import Pivots
namespace Sumner.Seven.Repair

-- Index the six strict upper-triangular entries in order 01,02,03,12,13,23.
private def upper (a b c d e f : Bool) (i j : Fin 4) : Bool :=
  match i.val,j.val with
  | 0,1 => a | 0,2 => b | 0,3 => c | 1,2 => d | 1,3 => e | _,_ => f

private def graph4 (a b c d e f : Bool) (i j : Fin 4) : Bool :=
  if i=j then false else if i<j then upper a b c d e f i j else !(upper a b c d e f j i)

private theorem smallPaths : ∀ a b c d e f p q : Bool, ∃ i j k : Fin 4,
    i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ direction (graph4 a b c d e f) p i j = true ∧
      direction (graph4 a b c d e f) q j k = true := by decide

private theorem arm3 {V : Type} (R : V → V → Bool) (loop : ∀ x, R x x=false)
    (opp : ∀ x y, x≠y → R x y = !(R y x)) (L : List V) (nd : L.Nodup)
    (sz : 4≤L.length) (p q : Bool) :
    ∃ a b c, a∈L ∧ b∈L ∧ c∈L ∧ [a,b,c].Nodup ∧ direction R p a b=true ∧ direction R q b c=true := by
  match L with
  | x::y::z::w::tail =>
    let g (i : Fin 4) := [x,y,z,w][i.val]'(by exact i.isLt)
    have includes (i : Fin 4) : g i ∈ x::y::z::w::tail := by
      exact List.mem_append_left tail (List.getElem_mem (l:=[x,y,z,w]) i.isLt)
    have inj : ∀ i j : Fin 4, g i=g j → i=j := by
      intro i j h
      have first : [x,y,z,w].Nodup := ((List.nodup_append (l₁:=[x,y,z,w]) (l₂:=tail)).mp nd).1
      have hne := List.pairwise_iff_getElem.mp first
      by_cases ij : i.val<j.val
      · exact False.elim (hne i.val j.val i.isLt j.isLt ij h)
      by_cases ji : j.val<i.val
      · exact False.elim (hne j.val i.val j.isLt i.isLt ji h.symm)
      exact Fin.ext (by omega)
    let U := upper (R x y) (R x z) (R x w) (R y z) (R y w) (R z w)
    let M := graph4 (R x y) (R x z) (R x w) (R y z) (R y w) (R z w)
    have enc (i j : Fin 4) (lt : i<j) : U i j=R (g i) (g j) := by
      have ci : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      have cj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases ci with rfl|rfl|rfl|rfl <;> rcases cj with rfl|rfl|rfl|rfl <;> first | rfl | contradiction
    have eq (i j : Fin 4) : M i j = R (g i) (g j) := by
      by_cases h : i=j
      · subst j; simp [M,graph4,loop]
      by_cases lt : i<j
      · simpa [M,graph4,h,lt,U] using enc i j lt
      · have rr := opp (g i) (g j) (fun e => h (inj i j e))
        simp only [M,graph4,if_neg h,if_neg lt]
        change (!(U j i)) = R (g i) (g j)
        rw [enc j i (by omega)]; exact rr.symm
    have de (b : Bool) (i j : Fin 4) : direction M b i j = direction R b (g i) (g j) := by
      cases b <;> exact eq _ _
    obtain ⟨i,j,k,ij,jk,ik,e1,e2⟩ := smallPaths (R x y) (R x z) (R x w) (R y z) (R y w) (R z w) p q
    refine ⟨g i,g j,g k,includes _,includes _,includes _,?_,(de p i j).symm.trans e1,(de q j k).symm.trans e2⟩
    have d1 : g i≠g j := fun h => ij (inj i j h)
    have d2 : g i≠g k := fun h => ik (inj i k h)
    have d3 : g j≠g k := fun h => jk (inj j k h)
    simp [d1,d2,d3]
  | [] | [_] | [_,_] | [_,_,_] => simp_all

/-- Every tournament on at least sixteen vertices realizes any orientation
of a seven-vertex path. Only core sizes 7..10
and the minority high set are relevant in the application. -/
theorem sevenOfSixteen {V : Type} (R : V → V → Bool) (loop : ∀ x, R x x=false)
    (opp : ∀ x y, x≠y → R x y = !(R y x)) (S : List V) (nd : S.Nodup)
    (sz : 16≤S.length) (b₀ b₁ b₂ b₃ b₄ b₅ : Bool) :
    ∃ a b c d e f g, [a,b,c,d,e,f,g].Nodup ∧ (∀ x ∈ [a,b,c,d,e,f,g], x ∈ S) ∧
      direction R b₀ a b=true ∧ direction R b₁ b c=true ∧ direction R b₂ c d=true ∧
      direction R b₃ d e=true ∧ direction R b₄ e f=true ∧ direction R b₅ f g=true := by
  obtain ⟨d,hd,L,K,nl,nk,lc,kc,hl,hk,dis⟩ := pools R loop opp S nd (!b₂) b₃ 4 4 (by decide) (by decide) sz
  obtain ⟨a,b,c,ha,hb,hc,nd₁,ab,bc⟩ := arm3 R loop opp L nl lc b₀ b₁
  obtain ⟨e,f,g,he,hf,hg,nd₂,ef,fg⟩ := arm3 R loop opp K nk kc b₄ b₅
  have inL (x) (h : x ∈ [a,b,c]) : x∈L := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> assumption
  have inK (x) (h : x ∈ [e,f,g]) : x∈K := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> assumption
  have dl : d ∉ L := by intro h; have := (hl d h).2; cases b₂ <;> simp [direction,loop] at this
  have dk : d ∉ K := by intro h; have := (hk d h).2; cases b₃ <;> simp [direction,loop] at this
  have out : (d::[e,f,g]).Nodup := List.nodup_cons.mpr ⟨fun h => dk (inK _ h),nd₂⟩
  have nd' : ([a,b,c]++d::[e,f,g]).Nodup := by
    refine List.nodup_append.mpr ⟨nd₁,out,?_⟩
    intro x hx y hy eq
    subst y
    rcases List.mem_cons.mp hy with eq|h
    · subst x; exact dl (inL _ hx)
    · exact dis _ (inL _ hx) (inK _ h)
  have cr := (hl c hc).2
  refine ⟨a,b,c,d,e,f,g,nd',?_,ab,bc,(by cases b₂ <;> exact cr),(hk e he).2,ef,fg⟩
  intro x hx
  change x ∈ [a,b,c]++d::[e,f,g] at hx
  rcases List.mem_append.mp hx with h|h
  · exact (hl _ (inL _ h)).1
  · rcases List.mem_cons.mp h with eq|h
    · exact eq ▸ hd
    · exact (hk _ (inK _ h)).1

#print axioms sevenOfSixteen
end Sumner.Seven.Repair
