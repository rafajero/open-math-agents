import BSRank
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b n m l : ℕ}
set_option maxHeartbeats 2400000

omit [DecidableRel A] in
theorem startWith (x : V) (p : Fin n → V) (pi : Function.Injective p)
    (edge : ∀ i j, i.val+1=j.val → A (p i) (p j))
    (fresh : x ∉ univ.image p) (link : ∀ i, i.val=0 → A x (p i)) :
    ∃ q : Fin (n+1) → V, Function.Injective q ∧
      (∀ i j, i.val+1=j.val → A (q i) (q j)) ∧ q 0=x ∧ ∀ i, q i.succ = p i := by
  let q : Fin (n+1) → V := Fin.cons x p
  have sep (j) : x ≠ p j := fun e => fresh (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
  refine ⟨q,?_,?_,by simp [q],fun _ => by simp [q]⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [q]
    · exact fun h => (sep _ h).elim
    · exact (sep _).symm
    exact fun h => pi h
  intro i j eq
  cases j using Fin.cases with
  | zero => simp at eq
  | succ j =>
    cases i using Fin.cases with
    | zero => simpa [q] using link j (by simp at eq;omega)
    | succ i => simpa [q] using edge i j (by simp at eq;omega)
#print axioms startWith

/-- From a longest directed path, take a cycle containing a long initial segment. -/
theorem longLoop (U : Finset V) (ne : U.Nonempty) (hm : 0 < m)
    (deg : ∀ x ∈ U, m ≤ (inc A U x).card) :
    ∃ n, m ≤ n ∧ ∃ p : Fin n → V, Function.Injective p ∧ (∀ i,p i ∈ U) ∧
      (∀ i j,i.val+1=j.val → A (p i) (p j)) ∧
      (∀ i j,i.val+1=n → j.val=0 → A (p i) (p j)) := by
  let has (n : ℕ) := 0<n ∧ ∃ p : Fin n → V, Function.Injective p ∧ (∀ i,p i ∈ U) ∧
    (∀ i j,i.val+1=j.val → A (p i) (p j))
  have bound (k) (h : has k) : k < U.card+1 := by
    obtain ⟨_,p,pi,ps,_⟩ := h
    have sub : univ.image p ⊆ U := image_subset_iff.mpr fun i _ => ps i
    have t := card_le_card sub
    rw [card_image_of_injective _ pi,card_univ,Fintype.card_fin] at t
    omega
  let K := (range (U.card+1)).filter has
  have on (k) (h : has k) : k ∈ K := mem_filter.mpr ⟨mem_range.mpr (bound _ h),h⟩
  have start : has m := ⟨hm,regSequence A U ne deg⟩
  obtain ⟨k,hk,best⟩ := K.exists_max_image id ⟨m,on _ start⟩
  obtain ⟨pos,p,pi,ps,path⟩ := (mem_filter.mp hk).2
  let o : Fin k := ⟨0,pos⟩
  have inside : inc A U (p o) ⊆ univ.image p := by
    intro y hy
    by_contra fresh
    obtain ⟨mem,e⟩ := mem_filter.mp hy
    obtain ⟨q,qi,qe,beg,tail⟩ := startWith A y p pi path fresh
      (fun i hi => by rw [show i=o from Fin.ext hi];exact e)
    have h : has (k+1) := by
      refine ⟨by omega,q,qi,?_,qe⟩
      intro i
      cases i using Fin.cases with
      | zero => rw [beg];exact mem
      | succ i => rw [tail];exact ps i
    exact (Nat.not_succ_le_self _) (best _ (on _ h))
  let early := univ.filter fun i : Fin k => i.val+1 < m
  have small : (early.image p).card < (inc A U (p o)).card := by
    have sub : early.image Fin.val ⊆ range (m-1) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (by have := (mem_filter.mp hj).2;omega)
    have h := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective,card_range] at h
    exact card_image_le.trans_lt ((show early.card < m by omega).trans_le (deg _ (ps o)))
  obtain ⟨v,hv,late⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨j,_,rfl⟩ := mem_image.mp (inside hv)
  have big : m ≤ j.val+1 := le_of_not_gt fun h => late (mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ _,h⟩))
  let lift : Fin (j.val+1) → Fin k := fun i => ⟨i.val,by omega⟩
  refine ⟨_,big,p ∘ lift,pi.comp ?_,fun i => ps _,fun i l h => path _ _ h,?_⟩
  · intro i l eq
    exact Fin.ext (congrArg (fun j : Fin k => j.val) eq)
  intro i l hi hl
  dsimp only [Function.comp_apply]
  rw [show lift i=j from Fin.ext (by dsimp [lift];omega),show lift l=o from Fin.ext hl]
  exact (mem_filter.mp hv).2
#print axioms longLoop

/-- A long cycle furnishes a set of starting points for paths inside the same set. -/
theorem loopStarts (U : Finset V) (ne : U.Nonempty) (hl : 0 < l)
    (deg : ∀ x ∈ U, l ≤ (inc A U x).card) :
    ∃ S ⊆ U, S.Nonempty ∧ ∀ v ∈ S, ∃ p : Fin l → V, Function.Injective p ∧
      (∀ i, p i ∈ S) ∧ (∀ i j,i.val+1=j.val → A (p i) (p j)) ∧ p ⟨0,hl⟩=v := by
  obtain ⟨n,big,p,pi,ps,path,last⟩ := longLoop A U ne hl deg
  refine ⟨univ.image p,image_subset_iff.mpr (fun i _ => ps i),?_,?_⟩
  · exact ⟨_,mem_image_of_mem p (mem_univ ⟨0,by omega⟩)⟩
  intro v hv
  obtain ⟨k,_,rfl⟩ := mem_image.mp hv
  let turn (i : Fin l) : Fin n :=
    ⟨if k.val+i.val<n then k.val+i.val else k.val+i.val-n,by split <;> omega⟩
  refine ⟨p ∘ turn,pi.comp ?_,fun i => mem_image_of_mem p (mem_univ _),?_,?_⟩
  · intro i j e
    have := congrArg Fin.val e
    apply Fin.ext
    dsimp only [turn] at this
    split_ifs at this <;> omega
  · intro i j h
    by_cases wrap : k.val+j.val = n
    · apply last
      · dsimp [turn];split <;> omega
      · dsimp [turn];split <;> omega
    apply path
    dsimp [turn];split_ifs <;> omega
  dsimp only [Function.comp_apply]
  congr 1
  exact Fin.ext (by simp [turn,k.isLt])
#print axioms loopStarts

/-- A maximal self-contained family of starts contains all its predecessors in U. -/
theorem closedStarts (U : Finset V) (ne : U.Nonempty) (l : ℕ) (hl : 0 < l)
    (deg : ∀ x ∈ U, l ≤ (inc A U x).card) :
    ∃ S ⊆ U, S.Nonempty ∧ (∀ v ∈ S, inc A U v ⊆ S) ∧
      ∀ v ∈ S, ∃ p : Fin l → V, Function.Injective p ∧
      (∀ i, p i ∈ S) ∧ (∀ i j,i.val+1=j.val → A (p i) (p j)) ∧ p ⟨0,hl⟩=v := by
  let ok (S : Finset V) := S.Nonempty ∧ ∀ v ∈ S, ∃ p : Fin l → V, Function.Injective p ∧
      (∀ i,p i ∈ S) ∧ (∀ i j,i.val+1=j.val → A (p i) (p j)) ∧ p ⟨0,hl⟩=v
  let C := U.powerset.filter ok
  obtain ⟨T,tu,seed⟩ := loopStarts A U ne hl deg
  obtain ⟨S,hs,best⟩ := C.exists_max_image Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr tu,seed⟩⟩
  obtain ⟨mem,ns,start⟩ := mem_filter.mp hs
  have su := mem_powerset.mp mem
  refine ⟨S,su,ns,?_,start⟩
  intro v hv x hx
  obtain ⟨xu,link⟩ := mem_filter.mp hx
  by_contra fresh
  have larger : insert x S ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xu su),insert_nonempty _ _,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|ys
    · obtain ⟨p,pi,ps,pe,beg⟩ := start _ hv
      obtain ⟨q,qi,qe,first,tail⟩ := startWith A y p pi pe
        (fun h => by obtain ⟨i,_,rfl⟩ := mem_image.mp h;exact fresh (ps i))
        (fun i hi => by rw [show i=⟨0,hl⟩ from Fin.ext hi,beg];exact link)
      have belongs (i) : q i ∈ insert y S := by
        cases i using Fin.cases with
        | zero => rw [first];exact mem_insert_self _ _
        | succ i => rw [tail];exact mem_insert_of_mem (ps i)
      refine ⟨q ∘ Fin.castSucc,qi.comp (fun _ _ e => Fin.castSucc_injective _ e),
        fun i => belongs _,fun i j h => qe _ _ h,first⟩
    obtain ⟨p,pi,ps,pe,beg⟩ := start _ ys
    exact ⟨p,pi,fun i => mem_insert_of_mem (ps i),pe,beg⟩
  exact (card_lt_card (ssubset_insert fresh)).not_ge (best _ larger)
#print axioms closedStarts

include ori in
theorem startSet (U : Finset V) (ne : U.Nonempty) (m : ℕ)
    (deg : ∀ x ∈ U, m ≤ (inc A U x).card) (l : ℕ) (hl : 0 < l) (lm : l ≤ m) :
    ∃ S ⊆ U, 2*m+1 ≤ S.card ∧ ∀ v ∈ S, ∃ p : Fin l → V, Function.Injective p ∧
      (∀ i, p i ∈ S) ∧ (∀ i j, i.val+1=j.val → A (p i) (p j)) ∧ p ⟨0,hl⟩=v := by
  obtain ⟨S,su,ns,close,paths⟩ := closedStarts A U ne l hl (fun x hx => lm.trans (deg _ hx))
  refine ⟨S,su,?_,paths⟩
  have h := BurrP1.Batch.LocalMove.pressure (⟨A⟩ : Digraph V) false ori S ns (r:=m)
    (fun x hx => by
      apply le_trans (deg _ (su hx))
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨close _ hx hy,(mem_filter.mp hy).2⟩)
  omega
#print axioms startSet
end BurrP1.Twin.Spine.Multi.Seven
