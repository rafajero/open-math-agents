import Sumner_TwoLeafPools

namespace SumnerLocal.Round104
open Finset
variable {V : Type*} [DecidableEq V] (R : V → V → Prop)
def Adj (x y : V) := R x y ∨ R y x
def Inner (S : Finset V) (v : V) := ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Adj R v a ∧ Adj R v b
noncomputable def inners (S : Finset V) : Finset V := by
  classical
  exact S.filter (Inner R S)
noncomputable def sinks (S : Finset V) : Finset V := by
  classical
  exact S.filter (fun x => ∀ y ∈ S, ¬ R x y)
noncomputable def outs (S : Finset V) (v : V) : Finset V := by
  classical
  exact S.filter (R v)
def Source (S : Finset V) (x : V) := ∀ y ∈ S, ¬ R y x
def Terminal (S A : Finset V) := ∀ x ∈ A, ∀ y ∈ S, R x y → y ∈ A
theorem memI {S : Finset V} {v : V} : v ∈ inners R S ↔ v ∈ S ∧ Inner R S v := by
  classical
  exact mem_filter

private theorem keepInner {S : Finset V} {x v : V} (hi : v ∈ inners R S)
    (hne : v ≠ x) (h : ¬ Adj R v x) : v ∈ inners R (S.erase x) := by
  obtain ⟨hv,a,ha,b,hb,hab,hva,hvb⟩ := (memI R).mp hi
  exact (memI R).mpr ⟨mem_erase.mpr ⟨hne,hv⟩,a,mem_erase.mpr ⟨fun e => h (e ▸ hva),ha⟩,
    b,mem_erase.mpr ⟨fun e => h (e ▸ hvb),hb⟩,hab,hva,hvb⟩

private theorem keepMany {S : Finset V} {x : V} (hs : Source R S x)
    (large : 9 ≤ (inners R S).card) (cap : (outs R S x).card ≤ 3) :
    5 ≤ (inners R (S.erase x)).card := by
  classical
  have sub : inners R S ⊆ inners R (S.erase x) ∪ insert x (outs R S x) := by
    intro v hv
    by_cases e : v=x
    · exact mem_union_right _ (mem_insert.mpr (Or.inl e))
    by_cases h : R x v
    · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨((memI R).mp hv).1,h⟩))
    exact mem_union_left _ (keepInner R hv e (fun q => q.elim (hs v ((memI R).mp hv).1) h))
  have h₁ := card_le_card sub
  have h₂ := card_union_le (inners R (S.erase x)) (insert x (outs R S x))
  have h₃ := card_insert_le x (outs R S x)
  omega

private theorem protectedTarget {S : Finset V} (asym : ∀ x y, R x y → ¬ R y x)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : R x y) :
    y ∈ inners R S ∪ sinks R S := by
  classical
  by_cases sk : ∀ z ∈ S, ¬ R y z
  · exact mem_union_right _ (mem_filter.mpr ⟨hy,sk⟩)
  push_neg at sk
  obtain ⟨z,hz,yz⟩ := sk
  have ne : x ≠ z := by intro h; subst z; exact asym _ _ hxy yz
  exact mem_union_left _ ((memI R).mpr ⟨hy,x,hx,z,hz,ne,Or.inr hxy,Or.inl yz⟩)

private theorem eraseLeaf {S : Finset V} {x : V} (hx : x ∈ S)
    (hn : x ∉ inners R S) (hs : Source R S x) (many : 6 ≤ (inners R S).card) :
    5 ≤ (inners R (S.erase x)).card := by
  classical
  have co : (outs R S x).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha,xa⟩ := mem_filter.mp ha
    obtain ⟨hb,xb⟩ := mem_filter.mp hb
    by_contra ne
    exact hn ((memI R).mpr ⟨hx,a,ha,b,hb,ne,Or.inl xa,Or.inl xb⟩)
  have sub : inners R S ⊆ inners R (S.erase x) ∪ outs R S x := by
    intro v hv
    by_cases h : R x v
    · exact mem_union_right _ (mem_filter.mpr ⟨((memI R).mp hv).1,h⟩)
    exact mem_union_left _ (keepInner R hv (fun e => hn (e ▸ hv))
      (fun q => q.elim (hs v ((memI R).mp hv).1) h))
  have u := card_union_le (inners R (S.erase x)) (outs R S x)
  have j := card_le_card sub
  omega

/-- With exactly five internal vertices, protecting the union of internal
vertices and sinks costs an overlap. That overlap pays for the second extra
witness needed at an internal sink. -/
private theorem fiveProtected {S : Finset V} (asym : ∀ x y, R x y → ¬ R y x)
    (hn : 13 < S.card) (num : (inners R S).card = 5) (sk : (sinks R S).card ≤ 3) :
    ∃ x ∈ S, Source R S x ∧ 5 ≤ (inners R (S.erase x)).card := by
  classical
  let I := inners R S
  let K := sinks R S
  have wit (v : I) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Adj R v.val a ∧ Adj R v.val b ∧
      (v.val ∈ K ∨ b ∈ I ∪ K) := by
    obtain ⟨hv,y,hy,z,hz,ne,vy,vz⟩ := (memI R).mp v.2
    by_cases sink : v.val ∈ K
    · exact ⟨y,hy,z,hz,ne,vy,vz,Or.inl sink⟩
    have ex : ∃ w ∈ S, R v.val w := by
      by_contra! h
      exact sink (mem_filter.mpr ⟨hv,h⟩)
    obtain ⟨w,hw,vw⟩ := ex
    have target := protectedTarget R asym hv hw vw
    by_cases yw : y=w
    · exact ⟨z,hz,w,hw,yw ▸ ne.symm,vz,Or.inl vw,Or.inr target⟩
    · exact ⟨y,hy,w,hw,yw,vy,Or.inl vw,Or.inr target⟩
  choose a ha b hb ne va vb special using wit
  let A := I.attach.image a
  let B := (I ∩ K).attach.image (fun t => b ⟨t.val,(mem_inter.mp t.2).1⟩)
  let Z := ((I ∪ K) ∪ A) ∪ B
  have ca : A.card ≤ I.card := by simpa [A] using (card_image_le (s := I.attach) (f := a))
  have cb : B.card ≤ (I ∩ K).card := by
    simpa [B] using (card_image_le (s := (I ∩ K).attach) (f := fun t => b ⟨t.val,(mem_inter.mp t.2).1⟩))
  have cz : Z.card ≤ 13 := by
    have ci := card_union_add_card_inter I K
    have cu := card_union_le (I ∪ K) A
    have cv := card_union_le ((I ∪ K) ∪ A) B
    change I.card = 5 at num
    change K.card ≤ 3 at sk
    dsimp [Z]; omega
  obtain ⟨x,hx,hz⟩ := Finset.not_subset.mp
    (fun h : S ⊆ Z => (not_le_of_lt (lt_of_le_of_lt cz hn)) (card_le_card h))
  have xn : x ∉ I ∧ x ∉ K ∧ x ∉ A ∧ x ∉ B := by
    simpa only [Z,mem_union,not_or,and_assoc] using hz
  have source : Source R S x := by
    intro y hy h
    exact (not_or.mpr ⟨xn.1,xn.2.1⟩) (mem_union.mp (protectedTarget R asym hy hx h))
  refine ⟨x,hx,source,?_⟩
  rw [← num]
  apply card_le_card
  intro v h
  let t : I := ⟨v,h⟩
  have an : a t ≠ x := fun e => xn.2.2.1 (e ▸ mem_image_of_mem a (Finset.mem_attach I t))
  have bn : b t ≠ x := by
    intro e
    rcases special t with hs | hp
    · let u : ↥(I ∩ K) := ⟨v,mem_inter.mpr ⟨h,hs⟩⟩
      have bm : b t ∈ B := mem_image_of_mem _ (Finset.mem_attach _ u)
      exact xn.2.2.2 (e ▸ bm)
    · exact (not_or.mpr ⟨xn.1,xn.2.1⟩) (mem_union.mp (e ▸ hp))
  exact (memI R).mpr ⟨mem_erase.mpr ⟨fun e => xn.1 (e ▸ h),((memI R).mp h).1⟩,
    a t,mem_erase.mpr ⟨an,ha t⟩,b t,mem_erase.mpr ⟨bn,hb t⟩,ne t,va t,vb t⟩

private theorem keepFewSharp {S : Finset V} (asym : ∀ x y, R x y → ¬ R y x)
    (hn : 13 < S.card) (lo : 5 ≤ (inners R S).card) (hi : (inners R S).card ≤ 8)
    (sk : (sinks R S).card ≤ 3) :
    ∃ x ∈ S, Source R S x ∧ 5 ≤ (inners R (S.erase x)).card := by
  classical
  by_cases five : (inners R S).card = 5
  · exact fiveProtected R asym hn five sk
  have cu := card_union_le (inners R S) (sinks R S)
  obtain ⟨x,hx,hz⟩ := Finset.not_subset.mp (fun h : S ⊆ inners R S ∪ sinks R S => by
    have := card_le_card h; omega)
  have source : Source R S x := fun y hy h => hz (protectedTarget R asym hy hx h)
  exact ⟨x,hx,source,eraseLeaf R hx (fun h => hz (mem_union_left _ h)) source (by omega)⟩

/-- A successor-closed kernel of order 8..13 with five internal vertices.
The source axiom is finite acyclicity; the bound on outdegree holds for forests
with at most three sinks, since distinct outgoing branches reach distinct sinks. -/
theorem small_kernel (S : Finset V) (asym : ∀ x y, R x y → ¬ R y x)
    (acyc : ∀ A ⊆ S, A.Nonempty → ∃ x ∈ A, Source R A x)
    (cap : ∀ A ⊆ S, ∀ x ∈ A, (outs R A x).card ≤ 3)
    (size : 8 ≤ S.card) (hi : 5 ≤ (inners R S).card) (sk : (sinks R S).card ≤ 3) :
    ∃ A ⊆ S, Terminal R S A ∧ 8 ≤ A.card ∧ A.card ≤ 13 ∧
      5 ≤ (inners R A).card ∧ (sinks R A).card ≤ 3 := by
  classical
  by_cases small : S.card ≤ 13
  · exact ⟨S,Subset.rfl,fun _ _ _ hy _ => hy,size,small,hi,sk⟩
  have step : ∃ x ∈ S, Source R S x ∧ 5 ≤ (inners R (S.erase x)).card := by
    by_cases many : 9 ≤ (inners R S).card
    · obtain ⟨x,hx,hs⟩ := acyc S Subset.rfl (Finset.card_pos.mp (by omega))
      exact ⟨x,hx,hs,keepMany R hs many (cap S Subset.rfl x hx)⟩
    · exact keepFewSharp R asym (by omega) hi (by omega) sk
  obtain ⟨x,hx,hs,hl⟩ := step
  have smaller := Finset.card_erase_of_mem hx
  have sub : S.erase x ⊆ S := Finset.erase_subset _ _
  have sn : sinks R (S.erase x) ⊆ sinks R S := by
    intro y h
    obtain ⟨hy,hout⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨sub hy, ?_⟩
    intro z hz
    by_cases eq : z=x
    · subst z; exact hs _ (sub hy)
    · exact hout z (mem_erase.mpr ⟨eq,hz⟩)
  obtain ⟨A,hA,ht,h8,h21,h5,h3⟩ := small_kernel (S.erase x) asym
    (fun U hU => acyc U (hU.trans sub)) (fun U hU => cap U (hU.trans sub))
    (by omega) hl ((card_le_card sn).trans sk)
  refine ⟨A,hA.trans sub,?_,h8,h21,h5,h3⟩
  intro u hu v hv edge
  have ne : v ≠ x := fun h => hs u (sub (hA hu)) (h ▸ edge)
  exact ht u hu v (mem_erase.mpr ⟨ne,hv⟩) edge
termination_by S.card
decreasing_by simp_wf; omega

set_option linter.hashCommand false
#print axioms small_kernel
end SumnerLocal.Round104
