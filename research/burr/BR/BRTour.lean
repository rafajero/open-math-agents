import BRResult
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000

include ori in
theorem smallest (S : Finset V) (h : Gap A (n+1) S) (sz : S.card ≤ 2*n+1) :
    (∀ x ∈ S, (inc A S x).card=n ∧ (out A univ x).card=n+1) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → A x y ∨ A y x) := by
  have count (x) (hx : x ∈ S) :
      (inc A S x).card + (out A S x).card + 1 ≤ S.card := by
    have sub : inc A S x ∪ out A S x ⊆ S.erase x := by
      intro y hy
      rcases mem_union.mp hy with hy|hy
      all_goals
        obtain ⟨ys,e⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,ys⟩
    have dis : Disjoint (inc A S x) (out A S x) := disjoint_left.mpr
      fun _ h g => ori _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
    have := card_le_card sub
    rw [card_union_of_disjoint dis] at this
    have := card_erase_add_one hx
    omega
  have low (x) (hx : x∈S) : n ≤ (inc A S x).card ∧ (out A S x).card ≤ n := by
    obtain ⟨a,b,_⟩ := h.2 _ hx
    have := count _ hx
    constructor <;> omega
  have reg := balance A S n low
  constructor
  · intro x hx
    have := count _ hx
    have := (reg x hx).2
    obtain ⟨a,b,_⟩ := h.2 _ hx
    constructor <;> omega
  intro x hx y hy diff
  by_contra! no
  have sub : inc A S x ∪ out A S x ⊆ (S.erase x).erase y := by
    intro z hz
    rcases mem_union.mp hz with e|e
    · obtain ⟨mem,a⟩ := mem_filter.mp e
      exact mem_erase.mpr ⟨by rintro rfl;exact no.2 a,mem_erase.mpr
        ⟨by rintro rfl;exact ori _ _ a a,mem⟩⟩
    obtain ⟨mem,a⟩ := mem_filter.mp e
    exact mem_erase.mpr ⟨by rintro rfl;exact no.1 a,mem_erase.mpr
      ⟨by rintro rfl;exact ori _ _ a a,mem⟩⟩
  have dis : Disjoint (inc A S x) (out A S x) := disjoint_left.mpr
    fun _ h g => ori _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  have := card_le_card sub
  rw [card_union_of_disjoint dis] at this
  have := card_erase_add_one hx
  have := card_erase_add_one (show y ∈ S.erase x from mem_erase.mpr ⟨diff.symm,hy⟩)
  have := (reg x hx).1
  have := (reg x hx).2
  omega

include ori in
omit [Fintype V] in
theorem dominates (S : Finset V) (ne : S.Nonempty)
    (hc : 2≤c) (deg : ∀ x ∈ S,(inc A S x).card=c)
    (tour : ∀ x ∈ S, ∀ y ∈ S, x≠y → A x y ∨ A y x) :
    ∃ P ⊆ S,P.card=c ∧ ∀ z ∈ S, z ∉ P → ∃ w ∈ P, ¬A z w := by
  obtain ⟨x,hx⟩ := ne
  let B := inc A S x
  have len : B.card=c := deg x hx
  have bs : B ⊆ S := filter_subset _ _
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have pick : ∃ y ∈ B, ∃ z ∈ B, A z y := by
    rcases tour _ (bs hu) _ (bs hv) uv with e|e
    · exact ⟨v,hv,u,hu,e⟩
    exact ⟨u,hu,v,hv,e⟩
  obtain ⟨y,hy,z,hz,zy⟩ := pick
  have off : x ∉ B := fun h => ori _ _ (mem_filter.mp h).2 (mem_filter.mp h).2
  refine ⟨insert x (B.erase y),insert_subset hx ((erase_subset y B).trans bs),?_,?_⟩
  · rw [card_insert_of_notMem (fun h => off (mem_of_mem_erase h)),card_erase_add_one hy,len]
  intro a ha free
  by_cases ax : A a x
  · have ay : a=y := by
      by_contra no
      exact free (mem_insert_of_mem (mem_erase.mpr ⟨no,mem_filter.mpr ⟨ha,ax⟩⟩))
    subst a
    exact ⟨z,mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl;exact ori _ _ zy zy,hz⟩),ori _ _ zy⟩
  exact ⟨x,mem_insert_self ..,ax⟩

include ori in
omit [Fintype V] in
theorem tourPath (P : Finset V) (sz : P.card=c) (hc : 0<c)
    (tour : ∀ x ∈ P, ∀ y ∈ P, x≠y → A x y ∨ A y x) :
    ∃ p : Fin c → V, Function.Injective p ∧ univ.image p=P ∧
      ∀ i j,i.val+1=j.val → A (p i) (p j) := by
  let R := fun x y : ↥P => A x.val y.val
  have eq : fromRel R = ⊤ := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj]
    exact ⟨fun h => h.1,fun h => ⟨h,tour _ x.property _ y.property (fun e => h (Subtype.ext e))⟩⟩
  have chi : (((c-1)+1 : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber := by
    rw [eq,chromaticNumber_top,Nat.sub_add_cancel hc,Fintype.card_coe,sz]
  obtain ⟨p,pi,e,_⟩ := anyPath R (fun x y => ori x.val y.val) hc (by omega) chi
  let q := Subtype.val ∘ p
  have inj : Function.Injective q := Subtype.val_injective.comp pi
  refine ⟨q,inj,eq_of_subset_of_card_le (fun y hy => ?_) ?_,e⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (p j).property
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,sz]
#print axioms smallest
#print axioms dominates
#print axioms tourPath
end BurrP1.Twin.Spine.Multi.Seven
