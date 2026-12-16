import BSMixed
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 2200000
include ori in
theorem joinPair (Z F U : Finset V) (us : U ⊆ Z \ F)
    (hc : 7 ≤ c) (hn : n=5 ∨ n=6)
    (a : Fin 2 → Fin c) (ai : Function.Injective a) (pos : ∀ j, (a j).val < 7)
    (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (x : V) (one : n=5 → 1 ≤ (inc A F x).card)
    (p : Fin n → V) (pi : Function.Injective p)
    (ps : ∀ i, p i ∈ Z \ F ∧ p i ∉ U ∧ 2 ≤ (inc A F (p i)).card)
    (pe : ∀ i j,i.val+1=j.val → A (p i) (p j))
    (link : ∀ i, i.val+1=n → A (p i) x)
    (q : Fin (c-n) → V) (qi : Function.Injective q)
    (qs : ∀ i, q i ∈ U) (qe : ∀ i j,i.val+1=j.val → A (q i) (q j))
    (beg : q ⟨0,by omega⟩ = x)
    (z : V) (zu : z ∈ U) (fresh : z ∉ univ.image q)
    (yz : A z (q ⟨6-n,by omega⟩)) (outz : b+c ≤ (out A U z).card + n) :
    Placed A a w := by
  let f (i : Fin c) := if h : i.val < n then p ⟨i.val,h⟩ else q ⟨i.val-n,by omega⟩
  have left (i : Fin c) (h : i.val < n) : f i = p ⟨i.val,h⟩ := dif_pos h
  have right (i : Fin c) (h : ¬i.val < n) : f i = q ⟨i.val-n,by omega⟩ := dif_neg h
  have part (i : Fin c) : f i ∈ U ↔ n ≤ i.val := by
    by_cases h : i.val < n
    · rw [left i h];exact iff_of_false (ps _).2.1 (by omega)
    rw [right i h];exact iff_of_true (qs _) (by omega)
  have mem (i) : f i ∈ Z \ F := by
    by_cases h : i.val < n
    · rw [left i h];exact (ps _).1
    exact us ((part i).mpr (by omega))
  have fi : Function.Injective f := by
    intro i j e
    have same : n ≤ i.val ↔ n ≤ j.val := by rw [← part,← part,e]
    by_cases h : i.val < n
    · rw [left i h,left j (by omega)] at e
      exact Fin.ext (congrArg (@Fin.val n) (pi e))
    rw [right i h,right j (by omega)] at e
    have eq : i.val-n=j.val-n := congrArg Fin.val (qi e)
    exact Fin.ext (by omega)
  have atx (i : Fin c) (h : i.val=n) : f i=x := by
    rw [right _ (by omega),← beg];congr 1;exact Fin.ext (by dsimp;omega)
  have path (i j : Fin c) (e : i.val+1=j.val) : A (f i) (f j) := by
    by_cases h : j.val<n
    · rw [left i (by omega),left j h];exact pe _ _ e
    by_cases eq : j.val=n
    · rw [left i (by omega),atx j eq];apply link;dsimp;omega
    rw [right i (by omega),right j h];apply qe;dsimp;omega
  apply mixedPair A ori f fi path (fun i => high _ (mem i)) a ai pos w onto F exp
    (fun i => (mem_sdiff.mp (mem i)).2) _ z (mem_sdiff.mp (us zu)).2
  · intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    have := (part i).mp (e.symm ▸ zu)
    rw [right i (by omega)] at e
    exact fresh (mem_image.mpr ⟨_,mem_univ _,e⟩)
  · intro i h
    rw [right i (by omega)]
    have eq : (⟨i.val-n,by omega⟩ : Fin (c-n)) = ⟨6-n,by omega⟩ := Fin.ext (by dsimp;omega)
    rwa [eq]
  · have sub : out A U z ⊆ univ.image q ∪ (out A univ z \ univ.image f) := by
      intro v hv
      obtain ⟨vu,edge⟩ := mem_filter.mp hv
      by_cases h : v∈univ.image f
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        have := (part i).mp vu
        exact mem_union_left _ (mem_image.mpr ⟨_,mem_univ _,(right i (by omega)).symm⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,h⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have qsiz : (univ.image q).card ≤ c-n := card_image_le.trans (by simp)
    omega
  intro i hi
  by_cases lt : i.val<n
  · rw [left i lt]
    have := (ps ⟨i.val,lt⟩).2.2
    exact ⟨by omega,fun _ => this⟩
  rw [atx i (by omega)]
  exact ⟨one (by omega),by intro h;omega⟩
#print axioms joinPair
end BurrP1.Twin.Spine.Multi.Seven
