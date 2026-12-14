import DriftPair
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

noncomputable def hits (A : V → V → Prop) [DecidableRel A] (w : V) (g : Fin n → V) (j : ℕ) :=
  inc A univ w ∩ (univ.filter fun i : Fin n => i.val < j).image g

theorem hits_mono (A : V → V → Prop) [DecidableRel A] (w : V) (g : Fin n → V)
    {v : ℕ} (le : v ≤ j) : hits A w g v ⊆ hits A w g j := by
  apply inter_subset_inter Subset.rfl
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 le⟩,rfl⟩
#print axioms hits_mono

theorem grow (A : V → V → Prop) [DecidableRel A] (w : V)
    (g : Fin n → V) (gi : Function.Injective g)
    (h : Fin c → Fin n) (idx : ∀ i, (h i).val=j+i.val) (e : ℕ) :
    (hits A w g j).card+(hits A w (g ∘ h) e).card ≤ (hits A w g (j+e)).card := by
  have dis : Disjoint (hits A w g j) (hits A w (g ∘ h) e) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    obtain ⟨k,_,eq⟩ := mem_image.mp (mem_inter.mp hy).2
    have a : h k=i := gi eq
    have := idx k
    have := (mem_filter.mp hi).2
    omega
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  apply union_subset (hits_mono A w g (by omega))
  intro x hx
  obtain ⟨hv,t'⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp t'
  exact mem_inter.mpr ⟨hv,mem_image.mpr ⟨h i,mem_filter.mpr ⟨mem_univ _,
    by have := (mem_filter.mp hi).2; have := idx i;omega⟩,rfl⟩⟩
#print axioms grow

theorem readyDual (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (p : Fin c → V) (w : V) (pi : Function.Injective p)
    (sep : ∀ i, p i ≠ w) (path : ∀ i k, i.val+1=k.val → A (p k) (p i))
    (edge : A (p r) w) (sz : l ≤ (inc A univ (p r) \ univ.image p).card)
    (room : l+t ≤ (inc A univ w \ univ.image p).card) :
    ContainsSubdigraph D (Relay.target r l t) := by
  obtain ⟨Z,good,g⟩ := exists_subset_card_eq sz
  let I := inc A univ w \ univ.image p
  apply finish D A ori sub r p w pi sep path edge (I \ Z) sdiff_subset
  · change l+t ≤ I.card at room
    have := card_sdiff_add_card_inter I Z
    have := card_le_card (show I ∩ Z ⊆ Z from inter_subset_right)
    omega
  rw [← g]
  apply card_le_card
  intro x hx
  have h := mem_sdiff.mp (good hx)
  exact mem_sdiff.mpr ⟨h.1, fun a => (mem_union.mp a).elim (fun v => (mem_sdiff.mp v).2 hx) h.2⟩
#print axioms readyDual

end BurrP1.Twin.Spine.Drift
