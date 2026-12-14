import AllLoads
namespace BurrP1.Twin.Spine.Exit
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d b : ℕ}

omit [Fintype V] in
theorem choose (L : Fin b → Finset V) (q : ∀ z, b ≤ (L z).card) :
    ∃ g, Function.Injective g ∧ ∀ z, g z ∈ L z := by
  apply (all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro J
  by_cases h : J.Nonempty
  · obtain ⟨z,hz⟩ := h
    have a : J.card ≤ b := by simpa using card_le_univ J
    exact (a.trans (q z)).trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
  simp [not_nonempty_iff_eq_empty.mp h]

def Ready (A : V → V → Prop) [DecidableRel A] (p : Fin c → V) (d b : ℕ) :=
  Function.Injective p ∧ (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧
  ∀ i, d+b ≤ (inc A univ (p i) \ univ.image p).card

def Realized (A : V → V → Prop) (u : Fin d → Fin c) (v : Fin b → Fin c) :=
  ∃ (p : Fin c → V) (g : Fin b → V) (l : Fin d → V),
    Function.Injective (Sum.elim (Sum.elim p g) l) ∧
    (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧
    (∀ z, A (p (v z)) (g z)) ∧ ∀ z, A (l z) (p (u z))

theorem place (A : V → V → Prop) [DecidableRel A] (p : Fin c → V)
    (u : Fin d → Fin c) (v : Fin b → Fin c) (ok : Ready A p d b)
    (free : ∀ z, b ≤ (out A univ (p (v z)) \ univ.image p).card) :
    Realized A u v := by
  obtain ⟨g,gi,ge⟩ := choose (fun z => out A univ (p (v z)) \ univ.image p) free
  let L := fun z => (inc A univ (p (u z)) \ univ.image p) \ univ.image g
  have q (z) : d ≤ (L z).card := by
    have h := ok.2.2 (u z)
    have a := card_sdiff_add_card_inter (inc A univ (p (u z)) \ univ.image p) (univ.image g)
    have w : (univ.image g).card ≤ b := card_image_le.trans (by simp)
    have t := card_le_card (show (inc A univ (p (u z)) \ univ.image p) ∩ univ.image g ⊆
      univ.image g from inter_subset_right)
    unfold L;omega
  obtain ⟨l,li,le⟩ := choose L q
  have sep (i z) : p i ≠ g z := fun e => (mem_sdiff.mp (ge z)).2 (mem_image.mpr ⟨i,mem_univ _,e⟩)
  refine ⟨p,g,l,Thirteen.joinInj (Thirteen.joinInj ok.1 gi sep) li ?_,ok.2.1,
    fun z => (mem_filter.mp (mem_sdiff.mp (ge z)).1).2,
    fun z => (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (le z)).1).1).2⟩
  rintro (i|i) z e
  · exact (mem_sdiff.mp (mem_sdiff.mp (le z)).1).2 (mem_image.mpr ⟨i,mem_univ _,e⟩)
  exact (mem_sdiff.mp (le z)).2 (mem_image.mpr ⟨i,mem_univ _,e⟩)

theorem selectPath (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (hc : 0 < c) (hk : 2 ≤ c+d+b)
    (chi : ((2*(c+d+b)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ p : Fin c → V, Ready A p d b := by
  rw [show 2*(c+d+b)-2=2*(c+d+b-2)+2 by omega] at chi
  obtain ⟨p,pi,e,q⟩ := stocked A ori hc (by omega) chi
  exact ⟨p,pi,e,fun i => by have := q i;omega⟩

theorem mixed (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (u : Fin d → Fin c) (v : Fin b → Fin c) (hc : 0 < c) (hk : 2 ≤ c+d+b)
    (chi : ((2*(c+d+b)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (deg : ∀ x, c+b-1 ≤ (out A univ x).card) : Realized A u v := by
  obtain ⟨p,pi,e,q⟩ := selectPath A ori hc hk chi
  apply place A p u v ⟨pi,e,q⟩
  intro z
  have h := outside (Thirteen.flip A) (fun x y => ori y x) univ p (v z)
  change (out A univ (p (v z))).card + 1 ≤ (out A univ (p (v z)) \ univ.image p).card+c at h
  have := deg (p (v z));omega

/-- A failed placement forces every stocked path to have a congested position. -/
theorem obstruction (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (u : Fin d → Fin c) (v : Fin b → Fin c) (p : Fin c → V)
    (ok : Ready A p d b) (no : ¬Realized A u v) :
    ∃ z, (out A univ (p (v z)) \ univ.image p).card < b ∧
      (out A univ (p (v z))).card + 2 ≤ c+b ∧
      (∀ j : Fin c, (v z).val+1=j.val → (out A univ (p (v z))).card + 3 ≤ c+b) ∧
      ((v z).val+b ≤ (out A univ (p (v z))).card →
        ∃ j : Fin c, (v z).val+1 < j.val ∧ A (p (v z)) (p j)) := by
  have bad : ¬∀ z, b ≤ (out A univ (p (v z)) \ univ.image p).card :=
    fun h => no (place A p u v ok h)
  push Not at bad
  obtain ⟨z,h⟩ := bad
  let i := v z
  let P := univ.image p
  let O := out A univ (p i)
  have t := card_sdiff_add_card_inter O P
  change (O \ P).card < b at h
  have size : P.card ≤ c := card_image_le.trans (by simp)
  have ip : p i ∈ P := mem_image_of_mem _ (mem_univ _)
  have sub : O ∩ P ⊆ P.erase (p i) := by
    intro x a
    obtain ⟨l,r⟩ := mem_inter.mp a
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ (mem_filter.mp l).2 (mem_filter.mp l).2,r⟩
  have := card_erase_add_one ip
  have := card_le_card sub
  refine ⟨z,h,show O.card + 2 ≤ c+b by omega,?_,?_⟩
  · intro j eq
    change i.val+1=j.val at eq
    have jp : p j ∈ P.erase (p i) :=
      mem_erase.mpr ⟨ok.1.ne (Fin.ne_of_val_ne (by omega)),mem_image_of_mem _ (mem_univ _)⟩
    have less : O ∩ P ⊆ (P.erase (p i)).erase (p j) := by
      intro x a
      exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ (ok.2.1 i j eq) (mem_filter.mp (mem_inter.mp a).1).2,sub a⟩
    have := card_erase_add_one jp
    have := card_le_card less
    change O.card+3 ≤ c+b
    omega
  intro big
  change i.val+b ≤ O.card at big
  by_contra! fail
  let S := univ.filter fun j : Fin c => j.val < i.val
  have lo : O ∩ P ⊆ S.image p := by
    intro x a
    obtain ⟨l,r⟩ := mem_inter.mp a
    obtain ⟨j,_,rfl⟩ := mem_image.mp r
    have e : A (p i) (p j) := (mem_filter.mp l).2
    have ne : j.val ≠ i.val := fun q => (mem_erase.mp (sub a)).1 (congrArg p (Fin.ext q))
    have n : i.val+1 ≠ j.val := fun q => ori _ _ (ok.2.1 i j q) e
    have up : ¬ i.val+1 < j.val := fun q => fail j q e
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩
  have small : S.image Fin.val ⊆ range i.val := by
    intro x a
    obtain ⟨j,r,rfl⟩ := mem_image.mp a
    exact mem_range.mpr (mem_filter.mp r).2
  have a := card_le_card small
  rw [card_image_of_injective _ Fin.val_injective,card_range] at a
  have := (card_le_card lo).trans card_image_le
  omega

theorem internal (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (u : Fin d → Fin c) (v : Fin b → Fin c) (hc : 0 < c) (hk : 2 ≤ c+d+b)
    (chi : ((2*(c+d+b)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (pos : ∀ z, (v z).val+1 < c)
    (deg : ∀ x, d+b ≤ (inc A univ x).card → c+b ≤ (out A univ x).card+2) :
    Realized A u v := by
  obtain ⟨p,ok⟩ := selectPath A ori hc hk chi
  by_contra no
  obtain ⟨z,_,_,lim,_⟩ := obstruction A ori u v p ok no
  have := lim ⟨_,pos z⟩ rfl
  have := deg _ ((ok.2.2 (v z)).trans (card_le_card sdiff_subset))
  omega
#print axioms choose
#print axioms place
#print axioms selectPath
#print axioms mixed
#print axioms obstruction
#print axioms internal
end BurrP1.Twin.Spine.Exit
