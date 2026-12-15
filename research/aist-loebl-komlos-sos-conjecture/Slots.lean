import Extend
import Mathlib.Combinatorics.Hall.Finite

/-!
# LKS-14. High-neighbor assignments and short paths

@rafajero with Codex. Uses the strict expansion in LKS-12 and Mathlib's
finite form of Hall's marriage theorem.
-/

open SimpleGraph Finset LKS_H2
open LKS.Minimal (high highNeighbors IsMinimal low_expansion)
open LKS.Extend (Expands)
open LKS.Contacts (contact)

namespace LKS.Slots

variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The second coordinates distinguish two slots at each high vertex. One
slot at the prescribed vertex is unavailable. The prescription may be low. -/
theorem exists_assignment (expands : Expands G k) (u : Fin n) :
    ∃ f : ↥((high G k)ᶜ : Finset (Fin n)) → Fin n × Fin 2,
      Function.Injective f ∧ ∀ y,
      (f y).1 ∈ high G k ∧ G.Adj y.val (f y).1 ∧ f y ≠ (u, (0 : Fin 2)) := by
  classical
  let L := (high G k)ᶜ
  let valid (y : ↥L) : Finset (Fin n × Fin 2) :=
    (((high G k).filter fun h => G.Adj y.val h) ×ˢ (univ : Finset (Fin 2))).erase (u, 0)
  obtain ⟨f, finj, fm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' valid).mp (by
      intro S
      by_cases hempty : S = ∅
      · simp [hempty]
      let Y := S.image (fun y : ↥L => y.val)
      have cardY : Y.card = S.card := card_image_of_injective _ Subtype.val_injective
      have hY : Y.Nonempty := card_pos.mp (by
        rw [cardY]
        exact card_pos.mpr (nonempty_iff_ne_empty.mpr hempty))
      have lowY : Y ⊆ (high G k)ᶜ := by
        intro y hy
        obtain ⟨v, _, rfl⟩ := mem_image.mp hy
        exact v.property
      have strict := expands Y hY lowY
      let P := highNeighbors G k Y ×ˢ (univ : Finset (Fin 2))
      have cardP : P.card = 2 * (highNeighbors G k Y).card := by
        simp [P, card_product, Nat.mul_comm]
      have sub : P.erase (u, 0) ⊆ S.biUnion valid := by
        intro p hp
        obtain ⟨ne, inP⟩ := mem_erase.mp hp
        obtain ⟨nh, _⟩ := mem_product.mp inP
        obtain ⟨hh, y, hy, adj⟩ := mem_filter.mp nh
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
        exact mem_biUnion.mpr ⟨v, hv, mem_erase.mpr
          ⟨ne, mem_product.mpr ⟨mem_filter.mpr ⟨hh, adj⟩, mem_univ _⟩⟩⟩
      by_cases hu : (u, (0 : Fin 2)) ∈ P
      · have eq := card_erase_add_one hu
        exact le_trans (by omega) (card_le_card sub)
      · rw [erase_eq_of_notMem hu] at sub
        exact le_trans (by omega) (card_le_card sub))
  refine ⟨f, finj, fun y => ?_⟩
  obtain ⟨ne, h⟩ := mem_erase.mp (fm y)
  obtain ⟨hh, adj⟩ := mem_filter.mp (mem_product.mp h).1
  exact ⟨hh, adj, ne⟩

/-- The assignment has capacity two at every high vertex and capacity one
at the prescribed vertex. The estimate counts assignments into any set. -/
theorem assignment_capacity {f : ↥((high G k)ᶜ : Finset (Fin n)) → Fin n × Fin 2}
    (inj : Function.Injective f) {u : Fin n}
    (avoids : ∀ y, f y ≠ (u, (0 : Fin 2)))
    (S : Finset ↥((high G k)ᶜ : Finset (Fin n))) (A : Finset (Fin n))
    (maps : ∀ y ∈ S, (f y).1 ∈ A) :
    S.card + (if u ∈ A then 1 else 0) ≤ 2 * A.card := by
  let P := A ×ˢ (univ : Finset (Fin 2))
  have bound : S.card ≤ (P.erase (u, 0)).card := by
    apply card_le_card_of_injOn f _ inj.injOn
    intro y hy
    exact mem_erase.mpr ⟨avoids y, mem_product.mpr ⟨maps y hy, mem_univ _⟩⟩
  have cardP : P.card = 2 * A.card := by simp [P, card_product, Nat.mul_comm]
  by_cases hu : u ∈ A
  · have hit : (u, (0 : Fin 2)) ∈ P := mem_product.mpr ⟨hu, mem_univ _⟩
    rw [if_pos hu, ← cardP, ← card_erase_add_one hit]
    omega
  · have miss : (u, (0 : Fin 2)) ∉ P := fun h => hu (mem_product.mp h).1
    rw [erase_eq_of_notMem miss] at bound
    simpa [if_neg hu, cardP] using bound

/-- The assignment exists in every minimum-order median counterexample. -/
theorem assignment_in_minimal {T : SimpleGraph (Fin (k+1))}
    (minimal : IsMinimal T G) (u : Fin n) :
    ∃ f : ↥((high G k)ᶜ : Finset (Fin n)) → Fin n × Fin 2,
      Function.Injective f ∧ ∀ y,
      (f y).1 ∈ high G k ∧ G.Adj y.val (f y).1 ∧ f y ≠ (u, (0 : Fin 2)) :=
  exists_assignment (low_expansion minimal) u

/-- A single assignment of the low vertices to their high neighbors.
High vertices own themselves, with one slot reserved at `u`. -/
structure Ownership (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (u : Fin n) where
  owner : Fin n → Fin n
  high_fix : ∀ y ∈ high G k, owner y = y
  owner_high : ∀ y, owner y ∈ high G k
  low_adj : ∀ y, y ∉ high G k → G.Adj y (owner y)
  low_capacity : ∀ S A : Finset (Fin n), S ⊆ (high G k)ᶜ →
    (∀ y ∈ S, owner y ∈ A) → S.card + (if u ∈ A then 1 else 0) ≤ 2 * A.card

/-- Strict expansion gives an assignment with a reserved slot. -/
theorem exists_ownership (expands : Expands G k) (u : Fin n) :
    Nonempty (Ownership G k u) := by
  classical
  obtain ⟨f, injective, assigned⟩ := exists_assignment expands u
  let H := high G k
  let dest (y : Fin n) : Fin n := if h : y ∈ Hᶜ then (f ⟨y, h⟩).1 else y
  have onHigh {y : Fin n} (yh : y ∈ H) : dest y = y :=
    dif_neg (fun h => (mem_compl.mp h) yh)
  have onLow {y : Fin n} (yl : y ∈ Hᶜ) : dest y = (f ⟨y, yl⟩).1 := dif_pos yl
  refine ⟨⟨dest, fun _ h => onHigh h, ?_, ?_, ?_⟩⟩
  · intro y
    by_cases hy : y ∈ H
    · rwa [onHigh hy]
    · let yl : y ∈ Hᶜ := mem_compl.mpr hy
      rw [onLow yl]
      exact (assigned ⟨y, yl⟩).1
  · intro y hy
    let yl : y ∈ Hᶜ := mem_compl.mpr hy
    rw [onLow yl]
    exact (assigned ⟨y, yl⟩).2.1
  · intro S A low into
    let slots := S.subtype (fun y => y ∈ Hᶜ)
    have hcard : slots.card = S.card := by
      rw [card_subtype, filter_eq_self.mpr (fun y hy => low hy)]
    rw [← hcard]
    apply assignment_capacity injective (fun y => (assigned y).2.2)
    intro y hy
    rw [← onLow y.property]
    exact into y.val (mem_subtype.mp hy)

/-- The same assignment can be kept after each extension. -/
theorem ownership_in_minimal {T : SimpleGraph (Fin (k+1))}
    (minimal : IsMinimal T G) (u : Fin n) : Nonempty (Ownership G k u) :=
  exists_ownership (low_expansion minimal) u

namespace Ownership

variable {u : Fin n}

/-- In any set of vertices, the high vertices assigned to `A` have
a direct cardinality cost. The low vertices use the available slots. -/
theorem card_preimage (D : Ownership G k u) (R A : Finset (Fin n)) :
    (R.filter fun y => D.owner y ∈ A).card + (if u ∈ A then 1 else 0) ≤
      ((R ∩ high G k) ∩ A).card + 2 * A.card := by
  let F := R.filter fun y => D.owner y ∈ A
  have parts := card_filter_add_card_filter_not (s := F) (fun y => y ∈ high G k)
  have highCard : (F.filter fun y => y ∈ high G k).card ≤
      ((R ∩ high G k) ∩ A).card := by
    apply card_le_card
    intro y hy
    obtain ⟨yf, yh⟩ := mem_filter.mp hy
    obtain ⟨yr, yd⟩ := mem_filter.mp yf
    rw [D.high_fix y yh] at yd
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨yr, yh⟩, yd⟩
  have lowCard := D.low_capacity (F.filter fun y => y ∉ high G k) A
    (fun _ hy => mem_compl.mpr (mem_filter.mp hy).2)
    (fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).2)
  change F.card + _ ≤ _
  omega

/-- When the reserve and the origin are in the used set, at most
`3 * A.card - 2` neighbors can be owned by the used set. -/
theorem used_neighbor_count (D : Ownership G k u) (A : Finset (Fin n))
    {x : Fin n} (xu : x ∈ A) (uu : u ∈ A) :
    ((G.neighborFinset x).filter fun y => D.owner y ∈ A).card + 2 ≤ 3 * A.card := by
  have pre := D.card_preimage (G.neighborFinset x) A
  rw [if_pos uu] at pre
  have sub : (G.neighborFinset x ∩ high G k) ∩ A ⊆ A.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_, (mem_inter.mp hy).2⟩
    exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_inter.mp hy).1).1).ne.symm
  have direct := card_le_card sub
  have erase := card_erase_add_one xu
  omega

/-- Extend from any used high vertex, retaining the same assignment.
The chosen first vertex is automatically fresh among all vertices
whose owner was already used. -/
theorem extend_from (D : Ownership G k u) (A : Finset (Fin n))
    {x : Fin n} (xh : x ∈ high G k) (xu : x ∈ A) (uu : u ∈ A)
    (room : 3 * A.card < k + 2) :
    ∃ y ∈ G.neighborFinset x,
      D.owner y ∈ high G k \ A ∧
      (y ∈ high G k ∧ D.owner y = y ∨ y ∉ high G k ∧ G.Adj y (D.owner y)) := by
  have bound := D.used_neighbor_count A xu uu
  have degree : k ≤ G.degree x := (mem_filter.mp xh).2
  have cardN := G.card_neighborFinset_eq_degree x
  have free : ((G.neighborFinset x).filter fun y => D.owner y ∉ A).Nonempty := by
    apply card_pos.mp
    have split := card_filter_add_card_filter_not (s := G.neighborFinset x)
      (fun y => D.owner y ∈ A)
    omega
  obtain ⟨y, hy⟩ := free
  obtain ⟨yn, yo⟩ := mem_filter.mp hy
  refine ⟨y, yn, mem_sdiff.mpr ⟨D.owner_high y, yo⟩, ?_⟩
  by_cases yH : y ∈ high G k
  · exact .inl ⟨yH, D.high_fix y yH⟩
  · exact .inr ⟨yH, D.low_adj y yH⟩

/-- Occupied vertices whose owners belong to the used high set cannot
appear as the first vertex of an extension. -/
theorem extend_avoiding_owned (D : Ownership G k u) (A B : Finset (Fin n))
    (occupied : ∀ b ∈ B, D.owner b ∈ A)
    {x : Fin n} (xh : x ∈ high G k) (xu : x ∈ A) (uu : u ∈ A)
    (room : 3 * A.card < k + 2) :
    ∃ z ∈ high G k \ A, contact G G.Adj ((high G k)ᶜ \ B) x z := by
  obtain ⟨y, yn, out, shape⟩ := D.extend_from A xh xu uu room
  refine ⟨D.owner y, out, ?_⟩
  have edge := (G.mem_neighborFinset _ _).mp yn
  rcases shape with ⟨_, eq⟩ | ⟨low, adj⟩
  · exact .inl (by rwa [eq])
  · have hy : y ∉ B := fun h => (mem_sdiff.mp out).2 (occupied y h)
    exact .inr ⟨y, mem_sdiff.mpr ⟨mem_compl.mpr low, hy⟩, edge, adj.symm⟩

end Ownership

/-- A path is indexed by its first vertex after the origin. A high index
is the endpoint of a direct edge. A low index is the interior vertex of
a two-edge path, so these interiors are pairwise distinct. -/
structure ShortPaths (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (x : Fin n) where
  first : Finset (Fin n)
  dest : Fin n → Fin n
  first_adj : first ⊆ G.neighborFinset x
  count : G.degree x ≤ first.card + 1
  all_direct : G.neighborFinset x ∩ high G k ⊆ first
  endpoint : ∀ y ∈ first, dest y ∈ (high G k).erase x
  direct : ∀ y ∈ first, y ∈ high G k → dest y = y
  indirect : ∀ y ∈ first, y ∉ high G k → G.Adj y (dest y)
  card_preimage : ∀ A : Finset (Fin n),
    (first.filter fun y => dest y ∈ A).card ≤
      ((G.neighborFinset x ∩ high G k) ∩ A).card + 2 * A.card

/-- Reserving one slot at the origin gives a path for every high neighbor
and for all but at most one low neighbor. -/
theorem exists_short_paths (expands : Expands G k) (x : Fin n) :
    Nonempty (ShortPaths G k x) := by
  classical
  obtain ⟨own⟩ := exists_ownership expands x
  let H := high G k
  let N := G.neighborFinset x
  let dest := own.owner
  have onHigh {y : Fin n} (yh : y ∈ H) : dest y = y := own.high_fix y yh
  have low_capacity := own.low_capacity
  let P := N.filter fun y => dest y ≠ x
  have omitLow : N.filter (fun y => dest y = x) ⊆ Hᶜ := by
    intro y hy
    obtain ⟨yn, yd⟩ := mem_filter.mp hy
    apply mem_compl.mpr
    intro yh
    rw [onHigh yh] at yd
    exact ((G.mem_neighborFinset _ _).mp yn).ne yd.symm
  have omitBound := low_capacity (N.filter (fun y => dest y = x)) {x} omitLow
    (fun y hy => mem_singleton.mpr (mem_filter.mp hy).2)
  simp only [mem_singleton, if_true, card_singleton, Nat.mul_one] at omitBound
  have splitN : (N.filter (fun y => dest y = x)).card + P.card = N.card :=
    card_filter_add_card_filter_not (s := N) (fun y => dest y = x)
  have degreeN : N.card = G.degree x := G.card_neighborFinset_eq_degree x
  refine ⟨⟨P, dest, filter_subset _ _, ?_, ?_, ?_, fun _ _ yh => onHigh yh,
    ?_, ?_⟩⟩
  · rw [← degreeN, ← splitN]
    omega
  · intro y hy
    obtain ⟨yn, yh⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨yn, fun eq =>
      ((G.mem_neighborFinset _ _).mp yn).ne ((onHigh yh).symm.trans eq).symm⟩
  · intro y hy
    apply mem_erase.mpr
    refine ⟨(mem_filter.mp hy).2, ?_⟩
    by_cases yh : y ∈ H
    · rwa [onHigh yh]
    · exact own.owner_high y
  · intro y _ yh
    exact own.low_adj y yh
  · intro A
    have pre := own.card_preimage P A
    have bound : ((P ∩ H) ∩ A).card ≤ ((N ∩ H) ∩ A).card :=
      card_le_card (inter_subset_inter_right (inter_subset_inter_right (filter_subset _ _)))
    change (P.filter (fun y => dest y ∈ A)).card ≤ ((N ∩ H) ∩ A).card + 2 * A.card
    change (P.filter (fun y => dest y ∈ A)).card + _ ≤ ((P ∩ H) ∩ A).card + _ at pre
    omega

/-- In a minimum-order median counterexample, a high vertex starts at
least `k - 1` short paths with distinct interiors. -/
theorem short_paths_in_minimal {T : SimpleGraph (Fin (k+1))}
    (minimal : IsMinimal T G) (x : Fin n) :
    Nonempty (ShortPaths G k x) :=
  exists_short_paths (low_expansion minimal) x

namespace ShortPaths

variable {x : Fin n}

/-- Remove paths whose endpoint is in `A` or whose low interior is in `B`. -/
def available (P : ShortPaths G k x) (A B : Finset (Fin n)) : Finset (Fin n) :=
  P.first.filter (fun y => P.dest y ∉ A ∧ (y ∈ high G k ∨ y ∉ B))

/-- Only forbidden high neighbors block direct paths. Only forbidden
low neighbors can block an interior. -/
theorem available_count (P : ShortPaths G k x) (A B : Finset (Fin n)) :
    G.degree x ≤ (P.available A B).card + ((G.neighborFinset x ∩ high G k) ∩ A).card +
      2 * A.card + ((G.neighborFinset x ∩ (high G k)ᶜ) ∩ B).card + 1 := by
  classical
  let E := P.first.filter fun y => P.dest y ∈ A
  let I := P.first.filter fun y => y ∉ high G k ∧ y ∈ B
  have sub : E ∪ I ⊆ P.first := union_subset (filter_subset _ _) (filter_subset _ _)
  have split := card_sdiff_add_card_eq_card sub
  have unionBound := card_union_le E I
  have removed : P.first \ (E ∪ I) = P.available A B := by
    ext y
    by_cases h : y ∈ high G k <;> simp [E, I, available, h] <;> tauto
  rw [removed] at split
  have endBound := P.card_preimage A
  have lowBound : I.card ≤ ((G.neighborFinset x ∩ (high G k)ᶜ) ∩ B).card := by
    apply card_le_card
    intro y hy
    obtain ⟨sel, low, forbid⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨P.first_adj sel, mem_compl.mpr low⟩, forbid⟩
  have degreeBound := P.count
  change E.card ≤ _ at endBound
  omega

/-- A surviving path is a contact avoiding both forbidden sets. -/
theorem contact_of_mem_available (P : ShortPaths G k x) {A B : Finset (Fin n)}
    {y : Fin n} (hy : y ∈ P.available A B) :
    P.dest y ∈ (high G k).erase x \ A ∧
      contact G G.Adj ((high G k)ᶜ \ B) x (P.dest y) := by
  obtain ⟨first, endFree, midFree⟩ := mem_filter.mp hy
  have adj := (G.mem_neighborFinset _ _).mp (P.first_adj first)
  refine ⟨mem_sdiff.mpr ⟨P.endpoint y first, endFree⟩, ?_⟩
  by_cases hh : y ∈ high G k
  · exact .inl (by rwa [P.direct y first hh])
  · exact .inr ⟨y, mem_sdiff.mpr ⟨mem_compl.mpr hh, midFree.resolve_left hh⟩,
      adj, (P.indirect y first hh).symm⟩

/-- At most two indirect paths can end at any one high vertex. The
additional direct paths end among the high neighbors of the origin. -/
theorem available_destination_count (P : ShortPaths G k x) (A B : Finset (Fin n)) :
    let D := (P.available A B).image P.dest
    (P.available A B).card ≤ ((G.neighborFinset x ∩ high G k) \ A).card + 2 * D.card := by
  dsimp only
  let R := P.available A B
  let D := R.image P.dest
  have sub : R ⊆ P.first.filter (fun y => P.dest y ∈ D) := by
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1, mem_image_of_mem _ hy⟩
  have count := (card_le_card sub).trans (P.card_preimage D)
  have direct : (G.neighborFinset x ∩ high G k) ∩ D ⊆
      (G.neighborFinset x ∩ high G k) \ A := by
    intro t ht
    obtain ⟨h, hd⟩ := mem_inter.mp ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hd
    exact mem_sdiff.mpr ⟨h, (mem_filter.mp hy).2.1⟩
  exact count.trans (Nat.add_le_add_right (card_le_card direct) _)

/-- Keep one path to each surviving endpoint. The retained paths are
disjoint outside their common origin. -/
theorem distinct_paths (P : ShortPaths G k x) (A B : Finset (Fin n)) :
    ∃ S ⊆ P.available A B, Set.InjOn P.dest ↑S ∧
      S.card = ((P.available A B).image P.dest).card := by
  let R := P.available A B
  have onto : Set.SurjOn P.dest ↑R ↑(R.image P.dest) := by
    intro z hz
    obtain ⟨y, hy, eq⟩ := mem_image.mp (mem_coe.mp hz)
    exact ⟨y, hy, eq⟩
  obtain ⟨S, sub, inj, img⟩ := exists_subset_injOn_image_eq_of_surjOn (f := P.dest) (R : Set (Fin n)) (R.image P.dest) onto
  exact ⟨S, sub, inj, (card_image_of_injOn inj).symm.trans (congrArg Finset.card img)⟩

/-- Picking one path per endpoint retains the degree trade-off, including
when some endpoints and low interiors are forbidden. -/
theorem distinct_path_count (P : ShortPaths G k x) (A B : Finset (Fin n)) :
    ∃ S ⊆ P.available A B, Set.InjOn P.dest ↑S ∧
      G.degree x ≤ degIn G (high G k) x + 2 * (A.card + S.card) +
        ((G.neighborFinset x ∩ (high G k)ᶜ) ∩ B).card + 1 := by
  obtain ⟨S, sub, inj, cardS⟩ := P.distinct_paths A B
  refine ⟨S, sub, inj, ?_⟩
  have avail := P.available_count A B
  have dest := P.available_destination_count A B
  have partition : ((G.neighborFinset x ∩ high G k) \ A).card +
      ((G.neighborFinset x ∩ high G k) ∩ A).card = degIn G (high G k) x := by
    exact card_sdiff_add_card_inter _ _
  dsimp only at dest
  omega

/-- A contact exists whenever the degree exceeds the blocking budget. -/
theorem exists_available_contact (P : ShortPaths G k x) (A B : Finset (Fin n))
    (room : ((G.neighborFinset x ∩ high G k) ∩ A).card + 2 * A.card +
      ((G.neighborFinset x ∩ (high G k)ᶜ) ∩ B).card + 1 < G.degree x) :
    ∃ z ∈ (high G k).erase x \ A, contact G G.Adj ((high G k)ᶜ \ B) x z := by
  have count := P.available_count A B
  obtain ⟨y, hy⟩ : (P.available A B).Nonempty := card_pos.mp (by omega)
  obtain ⟨endpoint, adjacent⟩ := P.contact_of_mem_available hy
  exact ⟨P.dest y, endpoint, adjacent⟩

end ShortPaths

/-- A forbidden high vertex costs up to three paths. The direct-edge
cost can be capped by the internal high degree. -/
theorem contact_avoiding_in_minimal {T : SimpleGraph (Fin (k+1))}
    (minimal : IsMinimal T G) {x : Fin n} (xh : x ∈ high G k)
    (A B : Finset (Fin n))
    (room : min A.card (degIn G (high G k) x) + 2 * A.card + B.card + 1 < k) :
    ∃ z ∈ (high G k).erase x \ A, contact G G.Adj ((high G k)ᶜ \ B) x z := by
  obtain ⟨P⟩ := short_paths_in_minimal minimal x
  apply P.exists_available_contact
  have highDegree : k ≤ G.degree x := (mem_filter.mp xh).2
  have direct : ((G.neighborFinset x ∩ high G k) ∩ A).card ≤
      min A.card (degIn G (high G k) x) :=
    le_min (card_le_card inter_subset_right) (card_le_card inter_subset_left)
  have low : ((G.neighborFinset x ∩ (high G k)ᶜ) ∩ B).card ≤ B.card :=
    card_le_card inter_subset_right
  omega

end LKS.Slots
