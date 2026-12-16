import TrioMass
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

theorem farFamily (kw : K ⊆ W) (two : K.card = 2)
    (cy : C ⊆ far G W K) (dy : D ⊆ far G W K) (ca : C ⊆ A) (db : D ⊆ B)
    (sa : Stable G A) (sb : Stable G B) (ab : Disjoint A B) :
    ∃ M : Finset (Finset V),
      (∑ x ∈ C, (aligned G K D x).card) = M.card ∧
      ∀ T ∈ M, Target G W 3 T ∧ W \ (A ∪ (D ∪ K)) ⊆ W \ T ∧
        common G W T ⊆ (W \ (A ∪ (D ∪ K))) ∩ (W \ (B ∪ (C ∪ K))) ∧
        W \ (B ∪ (C ∪ K)) ⊆ W \ T := by
  classical
  have per : ∀ x, ∀ z ∈ aligned G K D x, ∃ a ∈ K, G.Adj x a ∧ G.Adj z a :=
    fun _ _ i => ((entry G).mp i).2.2
  choose! a ak adj using per
  let Z := fun x z => ({x,z,a x z} : Finset V)
  let E := fun x => (aligned G K D x).image (Z x)
  have off (z) (i : z ∈ D) : z ∉ K := (mem_sdiff.mp (mem_sdiff.mp (dy i)).1).2
  have unique (x) (_ : x ∈ C) (z) (j : z ∈ aligned G K D x)
      (p) (q : p ∈ C) (u : p ∈ Z x z) : p = x := by
    have d := (entry G).mp j
    rcases mem_insert.mp u with e|l
    · exact e
    rcases mem_insert.mp l with rfl|h
    · exact False.elim (disjoint_left.mp ab (ca q) (db d.1))
    exact False.elim ((mem_sdiff.mp (mem_sdiff.mp (cy q)).1).2
      ((mem_singleton.mp h).symm ▸ ak x z j))
  have count (x) (_ : x ∈ C) : (aligned G K D x).card = (E x).card := by
    symm
    apply card_image_of_injOn
    intro z i w j e
    have m : z ∈ Z x w := by rw [← e]; exact mem_insert_of_mem (mem_insert_self _ _)
    have n := (entry G).mp i
    have b := (mem_insert.mp m).resolve_left n.2.1.ne.symm
    exact (mem_insert.mp b).resolve_right fun l => off z n.1
      ((mem_singleton.mp l).symm ▸ ak x w j)
  have sep : Set.PairwiseDisjoint (↑C : Set V) E := by
    intro x i y j ne
    apply disjoint_left.mpr
    intro t it jt
    obtain ⟨z,b,ez⟩ := mem_image.mp it
    obtain ⟨w,c,ew⟩ := mem_image.mp jt
    exact ne (unique y j w c x i (by rw [ew,← ez];exact mem_insert_self _ _))
  rw [sum_congr rfl count,← card_biUnion sep]
  refine ⟨_,rfl,?_⟩
  intro T ht
  obtain ⟨x,i,m⟩ := mem_biUnion.mp ht
  obtain ⟨z,j,rfl⟩ := mem_image.mp m
  have xa := ca i
  obtain ⟨xw,_⟩ := mem_sdiff.mp (mem_sdiff.mp (cy i)).1
  obtain ⟨zd,xz,_⟩ := (entry G).mp j
  have zw := (mem_sdiff.mp (mem_sdiff.mp (dy zd)).1).1
  have k := ak x z j
  obtain ⟨xa',za⟩ := adj x z j
  have h : Target G W 3 (Z x z) := by
    refine ⟨insert_subset xw (insert_subset zw (singleton_subset_iff.mpr (kw k))),?_,?_⟩
    · change G.IsClique (↑(insert x ({z,a x z} : Finset V)) : Set V)
      rw [coe_insert]
      apply (EdgeHull.pair G za).insert
      intro v hv _
      rcases mem_insert.mp hv with hu|l
      · rwa [hu]
      rwa [mem_singleton.mp l]
    simp [Z,xz.ne,xa'.ne,za.ne]
  have q : Z x z ⊆ A ∪ (D ∪ K) :=
    insert_subset (mem_union_left _ xa) (insert_subset (mem_union_right _ (mem_union_left _ zd))
      (singleton_subset_iff.mpr (mem_union_right _ (mem_union_right _ k))))
  have other : Z x z ⊆ B ∪ (C ∪ K) :=
    insert_subset (mem_union_right _ (mem_union_left _ i))
      (insert_subset (mem_union_left _ (db zd))
        (singleton_subset_iff.mpr (mem_union_right _ (mem_union_right _ k))))
  exact ⟨h,sdiff_subset_sdiff (Subset.refl _) q,exposed G two dy ca db sa sb h q
    ⟨z,mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),zd⟩⟩,
    sdiff_subset_sdiff (Subset.refl _) other⟩

#print axioms farFamily
end E628.Trio
