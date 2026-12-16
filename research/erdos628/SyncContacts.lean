import SyncReject
/- Erdős 628 P61. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Sync
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

open E628.SameRow
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable [Fintype V] {U Q H X L : Finset V} {s t : ℕ}
variable {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}

/-- Each contact joining an internal point of the first colour to
an exterior point of the second gives a triangle with all representatives visible. -/
theorem contactFamily (kw : K ⊆ W) (two : K.card = 2)
    (cy : C ⊆ far G W K) (dy : D ⊆ far G W K) (ca : C ⊆ A) (db : D ⊆ B)
    (sa : Stable G A) (sb : Stable G B) (ab : Disjoint A B) :
    ∃ M : Finset (Finset V),
      (∑ x ∈ A ∩ common G W K, (aligned G K D x).card) = M.card ∧
      ∀ T ∈ M, Target G W 3 T ∧ W \ (A ∪ (D ∪ K)) ⊆ W \ T ∧
        common G W T ⊆ (W \ (A ∪ (D ∪ K))) ∩ (W \ (B ∪ (C ∪ K))) ∧
        (T ∩ (W \ (B ∪ (C ∪ K)))).Nonempty := by
  classical
  let R := common G W K
  have per : ∀ x, ∀ z ∈ aligned G K D x, ∃ a ∈ K, G.Adj x a ∧ G.Adj z a :=
    fun _ _ i => ((entry G).mp i).2.2
  choose! a ak adj using per
  let Z := fun x z => ({x,z,a x z} : Finset V)
  let E := fun x => (aligned G K D x).image (Z x)
  have off (z) (i : z ∈ D) : z ∉ K := (mem_sdiff.mp (mem_sdiff.mp (dy i)).1).2
  have unique (x) (_ : x ∈ A ∩ R) (z) (j : z ∈ aligned G K D x)
      (p) (q : p ∈ R) (u : p ∈ Z x z) : p = x := by
    have d := (entry G).mp j
    rcases mem_insert.mp u with e|l
    · exact e
    rcases mem_insert.mp l with rfl|h
    · exact False.elim ((mem_sdiff.mp (dy d.1)).2 q)
    exact False.elim ((mem_sdiff.mp ((commonMem G).mp q).1).2
      ((mem_singleton.mp h).symm ▸ ak x z j))
  have count (x) (_ : x ∈ A ∩ R) : (aligned G K D x).card = (E x).card := by
    symm
    apply card_image_of_injOn
    intro z i w j e
    have m : z ∈ Z x w := by rw [← e]; exact mem_insert_of_mem (mem_insert_self _ _)
    have n := (entry G).mp i
    have b := (mem_insert.mp m).resolve_left n.2.1.ne.symm
    exact (mem_insert.mp b).resolve_right fun l => off z n.1
      ((mem_singleton.mp l).symm ▸ ak x w j)
  have sep : Set.PairwiseDisjoint (↑(A ∩ R) : Set V) E := by
    intro x i y j ne
    apply disjoint_left.mpr
    intro t it jt
    obtain ⟨z,b,ez⟩ := mem_image.mp it
    obtain ⟨w,c,ew⟩ := mem_image.mp jt
    exact ne (unique y j w c x (mem_inter.mp i).2 (by rw [ew,← ez];exact mem_insert_self _ _))
  rw [sum_congr rfl count,← card_biUnion sep]
  refine ⟨_,rfl,?_⟩
  intro T ht
  obtain ⟨x,i,m⟩ := mem_biUnion.mp ht
  obtain ⟨z,j,rfl⟩ := mem_image.mp m
  obtain ⟨xa,xr⟩ := mem_inter.mp i
  obtain ⟨xw,xk⟩ := mem_sdiff.mp ((commonMem G).mp xr).1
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
  have no : x ∉ B ∪ (C ∪ K) := by
    intro i'
    have c := (mem_union.mp i').resolve_left (disjoint_left.mp ab xa)
    exact (mem_sdiff.mp (cy ((mem_union.mp c).resolve_right xk))).2 xr
  exact ⟨h,sdiff_subset_sdiff (Subset.refl _) q,exposed G two dy ca db sa sb h q
    ⟨z,mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),zd⟩⟩,
    x,mem_inter.mpr ⟨mem_insert_self _ _,mem_sdiff.mpr ⟨xw,no⟩⟩⟩

/-- Each contact joining an internal point of the first colour to
an exterior point of the second gives a distinct rejected partition. -/
theorem contacts (sys : System G W 5 3 P B₀) (kw : K ⊆ W) (two : K.card = 2)
    (cy : C ⊆ far G W K) (dy : D ⊆ far G W K) (ca : C ⊆ A) (db : D ⊆ B)
    (sa : Stable G A) (sb : Stable G B) (ab : Disjoint A B) :
    ∑ x ∈ A ∩ common G W K, (aligned G K D x).card ≤
      (rejected G (W \ (A ∪ (D ∪ K))) (W \ (B ∪ (C ∪ K))) 5).card := by
  obtain ⟨M,n,p⟩ := contactFamily G kw two cy dy ca db sa sb ab
  exact n.le.trans (noReturn G sys M p)

#print axioms contactFamily
#print axioms contacts
end E628.Sync
