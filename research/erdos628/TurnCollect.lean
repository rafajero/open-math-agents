import TurnScore
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

/-- An auxiliary subfamily, adapted from P62 gather. -/
theorem nonAdjacent (kw : K ⊆ W) (u : V) :
    ∃ M : Finset (Finset V),
      (∑ x ∈ ((common G W K) \ nb G (common G W K) u).erase u, (aligned G K (far G W K) x).card) = M.card ∧
      ∀ T ∈ M, Hit G W K u T ∧ u ∉ common G W T := by
  let D := far G W K
  have dy : D ⊆ far G W K := Subset.refl _
  classical
  let R := common G W K
  let L := R \ nb G R u
  have per : ∀ x, ∀ z ∈ aligned G K D x, ∃ a ∈ K, G.Adj x a ∧ G.Adj z a :=
    fun _ _ i => ((entry G).mp i).2.2
  choose! a ak adj using per
  let Z := fun x z => ({x,z,a x z} : Finset V)
  let E := fun x => (aligned G K D x).image (Z x)
  have off (z) (i : z ∈ D) : z ∉ K := (mem_sdiff.mp (mem_sdiff.mp (dy i)).1).2
  have unique (x) (_ : x ∈ L.erase u) (z) (j : z ∈ aligned G K D x)
      (p) (q : p ∈ R) (u : p ∈ Z x z) : p = x := by
    have d := (entry G).mp j
    rcases mem_insert.mp u with e|l
    · exact e
    rcases mem_insert.mp l with rfl|h
    · exact False.elim ((mem_sdiff.mp (dy d.1)).2 q)
    exact False.elim ((mem_sdiff.mp ((commonMem G).mp q).1).2
      ((mem_singleton.mp h).symm ▸ ak x z j))
  have count (x) (_ : x ∈ L.erase u) : (aligned G K D x).card = (E x).card := by
    symm
    apply card_image_of_injOn
    intro z i w j e
    have m : z ∈ Z x w := by rw [← e]; exact mem_insert_of_mem (mem_insert_self _ _)
    have n := (entry G).mp i
    have b := (mem_insert.mp m).resolve_left n.2.1.ne.symm
    exact (mem_insert.mp b).resolve_right fun l => off z n.1
      ((mem_singleton.mp l).symm ▸ ak x w j)
  have sep : Set.PairwiseDisjoint (↑(L.erase u) : Set V) E := by
    intro x i y j ne
    apply disjoint_left.mpr
    intro t it jt
    obtain ⟨z,b,ez⟩ := mem_image.mp it
    obtain ⟨w,c,ew⟩ := mem_image.mp jt
    exact ne (unique y j w c x (mem_sdiff.mp (mem_erase.mp i).2).1 (by rw [ew,← ez];exact mem_insert_self _ _))
  rw [sum_congr rfl count,← card_biUnion sep]
  refine ⟨_,rfl,?_⟩
  intro T ht
  obtain ⟨x,i,m⟩ := mem_biUnion.mp ht
  obtain ⟨z,j,rfl⟩ := mem_image.mp m
  obtain ⟨xr,no⟩ := mem_sdiff.mp (mem_erase.mp i).2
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
  exact ⟨⟨h,x,mem_erase.mpr ⟨(mem_erase.mp i).1,xr⟩,z,zd,a x z,k,xz,xa',za,rfl⟩,
    fun c => no ((nbMem G).mpr ⟨xr,((commonMem G).mp c).2 x (mem_insert_self _ _)⟩)⟩

/-- At least 98 contacts have no representative equal to u. -/
theorem collect (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    ∃ M : Finset (Finset V), (∀ T ∈ M, Hit G W K u T) ∧ 192 ≤ M.card ∧
      ∃ N ⊆ M, 98 ≤ N.card ∧ ∀ T ∈ N, u ∉ common G W T := by
  classical
  let R := common G W K
  let Y := far G W K
  obtain ⟨r,h,t,_⟩ := minimumLink G rank ns cap kw ck two ur
  obtain ⟨M,m,p⟩ := gather G kw u
  obtain ⟨N,n,q⟩ := nonAdjacent G kw u
  have minC : 192 ≤ vol G K (R.erase u) Y := by
    by_cases d : R.card = 14
    · exact extraContacts G rank ns cap kw ck two ur d
    have l := (Trio.lower G (baseline G rank ns cap) rank ns cap kw ck two ur).1
    change 14 ≤ R.card at r
    exact le_trans (show 192 ≤ 14 * (R.card-1) by omega) l
  have big : 98 ≤ N.card := by
    rw [← n]
    have b := Sync.eight G h t ur r
    have i : u ∈ R \ nb G R u := mem_sdiff.mpr ⟨ur,fun a => ((nbMem G).mp a).2.ne rfl⟩
    have v := sum_le_sum (s:=(R \ nb G R u).erase u)
      (fun _ a => bothFourteen G rank ns cap kw ck two (mem_sdiff.mp (mem_erase.mp a).2).1)
    rw [sum_const,smul_eq_mul,card_erase_of_mem i,card_sdiff_of_subset (included G)] at v
    change (nb G R u).card + 8 ≤ R.card at b
    exact (show 98 ≤ (R.card - (nb G R u).card - 1)*14 by omega).trans v
  exact ⟨M ∪ N,fun _ i => (mem_union.mp i).elim (p _) (fun a => (q _ a).1),
    (minC.trans m.le).trans (card_le_card subset_union_left),
    N,subset_union_right,big,fun _ i => (q _ i).2⟩

#print axioms nonAdjacent
#print axioms collect
end E628.Turn
