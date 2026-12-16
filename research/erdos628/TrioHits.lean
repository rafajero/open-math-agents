import TrioTest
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
def Hit (W K : Finset V) (u : V) (T : Finset V) :=
  Target G W 3 T ∧ ∃ x ∈ (common G W K).erase u, ∃ y ∈ far G W K, ∃ a ∈ K,
    G.Adj x y ∧ G.Adj x a ∧ G.Adj y a ∧ T = {x,y,a}


/-- Collect all contacts without fixing any colour class first.
Adapted from Sync.contactFamily. -/
theorem gather (kw : K ⊆ W) (u : V) :
    ∃ M : Finset (Finset V),
      (∑ x ∈ (common G W K).erase u, (aligned G K (far G W K) x).card) = M.card ∧
      ∀ T ∈ M, Hit G W K u T := by
  let D := far G W K
  have dy : D ⊆ far G W K := Subset.refl _
  classical
  let R := common G W K
  have per : ∀ x, ∀ z ∈ aligned G K D x, ∃ a ∈ K, G.Adj x a ∧ G.Adj z a :=
    fun _ _ i => ((entry G).mp i).2.2
  choose! a ak adj using per
  let Z := fun x z => ({x,z,a x z} : Finset V)
  let E := fun x => (aligned G K D x).image (Z x)
  have off (z) (i : z ∈ D) : z ∉ K := (mem_sdiff.mp (mem_sdiff.mp (dy i)).1).2
  have unique (x) (_ : x ∈ R.erase u) (z) (j : z ∈ aligned G K D x)
      (p) (q : p ∈ R) (u : p ∈ Z x z) : p = x := by
    have d := (entry G).mp j
    rcases mem_insert.mp u with e|l
    · exact e
    rcases mem_insert.mp l with rfl|h
    · exact False.elim ((mem_sdiff.mp (dy d.1)).2 q)
    exact False.elim ((mem_sdiff.mp ((commonMem G).mp q).1).2
      ((mem_singleton.mp h).symm ▸ ak x z j))
  have count (x) (_ : x ∈ R.erase u) : (aligned G K D x).card = (E x).card := by
    symm
    apply card_image_of_injOn
    intro z i w j e
    have m : z ∈ Z x w := by rw [← e]; exact mem_insert_of_mem (mem_insert_self _ _)
    have n := (entry G).mp i
    have b := (mem_insert.mp m).resolve_left n.2.1.ne.symm
    exact (mem_insert.mp b).resolve_right fun l => off z n.1
      ((mem_singleton.mp l).symm ▸ ak x w j)
  have sep : Set.PairwiseDisjoint (↑(R.erase u) : Set V) E := by
    intro x i y j ne
    apply disjoint_left.mpr
    intro t it jt
    obtain ⟨z,b,ez⟩ := mem_image.mp it
    obtain ⟨w,c,ew⟩ := mem_image.mp jt
    exact ne (unique y j w c x (mem_erase.mp i).2 (by rw [ew,← ez];exact mem_insert_self _ _))
  rw [sum_congr rfl count,← card_biUnion sep]
  refine ⟨_,rfl,?_⟩
  intro T ht
  obtain ⟨x,i,m⟩ := mem_biUnion.mp ht
  obtain ⟨z,j,rfl⟩ := mem_image.mp m
  have xr := (mem_erase.mp i).2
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
  exact ⟨h,x,i,z,zd,a x z,k,xz,xa',za,rfl⟩

theorem many (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    ∃ M : Finset (Finset V), 182 ≤ M.card ∧ ∀ T ∈ M, Hit G W K u T := by
  obtain ⟨M,m,p⟩ := gather G kw u
  have bad : ∀ z ∈ common G W K, rk G (W \ insert z K) < 6 := by
    intro z zr
    obtain ⟨a,c⟩ := PinnedEdge.triple G kw ck two zr
    exact lowOutside G ns a c.ge
  have n := Fourteen.bound G rank cap kw ck two ⟨u,ur⟩ bad
  have d := sum_le_sum (s:=(common G W K).erase u) (fun _ i =>
    bothFourteen G rank ns cap kw ck two (mem_erase.mp i).2)
  rw [m,sum_const,smul_eq_mul,card_erase_of_mem ur] at d
  exact ⟨M,by omega,p⟩

#print axioms gather
#print axioms many
end E628.Trio
