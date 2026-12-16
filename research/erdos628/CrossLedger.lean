import CrossRows
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

noncomputable def aligned (K D : Finset V) (x : V) : Finset V := by
  classical
  exact (nb G D x).filter fun z => ∃ a ∈ K, G.Adj x a ∧ G.Adj z a

omit [DecidableEq V] in
theorem entry : z ∈ aligned G K D x ↔ z ∈ D ∧ G.Adj x z ∧ ∃ a ∈ K, G.Adj x a ∧ G.Adj z a := by
  classical
  simp only [aligned,mem_filter,nbMem,and_assoc]

variable [Fintype V]

theorem ledger (ck : G.IsClique (K : Set V)) (two : K.card = 2) (dj : D ⊆ W \ K) (x : V) :
    ∃ E : Finset (Finset V),
      E.card = (aligned G K D x).card + (if x ∈ common G W K then 1 else 0) ∧
      ∀ T ∈ E, T ⊆ nb G (D ∪ K) x ∧ G.IsClique (T : Set V) ∧ T.card = 2 := by
  classical
  have per : ∀ z ∈ aligned G K D x, ∃ a ∈ K, G.Adj x a ∧ G.Adj z a :=
    fun _ h => ((entry G).mp h).2.2
  choose! r rk' ar using per
  let pairAt := fun z => ({z,r z} : Finset V)
  let L := (aligned G K D x).image pairAt
  have off (z) (i : z ∈ aligned G K D x) : z ∉ K :=
    (mem_sdiff.mp (dj ((entry G).mp i).1)).2
  have n : L.card = (aligned G K D x).card := by
    apply card_image_of_injOn
    intro z i w j e
    have m : z ∈ pairAt w := by rw [← e]; exact mem_insert_self _ _
    exact (mem_insert.mp m).resolve_right (fun l => off z i ((mem_singleton.mp l).symm ▸ rk' w j))
  have data : ∀ T ∈ L, T ⊆ nb G (D ∪ K) x ∧ G.IsClique (T : Set V) ∧ T.card = 2 := by
    intro T h
    obtain ⟨z,i,rfl⟩ := mem_image.mp h
    obtain ⟨zd,xz,_⟩ := (entry G).mp i
    obtain ⟨xy,zy⟩ := ar z i
    exact ⟨insert_subset ((nbMem G).mpr ⟨mem_union_left _ zd,xz⟩)
      (singleton_subset_iff.mpr ((nbMem G).mpr ⟨mem_union_right _ (rk' z i),xy⟩)),
      EdgeHull.pair G zy,card_pair zy.ne⟩
  by_cases h : x ∈ common G W K
  · have miss : K ∉ L := by
      intro e
      obtain ⟨z,i,p⟩ := mem_image.mp e
      exact off z i (p ▸ (show z ∈ pairAt z from mem_insert_self _ _))
    refine ⟨insert K L,by rw [card_insert_of_notMem miss,n,if_pos h],?_⟩
    intro T ht
    rcases mem_insert.mp ht with rfl|hl
    · exact ⟨fun y i => (nbMem G).mpr ⟨mem_union_right _ i,((commonMem G).mp h).2 y i⟩,ck,two⟩
    exact data T hl
  exact ⟨L,by rw [if_neg h,add_zero,n],data⟩

theorem joint (rank : rk G W = k + 3) (ns : ¬ Split G W (k+1) 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (aj : A ⊆ W \ K) (dy : D ⊆ far G W K)
    (sa : Stable G A) (sd : Stable G D) (dis : Disjoint A D)
    {P : Finset (Set (V × V))} (cov : Covers G (W \ (A ∪ (D ∪ K))) k P) :
    (∑ x ∈ A, (aligned G K D x).card) + (A ∩ common G W K).card ≤ P.card := by
  have dj : D ⊆ W \ K := dy.trans sdiff_subset
  have b : rk G (D ∪ K) ≤ 2 := by
    obtain ⟨r,s,_,e⟩ := card_eq_two.mp two
    subst K
    apply Quiet.pairLow G sd
    intro z i zr zs
    apply (mem_sdiff.mp (dy i)).2
    apply (commonMem G).mpr
    refine ⟨dj i,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|m
    · exact zr
    rwa [mem_singleton.mp m]
  have no : Disjoint A (D ∪ K) := disjoint_left.mpr (fun x i h =>
    (mem_union.mp h).elim (disjoint_left.mp dis i) (mem_sdiff.mp (aj i)).2)
  choose E n data using ledger G ck two dj
  have h := rows G rank ns (aj.trans sdiff_subset) (union_subset (dj.trans sdiff_subset) kw)
    no sa b E (fun x _ => data x) cov
  rw [sum_congr rfl (fun x _ => n x),sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one] at h
  exact h

#print axioms entry
#print axioms ledger
#print axioms joint
end E628.Cross
