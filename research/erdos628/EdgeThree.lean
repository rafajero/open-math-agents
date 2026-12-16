import EdgeHull
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   In a nonsplitting instance, a common neighbourhood costs at most a-3. -/
namespace E628.EdgeThree
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K P R : Finset V} {u v : V} {a : ℕ}

theorem out (rank : rk G W = a + 2) (ha : 4 ≤ a) (ns : ¬ Split G W a 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (thin : Thin G (common G W K))
    (ur : u ∈ common G W K) (vr : v ∈ common G W K) (uv : G.Adj u v) :
    ∃ w ∈ far G W K, G.Adj w u ∧ G.Adj w v := by
  obtain ⟨x,xk⟩ := card_pos.mp (show 0 < K.card by omega)
  have up : ({u,v} : Finset V) ⊆ common G W K :=
    insert_subset ur (singleton_subset_iff.mpr vr)
  have q := enlargeClique G ck up (pair G uv)
  have tp : insert x ({u,v} : Finset V) ⊆ K ∪ {u,v} :=
    insert_subset (mem_union_left _ xk) subset_union_right
  have tw := tp.trans (union_subset kw (up.trans ((parts G kw).2.1.trans sdiff_subset)))
  have ct : G.IsClique (↑(insert x ({u,v} : Finset V)) : Set V) :=
    fun _ i _ j => q (tp i) (tp j)
  have xp : x ∉ ({u,v} : Finset V) := fun h =>
    (mem_sdiff.mp ((commonMem G).mp (up h)).1).2 xk
  have sz : (insert x ({u,v} : Finset V)).card = 3 := by
    rw [card_insert_of_notMem xp,card_pair uv.ne]
  have n := (ThreeSplit.extensions G rank (by omega) ns).2 _ tw ct sz
  obtain ⟨w,hw,wk⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < (common G W (insert x ({u,v} : Finset V))).card by omega)
  obtain ⟨h,i⟩ := (commonMem G).mp hw
  have wu := i u (by simp)
  have wv := i v (by simp)
  exact ⟨w,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,wk⟩,
    fun wr => thin w wr u ur v vr wu wv uv⟩,wu,wv⟩

theorem loss (rank : rk G W = a + 2) (ha : 4 ≤ a) (ns : ¬ Split G W a 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (thin : Thin G (common G W K))
    (ur : u ∈ common G W K) (vr : v ∈ common G W K) (uv : G.Adj u v) :
    rk G (common G W K \ {u,v}) + 2 < a := by
  obtain ⟨w,hw,wu,wv⟩ := out G rank ha ns kw ck two thin ur vr uv
  have h := mem_sdiff.mp hw
  have wk := mem_sdiff.mp h.1
  have p := insert_subset ur (singleton_subset_iff.mpr vr)
  have pw := p.trans ((parts G kw).2.1.trans sdiff_subset)
  have wp : w ∉ ({u,v} : Finset V) := fun m => h.2 (p m)
  have wc : w ∈ common G W {u,v} := by
    refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨wk.1,wp⟩,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|j
    · exact wu
    · rwa [mem_singleton.mp j]
  have low := lowOutside G ns (insert_subset wk.1 pw) (by
    rw [clRank G (cliqueAdd G (pair G uv) wc),card_insert_of_notMem wp,card_pair uv.ne])
  have sub : K ∪ (common G W K \ {u,v}) ⊆ W \ insert w {u,v} := by
    intro t ht
    rcases mem_union.mp ht with tk|tr
    · exact mem_sdiff.mpr ⟨kw tk,fun e => (mem_insert.mp e).elim
        (fun j => wk.2 (j ▸ tk)) (fun j => (mem_sdiff.mp ((commonMem G).mp (p j)).1).2 tk)⟩
    · obtain ⟨r,j⟩ := mem_sdiff.mp tr
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp ((commonMem G).mp r).1).1,
        fun e => (mem_insert.mp e).elim (fun l => h.2 (l ▸ r)) j⟩
  have d := (rmono G sub).trans_lt low
  rw [EdgeHull.join G ck sdiff_subset,two,Nat.add_comm] at d
  exact d

theorem limit (rank : rk G W = a + 2) (ha : 4 ≤ a) (ns : ¬ Split G W a 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (thin : Thin G (common G W K)) :
    rk G (common G W K) + 3 ≤ a ∧ 4 ≤ rk G (far G W K) := by
  have small : rk G (common G W K) + 2 ≤ a := by
    by_contra! big
    have no : ¬ Stable G (common G W K) := fun h => by
      have l := stableLow G h
      omega
    unfold Stable at no
    push Not at no
    obtain ⟨u,ur,v,vr,uv⟩ := no
    have s := survives G thin ur vr uv (by omega)
    have l := loss G rank ha ns kw ck two thin ur vr uv
    omega
  have ext := exterior G rank kw ck two (by omega)
  have f : 3 ≤ rk G (far G W K) := by omega
  have low := lowOutside G ns (show far G W K ⊆ W from sdiff_subset.trans sdiff_subset) f
  rw [← (parts G kw).2.2.2,Finset.sdiff_sdiff_eq_self
    (union_subset kw ((parts G kw).2.1.trans sdiff_subset)),
    EdgeHull.join G ck (Subset.refl _),two] at low
  constructor <;> omega

theorem three (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2) :
    rk G (common G W K) ≤ 3 ∧ 4 ≤ rk G (far G W K) := by
  have t := noTriangle G (b:=3) kw ck (by omega) cap
  have h := limit G (a:=6) rank (by decide) ns kw ck two t
  omega
#print axioms out
#print axioms loss
#print axioms limit
#print axioms three
end E628.EdgeThree
