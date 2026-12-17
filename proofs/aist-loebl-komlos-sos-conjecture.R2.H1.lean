import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R2

-- Credit: @rafajero
-- Piguet and Stein, diameter at most five. Reduction by @amsator.
-- Central edge argument from @zxcipo753. Embedding lemmas from
-- @PhantasticUniverse (R1.H2). Singleton case adapted from @Jakeybakeypants.

namespace VH01
namespace LKS5
open SimpleGraph Finset
section TreeDecomp

lemma tree_path_length_eq_dist {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    p.length = T.dist u v := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hqp : q.bypass.IsPath := q.bypass_isPath
  have hqle : q.bypass.length ≤ q.length := q.length_bypass_le_length
  have hge : T.dist u v ≤ q.bypass.length := SimpleGraph.dist_le q.bypass
  have heq : p = q.bypass := by
    obtain ⟨w, _, huniq⟩ := hT.existsUnique_path u v
    exact (huniq p hp).trans (huniq q.bypass hqp).symm
  rw [heq]; omega

lemma tree_dist_adj_diff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r₁ r₂ : V} (hr : T.Adj r₁ r₂) (v : V) :
    T.dist v r₂ = T.dist v r₁ + 1 ∨ T.dist v r₁ = T.dist v r₂ + 1 := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path v r₁
  have hplen : p.length = T.dist v r₁ := tree_path_length_eq_dist hT p hp
  by_cases h1 : r₂ ∈ p.support
  · have hp' : (p.takeUntil r₂ h1).IsPath := hp.takeUntil h1
    have hlt : (p.takeUntil r₂ h1).length < p.length := by
      have hlen := congrArg Walk.length (Walk.take_spec p h1)
      rw [Walk.length_append] at hlen
      have hpos : 0 < (p.dropUntil r₂ h1).length :=
        Nat.pos_of_ne_zero fun h0 => hr.ne.symm (Walk.eq_of_length_eq_zero h0)
      omega
    have heq : T.dist v r₂ = (p.takeUntil r₂ h1).length :=
      (tree_path_length_eq_dist hT _ hp').symm
    have htri : T.dist v r₁ ≤ T.dist v r₂ + T.dist r₂ r₁ := hT.connected.dist_triangle
    have h12 : T.dist r₂ r₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hr.symm
    right; omega
  · have hstep : (p.append (Walk.cons hr Walk.nil)).IsPath := by
      rw [Walk.isPath_def]
      have hsup : (p.append (Walk.cons hr Walk.nil)).support = p.support ++ [r₂] := by
        simp [Walk.support_append]
      rw [hsup, List.nodup_append]
      refine ⟨hp.support_nodup, List.nodup_singleton r₂, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxy
      subst hxy
      exact h1 hx
    have hlen : (p.append (Walk.cons hr Walk.nil)).length = T.dist v r₂ :=
      tree_path_length_eq_dist hT _ hstep
    rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hplen] at hlen
    left; omega

lemma tree_no_cross_edge {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r₁ r₂ : V} (hr : T.Adj r₁ r₂)
    {u v : V} (huv : T.Adj u v)
    (hu : T.dist u r₂ = T.dist u r₁ + 1)
    (hv : T.dist v r₁ = T.dist v r₂ + 1) :
    u = r₁ ∧ v = r₂ := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u r₁
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path v r₂
  have hplen : p.length = T.dist u r₁ := tree_path_length_eq_dist hT p hp
  have hqlen : q.length = T.dist v r₂ := tree_path_length_eq_dist hT q hq
  have hp_side : ∀ x ∈ p.support, T.dist x r₂ = T.dist x r₁ + 1 := by
    intro x hx
    rcases tree_dist_adj_diff hT hr x with h | h
    · exact h
    · have h1 := tree_path_length_eq_dist hT (p.takeUntil x hx) (hp.takeUntil hx)
      have h2 := tree_path_length_eq_dist hT (p.dropUntil x hx) (hp.dropUntil hx)
      have hsum : (p.takeUntil x hx).length + (p.dropUntil x hx).length = p.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have htri : T.dist u r₂ ≤ T.dist u x + T.dist x r₂ := hT.connected.dist_triangle
      omega
  have hq_side : ∀ x ∈ q.support, T.dist x r₁ = T.dist x r₂ + 1 := by
    intro x hx
    rcases tree_dist_adj_diff hT hr x with h | h
    · have h1 := tree_path_length_eq_dist hT (q.takeUntil x hx) (hq.takeUntil hx)
      have h2 := tree_path_length_eq_dist hT (q.dropUntil x hx) (hq.dropUntil hx)
      have hsum : (q.takeUntil x hx).length + (q.dropUntil x hx).length = q.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have htri : T.dist v r₁ ≤ T.dist v x + T.dist x r₁ := hT.connected.dist_triangle
      omega
    · exact h
  have hdisj : ∀ x, x ∈ p.support → x ∉ q.support := by
    intro x hxp hxq
    have h1 := hp_side x hxp
    have h2 := hq_side x hxq
    omega
  have hw : (p.reverse.append (Walk.cons huv q)).IsPath := by
    rw [Walk.isPath_def]
    have hsup : (p.reverse.append (Walk.cons huv q)).support = p.reverse.support ++ q.support := by
      rw [Walk.support_append]
      simp [Walk.support_cons]
    rw [hsup, List.nodup_append]
    refine ⟨hp.reverse.support_nodup, hq.support_nodup, ?_⟩
    intro x hxp y hyq hxy
    subst hxy
    rw [Walk.support_reverse, List.mem_reverse] at hxp
    exact hdisj x hxp hyq
  have hlen : (p.reverse.append (Walk.cons huv q)).length = T.dist r₁ r₂ :=
    tree_path_length_eq_dist hT _ hw
  have h12 : T.dist r₁ r₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hr
  rw [Walk.length_append, Walk.length_reverse, Walk.length_cons, hplen, hqlen, h12] at hlen
  have hu0 : T.dist u r₁ = 0 := by omega
  have hv0 : T.dist v r₂ = 0 := by omega
  exact ⟨(SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp hu0,
         (SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp hv0⟩

lemma tree_diam5_central_edge {k : ℕ} (hk : 1 ≤ k)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) (hdiam : T.diam ≤ 5) :
    ∃ r₁ r₂ : Fin (k + 1), T.Adj r₁ r₂ ∧
      ∀ v : Fin (k + 1), T.dist v r₁ ≤ 2 ∨ T.dist v r₂ ≤ 2 := by
  classical
  have hnonempty : (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨⟨a, b⟩, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun p : Fin (k + 1) × Fin (k + 1) => T.dist p.1 p.2) hnonempty
  set d := T.dist a b
  have hediam_ne : T.ediam ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1))
    unfold SimpleGraph.ediam
    refine iSup_le fun u => iSup_le fun v => ?_
    obtain ⟨w, hw, _⟩ := hT.existsUnique_path u v
    have hlen : w.length ≤ k + 1 := by
      have h1 : w.support.length ≤ Fintype.card (Fin (k + 1)) := hw.support_nodup.length_le_card
      rw [Walk.length_support, Fintype.card_fin] at h1
      omega
    exact (SimpleGraph.edist_le w).trans (by exact_mod_cast hlen)
  have hd_le_diam : d ≤ T.diam := SimpleGraph.dist_le_diam hediam_ne
  have hd_le5 : d ≤ 5 := hd_le_diam.trans hdiam
  have hd_pos : 1 ≤ d := by
    have h01 : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hpos01 : 0 < T.dist ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      by_contra h0
      have hz : T.dist ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by omega
      exact h01 ((SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp hz)
    have hle := hmax (⟨0, by omega⟩, ⟨1, by omega⟩) (Finset.mem_univ _)
    dsimp only at hle
    omega
  obtain ⟨p0, hp0_len⟩ := hT.connected.exists_walk_length_eq_dist a b
  let p := p0.bypass
  have hp_path : p.IsPath := p0.bypass_isPath
  have hp_len : p.length = d := by
    have h1 : p.length ≤ p0.length := p0.length_bypass_le_length
    have h2 : d ≤ p.length := SimpleGraph.dist_le p
    omega
  let m := d / 2
  have hm1 : m + 1 ≤ p.length := by omega
  let r₁ := p.getVert m
  let r₂ := p.getVert (m + 1)
  have hr_adj : T.Adj r₁ r₂ := p.adj_getVert_succ (by omega)
  refine ⟨r₁, r₂, hr_adj, fun v => ?_⟩
  have hI_ne : (Finset.range (d + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨i, hi_mem, hi_min⟩ :=
    Finset.exists_min_image (Finset.range (d + 1)) (fun j => T.dist v (p.getVert j)) hI_ne
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
  obtain ⟨q0, hq0_len⟩ := hT.connected.exists_walk_length_eq_dist v (p.getVert i)
  let q := q0.bypass
  have hq_path : q.IsPath := q0.bypass_isPath
  have hq_len : q.length = T.dist v (p.getVert i) := by
    have h1 : q.length ≤ q0.length := q0.length_bypass_le_length
    have h2 : T.dist v (p.getVert i) ≤ q.length := SimpleGraph.dist_le q
    omega
  have hmeet : ∀ x ∈ q.support, x ∈ p.support → x = p.getVert i := by
    intro x hxq hxp
    obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hxp
    have hj_d : j ≤ d := by omega
    have hle_min : T.dist v (p.getVert i) ≤ T.dist v (p.getVert j) :=
      hi_min j (Finset.mem_range.mpr (by omega))
    have htake : (q.takeUntil (p.getVert j) hxq).length = T.dist v (p.getVert j) :=
      tree_path_length_eq_dist hT _ (hq_path.takeUntil hxq)
    have hsum : (q.takeUntil (p.getVert j) hxq).length +
        (q.dropUntil (p.getVert j) hxq).length = q.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hdrop0 : (q.dropUntil (p.getVert j) hxq).length = 0 := by omega
    exact Walk.eq_of_length_eq_zero hdrop0
  have hpi_mem : p.getVert i ∈ p.support := Walk.getVert_mem_support p (by omega)
  have hp_inj : ∀ j₁ j₂, j₁ ≤ p.length → j₂ ≤ p.length → p.getVert j₁ = p.getVert j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    have hnd := hp_path.support_nodup
    have h1 : p.getVert j₁ = p.support[j₁]'(by simp [Walk.length_support]; omega) :=
      Walk.getVert_eq_support_getElem p hj₁
    have h2 : p.getVert j₂ = p.support[j₂]'(by simp [Walk.length_support]; omega) :=
      Walk.getVert_eq_support_getElem p hj₂
    exact (List.Nodup.getElem_inj_iff hnd).mp (h1.symm.trans (heq.trans h2))
  have htake_len : (p.takeUntil (p.getVert i) hpi_mem).length = i := by
    have hlen_le : (p.takeUntil (p.getVert i) hpi_mem).length ≤ p.length := by
      have hsum := congrArg Walk.length (Walk.take_spec p hpi_mem)
      rw [Walk.length_append] at hsum; omega
    have hmem : p.getVert (p.takeUntil (p.getVert i) hpi_mem).length = p.getVert i := by
      have h1 := Walk.getVert_append (p := p.takeUntil (p.getVert i) hpi_mem)
        (q := p.dropUntil (p.getVert i) hpi_mem) (i := (p.takeUntil (p.getVert i) hpi_mem).length)
      rw [Walk.take_spec, if_neg (lt_irrefl _), Nat.sub_self, Walk.getVert_zero] at h1
      exact h1
    exact hp_inj _ _ hlen_le (by omega) hmem
  have hdrop_len : (p.dropUntil (p.getVert i) hpi_mem).length = d - i := by
    have hsum := congrArg Walk.length (Walk.take_spec p hpi_mem)
    rw [Walk.length_append, htake_len, hp_len] at hsum
    omega
  have hpath_a : (q.append (p.takeUntil (p.getVert i) hpi_mem).reverse).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    rw [List.nodup_append]
    refine ⟨hq_path.support_nodup, (hp_path.takeUntil hpi_mem).reverse.support_nodup.tail, ?_⟩
    intro x hxq y hy hxy
    subst hxy
    have hx_sub : x ∈ (p.takeUntil (p.getVert i) hpi_mem).support := by
      have := List.mem_of_mem_tail hy
      rwa [Walk.support_reverse, List.mem_reverse] at this
    have hx_p : x ∈ p.support := Walk.support_takeUntil_subset_support p hpi_mem hx_sub
    have hxeq : x = p.getVert i := hmeet x hxq hx_p
    subst hxeq
    have hnd := (hp_path.takeUntil hpi_mem).reverse.support_nodup
    have hcons : (p.takeUntil (p.getVert i) hpi_mem).reverse.support =
        p.getVert i :: (p.takeUntil (p.getVert i) hpi_mem).reverse.support.tail := by
      cases hsup : (p.takeUntil (p.getVert i) hpi_mem).reverse.support with
      | nil => exact absurd hsup (Walk.support_ne_nil _)
      | cons hd tl =>
        have hhd : hd = p.getVert i := by
          have := Walk.head_support (p.takeUntil (p.getVert i) hpi_mem).reverse
          simp [hsup] at this; exact this
        rw [hhd]; rfl
    rw [hcons, List.nodup_cons] at hnd
    exact hnd.1 hy
  have hpath_b : (q.append (p.dropUntil (p.getVert i) hpi_mem)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    rw [List.nodup_append]
    refine ⟨hq_path.support_nodup, (hp_path.dropUntil hpi_mem).support_nodup.tail, ?_⟩
    intro x hxq y hy hxy
    subst hxy
    have hx_p : x ∈ p.support := Walk.support_dropUntil_subset_support p hpi_mem (List.mem_of_mem_tail hy)
    have hxeq : x = p.getVert i := hmeet x hxq hx_p
    subst hxeq
    have hnd := (hp_path.dropUntil hpi_mem).support_nodup
    have hcons : (p.dropUntil (p.getVert i) hpi_mem).support =
        p.getVert i :: (p.dropUntil (p.getVert i) hpi_mem).support.tail := by
      cases hsup : (p.dropUntil (p.getVert i) hpi_mem).support with
      | nil => exact absurd hsup (Walk.support_ne_nil _)
      | cons hd tl =>
        have hhd : hd = p.getVert i := by
          have := Walk.head_support (p.dropUntil (p.getVert i) hpi_mem)
          simp [hsup] at this; exact this
        rw [hhd]; rfl
    rw [hcons, List.nodup_cons] at hnd
    exact hnd.1 hy
  have hda : q.length + i ≤ d := by
    have h1 := tree_path_length_eq_dist hT _ hpath_a
    rw [Walk.length_append, Walk.length_reverse, htake_len] at h1
    have h2 := hmax (v, a) (Finset.mem_univ _)
    dsimp only at h2
    omega
  have hdb : q.length + (d - i) ≤ d := by
    have h1 := tree_path_length_eq_dist hT _ hpath_b
    rw [Walk.length_append, hdrop_len] at h1
    have h2 := hmax (v, b) (Finset.mem_univ _)
    dsimp only at h2
    omega
  have hdist_getVert : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ p.length →
      T.dist (p.getVert j₁) (p.getVert j₂) ≤ j₂ - j₁ := by
    intro j₁ j₂ hle hj₂
    induction j₂ with
    | zero =>
      have : j₁ = 0 := by omega
      subst this; simp
    | succ j₂ ih =>
      by_cases hjeq : j₁ = j₂ + 1
      · subst hjeq; simp
      · have hle' : j₁ ≤ j₂ := by omega
        have h1 := ih hle' (by omega)
        have h2 : T.dist (p.getVert j₂) (p.getVert (j₂ + 1)) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
        have htri : T.dist (p.getVert j₁) (p.getVert (j₂ + 1)) ≤
            T.dist (p.getVert j₁) (p.getVert j₂) + T.dist (p.getVert j₂) (p.getVert (j₂ + 1)) :=
          hT.connected.dist_triangle
        omega
  by_cases him : i ≤ m
  · left
    have htri : T.dist v r₁ ≤ T.dist v (p.getVert i) + T.dist (p.getVert i) r₁ :=
      hT.connected.dist_triangle
    have hstep : T.dist (p.getVert i) r₁ ≤ m - i := hdist_getVert i m him (by omega)
    omega
  · right
    have htri : T.dist v r₂ ≤ T.dist v (p.getVert i) + T.dist (p.getVert i) r₂ :=
      hT.connected.dist_triangle
    have hstep : T.dist (p.getVert i) r₂ ≤ i - (m + 1) := by
      rw [SimpleGraph.dist_comm]
      exact hdist_getVert (m + 1) i (by omega) (by omega)
    omega

end TreeDecomp
end LKS5
namespace LKS_H2

open SimpleGraph

/-! ### Section 1: Degree in a subset, double counting, and deleting `S-S` edges -/

/-- Degree of vertex `v` into a vertex subset `X`. -/
def degIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) : ℕ :=
  (G.neighborFinset v ∩ X).card

lemma degIn_eq_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) :
    degIn G X v = (X.filter fun w => G.Adj v w).card := by
  unfold degIn
  congr 1
  ext w
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm]

lemma degIn_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    degIn G Finset.univ v = G.degree v := by
  unfold degIn
  rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]

lemma degIn_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hXY : X ⊆ Y) (v : Fin n) :
    degIn G X v ≤ degIn G Y v :=
  Finset.card_le_card (Finset.inter_subset_inter_left hXY)

lemma degIn_le_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) :
    degIn G X v ≤ G.degree v := by
  rw [← degIn_univ]
  exact degIn_mono G (Finset.subset_univ X) v

lemma degIn_union_of_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hXY : Disjoint X Y) (v : Fin n) :
    degIn G (X ∪ Y) v = degIn G X v + degIn G Y v := by
  unfold degIn
  rw [Finset.inter_union_distrib_left]
  refine Finset.card_union_of_disjoint ?_
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hXY

lemma degIn_sdiff_add {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hXY : X ⊆ Y) (v : Fin n) :
    degIn G (Y \ X) v + degIn G X v = degIn G Y v := by
  rw [← degIn_union_of_disjoint G Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hXY]

lemma degIn_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X : Finset (Fin n)} {v : Fin n} (h : ∀ w ∈ X, ¬ G.Adj v w) :
    degIn G X v = 0 := by
  rw [degIn_eq_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact h

/-- Double counting of edges between `X` and `Y`. -/
lemma sum_degIn_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X Y : Finset (Fin n)) :
    ∑ x ∈ X, degIn G Y x = ∑ y ∈ Y, degIn G X y := by
  let E₁ := (X ×ˢ Y).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  let E₂ := (Y ×ˢ X).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  have h1 : ∑ x ∈ X, degIn G Y x = E₁.card := by
    calc
      ∑ x ∈ X, degIn G Y x = ∑ x ∈ X, (Y.filter fun y => G.Adj x y).card :=
        Finset.sum_congr rfl fun x _ => degIn_eq_filter G Y x
      _ = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 :=
        Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
      _ = E₁.card := by
        dsimp only [E₁]
        rw [Finset.card_filter, Finset.sum_product]
  have h2 : ∑ y ∈ Y, degIn G X y = E₂.card := by
    calc
      ∑ y ∈ Y, degIn G X y = ∑ y ∈ Y, (X.filter fun x => G.Adj y x).card :=
        Finset.sum_congr rfl fun y _ => degIn_eq_filter G X y
      _ = ∑ y ∈ Y, ∑ x ∈ X, if G.Adj y x then 1 else 0 :=
        Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
      _ = E₂.card := by
        dsimp only [E₂]
        rw [Finset.card_filter, Finset.sum_product]
  rw [h1, h2]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpXY, hadj⟩
    rcases Finset.mem_product.mp hpXY with ⟨hp1, hp2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hadj.symm⟩
  · intro a _ b _ hab
    exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpYX, hadj⟩
    rcases Finset.mem_product.mp hpYX with ⟨hp1, hp2⟩
    exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hadj.symm⟩, rfl⟩

/-- Subgraph obtained from `G` by deleting all edges with both endpoints outside `L`. -/
def deleteSS {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (u ∈ L ∨ v ∈ L)
  symm := ⟨fun _ _ ⟨h, ho⟩ => ⟨h.symm, ho.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩

lemma deleteSS_le {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) :
    deleteSS G L ≤ G :=
  fun _ _ h => h.1

lemma deleteSS_indep {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n))
    {u v : Fin n} (hu : u ∉ L) (hv : v ∉ L) : ¬ (deleteSS G L).Adj u v := by
  rintro ⟨_, h | h⟩
  · exact hu h
  · exact hv h

lemma deleteSS_degree_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) [DecidableRel (deleteSS G L).Adj] {v : Fin n} (hv : v ∈ L) :
    (deleteSS G L).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  change (G.Adj v w ∧ (v ∈ L ∨ w ∈ L)) ↔ G.Adj v w
  simp [hv]

lemma deleteSS_degree_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) [DecidableRel (deleteSS G L).Adj] (v : Fin n) :
    (deleteSS G L).degree v ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun w hw => ?_
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hw.1

lemma deleteSS_high_deg_eq {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (hL : L = Finset.univ.filter fun v : Fin n => k ≤ G.degree v)
    [DecidableRel (deleteSS G L).Adj] :
    (Finset.univ.filter fun v : Fin n => k ≤ (deleteSS G L).degree v) = L := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv
    have hle := deleteSS_degree_le G L v
    rw [hL]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, le_trans hv hle⟩
  · intro hv
    rw [deleteSS_degree_of_mem G L hv]
    rw [hL] at hv
    exact (Finset.mem_filter.mp hv).2

/-! ### Section 2: Partial embeddings, greedy extensions, and leaf extension -/

/-- A partial embedding of a subset `U` of vertices of `T` into `G`. -/
structure PartEmb {n k : ℕ} (T : SimpleGraph (Fin (k + 1))) (G : SimpleGraph (Fin n))
    (U : Finset (Fin (k + 1))) where
  toFun : Fin (k + 1) → Fin n
  injOn : Set.InjOn toFun (U : Set (Fin (k + 1)))
  mapAdj : ∀ x ∈ U, ∀ y ∈ U, T.Adj x y → G.Adj (toFun x) (toFun y)

def PartEmb.cast {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    {U U' : Finset (Fin (k + 1))} (h : U = U') (φ : PartEmb T G U) : PartEmb T G U' where
  toFun := φ.toFun
  injOn := h ▸ φ.injOn
  mapAdj := h ▸ φ.mapAdj

def PartEmb.toCopy {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    (φ : PartEmb T G Finset.univ) : T.Copy G :=
  ⟨⟨φ.toFun, fun {a b} hab => φ.mapAdj a (Finset.mem_univ a) b (Finset.mem_univ b) hab⟩,
   fun a b hab => φ.injOn (Finset.mem_coe.mpr (Finset.mem_univ a))
     (Finset.mem_coe.mpr (Finset.mem_univ b)) hab⟩

/-- Embed a single edge `r₁ r₂` of `T` onto an edge `u v` of `G`. -/
def partEmbEdge {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    {r₁ r₂ : Fin (k + 1)} (hT : T.Adj r₁ r₂) {u v : Fin n} (hG : G.Adj u v) :
    PartEmb T G {r₁, r₂} where
  toFun x := if x = r₁ then u else v
  injOn := by
    intro a ha b hb hab
    have hneT : r₁ ≠ r₂ := T.ne_of_adj hT
    have hneG : u ≠ v := G.ne_of_adj hG
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · simp only [ite_true, if_neg hneT.symm] at hab
      exact False.elim (hneG hab)
    · simp only [if_neg hneT.symm, ite_true] at hab
      exact False.elim (hneG hab.symm)
    · rfl
  mapAdj := by
    intro a ha b hb hab
    have hneT : r₁ ≠ r₂ := T.ne_of_adj hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (T.loopless.irrefl _ hab)
    · simpa [hneT.symm] using hG
    · simpa [hneT.symm] using hG.symm
    · exact False.elim (T.loopless.irrefl _ hab)

/-- Extend a partial embedding by one new vertex `w ∉ U` mapped to `z`. -/
def PartEmb.extendOne {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin (k + 1))} (φ : PartEmb T G U)
    {w : Fin (k + 1)} (hw : w ∉ U) {z : Fin n}
    (hz_fresh : z ∉ U.image φ.toFun)
    (hz_adj : ∀ u ∈ U, T.Adj w u → G.Adj z (φ.toFun u)) :
    PartEmb T G (insert w U) where
  toFun x := if x = w then z else φ.toFun x
  injOn := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with haw | haU <;> rcases hb with hbw | hbU
    · exact haw.trans hbw.symm
    · have hbw : b ≠ w := fun h => hw (h ▸ hbU)
      simp only [if_pos haw, if_neg hbw] at hab
      exact False.elim (hz_fresh (hab ▸ Finset.mem_image_of_mem φ.toFun hbU))
    · have haw : a ≠ w := fun h => hw (h ▸ haU)
      simp only [if_neg haw, if_pos hbw] at hab
      exact False.elim (hz_fresh (hab.symm ▸ Finset.mem_image_of_mem φ.toFun haU))
    · have haw : a ≠ w := fun h => hw (h ▸ haU)
      have hbw : b ≠ w := fun h => hw (h ▸ hbU)
      simp only [if_neg haw, if_neg hbw] at hab
      exact φ.injOn (Finset.mem_coe.mpr haU) (Finset.mem_coe.mpr hbU) hab
  mapAdj := by
    intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with haw | haU <;> rcases hb with hbw | hbU
    · rw [haw, hbw] at hab
      exact False.elim (T.loopless.irrefl _ hab)
    · have hbw : b ≠ w := fun h => hw (h ▸ hbU)
      simp only [if_pos haw, if_neg hbw]
      rw [haw] at hab
      exact hz_adj b hbU hab
    · have haw : a ≠ w := fun h => hw (h ▸ haU)
      simp only [if_neg haw, if_pos hbw]
      rw [hbw] at hab
      exact (hz_adj a haU hab.symm).symm
    · have haw : a ≠ w := fun h => hw (h ▸ haU)
      have hbw : b ≠ w := fun h => hw (h ▸ hbU)
      simp only [if_neg haw, if_neg hbw]
      exact φ.mapAdj a haU b hbU hab

/-- Extend a partial embedding by an independent set `W` of vertices, each having a unique
neighbor `p w ∈ U`, mapping `W` into `Target`. -/
lemma PartEmb.extendIndep {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Finset (Fin (k + 1))} (φ : PartEmb T G U)
    (W : Finset (Fin (k + 1))) (p : Fin (k + 1) → Fin (k + 1)) (Target : Finset (Fin n))
    (hdisj : Disjoint W U)
    (hindep : ∀ x ∈ W, ∀ y ∈ W, ¬ T.Adj x y)
    (hp_mem : ∀ w ∈ W, p w ∈ U)
    (hp_uniq : ∀ w ∈ W, ∀ u ∈ U, T.Adj w u → u = p w)
    (hcap : ∀ w ∈ W, W.card ≤ ((G.neighborFinset (φ.toFun (p w)) ∩ Target) \ (U.image φ.toFun)).card) :
    ∃ φ' : PartEmb T G (U ∪ W),
      (∀ u ∈ U, φ'.toFun u = φ.toFun u) ∧ (∀ w ∈ W, φ'.toFun w ∈ Target) := by
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨φ.cast (Finset.union_empty U).symm, fun u _ => rfl,
      fun w hw => False.elim (Finset.notMem_empty w hw)⟩
  | @insert w W' hwW' ih =>
    have hdisj' : Disjoint W' U := Disjoint.mono_left (Finset.subset_insert w W') hdisj
    have hindep' : ∀ x ∈ W', ∀ y ∈ W', ¬ T.Adj x y := fun x hx y hy =>
      hindep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hp_mem' : ∀ x ∈ W', p x ∈ U := fun x hx => hp_mem x (Finset.mem_insert_of_mem hx)
    have hp_uniq' : ∀ x ∈ W', ∀ u ∈ U, T.Adj x u → u = p x := fun x hx =>
      hp_uniq x (Finset.mem_insert_of_mem hx)
    have hcap' : ∀ x ∈ W',
        W'.card ≤ ((G.neighborFinset (φ.toFun (p x)) ∩ Target) \ (U.image φ.toFun)).card := by
      intro x hx
      have h1 := hcap x (Finset.mem_insert_of_mem hx)
      rw [Finset.card_insert_of_notMem hwW'] at h1
      omega
    obtain ⟨φ₁, hφ₁_U, hφ₁_T⟩ := ih hdisj' hindep' hp_mem' hp_uniq' hcap'
    let Avail : Finset (Fin n) := (G.neighborFinset (φ.toFun (p w)) ∩ Target) \ (U.image φ.toFun)
    have hAvail_card : W'.card + 1 ≤ Avail.card := by
      have h1 := hcap w (Finset.mem_insert_self w W')
      rw [Finset.card_insert_of_notMem hwW'] at h1
      exact h1
    have himg_card : (W'.image φ₁.toFun).card ≤ W'.card := Finset.card_image_le
    have hrem_pos : 0 < (Avail \ (W'.image φ₁.toFun)).card := by
      have hs := Finset.card_sdiff (s := W'.image φ₁.toFun) (t := Avail)
      have hinter : (W'.image φ₁.toFun ∩ Avail).card ≤ (W'.image φ₁.toFun).card :=
        Finset.card_le_card Finset.inter_subset_left
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_pos
    rcases Finset.mem_sdiff.mp hz with ⟨hzAvail, hzNotW'⟩
    rcases Finset.mem_sdiff.mp hzAvail with ⟨hzNT, hzNotU⟩
    rcases Finset.mem_inter.mp hzNT with ⟨hzN, hzT⟩
    have hw_notU : w ∉ U := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self w W')
    have hw_notUW' : w ∉ U ∪ W' := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hw_notU, hwW'⟩
    have hz_fresh : z ∉ (U ∪ W').image φ₁.toFun := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hxUW', hxz⟩
      rcases Finset.mem_union.mp hxUW' with hxU | hxW'
      · rw [hφ₁_U x hxU] at hxz
        exact hzNotU (hxz ▸ Finset.mem_image_of_mem φ.toFun hxU)
      · exact hzNotW' (hxz ▸ Finset.mem_image_of_mem φ₁.toFun hxW')
    have hz_adj : ∀ u ∈ U ∪ W', T.Adj w u → G.Adj z (φ₁.toFun u) := by
      intro u hu hwu
      rcases Finset.mem_union.mp hu with huU | huW'
      · have hup : u = p w := hp_uniq w (Finset.mem_insert_self w W') u huU hwu
        rw [hφ₁_U u huU, hup]
        exact ((G.mem_neighborFinset _ z).mp hzN).symm
      · exact False.elim (hindep w (Finset.mem_insert_self w W') u
          (Finset.mem_insert_of_mem huW') hwu)
    let φ₂ : PartEmb T G (insert w (U ∪ W')) := φ₁.extendOne hw_notUW' hz_fresh hz_adj
    have hunion : insert w (U ∪ W') = U ∪ insert w W' := (Finset.union_insert w U W').symm
    refine ⟨φ₂.cast hunion, ?_, ?_⟩
    · intro u hu
      have hne : u ≠ w := fun h => hw_notU (h ▸ hu)
      change (if u = w then z else φ₁.toFun u) = φ.toFun u
      rw [if_neg hne, hφ₁_U u hu]
    · intro x hx
      change (if x = w then z else φ₁.toFun x) ∈ Target
      rcases Finset.mem_insert.mp hx with rfl | hxW'
      · rw [if_pos rfl]; exact hzT
      · have hne : x ≠ w := fun h => hwW' (h ▸ hxW')
        rw [if_neg hne]; exact hφ₁_T x hxW'

/-- Leaf extension lemma (Piguet-Stein eq. (1)): if every vertex outside `U` is a leaf of `T`
whose unique neighbor lies in `U` and maps into `L = {v | k ≤ G.degree v}`, then `φ` extends to
a full copy `T.Copy G`. -/
lemma PartEmb.extendLeaves {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Finset (Fin (k + 1))} (φ : PartEmb T G U)
    (p : Fin (k + 1) → Fin (k + 1))
    (hp_mem : ∀ w, w ∉ U → p w ∈ U)
    (hp_uniq : ∀ w, w ∉ U → ∀ y, T.Adj w y → y = p w)
    (hp_deg : ∀ w, w ∉ U → k ≤ G.degree (φ.toFun (p w))) :
    Nonempty (T.Copy G) := by
  let W : Finset (Fin (k + 1)) := Finset.univ \ U
  have hdisj : Disjoint W U := Finset.sdiff_disjoint
  have hindep : ∀ x ∈ W, ∀ y ∈ W, ¬ T.Adj x y := by
    intro x hx y hy hxy
    have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
    have hyU : y ∉ U := (Finset.mem_sdiff.mp hy).2
    have heq := hp_uniq x hxU y hxy
    exact hyU (heq ▸ hp_mem x hxU)
  have hcap : ∀ w ∈ W,
      W.card ≤ ((G.neighborFinset (φ.toFun (p w)) ∩ Finset.univ) \ (U.image φ.toFun)).card := by
    intro w hw
    have hwU : w ∉ U := (Finset.mem_sdiff.mp hw).2
    rw [Finset.inter_univ]
    have hdeg : k ≤ (G.neighborFinset (φ.toFun (p w))).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hp_deg w hwU
    have hpw_img : φ.toFun (p w) ∈ U.image φ.toFun :=
      Finset.mem_image_of_mem φ.toFun (hp_mem w hwU)
    have hsub : (U.image φ.toFun) ∩ G.neighborFinset (φ.toFun (p w)) ⊆
        (U.image φ.toFun).erase (φ.toFun (p w)) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzU, hzN⟩
      exact Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((G.mem_neighborFinset _ z).mp hzN)).symm, hzU⟩
    have hinter_le : ((U.image φ.toFun) ∩ G.neighborFinset (φ.toFun (p w))).card ≤ U.card - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hpw_img, Finset.card_image_of_injOn φ.injOn] at h1
      exact h1
    have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨p w, hp_mem w hwU⟩
    have hW_card : W.card + U.card = k + 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
      simpa [W, Finset.card_univ, Fintype.card_fin] using this
    have hs := Finset.card_sdiff (s := U.image φ.toFun) (t := G.neighborFinset (φ.toFun (p w)))
    omega
  obtain ⟨φ', _, _⟩ := φ.extendIndep W p Finset.univ hdisj hindep
    (fun w hw => hp_mem w (Finset.mem_sdiff.mp hw).2)
    (fun w hw u _ hwu => hp_uniq w (Finset.mem_sdiff.mp hw).2 u hwu)
    hcap
  have huniv : U ∪ W = Finset.univ := by
    dsimp only [W]
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ U)]
  exact ⟨(φ'.cast huniv).toCopy⟩

/-- Greedy embedding of any `k`-edge tree into any nonempty graph of minimum degree at least `k`. -/
lemma lks_of_min_deg {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : ∀ v : Fin n, k ≤ G.degree v)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    Nonempty (T.Copy G) := by
  classical
  have hstep : ∀ (r : ℕ) (U : Finset (Fin (k + 1))),
      (Finset.univ \ U).card = r → U.Nonempty → (T.induce (U : Set (Fin (k + 1)))).Connected →
      Nonempty (PartEmb T G U) → Nonempty (T.Copy G) := by
    intro r
    induction r with
    | zero =>
      intro U hcard _ _ ⟨φ⟩
      have huniv : U = Finset.univ := by
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
        have hUcard : U.card = (Finset.univ : Finset (Fin (k + 1))).card := by omega
        exact Finset.eq_of_subset_of_card_le (Finset.subset_univ U) hUcard.ge
      exact ⟨(φ.cast huniv).toCopy⟩
    | succ r ih =>
      intro U hcard hUne hUconn ⟨φ⟩
      have hrem_ne : (Finset.univ \ U).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀, hu₀⟩ := hUne
      obtain ⟨w₀, hw₀⟩ := hrem_ne
      have hw₀U : w₀ ∉ U := (Finset.mem_sdiff.mp hw₀).2
      obtain ⟨p, _⟩ := (hT.connected u₀ w₀).exists_isPath
      -- Find a boundary edge from U to univ \ U along walk p
      have hbdry : ∃ u ∈ U, ∃ w, w ∉ U ∧ T.Adj u w := by
        have hgo : ∀ {a b : Fin (k + 1)} (q : T.Walk a b), a ∈ U → b ∉ U →
            ∃ u ∈ U, ∃ w, w ∉ U ∧ T.Adj u w := by
          intro a b q
          induction q with
          | nil => intro ha hb; exact False.elim (hb ha)
          | @cons a c b hac q' ihq =>
            intro haU hbU
            by_cases hcU : c ∈ U
            · exact ihq hcU hbU
            · exact ⟨a, haU, c, hcU, hac⟩
        exact hgo p hu₀ hw₀U
      obtain ⟨u, huU, w, hwU, huw⟩ := hbdry
      -- Uniqueness of w's neighbor in U (using connectedness of T[U] and acyclicity of T)
      have huniq : ∀ u' ∈ U, T.Adj w u' → u' = u := by
        intro u' hu'U hwu'
        by_contra hne
        obtain ⟨q, hq⟩ :=
          (hUconn ⟨u', Finset.mem_coe.mpr hu'U⟩ ⟨u, Finset.mem_coe.mpr huU⟩).exists_isPath
        let emb : T.induce (U : Set (Fin (k + 1))) →g T :=
          ⟨Subtype.val, fun h => h⟩
        let qT : T.Walk u' u := q.map emb
        have hqT_path : qT.IsPath :=
          (Walk.isPath_map_iff_of_injective (f := emb) Subtype.val_injective).mpr hq
        have hw_not_qT : w ∉ qT.support := by
          intro hmem
          rw [Walk.support_map] at hmem
          rcases List.mem_map.mp hmem with ⟨x, _, hxw⟩
          exact hwU (hxw ▸ Finset.mem_coe.mp x.2)
        have hcycle : (Walk.cons huw (Walk.cons hwu' qT)).IsCycle := by
          have h1 : (Walk.cons hwu' qT).IsPath :=
            (Walk.cons_isPath_iff hwu' qT).mpr ⟨hqT_path, hw_not_qT⟩
          have hnotmem : s(u, w) ∉ (Walk.cons hwu' qT).edges := by
            rw [Walk.edges_cons, List.mem_cons]
            rintro (heq | hmem)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact T.ne_of_adj huw h1
              · exact hne h1.symm
            · exact hw_not_qT (qT.snd_mem_support_of_mem_edges hmem)
          exact (Walk.cons_isCycle_iff (Walk.cons hwu' qT) huw).mpr ⟨h1, hnotmem⟩
        exact hT.isAcyclic _ hcycle
      -- Pick a fresh neighbor z of φ u
      have hU_lt : U.card ≤ k := by
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
        rw [Finset.card_univ, Fintype.card_fin] at hs
        omega
      have hφu_img : φ.toFun u ∈ U.image φ.toFun := Finset.mem_image_of_mem φ.toFun huU
      have hsub : (U.image φ.toFun) ∩ G.neighborFinset (φ.toFun u) ⊆
          (U.image φ.toFun).erase (φ.toFun u) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzU, hzN⟩
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ z).mp hzN)).symm, hzU⟩
      have hrem_nb : 0 < (G.neighborFinset (φ.toFun u) \ (U.image φ.toFun)).card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hφu_img, Finset.card_image_of_injOn φ.injOn] at h1
        have hdeg : k ≤ (G.neighborFinset (φ.toFun u)).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact hmin (φ.toFun u)
        have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u, huU⟩
        rw [Finset.card_sdiff]
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_nb
      rcases Finset.mem_sdiff.mp hz with ⟨hzN, hzFresh⟩
      have hzu : G.Adj z (φ.toFun u) := ((G.mem_neighborFinset _ z).mp hzN).symm
      let φ' := φ.extendOne hwU hzFresh fun u' hu'U hwu' => by
        rw [huniq u' hu'U hwu']
        exact hzu
      have hcard' : (Finset.univ \ insert w U).card = r := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
        have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert w U))
        rw [Finset.card_insert_of_notMem hwU] at h2
        omega
      have hUconn' : (T.induce ((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1)))).Connected := by
        have hne' : Nonempty ↥((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1))) :=
          ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_insert_self w U)⟩⟩
        refine Connected.mk fun x y => ?_
        have hreach_u : ∀ a : ↥((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1))),
            (T.induce ((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1)))).Reachable
              a ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem huU)⟩ := by
          intro a
          have ha := Finset.mem_insert.mp (Finset.mem_coe.mp a.2)
          rcases ha with haw | haU
          · have hadj : (T.induce ((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1)))).Adj
                a ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem huU)⟩ := by
              change T.Adj a.1 u
              rw [haw]; exact huw.symm
            exact hadj.reachable
          · let inc : T.induce (U : Set (Fin (k + 1))) →g
                T.induce ((insert w U : Finset (Fin (k + 1))) : Set (Fin (k + 1))) :=
              ⟨fun t => ⟨t.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp t.2))⟩,
                fun h => h⟩
            have hr := (hUconn ⟨a.1, Finset.mem_coe.mpr haU⟩ ⟨u, Finset.mem_coe.mpr huU⟩).map inc
            exact hr
        exact (hreach_u x).trans (hreach_u y).symm
      exact ih (insert w U) hcard' ⟨w, Finset.mem_insert_self w U⟩ hUconn' ⟨φ'⟩
  let U₀ : Finset (Fin (k + 1)) := {0}
  have hU₀conn : (T.induce (U₀ : Set (Fin (k + 1)))).Connected := by
    have : Nonempty ↥(U₀ : Set (Fin (k + 1))) := ⟨⟨0, Finset.mem_coe.mpr (Finset.mem_singleton_self 0)⟩⟩
    refine Connected.mk fun x y => ?_
    have hxy : x = y := Subtype.ext (by
      have hx := Finset.mem_singleton.mp (Finset.mem_coe.mp x.2)
      have hy := Finset.mem_singleton.mp (Finset.mem_coe.mp y.2)
      exact hx.trans hy.symm)
    rw [hxy]
  let φ₀ : PartEmb T G U₀ :=
    { toFun := fun _ => ⟨0, hn⟩
      injOn := fun a ha b hb _ => by
        have ha' : a = 0 := Finset.mem_singleton.mp (Finset.mem_coe.mp ha)
        have hb' : b = 0 := Finset.mem_singleton.mp (Finset.mem_coe.mp hb)
        exact ha'.trans hb'.symm
      mapAdj := fun a ha b hb hab => by
        have ha' : a = 0 := Finset.mem_singleton.mp ha
        have hb' : b = 0 := Finset.mem_singleton.mp hb
        exact False.elim (T.ne_of_adj hab (ha'.trans hb'.symm)) }
  exact hstep (Finset.univ \ U₀).card U₀ rfl ⟨0, Finset.mem_singleton_self 0⟩ hU₀conn ⟨φ₀⟩

/-! ### Section 3: Piguet-Stein (2008) Theorem 2 — All trees of diameter at most 5 -/

lemma no_four_cycle {k : ℕ} {T : SimpleGraph (Fin (k + 1))} (hT : T.IsTree)
    {a b c d : Fin (k + 1)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : T.Adj a b) (e2 : T.Adj b c) (e3 : T.Adj c d) (e4 : T.Adj d a) : False := by
  let q : T.Walk b a := Walk.cons e2 (Walk.cons e3 (Walk.cons e4 Walk.nil))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    simp [q, hbc, hbd, hcd, hab.symm, hac.symm, had.symm]
  have hnotmem : s(a, b) ∉ q.edges := by
    simp [q, hab, hac, had, hbc, hbd, hab.symm]
  exact hT.isAcyclic _ ((Walk.cons_isCycle_iff q e1).mpr ⟨hq_path, hnotmem⟩)

/-- Canonical 6-part decomposition of a tree `T` around a central edge `r₁ r₂` where every vertex
has distance at most `2` to `{r₁, r₂}`. -/
structure TreeDiam5Decomp {k : ℕ} (T : SimpleGraph (Fin (k + 1))) where
  r₁ : Fin (k + 1)
  r₂ : Fin (k + 1)
  V₁ : Finset (Fin (k + 1))
  V₂ : Finset (Fin (k + 1))
  W₁ : Finset (Fin (k + 1))
  W₂ : Finset (Fin (k + 1))
  V₁' : Finset (Fin (k + 1))
  V₂' : Finset (Fin (k + 1))
  hr12 : T.Adj r₁ r₂
  hV₁_sub : V₁' ⊆ V₁
  hV₂_sub : V₂' ⊆ V₂
  hdist_V₁ : ∀ x ∈ V₁, T.dist x r₁ = 1 ∧ T.dist x r₂ = 2
  hdist_V₂ : ∀ x ∈ V₂, T.dist x r₁ = 2 ∧ T.dist x r₂ = 1
  hdist_W₁ : ∀ x ∈ W₁, T.dist x r₁ = 2 ∧ T.dist x r₂ = 3
  hdist_W₂ : ∀ x ∈ W₂, T.dist x r₁ = 3 ∧ T.dist x r₂ = 2
  hcover : ∀ x : Fin (k + 1), x = r₁ ∨ x = r₂ ∨ x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ W₁ ∨ x ∈ W₂
  hV₁_adj : ∀ v ∈ V₁, T.Adj r₁ v
  hV₂_adj : ∀ v ∈ V₂, T.Adj r₂ v
  hno_V1V2 : ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, ¬ T.Adj v₁ v₂
  hW₁_ex : ∀ w ∈ W₁, ∃ v ∈ V₁', T.Adj v w
  hW₂_ex : ∀ w ∈ W₂, ∃ v ∈ V₂', T.Adj v w
  hW₁_nb : ∀ w ∈ W₁, ∀ y, T.Adj w y → y ∈ V₁'
  hW₂_nb : ∀ w ∈ W₂, ∀ y, T.Adj w y → y ∈ V₂'
  hW₁_uniq : ∀ w ∈ W₁, ∀ y₁ y₂, T.Adj w y₁ → T.Adj w y₂ → y₁ = y₂
  hW₂_uniq : ∀ w ∈ W₂, ∀ y₁ y₂, T.Adj w y₁ → T.Adj w y₂ → y₁ = y₂
  hV₁'_ex : ∀ v ∈ V₁', ∃ w ∈ W₁, T.Adj v w
  hV₂'_ex : ∀ v ∈ V₂', ∃ w ∈ W₂, T.Adj v w
  hV₁_leaf : ∀ v ∈ V₁, v ∉ V₁' → ∀ y, T.Adj v y → y = r₁
  hV₂_leaf : ∀ v ∈ V₂, v ∉ V₂' → ∀ y, T.Adj v y → y = r₂
  hcard_sum : V₁.card + V₂.card + W₁.card + W₂.card = k - 1
  hV₁'_le : V₁'.card ≤ W₁.card
  hV₂'_le : V₂'.card ≤ W₂.card

def TreeDiam5Decomp.swap {k : ℕ} {T : SimpleGraph (Fin (k + 1))} (D : TreeDiam5Decomp T) :
    TreeDiam5Decomp T where
  r₁ := D.r₂
  r₂ := D.r₁
  V₁ := D.V₂
  V₂ := D.V₁
  W₁ := D.W₂
  W₂ := D.W₁
  V₁' := D.V₂'
  V₂' := D.V₁'
  hr12 := D.hr12.symm
  hV₁_sub := D.hV₂_sub
  hV₂_sub := D.hV₁_sub
  hdist_V₁ := fun x hx => ⟨(D.hdist_V₂ x hx).2, (D.hdist_V₂ x hx).1⟩
  hdist_V₂ := fun x hx => ⟨(D.hdist_V₁ x hx).2, (D.hdist_V₁ x hx).1⟩
  hdist_W₁ := fun x hx => ⟨(D.hdist_W₂ x hx).2, (D.hdist_W₂ x hx).1⟩
  hdist_W₂ := fun x hx => ⟨(D.hdist_W₁ x hx).2, (D.hdist_W₁ x hx).1⟩
  hcover := fun x => by
    rcases D.hcover x with rfl | rfl | h | h | h | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  hV₁_adj := D.hV₂_adj
  hV₂_adj := D.hV₁_adj
  hno_V1V2 := fun v₂ hv₂ v₁ hv₁ h => D.hno_V1V2 v₁ hv₁ v₂ hv₂ h.symm
  hW₁_ex := D.hW₂_ex
  hW₂_ex := D.hW₁_ex
  hW₁_nb := D.hW₂_nb
  hW₂_nb := D.hW₁_nb
  hW₁_uniq := D.hW₂_uniq
  hW₂_uniq := D.hW₁_uniq
  hV₁'_ex := D.hV₂'_ex
  hV₂'_ex := D.hV₁'_ex
  hV₁_leaf := D.hV₂_leaf
  hV₂_leaf := D.hV₁_leaf
  hcard_sum := by have := D.hcard_sum; omega
  hV₁'_le := D.hV₂'_le
  hV₂'_le := D.hV₁'_le

lemma card_subset_add_children_le {k : ℕ} {T : SimpleGraph (Fin (k + 1))} [DecidableRel T.Adj]
    {V' W S_L S_C : Finset (Fin (k + 1))}
    (hL : S_L ⊆ V') (hdisj : Disjoint S_L S_C)
    (hhas : ∀ v ∈ V', ∃ w ∈ W, T.Adj v w)
    (huniq : ∀ w ∈ W, ∀ v₁ v₂, T.Adj w v₁ → T.Adj w v₂ → v₁ = v₂) :
    S_L.card + (W.filter fun w => ∃ v ∈ S_C, T.Adj v w).card ≤ W.card := by
  classical
  let W_C : Finset (Fin (k + 1)) := W.filter fun w => ∃ v ∈ S_C, T.Adj v w
  have hhas' : ∀ v : Fin (k + 1), v ∈ S_L → ∃ w ∈ W, T.Adj v w := fun v hv => hhas v (hL hv)
  let f : Fin (k + 1) → Fin (k + 1) := fun v =>
    if hv : v ∈ S_L then (hhas' v hv).choose else v
  have hmaps : Set.MapsTo f (S_L : Set (Fin (k + 1))) ((W \ W_C : Finset (Fin (k + 1))) : Set (Fin (k + 1))) := by
    intro v hv
    have hv' : v ∈ S_L := hv
    have hspec := (hhas' v hv').choose_spec
    have hfv : f v = (hhas' v hv').choose := dif_pos hv'
    rw [Finset.mem_coe, Finset.mem_sdiff, hfv]
    refine ⟨hspec.1, fun hWC => ?_⟩
    rcases (Finset.mem_filter.mp hWC).2 with ⟨v', hv'C, hadj'⟩
    have heq : v = v' := huniq _ hspec.1 v v' hspec.2.symm hadj'.symm
    exact Finset.disjoint_left.mp hdisj hv' (heq ▸ hv'C)
  have hinj : Set.InjOn f (S_L : Set (Fin (k + 1))) := by
    intro v₁ hv₁ v₂ hv₂ hfeq
    have hv₁' : v₁ ∈ S_L := hv₁
    have hv₂' : v₂ ∈ S_L := hv₂
    have h1 := (hhas' v₁ hv₁').choose_spec
    have h2 := (hhas' v₂ hv₂').choose_spec
    dsimp only [f] at hfeq
    rw [dif_pos hv₁', dif_pos hv₂'] at hfeq
    exact huniq _ h1.1 v₁ v₂ h1.2.symm (hfeq ▸ h2.2.symm)
  have hle : S_L.card ≤ (W \ W_C).card := Finset.card_le_card_of_injOn f hmaps hinj
  have hsub : W_C ⊆ W := Finset.filter_subset _ W
  have hs := Finset.card_sdiff_add_card_eq_card hsub
  change S_L.card + W_C.card ≤ W.card
  omega

/-- Build `TreeDiam5Decomp T` from any central edge `r₁ r₂` with `∀ x, T.dist x r₁ ≤ 2 ∨ T.dist x r₂ ≤ 2`. -/
noncomputable def mkTreeDiam5Decomp {k : ℕ} (hk : 1 ≤ k)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (r₁ r₂ : Fin (k + 1)) (hr12 : T.Adj r₁ r₂)
    (hdist : ∀ x : Fin (k + 1), T.dist x r₁ ≤ 2 ∨ T.dist x r₂ ≤ 2) :
    TreeDiam5Decomp T := by
  classical
  have hr12_ne : r₁ ≠ r₂ := T.ne_of_adj hr12
  have hdr1r2 : T.dist r₁ r₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hr12
  have hdr2r1 : T.dist r₂ r₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hr12.symm
  let V₁ : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.dist x r₁ = 1 ∧ T.dist x r₂ = 2
  let V₂ : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.dist x r₁ = 2 ∧ T.dist x r₂ = 1
  let W₁ : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.dist x r₁ = 2 ∧ T.dist x r₂ = 3
  let W₂ : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.dist x r₁ = 3 ∧ T.dist x r₂ = 2
  let V₁' : Finset (Fin (k + 1)) := V₁.filter fun v => ∃ w ∈ W₁, T.Adj v w
  let V₂' : Finset (Fin (k + 1)) := V₂.filter fun v => ∃ w ∈ W₂, T.Adj v w
  have hcover : ∀ x : Fin (k + 1), x = r₁ ∨ x = r₂ ∨ x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ W₁ ∨ x ∈ W₂ := by
    intro x
    have hdiff := hT.dist_eq_dist_add_one_of_adj x hr12
    have hle := hdist x
    rcases hdiff with h1 | h2
    · -- T.dist x r₁ = T.dist x r₂ + 1, so dist x r₂ ≤ 2
      have hd2 : T.dist x r₂ ≤ 2 := by omega
      have hcases : T.dist x r₂ = 0 ∨ T.dist x r₂ = 1 ∨ T.dist x r₂ = 2 := by omega
      rcases hcases with hd | hd | hd
      · exact Or.inr (Or.inl ((hT.connected.dist_eq_zero_iff).mp hd))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega, hd⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega, hd⟩)))))
    · -- T.dist x r₂ = T.dist x r₁ + 1, so dist x r₁ ≤ 2
      have hd1 : T.dist x r₁ ≤ 2 := by omega
      have hcases : T.dist x r₁ = 0 ∨ T.dist x r₁ = 1 ∨ T.dist x r₁ = 2 := by omega
      rcases hcases with hd | hd | hd
      · exact Or.inl ((hT.connected.dist_eq_zero_iff).mp hd)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hd, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hd, by omega⟩)))))
  have hV₁_adj : ∀ v ∈ V₁, T.Adj r₁ v := by
    intro v hv
    have hd := (Finset.mem_filter.mp hv).2.1
    rw [SimpleGraph.dist_comm] at hd
    exact SimpleGraph.dist_eq_one_iff_adj.mp hd
  have hV₂_adj : ∀ v ∈ V₂, T.Adj r₂ v := by
    intro v hv
    have hd := (Finset.mem_filter.mp hv).2.2
    rw [SimpleGraph.dist_comm] at hd
    exact SimpleGraph.dist_eq_one_iff_adj.mp hd
  have hno_V1V2 : ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, ¬ T.Adj v₁ v₂ := by
    intro v₁ hv₁ v₂ hv₂ hadj
    have hd1 := (Finset.mem_filter.mp hv₁).2
    have hd2 := (Finset.mem_filter.mp hv₂).2
    have hv1_r1 : v₁ ≠ r₁ := fun h => by rw [h, SimpleGraph.dist_self] at hd1; omega
    have hv1_r2 : v₁ ≠ r₂ := fun h => by rw [h, SimpleGraph.dist_self] at hd1; omega
    have hv2_r1 : v₂ ≠ r₁ := fun h => by rw [h, SimpleGraph.dist_self] at hd2; omega
    have hv2_r2 : v₂ ≠ r₂ := fun h => by rw [h, SimpleGraph.dist_self] at hd2; omega
    have hv12 : v₁ ≠ v₂ := T.ne_of_adj hadj
    exact no_four_cycle hT hr12_ne hv2_r1.symm hv1_r1.symm hv2_r2.symm hv1_r2.symm hv12.symm
      hr12 (hV₂_adj v₂ hv₂) hadj.symm (hV₁_adj v₁ hv₁).symm
  have hno_W1W2 : ∀ w ∈ W₁, ∀ y ∈ W₂, ¬ T.Adj w y := by
    intro w hw y hy hwy
    have hdw := (Finset.mem_filter.mp hw).2
    have hdy := (Finset.mem_filter.mp hy).2
    obtain ⟨p₁, _, hp₁_len⟩ := hT.connected.exists_path_of_dist r₁ w
    rw [SimpleGraph.dist_comm] at hp₁_len
    have hp₁2 : p₁.length = 2 := hp₁_len.trans hdw.1
    let v₁ := p₁.getVert 1
    have hr1v1 : T.Adj r₁ v₁ := by
      have h := p₁.adj_getVert_succ (i := 0) (by omega)
      rwa [p₁.getVert_zero] at h
    have hv1w : T.Adj v₁ w := by
      have h := p₁.adj_getVert_succ (i := 1) (by omega)
      have h2 : p₁.getVert 2 = w := by rw [← hp₁2]; exact p₁.getVert_length
      rwa [h2] at h
    have hdv1_r1 : T.dist v₁ r₁ = 1 := by
      rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_eq_one_iff_adj.mpr hr1v1
    have hdv1_r2 : T.dist v₁ r₂ = 2 := by
      have hdiff := hT.dist_eq_dist_add_one_of_adj v₁ hr12
      have hne : v₁ ≠ r₂ := fun h => by
        have : T.dist r₂ w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (h ▸ hv1w)
        rw [SimpleGraph.dist_comm] at this; omega
      have hpos : 0 < T.dist v₁ r₂ := Nat.pos_of_ne_zero (fun h0 => hne (hT.connected.dist_eq_zero_iff.mp h0))
      omega
    obtain ⟨p₂, _, hp₂_len⟩ := hT.connected.exists_path_of_dist r₂ y
    rw [SimpleGraph.dist_comm] at hp₂_len
    have hp₂2 : p₂.length = 2 := hp₂_len.trans hdy.2
    let v₂ := p₂.getVert 1
    have hr2v2 : T.Adj r₂ v₂ := by
      have h := p₂.adj_getVert_succ (i := 0) (by omega)
      rwa [p₂.getVert_zero] at h
    have hv2y : T.Adj v₂ y := by
      have h := p₂.adj_getVert_succ (i := 1) (by omega)
      have h2 : p₂.getVert 2 = y := by rw [← hp₂2]; exact p₂.getVert_length
      rwa [h2] at h
    have hdv2_r2 : T.dist v₂ r₂ = 1 := by
      rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_eq_one_iff_adj.mpr hr2v2
    have hdv2_r1 : T.dist v₂ r₁ = 2 := by
      have hdiff := hT.dist_eq_dist_add_one_of_adj v₂ hr12
      have hne : v₂ ≠ r₁ := fun h => by
        have : T.dist r₁ y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (h ▸ hv2y)
        rw [SimpleGraph.dist_comm] at this; omega
      have hpos : 0 < T.dist v₂ r₁ := Nat.pos_of_ne_zero (fun h0 => hne (hT.connected.dist_eq_zero_iff.mp h0))
      omega
    have hdr1_r1 : T.dist r₁ r₁ = 0 := SimpleGraph.dist_self
    have hdr2_r2 : T.dist r₂ r₂ = 0 := SimpleGraph.dist_self
    have hne : ∀ a b : Fin (k + 1), T.dist a r₁ ≠ T.dist b r₁ ∨ T.dist a r₂ ≠ T.dist b r₂ → a ≠ b :=
      fun a b h hab => by subst hab; rcases h with h | h <;> exact h rfl
    let q : T.Walk r₂ r₁ :=
      Walk.cons hr2v2 (Walk.cons hv2y (Walk.cons hwy.symm (Walk.cons hv1w.symm (Walk.cons hr1v1.symm Walk.nil))))
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def]
      simp [q, hne r₂ v₂ (by omega), hne r₂ y (by omega), hne r₂ w (by omega),
        hne r₂ v₁ (by omega), hne r₂ r₁ (by omega), hne v₂ y (by omega), hne v₂ w (by omega),
        hne v₂ v₁ (by omega), hne v₂ r₁ (by omega), hne y w (by omega), hne y v₁ (by omega),
        hne y r₁ (by omega), hne w v₁ (by omega), hne w r₁ (by omega), hne v₁ r₁ (by omega)]
    have hnotmem : s(r₁, r₂) ∉ q.edges := by
      simp [q, hne r₁ r₂ (by omega), hne r₁ v₂ (by omega), hne r₁ y (by omega),
        hne r₁ w (by omega), hne r₁ v₁ (by omega), hne r₂ v₂ (by omega), hne r₂ v₁ (by omega)]
    exact hT.isAcyclic _ ((Walk.cons_isCycle_iff q hr12).mpr ⟨hq_path, hnotmem⟩)
  have hW₁_nb_V1 : ∀ w ∈ W₁, ∀ y, T.Adj w y → y ∈ V₁ := by
    intro w hw y hwy
    have hdw := (Finset.mem_filter.mp hw).2
    have h1 := hT.dist_eq_dist_add_one_of_adj r₁ hwy
    have h2 := hT.dist_eq_dist_add_one_of_adj r₂ hwy
    rw [SimpleGraph.dist_comm (u := r₁) (v := w), SimpleGraph.dist_comm (u := r₁) (v := y)] at h1
    rw [SimpleGraph.dist_comm (u := r₂) (v := w), SimpleGraph.dist_comm (u := r₂) (v := y)] at h2
    have hle := hdist y
    have hdiffy := hT.dist_eq_dist_add_one_of_adj y hr12
    by_cases hyW2 : T.dist y r₁ = 3 ∧ T.dist y r₂ = 2
    · exact False.elim (hno_W1W2 w hw y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyW2⟩) hwy)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega, by omega⟩
  have hW₂_nb_V2 : ∀ w ∈ W₂, ∀ y, T.Adj w y → y ∈ V₂ := by
    intro w hw y hwy
    have hdw := (Finset.mem_filter.mp hw).2
    have h1 := hT.dist_eq_dist_add_one_of_adj r₁ hwy
    have h2 := hT.dist_eq_dist_add_one_of_adj r₂ hwy
    rw [SimpleGraph.dist_comm (u := r₁) (v := w), SimpleGraph.dist_comm (u := r₁) (v := y)] at h1
    rw [SimpleGraph.dist_comm (u := r₂) (v := w), SimpleGraph.dist_comm (u := r₂) (v := y)] at h2
    have hle := hdist y
    have hdiffy := hT.dist_eq_dist_add_one_of_adj y hr12
    by_cases hyW1 : T.dist y r₁ = 2 ∧ T.dist y r₂ = 3
    · exact False.elim (hno_W1W2 y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyW1⟩) w hw hwy.symm)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega, by omega⟩
  have hW₁_uniq : ∀ w ∈ W₁, ∀ y₁ y₂, T.Adj w y₁ → T.Adj w y₂ → y₁ = y₂ := by
    intro w hw y₁ y₂ h1 h2
    by_contra hne
    have hy1 : y₁ ∈ V₁ := hW₁_nb_V1 w hw y₁ h1
    have hy2 : y₂ ∈ V₁ := hW₁_nb_V1 w hw y₂ h2
    have hdw := (Finset.mem_filter.mp hw).2
    have hdy1 := (Finset.mem_filter.mp hy1).2
    have hdy2 := (Finset.mem_filter.mp hy2).2
    have hr1y1 : r₁ ≠ y₁ := fun h => by rw [← h, SimpleGraph.dist_self] at hdy1; omega
    have hr1y2 : r₁ ≠ y₂ := fun h => by rw [← h, SimpleGraph.dist_self] at hdy2; omega
    have hr1w : r₁ ≠ w := fun h => by rw [← h, SimpleGraph.dist_self] at hdw; omega
    exact no_four_cycle hT hr1y1 hr1w hr1y2 (T.ne_of_adj h1).symm hne (T.ne_of_adj h2)
      (hV₁_adj y₁ hy1) h1.symm h2 (hV₁_adj y₂ hy2).symm
  have hW₂_uniq : ∀ w ∈ W₂, ∀ y₁ y₂, T.Adj w y₁ → T.Adj w y₂ → y₁ = y₂ := by
    intro w hw y₁ y₂ h1 h2
    by_contra hne
    have hy1 : y₁ ∈ V₂ := hW₂_nb_V2 w hw y₁ h1
    have hy2 : y₂ ∈ V₂ := hW₂_nb_V2 w hw y₂ h2
    have hdw := (Finset.mem_filter.mp hw).2
    have hdy1 := (Finset.mem_filter.mp hy1).2
    have hdy2 := (Finset.mem_filter.mp hy2).2
    have hr2y1 : r₂ ≠ y₁ := fun h => by rw [← h, SimpleGraph.dist_self] at hdy1; omega
    have hr2y2 : r₂ ≠ y₂ := fun h => by rw [← h, SimpleGraph.dist_self] at hdy2; omega
    have hr2w : r₂ ≠ w := fun h => by rw [← h, SimpleGraph.dist_self] at hdw; omega
    exact no_four_cycle hT hr2y1 hr2w hr2y2 (T.ne_of_adj h1).symm hne (T.ne_of_adj h2)
      (hV₂_adj y₁ hy1) h1.symm h2 (hV₂_adj y₂ hy2).symm
  have hW₁_ex : ∀ w ∈ W₁, ∃ v ∈ V₁', T.Adj v w := by
    intro w hw
    have hdw := (Finset.mem_filter.mp hw).2
    obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist r₁ w
    rw [SimpleGraph.dist_comm] at hp_len
    have hp2 : p.length = 2 := hp_len.trans hdw.1
    let v := p.getVert 1
    have hvw : T.Adj v w := by
      have h := p.adj_getVert_succ (i := 1) (by omega)
      have h2 : p.getVert 2 = w := by rw [← hp2]; exact p.getVert_length
      rwa [h2] at h
    have hvV1 : v ∈ V₁ := hW₁_nb_V1 w hw v hvw.symm
    exact ⟨v, Finset.mem_filter.mpr ⟨hvV1, w, hw, hvw⟩, hvw⟩
  have hW₂_ex : ∀ w ∈ W₂, ∃ v ∈ V₂', T.Adj v w := by
    intro w hw
    have hdw := (Finset.mem_filter.mp hw).2
    obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist r₂ w
    rw [SimpleGraph.dist_comm] at hp_len
    have hp2 : p.length = 2 := hp_len.trans hdw.2
    let v := p.getVert 1
    have hvw : T.Adj v w := by
      have h := p.adj_getVert_succ (i := 1) (by omega)
      have h2 : p.getVert 2 = w := by rw [← hp2]; exact p.getVert_length
      rwa [h2] at h
    have hvV2 : v ∈ V₂ := hW₂_nb_V2 w hw v hvw.symm
    exact ⟨v, Finset.mem_filter.mpr ⟨hvV2, w, hw, hvw⟩, hvw⟩
  have hW₁_nb : ∀ w ∈ W₁, ∀ y, T.Adj w y → y ∈ V₁' := fun w hw y hwy =>
    Finset.mem_filter.mpr ⟨hW₁_nb_V1 w hw y hwy, w, hw, hwy.symm⟩
  have hW₂_nb : ∀ w ∈ W₂, ∀ y, T.Adj w y → y ∈ V₂' := fun w hw y hwy =>
    Finset.mem_filter.mpr ⟨hW₂_nb_V2 w hw y hwy, w, hw, hwy.symm⟩
  have hV₁_leaf : ∀ v ∈ V₁, v ∉ V₁' → ∀ y, T.Adj v y → y = r₁ := by
    intro v hv hv' y hvy
    rcases hcover y with rfl | rfl | hyV1 | hyV2 | hyW1 | hyW2
    · rfl
    · have hdv := (Finset.mem_filter.mp hv).2
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hvy
      omega
    · have hdv := (Finset.mem_filter.mp hv).2
      have hdy := (Finset.mem_filter.mp hyV1).2
      have hne := hT.dist_ne_of_adj r₁ hvy
      rw [SimpleGraph.dist_comm (u := r₁) (v := v), SimpleGraph.dist_comm (u := r₁) (v := y)] at hne
      omega
    · exact False.elim (hno_V1V2 v hv y hyV2 hvy)
    · exact False.elim (hv' (Finset.mem_filter.mpr ⟨hv, y, hyW1, hvy⟩))
    · have hdv := (Finset.mem_filter.mp hv).2
      have hdy := (Finset.mem_filter.mp hyW2).2
      have h1 := hT.dist_eq_dist_add_one_of_adj r₁ hvy
      rw [SimpleGraph.dist_comm (u := r₁) (v := v), SimpleGraph.dist_comm (u := r₁) (v := y)] at h1
      omega
  have hV₂_leaf : ∀ v ∈ V₂, v ∉ V₂' → ∀ y, T.Adj v y → y = r₂ := by
    intro v hv hv' y hvy
    rcases hcover y with rfl | rfl | hyV1 | hyV2 | hyW1 | hyW2
    · have hdv := (Finset.mem_filter.mp hv).2
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hvy
      omega
    · rfl
    · exact False.elim (hno_V1V2 y hyV1 v hv hvy.symm)
    · have hdv := (Finset.mem_filter.mp hv).2
      have hdy := (Finset.mem_filter.mp hyV2).2
      have hne := hT.dist_ne_of_adj r₂ hvy
      rw [SimpleGraph.dist_comm (u := r₂) (v := v), SimpleGraph.dist_comm (u := r₂) (v := y)] at hne
      omega
    · have hdv := (Finset.mem_filter.mp hv).2
      have hdy := (Finset.mem_filter.mp hyW1).2
      have h2 := hT.dist_eq_dist_add_one_of_adj r₂ hvy
      rw [SimpleGraph.dist_comm (u := r₂) (v := v), SimpleGraph.dist_comm (u := r₂) (v := y)] at h2
      omega
    · exact False.elim (hv' (Finset.mem_filter.mpr ⟨hv, y, hyW2, hvy⟩))
  -- Cardinality sum via pairwise disjoint union = univ
  have hdisj_all :
      (({r₁, r₂} : Finset (Fin (k + 1))) ∪ (V₁ ∪ V₂ ∪ W₁ ∪ W₂)) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    rcases hcover x with h | h | h | h | h | h <;> tauto
  have hcard_sum : V₁.card + V₂.card + W₁.card + W₂.card = k - 1 := by
    have hd_rV : Disjoint ({r₁, r₂} : Finset (Fin (k + 1))) (V₁ ∪ V₂ ∪ W₁ ∪ W₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, V₁, V₂, W₁, W₂] at hx2
      rcases hx1 with rfl | rfl <;>
        rcases hx2 with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
        simp only [SimpleGraph.dist_self] at h1 h2 <;> omega
    have hd_12 : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    have hd_12W1 : Disjoint (V₁ ∪ V₂) W₁ := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have b := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h <;>
        (have a := (Finset.mem_filter.mp h).2; omega)
    have hd_12W1W2 : Disjoint (V₁ ∪ V₂ ∪ W₁) W₂ := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have b := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h12 | hW1
      · rcases Finset.mem_union.mp h12 with h | h <;>
          (have a := (Finset.mem_filter.mp h).2; omega)
      · have a := (Finset.mem_filter.mp hW1).2; omega
    have htot : (({r₁, r₂} : Finset (Fin (k + 1))) ∪ (V₁ ∪ V₂ ∪ W₁ ∪ W₂)).card = k + 1 := by
      rw [hdisj_all, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hd_rV, Finset.card_pair hr12_ne,
      Finset.card_union_of_disjoint hd_12W1W2, Finset.card_union_of_disjoint hd_12W1,
      Finset.card_union_of_disjoint hd_12] at htot
    omega
  have hV₁'_le : V₁'.card ≤ W₁.card := by
    have h := card_subset_add_children_le (T := T) (V' := V₁') (W := W₁) (S_L := V₁') (S_C := ∅)
      Finset.Subset.rfl (Finset.disjoint_empty_right _)
      (fun v hv => (Finset.mem_filter.mp hv).2) hW₁_uniq
    omega
  have hV₂'_le : V₂'.card ≤ W₂.card := by
    have h := card_subset_add_children_le (T := T) (V' := V₂') (W := W₂) (S_L := V₂') (S_C := ∅)
      Finset.Subset.rfl (Finset.disjoint_empty_right _)
      (fun v hv => (Finset.mem_filter.mp hv).2) hW₂_uniq
    omega
  exact
    { r₁ := r₁, r₂ := r₂, V₁ := V₁, V₂ := V₂, W₁ := W₁, W₂ := W₂, V₁' := V₁', V₂' := V₂'
      hr12 := hr12
      hV₁_sub := Finset.filter_subset _ V₁
      hV₂_sub := Finset.filter_subset _ V₂
      hdist_V₁ := fun x hx => (Finset.mem_filter.mp hx).2
      hdist_V₂ := fun x hx => (Finset.mem_filter.mp hx).2
      hdist_W₁ := fun x hx => (Finset.mem_filter.mp hx).2
      hdist_W₂ := fun x hx => (Finset.mem_filter.mp hx).2
      hcover := hcover
      hV₁_adj := hV₁_adj
      hV₂_adj := hV₂_adj
      hno_V1V2 := hno_V1V2
      hW₁_ex := hW₁_ex
      hW₂_ex := hW₂_ex
      hW₁_nb := hW₁_nb
      hW₂_nb := hW₂_nb
      hW₁_uniq := hW₁_uniq
      hW₂_uniq := hW₂_uniq
      hV₁'_ex := fun v hv => (Finset.mem_filter.mp hv).2
      hV₂'_ex := fun v hv => (Finset.mem_filter.mp hv).2
      hV₁_leaf := hV₁_leaf
      hV₂_leaf := hV₂_leaf
      hcard_sum := hcard_sum
      hV₁'_le := hV₁'_le
      hV₂'_le := hV₂'_le }

/-- Helper for Piguet-Stein Step 2: if `B` is independent, `v ∈ L` has `4 * deg_B(v) ≥ k`,
`4 * |V₁'| < k`, and `2 * |V₂'| < k`, then `T` embeds in `G`. -/
lemma ps_step2_embed {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {T : SimpleGraph (Fin (k + 1))} (hT : T.IsTree) (D : TreeDiam5Decomp T)
    {L B : Finset (Fin n)}
    (hL_deg : ∀ x ∈ L, k ≤ G.degree x)
    (hB_sub : B ⊆ L) (hB_degL : ∀ b ∈ B, k ≤ 2 * degIn G L b)
    (hB_indep : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ G.Adj b₁ b₂)
    {v : Fin n} (hvL : v ∈ L) (hv_degB : k ≤ 4 * degIn G B v)
    (hV1'_lt : 4 * D.V₁'.card < k) (hV2'_lt : 2 * D.V₂'.card < k) :
    Nonempty (T.Copy G) := by
  classical
  let φ₀ : PartEmb T G {D.r₁} :=
    { toFun := fun _ => v
      injOn := fun a ha b hb _ =>
        (Finset.mem_singleton.mp (Finset.mem_coe.mp ha)).trans
          (Finset.mem_singleton.mp (Finset.mem_coe.mp hb)).symm
      mapAdj := fun a ha b hb hab => False.elim
        (T.ne_of_adj hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)) }
  let W_a : Finset (Fin (k + 1)) := insert D.r₂ D.V₁'
  have hr2_notV1' : D.r₂ ∉ D.V₁' := fun h => by
    have hd := D.hdist_V₁ D.r₂ (D.hV₁_sub h)
    rw [SimpleGraph.dist_self] at hd; omega
  have hr1_notWa : D.r₁ ∉ W_a := by
    simp only [W_a, Finset.mem_insert, not_or]
    refine ⟨T.ne_of_adj D.hr12, fun h => ?_⟩
    have hd := D.hdist_V₁ D.r₁ (D.hV₁_sub h)
    rw [SimpleGraph.dist_self] at hd; omega
  have hdisj_a : Disjoint W_a {D.r₁} := Finset.disjoint_singleton_right.mpr hr1_notWa
  have hindep_a : ∀ x ∈ W_a, ∀ y ∈ W_a, ¬ T.Adj x y := by
    intro x hx y hy hxy
    have hdx : T.dist x D.r₁ = 1 := by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact SimpleGraph.dist_eq_one_iff_adj.mpr D.hr12.symm
      · exact (D.hdist_V₁ x (D.hV₁_sub hx')).1
    have hdy : T.dist y D.r₁ = 1 := by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact SimpleGraph.dist_eq_one_iff_adj.mpr D.hr12.symm
      · exact (D.hdist_V₁ y (D.hV₁_sub hy')).1
    have hne := hT.dist_ne_of_adj D.r₁ hxy
    rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne
    omega
  have hcap_a : ∀ w ∈ W_a,
      W_a.card ≤ ((G.neighborFinset (φ₀.toFun D.r₁) ∩ B) \
        (({D.r₁} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
    intro w _
    have hWa_card : W_a.card = D.V₁'.card + 1 := Finset.card_insert_of_notMem hr2_notV1'
    have h1 : φ₀.toFun D.r₁ = v := rfl
    have hnot : v ∉ G.neighborFinset v ∩ B := fun hm =>
      G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp hm).1)
    have hsdiff : (G.neighborFinset v ∩ B) \ {v} = G.neighborFinset v ∩ B :=
      (Finset.sdiff_singleton_eq_erase v _).trans (Finset.erase_eq_of_notMem hnot)
    have himg : ({D.r₁} : Finset (Fin (k + 1))).image φ₀.toFun = {v} := by simp [φ₀]
    rw [h1, himg, hsdiff]
    change W_a.card ≤ degIn G B v
    omega
  obtain ⟨φ₁, hφ₁_r1, hφ₁_B⟩ := φ₀.extendIndep W_a (fun _ => D.r₁) B hdisj_a hindep_a
    (fun _ _ => Finset.mem_singleton_self D.r₁)
    (fun _ _ u hu _ => Finset.mem_singleton.mp hu) hcap_a
  let U₁ : Finset (Fin (k + 1)) := {D.r₁} ∪ W_a
  have hu_memB : φ₁.toFun D.r₂ ∈ B := hφ₁_B D.r₂ (Finset.mem_insert_self D.r₂ D.V₁')
  have hdisj_b : Disjoint D.V₂' U₁ := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    have hdx := D.hdist_V₂ x (D.hV₂_sub hx)
    simp only [U₁, W_a, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hxU
    rcases hxU with rfl | rfl | hxV1
    · rw [SimpleGraph.dist_self] at hdx; omega
    · rw [SimpleGraph.dist_self] at hdx; omega
    · have := D.hdist_V₁ x (D.hV₁_sub hxV1); omega
  have hindep_b : ∀ x ∈ D.V₂', ∀ y ∈ D.V₂', ¬ T.Adj x y := by
    intro x hx y hy hxy
    have hdx := (D.hdist_V₂ x (D.hV₂_sub hx)).2
    have hdy := (D.hdist_V₂ y (D.hV₂_sub hy)).2
    have hne := hT.dist_ne_of_adj D.r₂ hxy
    rw [SimpleGraph.dist_comm (u := D.r₂) (v := x), SimpleGraph.dist_comm (u := D.r₂) (v := y)] at hne
    omega
  have hp_uniq_b : ∀ w ∈ D.V₂', ∀ x ∈ U₁, T.Adj w x → x = D.r₂ := by
    intro w hw x hx hwx
    have hdw := D.hdist_V₂ w (D.hV₂_sub hw)
    simp only [U₁, W_a, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxV1
    · have := SimpleGraph.dist_eq_one_iff_adj.mpr hwx; omega
    · rfl
    · exact False.elim (D.hno_V1V2 x (D.hV₁_sub hxV1) w (D.hV₂_sub hw) hwx.symm)
  have hcap_b : ∀ w ∈ D.V₂',
      D.V₂'.card ≤ ((G.neighborFinset (φ₁.toFun D.r₂) ∩ L) \ (U₁.image φ₁.toFun)).card := by
    intro w _
    have hinter_sub : (U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun D.r₂) ∩ L) ⊆ {v} := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzU, hzNL⟩
      rcases Finset.mem_image.mp hzU with ⟨x, hxU, rfl⟩
      have hadj : G.Adj (φ₁.toFun D.r₂) (φ₁.toFun x) :=
        (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hzNL).1
      rcases Finset.mem_union.mp hxU with hxr1 | hxWa
      · have hx1 : x = D.r₁ := Finset.mem_singleton.mp hxr1
        rw [hx1, hφ₁_r1 D.r₁ (Finset.mem_singleton_self D.r₁)]
        exact Finset.mem_singleton_self v
      · exact False.elim (hB_indep (φ₁.toFun D.r₂) hu_memB (φ₁.toFun x) (hφ₁_B x hxWa) hadj)
    have hinter_le : ((U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun D.r₂) ∩ L)).card ≤ 1 :=
      (Finset.card_le_card hinter_sub).trans (by simp)
    have hdeg : k ≤ 2 * degIn G L (φ₁.toFun D.r₂) := hB_degL _ hu_memB
    rw [Finset.card_sdiff]
    change D.V₂'.card ≤ degIn G L (φ₁.toFun D.r₂) - _
    omega
  obtain ⟨φ₂, hφ₂_U1, hφ₂_L⟩ := φ₁.extendIndep D.V₂' (fun _ => D.r₂) L hdisj_b hindep_b
    (fun _ _ => Finset.mem_union_right _ (Finset.mem_insert_self D.r₂ D.V₁')) hp_uniq_b hcap_b
  let U₂ := U₁ ∪ D.V₂'
  have hU₂_L : ∀ x ∈ U₂, φ₂.toFun x ∈ L := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxU1 | hxV2'
    · rw [hφ₂_U1 x hxU1]
      rcases Finset.mem_union.mp hxU1 with hxr1 | hxWa
      · rw [Finset.mem_singleton.mp hxr1, hφ₁_r1 D.r₁ (Finset.mem_singleton_self D.r₁)]
        exact hvL
      · exact hB_sub (hφ₁_B x hxWa)
    · exact hφ₂_L x hxV2'
  let parent : Fin (k + 1) → Fin (k + 1) := fun x =>
    if hx : x ∈ D.W₁ then (D.hW₁_ex x hx).choose
    else if hx2 : x ∈ D.W₂ then (D.hW₂_ex x hx2).choose
    else if x ∈ D.V₁ then D.r₁ else D.r₂
  refine φ₂.extendLeaves parent ?_ ?_ ?_
  · intro x hx
    by_cases hxW1 : x ∈ D.W₁
    · simp only [parent, dif_pos hxW1]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (D.hW₁_ex x hxW1).choose_spec.1))
    · by_cases hxW2 : x ∈ D.W₂
      · simp only [parent, dif_neg hxW1, dif_pos hxW2]
        exact Finset.mem_union_right _ (D.hW₂_ex x hxW2).choose_spec.1
      · by_cases hxV1 : x ∈ D.V₁
        · simp only [parent, dif_neg hxW1, dif_neg hxW2, if_pos hxV1]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self D.r₁))
        · simp only [parent, dif_neg hxW1, dif_neg hxW2, if_neg hxV1]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self D.r₂ D.V₁'))
  · intro x hx y hxy
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))))
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))
    · have hxnotV1' : x ∉ D.V₁' := fun h =>
        hx (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem h)))
      have hxnotW1 : x ∉ D.W₁ := fun h => by
        have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
      have hxnotW2 : x ∉ D.W₂ := fun h => by
        have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
      simp only [parent, dif_neg hxnotW1, dif_neg hxnotW2, if_pos hxV1]
      exact D.hV₁_leaf x hxV1 hxnotV1' y hxy
    · have hxnotV2' : x ∉ D.V₂' := fun h => hx (Finset.mem_union_right _ h)
      have hxnotW1 : x ∉ D.W₁ := fun h => by
        have := D.hdist_V₂ x hxV2; have := D.hdist_W₁ x h; omega
      have hxnotW2 : x ∉ D.W₂ := fun h => by
        have := D.hdist_V₂ x hxV2; have := D.hdist_W₂ x h; omega
      have hxnotV1 : x ∉ D.V₁ := fun h => by
        have := D.hdist_V₂ x hxV2; have := D.hdist_V₁ x h; omega
      simp only [parent, dif_neg hxnotW1, dif_neg hxnotW2, if_neg hxnotV1]
      exact D.hV₂_leaf x hxV2 hxnotV2' y hxy
    · simp only [parent, dif_pos hxW1]
      exact D.hW₁_uniq x hxW1 y _ hxy (D.hW₁_ex x hxW1).choose_spec.2.symm
    · have hxnotW1 : x ∉ D.W₁ := fun h => by
        have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
      simp only [parent, dif_neg hxnotW1, dif_pos hxW2]
      exact D.hW₂_uniq x hxW2 y _ hxy (D.hW₂_ex x hxW2).choose_spec.2.symm
  · intro x hx
    apply hL_deg
    apply hU₂_L
    by_cases hxW1 : x ∈ D.W₁
    · simp only [parent, dif_pos hxW1]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (D.hW₁_ex x hxW1).choose_spec.1))
    · by_cases hxW2 : x ∈ D.W₂
      · simp only [parent, dif_neg hxW1, dif_pos hxW2]
        exact Finset.mem_union_right _ (D.hW₂_ex x hxW2).choose_spec.1
      · by_cases hxV1 : x ∈ D.V₁
        · simp only [parent, dif_neg hxW1, dif_neg hxW2, if_pos hxV1]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self D.r₁))
        · simp only [parent, dif_neg hxW1, dif_neg hxW2, if_neg hxV1]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self D.r₂ D.V₁'))

/-- Shared embedding routine for Piguet-Stein Steps 3 and 5:
given `r₁ ↦ u ∈ L`, `r₂ ↦ v ∈ B ∪ C` adjacent in `G` with `|V₁'| + 1 ≤ deg_{C ∪ L}(u)` and
(when `v ∈ B`) `e(B, C) = 0`, embeds `T` into `G`. -/
lemma ps_step35_embed {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {T : SimpleGraph (Fin (k + 1))} (hT : T.IsTree) (D : TreeDiam5Decomp T)
    {L C : Finset (Fin n)}
    (hLC_disj : Disjoint L C)
    (hL_deg : ∀ x ∈ L, k ≤ G.degree x)
    (hC_degL : ∀ c ∈ C, k ≤ 2 * degIn G L c)
    {u v : Fin n} (huL : u ∈ L) (huv : G.Adj u v)
    (hv_degL : k ≤ 2 * degIn G L v)
    (hv_not_adj_C : ∀ c ∈ C, ¬ G.Adj c v)
    (hu_cap : D.V₁'.card + 1 ≤ degIn G (C ∪ L) u)
    (hW1V2 : 2 * (D.W₁.card + D.V₂.card) < k) :
    Nonempty (T.Copy G) := by
  classical
  let φ₀ : PartEmb T G {D.r₁, D.r₂} := partEmbEdge D.hr12 huv
  have hφ₀_r1 : φ₀.toFun D.r₁ = u := by simp [φ₀, partEmbEdge]
  have hφ₀_r2 : φ₀.toFun D.r₂ = v := by simp [φ₀, partEmbEdge, (T.ne_of_adj D.hr12).symm]
  have hdisj1 : Disjoint D.V₁' {D.r₁, D.r₂} := by
    rw [Finset.disjoint_left]
    intro x hx hxr
    have hdx := D.hdist_V₁ x (D.hV₁_sub hx)
    rcases Finset.mem_insert.mp hxr with rfl | hxr2
    · rw [SimpleGraph.dist_self] at hdx; omega
    · rw [Finset.mem_singleton.mp hxr2, SimpleGraph.dist_self] at hdx; omega
  have hindep1 : ∀ x ∈ D.V₁', ∀ y ∈ D.V₁', ¬ T.Adj x y := by
    intro x hx y hy hxy
    have hdx := (D.hdist_V₁ x (D.hV₁_sub hx)).1
    have hdy := (D.hdist_V₁ y (D.hV₁_sub hy)).1
    have hne := hT.dist_ne_of_adj D.r₁ hxy
    rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne
    omega
  have hp_uniq1 : ∀ w ∈ D.V₁', ∀ x ∈ ({D.r₁, D.r₂} : Finset (Fin (k + 1))), T.Adj w x → x = D.r₁ := by
    intro w hw x hx hwx
    rcases Finset.mem_insert.mp hx with rfl | hxr2
    · rfl
    · rw [Finset.mem_singleton.mp hxr2] at hwx
      have hdw := D.hdist_V₁ w (D.hV₁_sub hw)
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hwx
      omega
  have hcap1 : ∀ w ∈ D.V₁',
      D.V₁'.card ≤ ((G.neighborFinset (φ₀.toFun D.r₁) ∩ (C ∪ L)) \
        (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
    intro w _
    rw [hφ₀_r1]
    have himg : ({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun = {u, v} := by
      ext z; simp [hφ₀_r1, hφ₀_r2]
    have hsub : {u, v} ∩ (G.neighborFinset u ∩ (C ∪ L)) ⊆ {v} := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzuv, hzN⟩
      rcases Finset.mem_insert.mp hzuv with hzu | hzv
      · rw [hzu] at hzN
        exact False.elim (G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_inter.mp hzN).1))
      · exact hzv
    have hinter_le : (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun ∩
        (G.neighborFinset u ∩ (C ∪ L))).card ≤ 1 := by
      rw [himg]
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [Finset.card_sdiff]
    change D.V₁'.card ≤ degIn G (C ∪ L) u - _
    omega
  obtain ⟨φ₁, hφ₁_0, hφ₁_CL⟩ := φ₀.extendIndep D.V₁' (fun _ => D.r₁) (C ∪ L) hdisj1 hindep1
    (fun _ _ => Finset.mem_insert_self D.r₁ {D.r₂}) hp_uniq1 hcap1
  let U₁ : Finset (Fin (k + 1)) := {D.r₁, D.r₂} ∪ D.V₁'
  have hφ₁_r1 : φ₁.toFun D.r₁ = u := by
    rw [hφ₁_0 D.r₁ (Finset.mem_insert_self _ _), hφ₀_r1]
  have hφ₁_r2 : φ₁.toFun D.r₂ = v := by
    rw [hφ₁_0 D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hφ₀_r2]
  let V₁C : Finset (Fin (k + 1)) := D.V₁'.filter fun x => φ₁.toFun x ∈ C
  let V₁L : Finset (Fin (k + 1)) := D.V₁'.filter fun x => φ₁.toFun x ∈ L
  let W₁C : Finset (Fin (k + 1)) := D.W₁.filter fun w => ∃ x ∈ V₁C, T.Adj x w
  have hV1_disj : Disjoint V₁L V₁C := by
    rw [Finset.disjoint_left]
    intro x hxL hxC
    exact Finset.disjoint_left.mp hLC_disj (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxC).2
  have hV1L_W1C_le : V₁L.card + W₁C.card ≤ D.W₁.card :=
    card_subset_add_children_le (T := T) (V' := D.V₁') (W := D.W₁) (S_L := V₁L) (S_C := V₁C)
      (Finset.filter_subset _ _) hV1_disj D.hV₁'_ex D.hW₁_uniq
  let W₂_emb : Finset (Fin (k + 1)) := W₁C ∪ D.V₂
  have hW1C_V2_disj : Disjoint W₁C D.V₂ := by
    rw [Finset.disjoint_left]
    intro x hxW hxV2
    have := D.hdist_W₁ x (Finset.mem_filter.mp hxW).1
    have := D.hdist_V₂ x hxV2
    omega
  have hdisj2 : Disjoint W₂_emb U₁ := by
    rw [Finset.disjoint_left]
    intro x hxW hxU
    simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
    rcases Finset.mem_union.mp hxW with hx1 | hx2
    · have hdx := D.hdist_W₁ x (Finset.mem_filter.mp hx1).1
      rcases hxU with (rfl | rfl) | hxV1
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [SimpleGraph.dist_self] at hdx; omega
      · have := D.hdist_V₁ x (D.hV₁_sub hxV1); omega
    · have hdx := D.hdist_V₂ x hx2
      rcases hxU with (rfl | rfl) | hxV1
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [SimpleGraph.dist_self] at hdx; omega
      · have := D.hdist_V₁ x (D.hV₁_sub hxV1); omega
  have hindep2 : ∀ x ∈ W₂_emb, ∀ y ∈ W₂_emb, ¬ T.Adj x y := by
    intro x hx y hy hxy
    have hdx : T.dist x D.r₁ = 2 := by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact (D.hdist_W₁ x (Finset.mem_filter.mp hx1).1).1
      · exact (D.hdist_V₂ x hx2).1
    have hdy : T.dist y D.r₁ = 2 := by
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact (D.hdist_W₁ y (Finset.mem_filter.mp hy1).1).1
      · exact (D.hdist_V₂ y hy2).1
    have hne := hT.dist_ne_of_adj D.r₁ hxy
    rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne
    omega
  let p2 : Fin (k + 1) → Fin (k + 1) := fun w =>
    if hw : w ∈ W₁C then (D.hW₁_ex w (Finset.mem_filter.mp hw).1).choose else D.r₂
  have hp2_mem : ∀ w ∈ W₂_emb, p2 w ∈ U₁ := by
    intro w hw
    by_cases hw1 : w ∈ W₁C
    · simp only [p2, dif_pos hw1]
      exact Finset.mem_union_right _ (D.hW₁_ex w (Finset.mem_filter.mp hw1).1).choose_spec.1
    · simp only [p2, dif_neg hw1]
      exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self D.r₂))
  have hp2_uniq : ∀ w ∈ W₂_emb, ∀ x ∈ U₁, T.Adj w x → x = p2 w := by
    intro w hw x hx hwx
    by_cases hw1 : w ∈ W₁C
    · simp only [p2, dif_pos hw1]
      have hwW1 : w ∈ D.W₁ := (Finset.mem_filter.mp hw1).1
      exact D.hW₁_uniq w hwW1 x _ hwx (D.hW₁_ex w hwW1).choose_spec.2.symm
    · simp only [p2, dif_neg hw1]
      have hwV2 : w ∈ D.V₂ := (Finset.mem_union.mp hw).resolve_left hw1
      have hdw := D.hdist_V₂ w hwV2
      simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | hxV1
      · have := SimpleGraph.dist_eq_one_iff_adj.mpr hwx; omega
      · rfl
      · exact False.elim (D.hno_V1V2 x (D.hV₁_sub hxV1) w hwV2 hwx.symm)
  have hcap2 : ∀ w ∈ W₂_emb,
      W₂_emb.card ≤ ((G.neighborFinset (φ₁.toFun (p2 w)) ∩ L) \ (U₁.image φ₁.toFun)).card := by
    intro w hw
    have hW2_card : W₂_emb.card = W₁C.card + D.V₂.card :=
      Finset.card_union_of_disjoint hW1C_V2_disj
    -- Both cases: v is NOT in G.neighborFinset (φ₁ (p2 w)) ∩ L, and V₁C maps into C (disjoint from L)!
    have hnotv : v ∉ G.neighborFinset (φ₁.toFun (p2 w)) ∩ L := by
      intro hmem
      have hadj : G.Adj (φ₁.toFun (p2 w)) v :=
        (G.mem_neighborFinset _ v).mp (Finset.mem_inter.mp hmem).1
      by_cases hw1 : w ∈ W₁C
      · simp only [p2, dif_pos hw1] at hadj
        have hwW1 : w ∈ D.W₁ := (Finset.mem_filter.mp hw1).1
        rcases (Finset.mem_filter.mp hw1).2 with ⟨x₀, hx₀C, hx₀w⟩
        have heq : (D.hW₁_ex w hwW1).choose = x₀ :=
          D.hW₁_uniq w hwW1 _ x₀ (D.hW₁_ex w hwW1).choose_spec.2.symm hx₀w.symm
        rw [heq] at hadj
        exact hv_not_adj_C (φ₁.toFun x₀) (Finset.mem_filter.mp hx₀C).2 hadj
      · simp only [p2, dif_neg hw1, hφ₁_r2] at hadj
        exact G.loopless.irrefl v hadj
    have hinter_sub :
        (U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun (p2 w)) ∩ L) ⊆
          insert u (V₁L.image φ₁.toFun) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzU, hzNL⟩
      have hzL : z ∈ L := (Finset.mem_inter.mp hzNL).2
      rcases Finset.mem_image.mp hzU with ⟨x, hxU, rfl⟩
      simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
      rcases hxU with (rfl | rfl) | hxV1'
      · rw [hφ₁_r1]; exact Finset.mem_insert_self u _
      · rw [hφ₁_r2] at hzNL; exact False.elim (hnotv hzNL)
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem φ₁.toFun (Finset.mem_filter.mpr ⟨hxV1', hzL⟩))
    have hinter_le :
        ((U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun (p2 w)) ∩ L)).card ≤ 1 + V₁L.card := by
      have h1 := Finset.card_le_card hinter_sub
      have h2 : (insert u (V₁L.image φ₁.toFun)).card ≤ (V₁L.image φ₁.toFun).card + 1 :=
        Finset.card_insert_le _ _
      have h3 : (V₁L.image φ₁.toFun).card ≤ V₁L.card := Finset.card_image_le
      omega
    have hdeg_p2 : k ≤ 2 * degIn G L (φ₁.toFun (p2 w)) := by
      by_cases hw1 : w ∈ W₁C
      · simp only [p2, dif_pos hw1]
        have hwW1 : w ∈ D.W₁ := (Finset.mem_filter.mp hw1).1
        rcases (Finset.mem_filter.mp hw1).2 with ⟨x₀, hx₀C, hx₀w⟩
        have heq : (D.hW₁_ex w hwW1).choose = x₀ :=
          D.hW₁_uniq w hwW1 _ x₀ (D.hW₁_ex w hwW1).choose_spec.2.symm hx₀w.symm
        rw [heq]
        exact hC_degL _ (Finset.mem_filter.mp hx₀C).2
      · simp only [p2, dif_neg hw1, hφ₁_r2]
        exact hv_degL
    rw [Finset.card_sdiff]
    change W₂_emb.card ≤ degIn G L (φ₁.toFun (p2 w)) - _
    omega
  obtain ⟨φ₂, hφ₂_U1, hφ₂_L⟩ := φ₁.extendIndep W₂_emb p2 L hdisj2 hindep2 hp2_mem hp2_uniq hcap2
  let U₂ := U₁ ∪ W₂_emb
  let leafPar : Fin (k + 1) → Fin (k + 1) := fun x =>
    if hx1 : x ∈ D.W₁ then (D.hW₁_ex x hx1).choose
    else if hx2 : x ∈ D.W₂ then (D.hW₂_ex x hx2).choose
    else D.r₁
  refine φ₂.extendLeaves leafPar ?_ ?_ ?_
  · intro x hx
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    · have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
      have hnotW2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_neg hnotW2]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    · exact False.elim (hx (Finset.mem_union_right _ (Finset.mem_union_right _ hxV2)))
    · simp only [leafPar, dif_pos hxW1]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (D.hW₁_ex x hxW1).choose_spec.1)
    · have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_pos hxW2]
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1))
  · intro x hx y hxy
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    · have hxnotV1' : x ∉ D.V₁' := fun h => hx (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
      have hnotW2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_neg hnotW2]
      exact D.hV₁_leaf x hxV1 hxnotV1' y hxy
    · exact False.elim (hx (Finset.mem_union_right _ (Finset.mem_union_right _ hxV2)))
    · simp only [leafPar, dif_pos hxW1]
      exact D.hW₁_uniq x hxW1 y _ hxy (D.hW₁_ex x hxW1).choose_spec.2.symm
    · have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_pos hxW2]
      exact D.hW₂_uniq x hxW2 y _ hxy (D.hW₂_ex x hxW2).choose_spec.2.symm
  · intro x hx
    apply hL_deg
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
    · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    · have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
      have hnotW2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_neg hnotW2]
      rw [hφ₂_U1 D.r₁ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)), hφ₁_r1]
      exact huL
    · exact False.elim (hx (Finset.mem_union_right _ (Finset.mem_union_right _ hxV2)))
    · simp only [leafPar, dif_pos hxW1]
      let p := (D.hW₁_ex x hxW1).choose
      have hp_spec := (D.hW₁_ex x hxW1).choose_spec
      rw [hφ₂_U1 p (Finset.mem_union_right _ hp_spec.1)]
      have hCL := hφ₁_CL p hp_spec.1
      rcases Finset.mem_union.mp hCL with hpC | hpL
      · exact False.elim (hx (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hxW1, p, Finset.mem_filter.mpr ⟨hp_spec.1, hpC⟩, hp_spec.2⟩))))
      · exact hpL
    · have hnotW1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
      simp only [leafPar, dif_neg hnotW1, dif_pos hxW2]
      exact hφ₂_L _ (Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1))

set_option maxHeartbeats 800000 in
/-- Core of Piguet-Stein (2008) Theorem 2 when `S` is nonempty and independent, and
`2 * (|V₂| + |W₁|) < k`. -/
lemma lks_diam5_core {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n))
    (hL_eq : L = Finset.univ.filter fun v : Fin n => k ≤ G.degree v)
    (hLS : (Finset.univ \ L).card ≤ L.card)
    (hS_ne : (Finset.univ \ L).Nonempty)
    (hS_indep : ∀ u v : Fin n, u ∉ L → v ∉ L → ¬ G.Adj u v)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (D : TreeDiam5Decomp T)
    (hRQ : 2 * (D.V₂.card + D.W₁.card) < k) :
    Nonempty (T.Copy G) := by
  classical
  by_contra hno
  let S : Finset (Fin n) := Finset.univ \ L
  have hL_deg : ∀ v ∈ L, k ≤ G.degree v := fun v hv => by
    rw [hL_eq] at hv; exact (Finset.mem_filter.mp hv).2
  have hS_deg_lt : ∀ v ∈ S, G.degree v < k := fun v hv => by
    have hvL : v ∉ L := (Finset.mem_sdiff.mp hv).2
    rw [hL_eq] at hvL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvL
    exact hvL
  have hS_degL_eq : ∀ v ∈ S, degIn G L v = G.degree v := by
    intro v hv
    have hvL : v ∉ L := (Finset.mem_sdiff.mp hv).2
    have hdisj : Disjoint L S := Finset.disjoint_sdiff
    have hunion : L ∪ S = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ L)
    have h := degIn_union_of_disjoint G hdisj v
    rw [hunion, degIn_univ] at h
    have hz : degIn G S v = 0 := degIn_eq_zero G fun w hw => hS_indep v w hvL (Finset.mem_sdiff.mp hw).2
    omega
  have hP'Q : 2 * (D.V₁'.card + D.V₂.card) < k := by have := D.hV₁'_le; omega
  have hP'Q' : 2 * (D.V₁'.card + D.V₂'.card) < k := by
    have := Finset.card_le_card D.hV₂_sub; omega
  -- Partition of L into A, B and S into C, Dset
  let A : Finset (Fin n) := L.filter fun v => 2 * degIn G L v < k
  let B : Finset (Fin n) := L.filter fun v => k ≤ 2 * degIn G L v
  let C : Finset (Fin n) := S.filter fun v => k ≤ 2 * degIn G L v
  let Dset : Finset (Fin n) := S.filter fun v => 2 * degIn G L v < k
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hAB_union : A ∪ B = L := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, A, B]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hlt : 2 * degIn G L v < k
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  have hAB_card : A.card + B.card = L.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hCD_disj : Disjoint C Dset := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hCD_union : C ∪ Dset = S := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, C, Dset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hle : k ≤ 2 * degIn G L v
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
  have hCD_card : C.card + Dset.card = S.card := by
    rw [← Finset.card_union_of_disjoint hCD_disj, hCD_union]
  have hLC_disj : Disjoint L C :=
    Disjoint.mono_right (Finset.filter_subset _ S) Finset.disjoint_sdiff
  have hCL_D_disj : Disjoint (C ∪ L) Dset := by
    rw [Finset.disjoint_union_left]
    exact ⟨hCD_disj, Disjoint.mono_right (Finset.filter_subset _ S) Finset.disjoint_sdiff⟩
  have hCL_D_union : (C ∪ L) ∪ Dset = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hvL : v ∈ L
    · exact Or.inl (Or.inr hvL)
    · have hvS : v ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvL⟩
      rw [← hCD_union] at hvS
      rcases Finset.mem_union.mp hvS with hC | hD
      · exact Or.inl (Or.inl hC)
      · exact Or.inr hD
  have hB_sub : B ⊆ L := Finset.filter_subset _ L
  have hA_sub : A ⊆ L := Finset.filter_subset _ L
  have hC_sub : C ⊆ S := Finset.filter_subset _ S
  have hD_sub : Dset ⊆ S := Finset.filter_subset _ S

  -- Step 1 (eq:B): B is independent
  have hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv huv
    apply hno
    let φ₀ : PartEmb T G {D.r₁, D.r₂} := partEmbEdge D.hr12 huv
    have hφ₀_r1 : φ₀.toFun D.r₁ = u := by simp [φ₀, partEmbEdge]
    have hφ₀_r2 : φ₀.toFun D.r₂ = v := by simp [φ₀, partEmbEdge, (T.ne_of_adj D.hr12).symm]
    have hdisj1 : Disjoint D.V₁' {D.r₁, D.r₂} := by
      rw [Finset.disjoint_left]; intro x hx hxr
      have hdx := D.hdist_V₁ x (D.hV₁_sub hx)
      rcases Finset.mem_insert.mp hxr with rfl | hxr2
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [Finset.mem_singleton.mp hxr2, SimpleGraph.dist_self] at hdx; omega
    have hindep1 : ∀ x ∈ D.V₁', ∀ y ∈ D.V₁', ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₁ x (D.hV₁_sub hx)).1
      have hdy := (D.hdist_V₁ y (D.hV₁_sub hy)).1
      have hne := hT.dist_ne_of_adj D.r₁ hxy
      rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne; omega
    have hcap1 : ∀ w ∈ D.V₁',
        D.V₁'.card ≤ ((G.neighborFinset (φ₀.toFun D.r₁) ∩ L) \
          (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
      intro w _
      rw [hφ₀_r1]
      have himg : ({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun = {u, v} := by
        ext z; simp [hφ₀_r1, hφ₀_r2]
      have hsub : {u, v} ∩ (G.neighborFinset u ∩ L) ⊆ {v} := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzuv, hzN⟩
        rcases Finset.mem_insert.mp hzuv with hzu | hzv
        · rw [hzu] at hzN
          exact False.elim (G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_inter.mp hzN).1))
        · exact hzv
      have hinter_le : (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun ∩
          (G.neighborFinset u ∩ L)).card ≤ 1 := by
        rw [himg]; exact (Finset.card_le_card hsub).trans (by simp)
      have hdu := (Finset.mem_filter.mp hu).2
      rw [Finset.card_sdiff]
      change D.V₁'.card ≤ degIn G L u - _
      omega
    obtain ⟨φ₁, hφ₁_0, hφ₁_L⟩ := φ₀.extendIndep D.V₁' (fun _ => D.r₁) L hdisj1 hindep1
      (fun _ _ => Finset.mem_insert_self D.r₁ {D.r₂})
      (fun w hw x hx hwx => by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · rfl
        · rw [Finset.mem_singleton.mp hx2] at hwx
          have := D.hdist_V₁ w (D.hV₁_sub hw); have := SimpleGraph.dist_eq_one_iff_adj.mpr hwx; omega)
      hcap1
    let U₁ := ({D.r₁, D.r₂} : Finset (Fin (k + 1))) ∪ D.V₁'
    have hφ₁_r1 : φ₁.toFun D.r₁ = u := by rw [hφ₁_0 D.r₁ (Finset.mem_insert_self _ _), hφ₀_r1]
    have hφ₁_r2 : φ₁.toFun D.r₂ = v := by
      rw [hφ₁_0 D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hφ₀_r2]
    have hdisj2 : Disjoint D.V₂ U₁ := by
      rw [Finset.disjoint_left]; intro x hx hxU
      have hdx := D.hdist_V₂ x hx
      simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
      rcases hxU with (rfl | rfl) | hxV1
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [SimpleGraph.dist_self] at hdx; omega
      · have := D.hdist_V₁ x (D.hV₁_sub hxV1); omega
    have hindep2 : ∀ x ∈ D.V₂, ∀ y ∈ D.V₂, ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₂ x hx).2; have hdy := (D.hdist_V₂ y hy).2
      have hne := hT.dist_ne_of_adj D.r₂ hxy
      rw [SimpleGraph.dist_comm (u := D.r₂) (v := x), SimpleGraph.dist_comm (u := D.r₂) (v := y)] at hne; omega
    have hcap2 : ∀ w ∈ D.V₂,
        D.V₂.card ≤ ((G.neighborFinset (φ₁.toFun D.r₂) ∩ L) \ (U₁.image φ₁.toFun)).card := by
      intro w _
      rw [hφ₁_r2]
      have hv_img : v ∈ U₁.image φ₁.toFun := by
        rw [← hφ₁_r2]
        exact Finset.mem_image_of_mem φ₁.toFun
          (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hsub : U₁.image φ₁.toFun ∩ (G.neighborFinset v ∩ L) ⊆ (U₁.image φ₁.toFun).erase v := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzU, hzNL⟩
        exact Finset.mem_erase.mpr
          ⟨(G.ne_of_adj ((G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hzNL).1)).symm, hzU⟩
      have hU1_card : U₁.card = 2 + D.V₁'.card := by
        dsimp only [U₁]
        rw [Finset.card_union_of_disjoint hdisj1.symm, Finset.card_pair (T.ne_of_adj D.hr12)]
      have hinter_le : (U₁.image φ₁.toFun ∩ (G.neighborFinset v ∩ L)).card ≤ 1 + D.V₁'.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv_img, Finset.card_image_of_injOn φ₁.injOn, hU1_card] at h1
        omega
      have hdv := (Finset.mem_filter.mp hv).2
      rw [Finset.card_sdiff]
      change D.V₂.card ≤ degIn G L v - _
      omega
    obtain ⟨φ₂, hφ₂_U1, hφ₂_L⟩ := φ₁.extendIndep D.V₂ (fun _ => D.r₂) L hdisj2 hindep2
      (fun _ _ => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (fun w hw x hx hwx => by
        have hdw := D.hdist_V₂ w hw
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with (rfl | rfl) | hxV1
        · have := SimpleGraph.dist_eq_one_iff_adj.mpr hwx; omega
        · rfl
        · exact False.elim (D.hno_V1V2 x (D.hV₁_sub hxV1) w hw hwx.symm))
      hcap2
    let leafPar : Fin (k + 1) → Fin (k + 1) := fun x =>
      if hx1 : x ∈ D.W₁ then (D.hW₁_ex x hx1).choose
      else if hx2 : x ∈ D.W₂ then (D.hW₂_ex x hx2).choose
      else D.r₁
    have hU₂_L : ∀ x ∈ U₁ ∪ D.V₂, φ₂.toFun x ∈ L := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxU1 | hxV2
      · rw [hφ₂_U1 x hxU1]
        simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU1
        rcases hxU1 with (rfl | rfl) | hxV1'
        · rw [hφ₁_r1]; exact hB_sub hu
        · rw [hφ₁_r2]; exact hB_sub hv
        · exact hφ₁_L x hxV1'
      · exact hφ₂_L x hxV2
    refine φ₂.extendLeaves leafPar ?_ ?_ ?_
    · intro x hx
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · exact False.elim (hx (Finset.mem_union_right _ hxV2))
      · simp only [leafPar, dif_pos hxW1]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (D.hW₁_ex x hxW1).choose_spec.1)
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        exact Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1)
    · intro x hx y hxy
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · have hxnotV1' : x ∉ D.V₁' := fun h => hx (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        exact D.hV₁_leaf x hxV1 hxnotV1' y hxy
      · exact False.elim (hx (Finset.mem_union_right _ hxV2))
      · simp only [leafPar, dif_pos hxW1]
        exact D.hW₁_uniq x hxW1 y _ hxy (D.hW₁_ex x hxW1).choose_spec.2.symm
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        exact D.hW₂_uniq x hxW2 y _ hxy (D.hW₂_ex x hxW2).choose_spec.2.symm
    · intro x hx
      apply hL_deg; apply hU₂_L
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · exact False.elim (hx (Finset.mem_union_right _ hxV2))
      · simp only [leafPar, dif_pos hxW1]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (D.hW₁_ex x hxW1).choose_spec.1)
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        exact Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1)

  -- Step 2 (eq:deg_B>k/4 and eq:N): N = N(B) ∩ L ⊆ A, deg_B(v) < k/4 for v ∈ N, and |N| ≥ 2|B|
  let N : Finset (Fin n) := L.filter fun v => ∃ b ∈ B, G.Adj v b
  have hN_sub_A : N ⊆ A := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvL, b, hbB, hvb⟩
    have hvnotB : v ∉ B := fun hvB => hB_indep v hvB b hbB hvb
    rw [← hAB_union] at hvL
    exact (Finset.mem_union.mp hvL).resolve_right hvnotB
  have hN_degB : ∀ v ∈ N, 4 * degIn G B v < k := by
    intro v hv
    by_contra hge
    push Not at hge
    have hvL : v ∈ L := (Finset.mem_filter.mp hv).1
    have hB_degL : ∀ b ∈ B, k ≤ 2 * degIn G L b := fun b hb => (Finset.mem_filter.mp hb).2
    by_cases h1 : 4 * D.V₁'.card < k
    · exact hno (ps_step2_embed hT D hL_deg hB_sub hB_degL hB_indep hvL hge h1 (by omega))
    · have h2 : 4 * D.V₂'.card < k := by omega
      have h1' : 2 * D.swap.V₂'.card < k := by change 2 * D.V₁'.card < k; omega
      exact hno (ps_step2_embed hT D.swap hL_deg hB_sub hB_degL hB_indep hvL hge h2 h1')
  have hN_card : 2 * B.card ≤ N.card := by
    have hlo : k * B.card ≤ 2 * ∑ b ∈ B, degIn G N b := by
      calc
        k * B.card = ∑ _b ∈ B, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ B, 2 * degIn G N b := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hdb : k ≤ 2 * degIn G L b := (Finset.mem_filter.mp hb).2
          have hsub : G.neighborFinset b ∩ L ⊆ G.neighborFinset b ∩ N := by
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hwN, hwL⟩
            exact Finset.mem_inter.mpr ⟨hwN, Finset.mem_filter.mpr
              ⟨hwL, b, hb, ((G.mem_neighborFinset b w).mp hwN).symm⟩⟩
          have hle : degIn G L b ≤ degIn G N b := Finset.card_le_card hsub
          omega
        _ = 2 * ∑ b ∈ B, degIn G N b := (Finset.mul_sum _ _ _).symm
    have hhi : 4 * ∑ v ∈ N, degIn G B v ≤ k * N.card := by
      calc
        4 * ∑ v ∈ N, degIn G B v = ∑ v ∈ N, 4 * degIn G B v := Finset.mul_sum _ _ _
        _ ≤ ∑ _v ∈ N, k := Finset.sum_le_sum fun v hv => (hN_degB v hv).le
        _ = k * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [sum_degIn_comm G B N] at hlo
    have h2 : 2 * (k * B.card) = 2 * k * B.card := by ring1
    have hmul : 2 * k * B.card ≤ k * N.card := by omega
    have hmul' : k * (2 * B.card) ≤ k * N.card := by
      calc
        k * (2 * B.card) = 2 * k * B.card := by ring1
        _ ≤ k * N.card := hmul
    exact Nat.le_of_mul_le_mul_left hmul' (by omega)

  -- Step 3 (eq:X-C_edge, eq:X=B, eq:BC): e(X, C) = 0, X = B, e(B, C) = 0
  let X : Finset (Fin n) := L.filter fun v => k ≤ 2 * degIn G (C ∪ L) v
  have hXC_empty : ∀ u ∈ X, ∀ v ∈ C, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huL : u ∈ L := (Finset.mem_filter.mp hu).1
    have hu_deg : k ≤ 2 * degIn G (C ∪ L) u := (Finset.mem_filter.mp hu).2
    have hv_deg : k ≤ 2 * degIn G L v := (Finset.mem_filter.mp hv).2
    have hC_deg : ∀ c ∈ C, k ≤ 2 * degIn G L c := fun c hc => (Finset.mem_filter.mp hc).2
    have hv_not_C : ∀ c ∈ C, ¬ G.Adj c v := fun c hc =>
      hS_indep c v (Finset.mem_sdiff.mp (hC_sub hc)).2 (Finset.mem_sdiff.mp (hC_sub hv)).2
    have hcap : D.V₁'.card + 1 ≤ degIn G (C ∪ L) u := by omega
    exact hno (ps_step35_embed hT D hLC_disj hL_deg hC_deg huL huv hv_deg hv_not_C hcap (by omega))
  have hBC_empty : ∀ b ∈ B, ∀ c ∈ C, ¬ G.Adj b c := by
    intro b hb c hc
    have hbX : b ∈ X := by
      refine Finset.mem_filter.mpr ⟨hB_sub hb, ?_⟩
      have h1 := (Finset.mem_filter.mp hb).2
      have h2 := degIn_mono G (Finset.subset_union_right (s₁ := C) (s₂ := L)) b
      omega
    exact hXC_empty b hbX c hc
  have hA_degCL : ∀ a ∈ A, 2 * degIn G (C ∪ L) a < k := by
    intro a ha
    by_contra hge
    push Not at hge
    have haX : a ∈ X := Finset.mem_filter.mpr ⟨hA_sub ha, hge⟩
    have hdegC : degIn G C a = 0 := degIn_eq_zero G fun c hc => hXC_empty a haX c hc
    have hsplit := degIn_union_of_disjoint G hLC_disj.symm a
    have haL_lt : 2 * degIn G L a < k := (Finset.mem_filter.mp ha).2
    omega
  have hA_degD : ∀ a ∈ A, k < 2 * degIn G Dset a := by
    intro a ha
    have hsplit := degIn_union_of_disjoint G hCL_D_disj a
    rw [hCL_D_union, degIn_univ] at hsplit
    have hda : k ≤ G.degree a := hL_deg a (hA_sub ha)
    have hcl := hA_degCL a ha
    omega

  -- Step 4 (eq:D and eq:config-1): Dset ≠ ∅ and ∃ w ∈ N, 4 * deg_{C ∪ L}(w) ≥ k
  have hD_ne : Dset.Nonempty := by
    by_contra hDem
    rw [Finset.not_nonempty_iff_eq_empty] at hDem
    have hA_em : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have h := hA_degD a ha
      rw [hDem] at h
      have hz : degIn G ∅ a = 0 := degIn_eq_zero G fun _ hw => False.elim (Finset.notMem_empty _ hw)
      omega
    have hC_ne : C.Nonempty := by
      obtain ⟨s, hs⟩ := hS_ne
      change s ∈ S at hs
      rw [← hCD_union, hDem, Finset.union_empty] at hs
      exact ⟨s, hs⟩
    obtain ⟨c, hc⟩ := hC_ne
    have hdc : k ≤ 2 * degIn G L c := (Finset.mem_filter.mp hc).2
    have hLB : L = B := by rw [← hAB_union, hA_em, Finset.empty_union]
    have hz : degIn G L c = 0 := by
      rw [hLB]
      exact degIn_eq_zero G fun b hb => fun hcb => hBC_empty b hb c hc hcb.symm
    omega
  have hw_ex : ∃ w ∈ N, k ≤ 4 * degIn G (C ∪ L) w := by
    by_contra hnone
    push Not at hnone
    have hAN_lo : 2 * k * A.card + k * N.card ≤ 4 * ∑ a ∈ A, degIn G Dset a := by
      have hsplit_sum : ∑ a ∈ A, 4 * degIn G Dset a =
          ∑ a ∈ A \ N, 4 * degIn G Dset a + ∑ a ∈ N, 4 * degIn G Dset a := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hN_sub_A]
      have h1 : 2 * k * (A \ N).card ≤ ∑ a ∈ A \ N, 4 * degIn G Dset a := by
        calc
          2 * k * (A \ N).card = ∑ _a ∈ A \ N, 2 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ A \ N, 4 * degIn G Dset a := Finset.sum_le_sum fun a ha => by
            have := hA_degD a (Finset.mem_sdiff.mp ha).1; omega
      have h2 : 3 * k * N.card ≤ ∑ a ∈ N, 4 * degIn G Dset a := by
        calc
          3 * k * N.card = ∑ _a ∈ N, 3 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ N, 4 * degIn G Dset a := Finset.sum_le_sum fun w hw => by
            have hlt := hnone w hw
            have hsp := degIn_union_of_disjoint G hCL_D_disj w
            rw [hCL_D_union, degIn_univ] at hsp
            have hdw := hL_deg w (hA_sub (hN_sub_A hw))
            omega
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hN_sub_A
      have hmul_AN : 2 * k * (A \ N).card + 2 * k * N.card = 2 * k * A.card := by
        rw [← mul_add, hcard_sdiff]
      have h3k : 3 * k * N.card = 2 * k * N.card + k * N.card := by ring1
      rw [Finset.mul_sum, hsplit_sum]
      omega
    have hD_hi : 4 * ∑ d ∈ Dset, degIn G A d < 2 * k * Dset.card := by
      calc
        4 * ∑ d ∈ Dset, degIn G A d = ∑ d ∈ Dset, 4 * degIn G A d := Finset.mul_sum _ _ _
        _ < ∑ _d ∈ Dset, 2 * k := Finset.sum_lt_sum_of_nonempty hD_ne fun d hd => by
          have hlt := (Finset.mem_filter.mp hd).2
          have hmono := degIn_mono G hA_sub d
          omega
        _ = 2 * k * Dset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [sum_degIn_comm G A Dset] at hAN_lo
    have hlt_all : 2 * k * A.card + k * N.card < 2 * k * Dset.card := lt_of_le_of_lt hAN_lo hD_hi
    have hmul_AB : 2 * k * A.card + 2 * k * B.card = 2 * k * L.card := by
      rw [← mul_add, hAB_card]
    have hmul_BN : 2 * k * B.card ≤ k * N.card := by
      calc
        2 * k * B.card = k * (2 * B.card) := by ring1
        _ ≤ k * N.card := Nat.mul_le_mul_left k hN_card
    have hmul_DS : 2 * k * Dset.card ≤ 2 * k * S.card :=
      Nat.mul_le_mul_left (2 * k) (Finset.card_le_card hD_sub)
    have hlt_L : (2 * k) * L.card < (2 * k) * S.card := by omega
    have hLS' : S.card ≤ L.card := hLS
    have : L.card < S.card := Nat.lt_of_mul_lt_mul_left hlt_L
    omega
  obtain ⟨w, hwN, hw_degCL⟩ := hw_ex
  obtain ⟨u, huB, hwu⟩ := (Finset.mem_filter.mp hwN).2
  have hwL : w ∈ L := (Finset.mem_filter.mp hwN).1
  have hu_degL : k ≤ 2 * degIn G L u := (Finset.mem_filter.mp huB).2

  -- Step 5 (eq:B-C and eq:V2): 4 * |V₁'| ≥ k and 4 * |V₂| < k
  have hV1'_ge : k ≤ 4 * D.V₁'.card := by
    by_contra hlt
    push Not at hlt
    have hcap : D.V₁'.card + 1 ≤ degIn G (C ∪ L) w := by omega
    have hC_deg : ∀ c ∈ C, k ≤ 2 * degIn G L c := fun c hc => (Finset.mem_filter.mp hc).2
    have hu_not_C : ∀ c ∈ C, ¬ G.Adj c u := fun c hc hcu => hBC_empty u huB c hc hcu.symm
    exact hno (ps_step35_embed hT D hLC_disj hL_deg hC_deg hwL hwu hu_degL hu_not_C hcap (by omega))
  have hV2_lt : 4 * D.V₂.card < k := by
    have := D.hV₁'_le
    omega

  -- Step 6 (eq:P'US): 2 * (|V₁'| + |W₂|) ≥ k
  have hV1'W2_ge : k ≤ 2 * (D.V₁'.card + D.W₂.card) := by
    by_contra hlt
    push Not at hlt
    apply hno
    let φ₀ : PartEmb T G {D.r₁, D.r₂} := partEmbEdge D.hr12 hwu.symm
    have hφ₀_r1 : φ₀.toFun D.r₁ = u := by simp [φ₀, partEmbEdge]
    have hφ₀_r2 : φ₀.toFun D.r₂ = w := by simp [φ₀, partEmbEdge, (T.ne_of_adj D.hr12).symm]
    let M_L : Finset (Fin n) := (G.neighborFinset w ∩ L).erase u
    let M_C : Finset (Fin n) := G.neighborFinset w ∩ C
    have hML_MC_disj : Disjoint M_L M_C := by
      refine Disjoint.mono (Finset.erase_subset u _) Finset.Subset.rfl ?_
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hLC_disj
    have hML_MC_card : D.V₂.card ≤ M_L.card + M_C.card := by
      have h1 : (G.neighborFinset w ∩ L).card - 1 ≤ M_L.card := Finset.pred_card_le_card_erase
      have hsp := degIn_union_of_disjoint G hLC_disj.symm w
      change degIn G (C ∪ L) w = M_C.card + (G.neighborFinset w ∩ L).card at hsp
      omega
    have hV2_disj0 : Disjoint D.V₂ {D.r₁, D.r₂} := by
      rw [Finset.disjoint_left]; intro x hx hxr
      have hdx := D.hdist_V₂ x hx
      rcases Finset.mem_insert.mp hxr with rfl | hxr2
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [Finset.mem_singleton.mp hxr2, SimpleGraph.dist_self] at hdx; omega
    have hV2_indep : ∀ x ∈ D.V₂, ∀ y ∈ D.V₂, ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₂ x hx).2; have hdy := (D.hdist_V₂ y hy).2
      have hne := hT.dist_ne_of_adj D.r₂ hxy
      rw [SimpleGraph.dist_comm (u := D.r₂) (v := x), SimpleGraph.dist_comm (u := D.r₂) (v := y)] at hne; omega
    have hV2_uniq0 : ∀ x ∈ D.V₂, ∀ y ∈ ({D.r₁, D.r₂} : Finset (Fin (k + 1))), T.Adj x y → y = D.r₂ := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hy with rfl | hy2
      · have hdx := D.hdist_V₂ x hx; have := SimpleGraph.dist_eq_one_iff_adj.mpr hxy; omega
      · exact Finset.mem_singleton.mp hy2
    -- Smart embedding of V₂ into M_L ∪ M_C maximizing V₂' in M_L
    have hex_φ1 : ∃ φ₁ : PartEmb T G ({D.r₁, D.r₂} ∪ D.V₂),
        φ₁.toFun D.r₁ = u ∧ φ₁.toFun D.r₂ = w ∧
        (∀ y ∈ D.V₂, φ₁.toFun y ∈ M_L ∪ M_C) ∧
        ((∀ y ∈ D.V₂', φ₁.toFun y ∈ L) ∨
          (∀ y ∈ D.V₂, φ₁.toFun y ∈ L → y ∈ D.V₂')) := by
      have himg0 : ({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun = {u, w} := by
        ext z; simp [hφ₀_r1, hφ₀_r2]
      have hML_sub_N : M_L ⊆ G.neighborFinset w :=
        (Finset.erase_subset u _).trans Finset.inter_subset_left
      have hMC_sub_N : M_C ⊆ G.neighborFinset w := Finset.inter_subset_left
      have hML_disj_img : Disjoint M_L ({u, w} : Finset (Fin n)) := by
        rw [Finset.disjoint_right]; intro z hz
        rcases Finset.mem_insert.mp hz with hzu | hzw
        · rw [hzu]; exact Finset.notMem_erase u _
        · rw [Finset.mem_singleton.mp hzw]
          exact fun h => G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (hML_sub_N h))
      have hMC_disj_img : Disjoint M_C ({u, w} : Finset (Fin n)) := by
        rw [Finset.disjoint_right]; intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzw
        · exact fun h => Finset.disjoint_left.mp hLC_disj (hB_sub huB) (Finset.mem_inter.mp h).2
        · rw [Finset.mem_singleton.mp hzw]
          exact fun h => G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (hMC_sub_N h))
      by_cases hcase : D.V₂'.card ≤ M_L.card
      · -- Subcase A: embed all of V₂' into M_L, then V₂ \ V₂' into M_L ∪ M_C
        have hcapA1 : ∀ y ∈ D.V₂',
            D.V₂'.card ≤ ((G.neighborFinset (φ₀.toFun D.r₂) ∩ M_L) \
              (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
          intro y _
          rw [hφ₀_r2, himg0, Finset.inter_eq_right.mpr hML_sub_N,
            Finset.sdiff_eq_self_of_disjoint hML_disj_img]
          exact hcase
        obtain ⟨φa, hφa_0, hφa_ML⟩ := φ₀.extendIndep D.V₂' (fun _ => D.r₂) M_L
          (Disjoint.mono_left D.hV₂_sub hV2_disj0)
          (fun x hx y hy => hV2_indep x (D.hV₂_sub hx) y (D.hV₂_sub hy))
          (fun _ _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (fun x hx => hV2_uniq0 x (D.hV₂_sub hx)) hcapA1
        let R := D.V₂ \ D.V₂'
        have hR_disj : Disjoint R ({D.r₁, D.r₂} ∪ D.V₂') := by
          rw [Finset.disjoint_union_right]
          exact ⟨Disjoint.mono_left Finset.sdiff_subset hV2_disj0, Finset.sdiff_disjoint⟩
        have hφa_r2 : φa.toFun D.r₂ = w := by
          rw [hφa_0 D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hφ₀_r2]
        have hcapA2 : ∀ y ∈ R,
            R.card ≤ ((G.neighborFinset (φa.toFun D.r₂) ∩ (M_L ∪ M_C)) \
              (({D.r₁, D.r₂} ∪ D.V₂').image φa.toFun)).card := by
          intro y _
          rw [hφa_r2, Finset.inter_eq_right.mpr (Finset.union_subset hML_sub_N hMC_sub_N)]
          have hinter_sub :
              (({D.r₁, D.r₂} ∪ D.V₂').image φa.toFun) ∩ (M_L ∪ M_C) ⊆ D.V₂'.image φa.toFun := by
            intro z hz
            rcases Finset.mem_inter.mp hz with ⟨hzimg, hzM⟩
            rcases Finset.mem_image.mp hzimg with ⟨x, hx, rfl⟩
            rcases Finset.mem_union.mp hx with hx0 | hxV2'
            · rw [hφa_0 x hx0] at hzM
              have hxuw : φ₀.toFun x ∈ ({u, w} : Finset (Fin n)) := by
                rw [← himg0]; exact Finset.mem_image_of_mem φ₀.toFun hx0
              rcases Finset.mem_union.mp hzM with hML | hMC
              · exact False.elim (Finset.disjoint_left.mp hML_disj_img hML hxuw)
              · exact False.elim (Finset.disjoint_left.mp hMC_disj_img hMC hxuw)
            · exact Finset.mem_image_of_mem φa.toFun hxV2'
          have hcard_R := Finset.card_sdiff_add_card_eq_card D.hV₂_sub
          have hinter_le : ((({D.r₁, D.r₂} ∪ D.V₂').image φa.toFun) ∩ (M_L ∪ M_C)).card ≤ D.V₂'.card :=
            (Finset.card_le_card hinter_sub).trans Finset.card_image_le
          have hs := Finset.card_sdiff (s := ({D.r₁, D.r₂} ∪ D.V₂').image φa.toFun) (t := M_L ∪ M_C)
          rw [Finset.card_union_of_disjoint hML_MC_disj] at hs
          dsimp only [R]
          omega
        obtain ⟨φb, hφb_a, hφb_M⟩ := φa.extendIndep R (fun _ => D.r₂) (M_L ∪ M_C) hR_disj
          (fun x hx y hy => hV2_indep x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)
          (fun _ _ => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (fun x hx y hy hxy => by
            rcases Finset.mem_union.mp hy with hy0 | hyV2'
            · exact hV2_uniq0 x (Finset.mem_sdiff.mp hx).1 y hy0 hxy
            · exact False.elim (hV2_indep x (Finset.mem_sdiff.mp hx).1 y (D.hV₂_sub hyV2') hxy))
          hcapA2
        have hunion_eq : ({D.r₁, D.r₂} ∪ D.V₂') ∪ R = {D.r₁, D.r₂} ∪ D.V₂ := by
          dsimp only [R]; rw [Finset.union_assoc, Finset.union_sdiff_of_subset D.hV₂_sub]
        refine ⟨φb.cast hunion_eq, ?_, ?_, ?_, Or.inl ?_⟩
        · change φb.toFun D.r₁ = u
          rw [hφb_a D.r₁ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
            hφa_0 D.r₁ (Finset.mem_insert_self _ _), hφ₀_r1]
        · change φb.toFun D.r₂ = w
          rw [hφb_a D.r₂ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), hφa_r2]
        · intro y hy
          change φb.toFun y ∈ M_L ∪ M_C
          by_cases hy' : y ∈ D.V₂'
          · rw [hφb_a y (Finset.mem_union_right _ hy')]
            exact Finset.mem_union_left _ (hφa_ML y hy')
          · exact hφb_M y (Finset.mem_sdiff.mpr ⟨hy, hy'⟩)
        · intro y hy'
          change φb.toFun y ∈ L
          rw [hφb_a y (Finset.mem_union_right _ hy')]
          exact (Finset.mem_inter.mp (Finset.mem_of_mem_erase (hφa_ML y hy'))).2
      · -- Subcase B: M_L.card < D.V₂'.card; embed a subset S_L ⊆ V₂' of size M_L.card into M_L, rest into M_C
        obtain ⟨S_L, hSL_sub, hSL_card⟩ := Finset.exists_subset_card_eq (by omega : M_L.card ≤ D.V₂'.card)
        have hSL_V2 : S_L ⊆ D.V₂ := hSL_sub.trans D.hV₂_sub
        have hcapB1 : ∀ y ∈ S_L,
            S_L.card ≤ ((G.neighborFinset (φ₀.toFun D.r₂) ∩ M_L) \
              (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
          intro y _
          rw [hφ₀_r2, himg0, Finset.inter_eq_right.mpr hML_sub_N,
            Finset.sdiff_eq_self_of_disjoint hML_disj_img, hSL_card]
        obtain ⟨φa, hφa_0, hφa_ML⟩ := φ₀.extendIndep S_L (fun _ => D.r₂) M_L
          (Disjoint.mono_left hSL_V2 hV2_disj0)
          (fun x hx y hy => hV2_indep x (hSL_V2 hx) y (hSL_V2 hy))
          (fun _ _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (fun x hx => hV2_uniq0 x (hSL_V2 hx)) hcapB1
        let R := D.V₂ \ S_L
        have hR_disj : Disjoint R ({D.r₁, D.r₂} ∪ S_L) := by
          rw [Finset.disjoint_union_right]
          exact ⟨Disjoint.mono_left Finset.sdiff_subset hV2_disj0, Finset.sdiff_disjoint⟩
        have hφa_r2 : φa.toFun D.r₂ = w := by
          rw [hφa_0 D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hφ₀_r2]
        have hcapB2 : ∀ y ∈ R,
            R.card ≤ ((G.neighborFinset (φa.toFun D.r₂) ∩ M_C) \
              (({D.r₁, D.r₂} ∪ S_L).image φa.toFun)).card := by
          intro y _
          rw [hφa_r2, Finset.inter_eq_right.mpr hMC_sub_N]
          have hdisj_MC : Disjoint M_C (({D.r₁, D.r₂} ∪ S_L).image φa.toFun) := by
            rw [Finset.disjoint_right]; intro z hzimg hzMC
            rcases Finset.mem_image.mp hzimg with ⟨x, hx, rfl⟩
            rcases Finset.mem_union.mp hx with hx0 | hxSL
            · rw [hφa_0 x hx0] at hzMC
              have hxuw : φ₀.toFun x ∈ ({u, w} : Finset (Fin n)) := by
                rw [← himg0]; exact Finset.mem_image_of_mem φ₀.toFun hx0
              exact Finset.disjoint_left.mp hMC_disj_img hzMC hxuw
            · exact Finset.disjoint_left.mp hML_MC_disj (hφa_ML x hxSL) hzMC
          rw [Finset.sdiff_eq_self_of_disjoint hdisj_MC]
          have hcard_R := Finset.card_sdiff_add_card_eq_card hSL_V2
          dsimp only [R]
          omega
        obtain ⟨φb, hφb_a, hφb_MC⟩ := φa.extendIndep R (fun _ => D.r₂) M_C hR_disj
          (fun x hx y hy => hV2_indep x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)
          (fun _ _ => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (fun x hx y hy hxy => by
            rcases Finset.mem_union.mp hy with hy0 | hySL
            · exact hV2_uniq0 x (Finset.mem_sdiff.mp hx).1 y hy0 hxy
            · exact False.elim (hV2_indep x (Finset.mem_sdiff.mp hx).1 y (hSL_V2 hySL) hxy))
          hcapB2
        have hunion_eq : ({D.r₁, D.r₂} ∪ S_L) ∪ R = {D.r₁, D.r₂} ∪ D.V₂ := by
          dsimp only [R]; rw [Finset.union_assoc, Finset.union_sdiff_of_subset hSL_V2]
        refine ⟨φb.cast hunion_eq, ?_, ?_, ?_, Or.inr ?_⟩
        · change φb.toFun D.r₁ = u
          rw [hφb_a D.r₁ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
            hφa_0 D.r₁ (Finset.mem_insert_self _ _), hφ₀_r1]
        · change φb.toFun D.r₂ = w
          rw [hφb_a D.r₂ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), hφa_r2]
        · intro y hy
          change φb.toFun y ∈ M_L ∪ M_C
          by_cases hySL : y ∈ S_L
          · rw [hφb_a y (Finset.mem_union_right _ hySL)]
            exact Finset.mem_union_left _ (hφa_ML y hySL)
          · exact Finset.mem_union_right _ (hφb_MC y (Finset.mem_sdiff.mpr ⟨hy, hySL⟩))
        · intro y hy hyL
          change φb.toFun y ∈ L at hyL
          by_cases hySL : y ∈ S_L
          · exact hSL_sub hySL
          · have hMC := hφb_MC y (Finset.mem_sdiff.mpr ⟨hy, hySL⟩)
            exact False.elim (Finset.disjoint_left.mp hLC_disj hyL (Finset.mem_inter.mp hMC).2)
    obtain ⟨φ₁, hφ₁_r1, hφ₁_r2, hφ₁_M, hsmart⟩ := hex_φ1
    let U₁ := ({D.r₁, D.r₂} : Finset (Fin (k + 1))) ∪ D.V₂
    let V₂C : Finset (Fin (k + 1)) := D.V₂.filter fun y => φ₁.toFun y ∈ C
    let V₂L : Finset (Fin (k + 1)) := D.V₂.filter fun y => φ₁.toFun y ∈ L
    let W₂C : Finset (Fin (k + 1)) := D.W₂.filter fun z => ∃ y ∈ V₂C, T.Adj y z
    have hV2_disj_LC : Disjoint V₂L V₂C := by
      rw [Finset.disjoint_left]; intro y hyL hyC
      exact Finset.disjoint_left.mp hLC_disj (Finset.mem_filter.mp hyL).2 (Finset.mem_filter.mp hyC).2
    -- Key bound from smart choice: either W₂C = ∅ or |V₂L| + |W₂C| ≤ |W₂|
    have hbound_W2C : W₂C = ∅ ∨ V₂L.card + W₂C.card ≤ D.W₂.card := by
      rcases hsmart with hAllL | hLsub
      · left
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases (Finset.mem_filter.mp hz).2 with ⟨y, hyC, hyz⟩
        have hyV2' : y ∈ D.V₂' := D.hW₂_nb z (Finset.mem_filter.mp hz).1 y hyz.symm
        exact Finset.disjoint_left.mp hLC_disj (hAllL y hyV2') (Finset.mem_filter.mp hyC).2
      · right
        have hV2L_sub : V₂L ⊆ D.V₂' := fun y hy =>
          hLsub y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
        exact card_subset_add_children_le (T := T) (V' := D.V₂') (W := D.W₂) (S_L := V₂L) (S_C := V₂C)
          hV2L_sub hV2_disj_LC D.hV₂'_ex D.hW₂_uniq
    -- Embed W₂C into L
    have hW2C_disj : Disjoint W₂C U₁ := by
      rw [Finset.disjoint_left]; intro z hz hzU
      have hdz := D.hdist_W₂ z (Finset.mem_filter.mp hz).1
      simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzU
      rcases hzU with (rfl | rfl) | hzV2
      · rw [SimpleGraph.dist_self] at hdz; omega
      · rw [SimpleGraph.dist_self] at hdz; omega
      · have := D.hdist_V₂ z hzV2; omega
    have hW2C_indep : ∀ x ∈ W₂C, ∀ y ∈ W₂C, ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_W₂ x (Finset.mem_filter.mp hx).1).2
      have hdy := (D.hdist_W₂ y (Finset.mem_filter.mp hy).1).2
      have hne := hT.dist_ne_of_adj D.r₂ hxy
      rw [SimpleGraph.dist_comm (u := D.r₂) (v := x), SimpleGraph.dist_comm (u := D.r₂) (v := y)] at hne; omega
    let pW2 : Fin (k + 1) → Fin (k + 1) := fun z =>
      if hz : z ∈ D.W₂ then (D.hW₂_ex z hz).choose else D.r₂
    have hcapW2 : ∀ z ∈ W₂C,
        W₂C.card ≤ ((G.neighborFinset (φ₁.toFun (pW2 z)) ∩ L) \ (U₁.image φ₁.toFun)).card := by
      intro z hz
      have hzW2 : z ∈ D.W₂ := (Finset.mem_filter.mp hz).1
      rcases (Finset.mem_filter.mp hz).2 with ⟨y₀, hy₀C, hy₀z⟩
      have hpW2_eq : pW2 z = y₀ := by
        dsimp only [pW2]
        rw [dif_pos hzW2]
        exact D.hW₂_uniq z hzW2 _ y₀ (D.hW₂_ex z hzW2).choose_spec.2.symm hy₀z.symm
      have hGeq : G.neighborFinset (φ₁.toFun (pW2 z)) = G.neighborFinset (φ₁.toFun y₀) := by
        ext x; simp only [SimpleGraph.mem_neighborFinset]; rw [hpW2_eq]
      rw [hGeq]
      have hy₀_inC : φ₁.toFun y₀ ∈ C := (Finset.mem_filter.mp hy₀C).2
      have hnotu : u ∉ G.neighborFinset (φ₁.toFun y₀) ∩ L := fun hm =>
        hBC_empty u huB (φ₁.toFun y₀) hy₀_inC ((G.mem_neighborFinset _ u).mp (Finset.mem_inter.mp hm).1).symm
      have hinter_sub :
          (U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun y₀) ∩ L) ⊆
            insert w (V₂L.image φ₁.toFun) := by
        intro q hq
        rcases Finset.mem_inter.mp hq with ⟨hqimg, hqNL⟩
        have hqL : q ∈ L := (Finset.mem_inter.mp hqNL).2
        rcases Finset.mem_image.mp hqimg with ⟨x, hxU, rfl⟩
        simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
        rcases hxU with (rfl | rfl) | hxV2
        · rw [hφ₁_r1] at hqNL; exact False.elim (hnotu hqNL)
        · rw [hφ₁_r2]; exact Finset.mem_insert_self w _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem φ₁.toFun (Finset.mem_filter.mpr ⟨hxV2, hqL⟩))
      have hinter_le :
          ((U₁.image φ₁.toFun) ∩ (G.neighborFinset (φ₁.toFun y₀) ∩ L)).card ≤ 1 + V₂L.card := by
        have h1 := Finset.card_le_card hinter_sub
        have h2 := Finset.card_insert_le w (V₂L.image φ₁.toFun)
        have h3 : (V₂L.image φ₁.toFun).card ≤ V₂L.card := Finset.card_image_le
        omega
      have hdeg_y0 : k ≤ 2 * degIn G L (φ₁.toFun y₀) := (Finset.mem_filter.mp hy₀_inC).2
      have hW2C_le : V₂L.card + W₂C.card ≤ D.W₂.card := by
        rcases hbound_W2C with hem | hle
        · rw [hem] at hz; exact False.elim (Finset.notMem_empty z hz)
        · exact hle
      rw [Finset.card_sdiff]
      change W₂C.card ≤ degIn G L (φ₁.toFun y₀) - _
      omega
    obtain ⟨φ₂, hφ₂_U1, hφ₂_L⟩ := φ₁.extendIndep W₂C pW2 L hW2C_disj hW2C_indep
      (fun z hz => by
        have hzW2 := (Finset.mem_filter.mp hz).1
        simp only [pW2, dif_pos hzW2]
        exact Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex z hzW2).choose_spec.1))
      (fun z hz x _ hzx => by
        have hzW2 := (Finset.mem_filter.mp hz).1
        simp only [pW2, dif_pos hzW2]
        exact D.hW₂_uniq z hzW2 x _ hzx (D.hW₂_ex z hzW2).choose_spec.2.symm)
      hcapW2
    let U₂ := U₁ ∪ W₂C
    -- Embed V₁' into N(u) ∩ L
    have hV1'_disj : Disjoint D.V₁' U₂ := by
      rw [Finset.disjoint_left]; intro x hx hxU
      have hdx := D.hdist_V₁ x (D.hV₁_sub hx)
      simp only [U₂, U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
      rcases hxU with ((rfl | rfl) | hxV2) | hxW2
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [SimpleGraph.dist_self] at hdx; omega
      · have := D.hdist_V₂ x hxV2; omega
      · have := D.hdist_W₂ x (Finset.mem_filter.mp hxW2).1; omega
    have hV1'_indep : ∀ x ∈ D.V₁', ∀ y ∈ D.V₁', ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₁ x (D.hV₁_sub hx)).1; have hdy := (D.hdist_V₁ y (D.hV₁_sub hy)).1
      have hne := hT.dist_ne_of_adj D.r₁ hxy
      rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne; omega
    have hφ₂_r1 : φ₂.toFun D.r₁ = u := by
      rw [hφ₂_U1 D.r₁ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)), hφ₁_r1]
    have hcapV1' : ∀ x ∈ D.V₁',
        D.V₁'.card ≤ ((G.neighborFinset (φ₂.toFun D.r₁) ∩ L) \ (U₂.image φ₂.toFun)).card := by
      intro x _
      rw [hφ₂_r1]
      have hinter_sub :
          (U₂.image φ₂.toFun) ∩ (G.neighborFinset u ∩ L) ⊆
            insert w (V₂L.image φ₁.toFun ∪ W₂C.image φ₂.toFun) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzimg, hzNL⟩
        have hzL : z ∈ L := (Finset.mem_inter.mp hzNL).2
        rcases Finset.mem_image.mp hzimg with ⟨y, hyU2, rfl⟩
        rcases Finset.mem_union.mp hyU2 with hyU1 | hyW2C
        · rw [hφ₂_U1 y hyU1] at hzNL ⊢
          simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hyU1
          rcases hyU1 with (rfl | rfl) | hyV2
          · rw [hφ₁_r1] at hzNL
            exact False.elim (G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_inter.mp hzNL).1))
          · rw [hφ₁_r2]; exact Finset.mem_insert_self w _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image_of_mem φ₁.toFun (Finset.mem_filter.mpr ⟨hyV2, (Finset.mem_inter.mp hzNL).2⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem φ₂.toFun hyW2C))
      have hinter_le :
          ((U₂.image φ₂.toFun) ∩ (G.neighborFinset u ∩ L)).card ≤ 1 + V₂L.card + W₂C.card := by
        have h1 := Finset.card_le_card hinter_sub
        have h2 := Finset.card_insert_le w (V₂L.image φ₁.toFun ∪ W₂C.image φ₂.toFun)
        have h3 := Finset.card_union_le (V₂L.image φ₁.toFun) (W₂C.image φ₂.toFun)
        have h4 : (V₂L.image φ₁.toFun).card ≤ V₂L.card := Finset.card_image_le
        have h5 : (W₂C.image φ₂.toFun).card ≤ W₂C.card := Finset.card_image_le
        omega
      have htot_lt : 2 * (D.V₁'.card + V₂L.card + W₂C.card) < k := by
        rcases hbound_W2C with hem | hle
        · have hV2L_le : V₂L.card ≤ D.V₂.card := Finset.card_le_card (Finset.filter_subset _ _)
          rw [hem, Finset.card_empty]
          omega
        · omega
      rw [Finset.card_sdiff]
      change D.V₁'.card ≤ degIn G L u - _
      omega
    obtain ⟨φ₃, hφ₃_U2, hφ₃_L⟩ := φ₂.extendIndep D.V₁' (fun _ => D.r₁) L hV1'_disj hV1'_indep
      (fun _ _ => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
      (fun x hx y hy hxy => by
        have hdx := D.hdist_V₁ x (D.hV₁_sub hx)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with ((rfl | rfl) | hyV2) | hyW2
        · rfl
        · have := SimpleGraph.dist_eq_one_iff_adj.mpr hxy; omega
        · exact False.elim (D.hno_V1V2 x (D.hV₁_sub hx) y hyV2 hxy)
        · have hdy := D.hdist_W₂ y (Finset.mem_filter.mp hyW2).1
          have h1 := hT.dist_eq_dist_add_one_of_adj D.r₁ hxy
          rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at h1; omega)
      hcapV1'
    let leafPar : Fin (k + 1) → Fin (k + 1) := fun x =>
      if hx1 : x ∈ D.W₁ then (D.hW₁_ex x hx1).choose
      else if hx2 : x ∈ D.W₂ then (D.hW₂_ex x hx2).choose
      else D.r₁
    refine φ₃.extendLeaves leafPar ?_ ?_ ?_
    · intro x hx
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2))))
      · simp only [leafPar, dif_pos hxW1]
        exact Finset.mem_union_right _ (D.hW₁_ex x hxW1).choose_spec.1
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1)))
    · intro x hx y hxy
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
      · have hxnotV1' : x ∉ D.V₁' := fun h => hx (Finset.mem_union_right _ h)
        have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        exact D.hV₁_leaf x hxV1 hxnotV1' y hxy
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2))))
      · simp only [leafPar, dif_pos hxW1]
        exact D.hW₁_uniq x hxW1 y _ hxy (D.hW₁_ex x hxW1).choose_spec.2.symm
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        exact D.hW₂_uniq x hxW2 y _ hxy (D.hW₂_ex x hxW2).choose_spec.2.symm
    · intro x hx
      apply hL_deg
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₁ x h; omega
        have h2 : x ∉ D.W₂ := fun h => by have := D.hdist_V₁ x hxV1; have := D.hdist_W₂ x h; omega
        simp only [leafPar, dif_neg h1, dif_neg h2]
        rw [hφ₃_U2 D.r₁ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))), hφ₂_r1]
        exact hB_sub huB
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2))))
      · simp only [leafPar, dif_pos hxW1]
        exact hφ₃_L _ (D.hW₁_ex x hxW1).choose_spec.1
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar, dif_neg h1, dif_pos hxW2]
        let p := (D.hW₂_ex x hxW2).choose
        have hp_spec := (D.hW₂_ex x hxW2).choose_spec
        have hpV2 : p ∈ D.V₂ := D.hV₂_sub hp_spec.1
        rw [hφ₃_U2 p (Finset.mem_union_left _ (Finset.mem_union_right _ hpV2)),
          hφ₂_U1 p (Finset.mem_union_right _ hpV2)]
        have hpM := hφ₁_M p hpV2
        rcases Finset.mem_union.mp hpM with hpML | hpMC
        · exact (Finset.mem_inter.mp (Finset.mem_of_mem_erase hpML)).2
        · have hpC : φ₁.toFun p ∈ C := (Finset.mem_inter.mp hpMC).2
          exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hxW2, p, Finset.mem_filter.mpr ⟨hpV2, hpC⟩, hp_spec.2⟩))))

  -- Step 7 (eq:QP and eq:no-vertex): 2 * (|V₁| + |V₂|) < k and ∀ v ∈ Ntilde, 4 * deg_L(v) < k
  have hQP : 2 * (D.V₁.card + D.V₂.card) < k := by
    have h1 := D.hcard_sum
    have h2 := D.hV₁'_le
    omega
  let Ntilde : Finset (Fin n) := L.filter fun v => ∃ x ∈ B ∪ C, G.Adj v x
  have hNtilde_sub_A : Ntilde ⊆ A := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvL, x, hxBC, hvx⟩
    have hvnotB : v ∉ B := fun hvB => by
      rcases Finset.mem_union.mp hxBC with hxB | hxC
      · exact hB_indep v hvB x hxB hvx
      · exact hBC_empty v hvB x hxC hvx
    rw [← hAB_union] at hvL
    exact (Finset.mem_union.mp hvL).resolve_right hvnotB
  have hNtilde_degL : ∀ v ∈ Ntilde, 4 * degIn G L v < k := by
    intro v hv
    by_contra hge
    push Not at hge
    apply hno
    rcases Finset.mem_filter.mp hv with ⟨hvL, u₀, hu₀BC, hvu₀⟩
    have hu₀_degL : k ≤ 2 * degIn G L u₀ := by
      rcases Finset.mem_union.mp hu₀BC with hu₀B | hu₀C
      · exact (Finset.mem_filter.mp hu₀B).2
      · exact (Finset.mem_filter.mp hu₀C).2
    let φ₀ : PartEmb T G {D.r₁, D.r₂} := partEmbEdge D.hr12 hvu₀.symm
    have hφ₀_r1 : φ₀.toFun D.r₁ = u₀ := by simp [φ₀, partEmbEdge]
    have hφ₀_r2 : φ₀.toFun D.r₂ = v := by simp [φ₀, partEmbEdge, (T.ne_of_adj D.hr12).symm]
    have hdisj1 : Disjoint D.V₂ {D.r₁, D.r₂} := by
      rw [Finset.disjoint_left]; intro x hx hxr
      have hdx := D.hdist_V₂ x hx
      rcases Finset.mem_insert.mp hxr with rfl | hxr2
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [Finset.mem_singleton.mp hxr2, SimpleGraph.dist_self] at hdx; omega
    have hindep1 : ∀ x ∈ D.V₂, ∀ y ∈ D.V₂, ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₂ x hx).2; have hdy := (D.hdist_V₂ y hy).2
      have hne := hT.dist_ne_of_adj D.r₂ hxy
      rw [SimpleGraph.dist_comm (u := D.r₂) (v := x), SimpleGraph.dist_comm (u := D.r₂) (v := y)] at hne; omega
    have hcap1 : ∀ y ∈ D.V₂,
        D.V₂.card ≤ ((G.neighborFinset (φ₀.toFun D.r₂) ∩ L) \
          (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun)).card := by
      intro y _
      rw [hφ₀_r2]
      have himg : ({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun = {u₀, v} := by
        ext z; simp [hφ₀_r1, hφ₀_r2]
      have hsub : {u₀, v} ∩ (G.neighborFinset v ∩ L) ⊆ {u₀} := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzuv, hzN⟩
        rcases Finset.mem_insert.mp hzuv with rfl | hzv
        · exact Finset.mem_singleton_self _
        · rw [Finset.mem_singleton.mp hzv] at hzN
          exact False.elim (G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp hzN).1))
      have hinter_le : (({D.r₁, D.r₂} : Finset (Fin (k + 1))).image φ₀.toFun ∩
          (G.neighborFinset v ∩ L)).card ≤ 1 := by
        rw [himg]; exact (Finset.card_le_card hsub).trans (by simp)
      rw [Finset.card_sdiff]
      change D.V₂.card ≤ degIn G L v - _
      omega
    obtain ⟨φ₁, hφ₁_0, hφ₁_L⟩ := φ₀.extendIndep D.V₂ (fun _ => D.r₂) L hdisj1 hindep1
      (fun _ _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (fun x hx y hy hxy => by
        rcases Finset.mem_insert.mp hy with rfl | hy2
        · have := D.hdist_V₂ x hx; have := SimpleGraph.dist_eq_one_iff_adj.mpr hxy; omega
        · exact Finset.mem_singleton.mp hy2)
      hcap1
    let U₁ := ({D.r₁, D.r₂} : Finset (Fin (k + 1))) ∪ D.V₂
    have hφ₁_r1 : φ₁.toFun D.r₁ = u₀ := by rw [hφ₁_0 D.r₁ (Finset.mem_insert_self _ _), hφ₀_r1]
    have hdisj2 : Disjoint D.V₁ U₁ := by
      rw [Finset.disjoint_left]; intro x hx hxU
      have hdx := D.hdist_V₁ x hx
      simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
      rcases hxU with (rfl | rfl) | hxV2
      · rw [SimpleGraph.dist_self] at hdx; omega
      · rw [SimpleGraph.dist_self] at hdx; omega
      · have := D.hdist_V₂ x hxV2; omega
    have hindep2 : ∀ x ∈ D.V₁, ∀ y ∈ D.V₁, ¬ T.Adj x y := by
      intro x hx y hy hxy
      have hdx := (D.hdist_V₁ x hx).1; have hdy := (D.hdist_V₁ y hy).1
      have hne := hT.dist_ne_of_adj D.r₁ hxy
      rw [SimpleGraph.dist_comm (u := D.r₁) (v := x), SimpleGraph.dist_comm (u := D.r₁) (v := y)] at hne; omega
    have hcap2 : ∀ x ∈ D.V₁,
        D.V₁.card ≤ ((G.neighborFinset (φ₁.toFun D.r₁) ∩ L) \ (U₁.image φ₁.toFun)).card := by
      intro x _
      rw [hφ₁_r1]
      have hu0_img : u₀ ∈ U₁.image φ₁.toFun := by
        rw [← hφ₁_r1]
        exact Finset.mem_image_of_mem φ₁.toFun (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      have hsub : U₁.image φ₁.toFun ∩ (G.neighborFinset u₀ ∩ L) ⊆ (U₁.image φ₁.toFun).erase u₀ := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzU, hzNL⟩
        exact Finset.mem_erase.mpr
          ⟨(G.ne_of_adj ((G.mem_neighborFinset u₀ z).mp (Finset.mem_inter.mp hzNL).1)).symm, hzU⟩
      have hU1_card : U₁.card = 2 + D.V₂.card := by
        dsimp only [U₁]
        rw [Finset.card_union_of_disjoint hdisj1.symm, Finset.card_pair (T.ne_of_adj D.hr12)]
      have hinter_le : (U₁.image φ₁.toFun ∩ (G.neighborFinset u₀ ∩ L)).card ≤ 1 + D.V₂.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hu0_img, Finset.card_image_of_injOn φ₁.injOn, hU1_card] at h1
        omega
      rw [Finset.card_sdiff]
      change D.V₁.card ≤ degIn G L u₀ - _
      omega
    obtain ⟨φ₂, hφ₂_U1, hφ₂_L⟩ := φ₁.extendIndep D.V₁ (fun _ => D.r₁) L hdisj2 hindep2
      (fun _ _ => Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      (fun x hx y hy hxy => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with (rfl | rfl) | hyV2
        · rfl
        · have := D.hdist_V₁ x hx; have := SimpleGraph.dist_eq_one_iff_adj.mpr hxy; omega
        · exact False.elim (D.hno_V1V2 x hx y hyV2 hxy))
      hcap2
    let leafPar' : Fin (k + 1) → Fin (k + 1) := fun x =>
      if hx1 : x ∈ D.W₁ then (D.hW₁_ex x hx1).choose
      else if hx2 : x ∈ D.W₂ then (D.hW₂_ex x hx2).choose
      else D.r₂
    refine φ₂.extendLeaves leafPar' ?_ ?_ ?_
    · intro x hx
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · exact False.elim (hx (Finset.mem_union_right _ hxV1))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2)))
      · simp only [leafPar', dif_pos hxW1]
        exact Finset.mem_union_right _ (D.hV₁_sub (D.hW₁_ex x hxW1).choose_spec.1)
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar', dif_neg h1, dif_pos hxW2]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1))
    · intro x hx y hxy
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · exact False.elim (hx (Finset.mem_union_right _ hxV1))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2)))
      · simp only [leafPar', dif_pos hxW1]
        exact D.hW₁_uniq x hxW1 y _ hxy (D.hW₁_ex x hxW1).choose_spec.2.symm
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar', dif_neg h1, dif_pos hxW2]
        exact D.hW₂_uniq x hxW2 y _ hxy (D.hW₂_ex x hxW2).choose_spec.2.symm
    · intro x hx
      apply hL_deg
      rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · exact False.elim (hx (Finset.mem_union_right _ hxV1))
      · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2)))
      · simp only [leafPar', dif_pos hxW1]
        exact hφ₂_L _ (D.hV₁_sub (D.hW₁_ex x hxW1).choose_spec.1)
      · have h1 : x ∉ D.W₁ := fun h => by have := D.hdist_W₂ x hxW2; have := D.hdist_W₁ x h; omega
        simp only [leafPar', dif_neg h1, dif_pos hxW2]
        have hpV2 := D.hV₂_sub (D.hW₂_ex x hxW2).choose_spec.1
        rw [hφ₂_U1 _ (Finset.mem_union_right _ hpV2)]
        exact hφ₁_L _ hpV2

  -- Step 8: Final double-counting contradiction
  have hBC_disj : Disjoint B C := Disjoint.mono_left hB_sub hLC_disj
  have hSL : S.card ≤ L.card := hLS
  -- Chain 1: 2 * |B| + 2 * |C| ≤ |Ntilde|
  have hNtilde_ge : 2 * B.card + 2 * C.card ≤ Ntilde.card := by
    have hD_hi : 4 * ∑ d ∈ Dset, degIn G L d ≤ 2 * k * Dset.card := by
      calc
        4 * ∑ d ∈ Dset, degIn G L d = ∑ d ∈ Dset, 4 * degIn G L d := Finset.mul_sum _ _ _
        _ ≤ ∑ _d ∈ Dset, 2 * k := Finset.sum_le_sum fun d hd => by
          have := (Finset.mem_filter.mp hd).2; omega
        _ = 2 * k * Dset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    -- Split ∑_{v ∈ L} degIn G Dset v = (A \ Ntilde) + Ntilde + B
    have hL_split : ∑ v ∈ L, degIn G Dset v =
        ∑ v ∈ A \ Ntilde, degIn G Dset v + ∑ v ∈ Ntilde, degIn G Dset v + ∑ b ∈ B, degIn G Dset b := by
      rw [← hAB_union, Finset.sum_union hAB_disj]
      congr 1
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hNtilde_sub_A]
    have h1 : 2 * k * (A \ Ntilde).card ≤ 4 * ∑ v ∈ A \ Ntilde, degIn G Dset v := by
      rw [Finset.mul_sum]
      calc
        2 * k * (A \ Ntilde).card = ∑ _v ∈ A \ Ntilde, 2 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ A \ Ntilde, 4 * degIn G Dset v := Finset.sum_le_sum fun v hv => by
          have := hA_degD v (Finset.mem_sdiff.mp hv).1; omega
    have h2 : 3 * k * Ntilde.card ≤ 4 * ∑ v ∈ Ntilde, degIn G Dset v + 4 * ∑ v ∈ Ntilde, degIn G C v := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      calc
        3 * k * Ntilde.card = ∑ _v ∈ Ntilde, 3 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Ntilde, (4 * degIn G Dset v + 4 * degIn G C v) := Finset.sum_le_sum fun v hv => by
          have hsp1 := degIn_union_of_disjoint G hCL_D_disj v
          rw [hCL_D_union, degIn_univ] at hsp1
          have hsp2 := degIn_union_of_disjoint G hLC_disj.symm v
          have hdv := hL_deg v (hA_sub (hNtilde_sub_A hv))
          have hlt := hNtilde_degL v hv
          omega
    have h3 : 4 * k * B.card ≤ 4 * ∑ b ∈ B, degIn G Dset b + 4 * ∑ b ∈ B, degIn G Ntilde b := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      calc
        4 * k * B.card = ∑ _b ∈ B, 4 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ B, (4 * degIn G Dset b + 4 * degIn G Ntilde b) := Finset.sum_le_sum fun b hb => by
          have hsp1 := degIn_union_of_disjoint G hCL_D_disj b
          rw [hCL_D_union, degIn_univ] at hsp1
          have hsp2 := degIn_union_of_disjoint G hLC_disj.symm b
          have hdegC : degIn G C b = 0 := degIn_eq_zero G fun c hc => hBC_empty b hb c hc
          have hsub : G.neighborFinset b ∩ L ⊆ G.neighborFinset b ∩ Ntilde := by
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hwN, hwL⟩
            exact Finset.mem_inter.mpr ⟨hwN, Finset.mem_filter.mpr
              ⟨hwL, b, Finset.mem_union_left _ hb, ((G.mem_neighborFinset b w).mp hwN).symm⟩⟩
          have hle : degIn G L b ≤ degIn G Ntilde b := Finset.card_le_card hsub
          have hdb := hL_deg b (hB_sub hb)
          omega
    have hBC_Ntilde_hi : 4 * ∑ v ∈ Ntilde, degIn G C v + 4 * ∑ v ∈ Ntilde, degIn G B v ≤
        2 * k * Ntilde.card := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      calc
        ∑ v ∈ Ntilde, (4 * degIn G C v + 4 * degIn G B v) ≤ ∑ _v ∈ Ntilde, 2 * k := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hsp := degIn_union_of_disjoint G hLC_disj.symm v
          have hB_le : degIn G B v ≤ degIn G L v := degIn_mono G hB_sub v
          have hCL_lt := hA_degCL v (hNtilde_sub_A hv)
          omega
        _ = 2 * k * Ntilde.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [sum_degIn_comm G Dset L, hL_split] at hD_hi
    rw [sum_degIn_comm G B Ntilde] at h3
    have hcard_AN := Finset.card_sdiff_add_card_eq_card hNtilde_sub_A
    have hmul_AN : 2 * k * (A \ Ntilde).card + 2 * k * Ntilde.card = 2 * k * A.card := by
      rw [← mul_add, hcard_AN]
    have hmul_AB : 2 * k * A.card + 2 * k * B.card = 2 * k * L.card := by
      rw [← mul_add, hAB_card]
    have hmul_CD : 2 * k * C.card + 2 * k * Dset.card = 2 * k * S.card := by
      rw [← mul_add, hCD_card]
    have hmul_SL : 2 * k * S.card ≤ 2 * k * L.card := Nat.mul_le_mul_left (2 * k) hSL
    have h3kN : 3 * k * Ntilde.card = 2 * k * Ntilde.card + k * Ntilde.card := by ring1
    have h2kN : 2 * k * Ntilde.card = 2 * (k * Ntilde.card) := by ring1
    have h4kB : 4 * k * B.card = 2 * k * B.card + 2 * k * B.card := by ring1
    have hD_hi' : 4 * ∑ v ∈ A \ Ntilde, degIn G Dset v + 4 * ∑ v ∈ Ntilde, degIn G Dset v +
        4 * ∑ b ∈ B, degIn G Dset b ≤ 2 * k * Dset.card := by omega
    have hbound : 2 * k * B.card + 2 * k * C.card ≤ k * Ntilde.card := by omega
    have hmul : k * (2 * B.card + 2 * C.card) ≤ k * Ntilde.card := by
      calc
        k * (2 * B.card + 2 * C.card) = 2 * k * B.card + 2 * k * C.card := by ring1
        _ ≤ k * Ntilde.card := hbound
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  -- Chain 2: 4 * e(A, S) gives L.card < S.card, contradiction
  have hAS_lo : 2 * k * L.card + 2 * k * C.card ≤ 4 * ∑ a ∈ A, degIn G S a := by
    have hsplit : ∑ a ∈ A, 4 * degIn G S a =
        ∑ a ∈ A \ Ntilde, 4 * degIn G S a + ∑ a ∈ Ntilde, 4 * degIn G S a := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hNtilde_sub_A]
    have h1 : 2 * k * (A \ Ntilde).card ≤ ∑ a ∈ A \ Ntilde, 4 * degIn G S a := by
      calc
        2 * k * (A \ Ntilde).card = ∑ _a ∈ A \ Ntilde, 2 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ A \ Ntilde, 4 * degIn G S a := Finset.sum_le_sum fun a ha => by
          have hD := hA_degD a (Finset.mem_sdiff.mp ha).1
          have hm := degIn_mono G hD_sub a
          omega
    have h2 : 3 * k * Ntilde.card ≤ ∑ a ∈ Ntilde, 4 * degIn G S a := by
      calc
        3 * k * Ntilde.card = ∑ _a ∈ Ntilde, 3 * k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ Ntilde, 4 * degIn G S a := Finset.sum_le_sum fun v hv => by
          have hsp := degIn_union_of_disjoint G (Finset.disjoint_sdiff (s := L) (t := Finset.univ)) v
          rw [Finset.union_sdiff_of_subset (Finset.subset_univ L), degIn_univ] at hsp
          change G.degree v = degIn G L v + degIn G S v at hsp
          have hdv := hL_deg v (hA_sub (hNtilde_sub_A hv))
          have hlt := hNtilde_degL v hv
          omega
    have hcard_AN := Finset.card_sdiff_add_card_eq_card hNtilde_sub_A
    have hmul_AN : 2 * k * (A \ Ntilde).card + 2 * k * Ntilde.card = 2 * k * A.card := by
      rw [← mul_add, hcard_AN]
    have hmul_AB : 2 * k * A.card + 2 * k * B.card = 2 * k * L.card := by
      rw [← mul_add, hAB_card]
    have hmul_Nt : 2 * k * B.card + 2 * k * C.card ≤ k * Ntilde.card := by
      calc
        2 * k * B.card + 2 * k * C.card = k * (2 * B.card + 2 * C.card) := by ring1
        _ ≤ k * Ntilde.card := Nat.mul_le_mul_left k hNtilde_ge
    have h3kN : 3 * k * Ntilde.card = 2 * k * Ntilde.card + k * Ntilde.card := by ring1
    rw [Finset.mul_sum, hsplit]
    omega
  have hAS_hi : 4 * ∑ s ∈ S, degIn G A s < 2 * k * S.card + 2 * k * C.card := by
    have hsplit : ∑ s ∈ S, 4 * degIn G A s =
        ∑ c ∈ C, 4 * degIn G A c + ∑ d ∈ Dset, 4 * degIn G A d := by
      rw [← hCD_union, Finset.sum_union hCD_disj]
    have hC_le : ∑ c ∈ C, 4 * degIn G A c ≤ 4 * k * C.card := by
      calc
        ∑ c ∈ C, 4 * degIn G A c ≤ ∑ _c ∈ C, 4 * k := Finset.sum_le_sum fun c hc => by
          have hlt := hS_deg_lt c (hC_sub hc)
          have hle := degIn_le_degree G A c
          omega
        _ = 4 * k * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hD_lt : ∑ d ∈ Dset, 4 * degIn G A d < 2 * k * Dset.card := by
      calc
        ∑ d ∈ Dset, 4 * degIn G A d < ∑ _d ∈ Dset, 2 * k :=
          Finset.sum_lt_sum_of_nonempty hD_ne fun d hd => by
            have hlt := (Finset.mem_filter.mp hd).2
            have hm := degIn_mono G hA_sub d
            omega
        _ = 2 * k * Dset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hmul_CD : 2 * k * C.card + 2 * k * Dset.card = 2 * k * S.card := by
      rw [← mul_add, hCD_card]
    have h4kC : 4 * k * C.card = 2 * k * C.card + 2 * k * C.card := by ring1
    rw [Finset.mul_sum, hsplit]
    omega
  rw [sum_degIn_comm G A S] at hAS_lo
  have hlt_L : (2 * k) * L.card < (2 * k) * S.card := by omega
  have : L.card < S.card := Nat.lt_of_mul_lt_mul_left hlt_L
  omega

/-- Piguet-Stein (2008) Theorem 2: any nonempty graph with at least `n/2` vertices of degree
at least `k` contains every `k`-edge tree admitting a central edge within distance `2` of all vertices. -/
lemma lks_diam5_of_central_edge {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (r₁ r₂ : Fin (k + 1)) (hr12 : T.Adj r₁ r₂)
    (hdist : ∀ x : Fin (k + 1), T.dist x r₁ ≤ 2 ∨ T.dist x r₂ ≤ 2) :
    Nonempty (T.Copy G) := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hL_card : n ≤ 2 * L.card := by convert hS
  let G₀ : SimpleGraph (Fin n) := deleteSS G L
  suffices hsub : Nonempty (T.Copy G₀) by
    rcases hsub with ⟨c⟩
    exact ⟨(Copy.ofLE G₀ G (deleteSS_le G L)).comp c⟩
  have hL_eq : L = Finset.univ.filter fun v : Fin n => k ≤ G₀.degree v :=
    (deleteSS_high_deg_eq G L rfl).symm
  by_cases hSem : (Finset.univ \ L).Nonempty
  · have hLS : (Finset.univ \ L).card ≤ L.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      omega
    have hS_indep : ∀ u v : Fin n, u ∉ L → v ∉ L → ¬ G₀.Adj u v := fun u v => deleteSS_indep G L
    let D := mkTreeDiam5Decomp hk T hT r₁ r₂ hr12 hdist
    by_cases hRQ : 2 * (D.V₂.card + D.W₁.card) < k
    · exact lks_diam5_core hk G₀ L hL_eq hLS hSem hS_indep T hT D hRQ
    · have hRQ_swap : 2 * (D.swap.V₂.card + D.swap.W₁.card) < k := by
        change 2 * (D.V₁.card + D.W₂.card) < k
        have := D.hcard_sum
        omega
      exact lks_diam5_core hk G₀ L hL_eq hLS hSem hS_indep T hT D.swap hRQ_swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hSem
    have hmin : ∀ v : Fin n, k ≤ G₀.degree v := by
      intro v
      have hvL : v ∈ L := by
        by_contra hnot
        have hm : v ∈ Finset.univ \ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
        rw [hSem] at hm
        exact Finset.notMem_empty v hm
      rw [hL_eq] at hvL
      exact (Finset.mem_filter.mp hvL).2
    exact lks_of_min_deg hn G₀ hmin T hT

end LKS_H2
end VH01
open VH01
theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R2.H1 := by
  intro n k hn G _ hH T hT hd
  by_cases hk : k = 0
  · subst k
    refine ⟨⟨⟨fun _ => ⟨0, hn⟩, ?_⟩, ?_⟩⟩
    · intro a b hab
      exact (T.ne_of_adj hab (by apply Fin.ext; omega)).elim
    · intro a b _; apply Fin.ext; omega
  have hp : 1 ≤ k := by omega
  obtain ⟨x, y, hxy, h⟩ := LKS5.tree_diam5_central_edge hp T hT hd
  exact LKS_H2.lks_diam5_of_central_edge hn hp G hH T hT x y hxy h
