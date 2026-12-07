import Eight
import HallTriangle
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient degree_sum_finset core_isTree leaf_parent_exists
  exists_outDeg_ge_n_sub_one exists_inDeg_ge_n_sub_one no_adjacent_leaves unique_neighbor
  adj_or_rev_tourn not_adj_rev_tourn ne_of_adj_tourn two_mul_sum_inDeg_finset two_mul_sum_outDeg_finset
  embeds_of_master_hall_criterion leaf_partition_sum from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Seven.Repair
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj]

variable {D G} {n : ℕ} (hn : 2 ≤ n) (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2*n-2) (hG : G.IsTournament) (hc : 2 ≤ n-(leaves D).card)

set_option maxHeartbeats 2400000 in
include hW hD hV hG hc in
theorem embeds_seven_pinned (hk7 : (leaves D).card = 7)
    (hs : semi G (n-5)) (hunit : ∀ v ∈ core D, pos D v + neg D v ≤ 1)
    (P Q : ℕ) (profile : P=3 ∧ Q=4 ∨ P=4 ∧ Q=3)
    (hp4 : (∑ v ∈ core D, pos D v) = P) (hm4 : (∑ v ∈ core D, neg D v) = Q)
    (g : ↥(core D) → V) (gInj : Function.Injective g)
    (gAdj : ∀ x y : ↥(core D), D.Adj x.val y.val → G.Adj (g x) (g y))
    (i j : ↥(core D)) (hij : i ≠ j) (pi : 0 < pos D i.val) (pj : 0 < pos D j.val)
    (safe : P=4 → ∀ x y z : ↥(core D), 0<neg D x.val → 0<neg D y.val → 0<neg D z.val →
      ¬ Bad G.Adj (g x) (g y) (g z))
    (high : ∀ x ∈ ({i,j} : Finset ↥(core D)), n-1 ≤ (univ.filter (G.Adj (g x))).card) :
    Embeds D G := by
  classical
  let a : ℕ := 4
  let signOut := true
  have hSemi : semi G (n-1-a) := by simpa [a,Nat.sub_sub] using hs
  have hcore2 := hc
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let k := Lset.card
  let m := Cset.card
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := by
    intro w; simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := by
    intro w; simp [Cset, hdeg_eq w]
  have hLC_sum : m + k = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hcore2' : 2 ≤ n - k := hcore2
  have hm_ge2 : 2 ≤ m := by omega
  have hk7' : k = 7 := hk7
  have hk_ge_a : a ≤ k := by dsimp [a]; omega
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨i.val,(hC_iff _).mp i.property⟩⟩
  choose parent hparent using leaf_parent_exists T hT hc_ne
  let Dc : Digraph ({w : W | T.degree w ≠ 1} : Set W) := ⟨fun u v => D.Adj u.val v.val⟩
  have hcard_core : Fintype.card ({w : W | T.degree w ≠ 1} : Set W) = m :=
    Fintype.card_of_subtype Cset (fun w => hC_iff w)
  let lift (w : {w : W | T.degree w ≠ 1}) : ↥(core D) := ⟨w.val,(hC_iff w.val).mpr w.property⟩
  let f : Dc →g G := ⟨fun w => g (lift w),fun {x y} e => gAdj (lift x) (lift y) e⟩
  have hf_inj : Function.Injective f := fun x y e => Subtype.ext (congrArg (fun w : ↥(core D) => w.val) (gInj e))
  let fc : ({w : W | T.degree w ≠ 1} : Set W) → V := fun w => f w
  have hfc_inj : Function.Injective fc := hf_inj
  let used : Finset V := Finset.univ.image fc
  have hused_card : used.card = m := by
    rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_univ, hcard_core]
  let F : Finset V := Finset.univ \ used
  have hF_card : F.card = n + k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, hV, hused_card]
    omega
  -- Leaf type and candidate choices in F
  let Lsub := ({w : W | T.degree w = 1} : Set W)
  have hLsub_card : Fintype.card Lsub = k :=
    Fintype.card_of_subtype Lset (fun w => hL_iff w)
  let isOut (l : Lsub) : Prop := D.Adj (parent l).val l.val
  let choices (l : Lsub) : Finset V :=
    if isOut l then F.filter (G.Adj (fc (parent l)))
    else F.filter (fun u => G.Adj u (fc (parent l)))
  -- Helper: split neighbors of any fc p into F and used.erase (fc p)
  have hsplit_out : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (G.Adj (fc p))).card + (used.filter (G.Adj (fc p))).card =
        (Finset.univ.filter (G.Adj (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (G.Adj (fc p))) (used.filter (G.Adj (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (G.Adj (fc p)) ∪ used.filter (G.Adj (fc p)) =
        Finset.univ.filter (G.Adj (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_in : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (fun u => G.Adj u (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card =
        (Finset.univ.filter (fun u => G.Adj u (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (fun u => G.Adj u (fc p))) (used.filter (fun u => G.Adj u (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (fun u => G.Adj u (fc p)) ∪ used.filter (fun u => G.Adj u (fc p)) =
        Finset.univ.filter (fun u => G.Adj u (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hused_deg : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (used.filter (G.Adj (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card = m - 1 := by
    intro p
    have hp_mem : fc p ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ p)
    have h := degree_sum_finset hG used (fc p) hp_mem
    rwa [hused_card] at h
  -- Verify Hall's Marriage Condition on Lsub!
  have hHall : ∀ S : Finset Lsub, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra! hviol
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScard_le_k : S.card ≤ k := by
      have := Finset.card_le_univ S; rwa [hLsub_card] at this
    obtain ⟨d, hd_eq⟩ : ∃ d, d = k - S.card := ⟨_, rfl⟩
    have hSkd : S.card = k - d := by omega
    have h1_le_kd : 1 ≤ k - d := by omega
    obtain ⟨U_S, hUS_eq⟩ : ∃ U, U = S.biUnion choices := ⟨_, rfl⟩
    have hUS_le : U_S.card ≤ k - d - 1 := by rw [hUS_eq]; omega
    -- 1. Every leaf l ∈ S has choices(l).card ≥ k - a, so d < a!
    obtain ⟨l0, hl0S⟩ := hSne
    have hchoices_lb : ∀ l : Lsub, k - a ≤ (choices l).card := by
      intro l
      have h1 := hused_deg (parent l)
      by_cases ho : isOut l
      · have h2 := hsplit_out (parent l)
        have h3 := (hSemi (fc (parent l))).1
        have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
      · have h2 := hsplit_in (parent l)
        have h3 := (hSemi (fc (parent l))).2
        have hch : (choices l).card = (F.filter (fun u => G.Adj u (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
    have hl0_le_US : (choices l0).card ≤ U_S.card := by
      rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hl0S)
    have hd_lt_a : d < a := by
      have := hchoices_lb l0
      omega
    -- 2. Define Aplus and Aminus in Cset
    let Splus := S.filter (fun l => isOut l)
    let Sminus := S.filter (fun l => ¬ isOut l)
    have hS_split : Splus.card + Sminus.card = S.card := by
      have hdisjS : Disjoint Splus Sminus :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisjS]
      congr 1; ext l; simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]; tauto
    let Csub := ({w : W | T.degree w ≠ 1} : Set W)
    let Aplus_sub : Finset Csub := Splus.image parent
    let Aminus_sub : Finset Csub := Sminus.image parent
    let embC : Csub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    let Aplus : Finset W := Aplus_sub.map embC
    let Aminus : Finset W := Aminus_sub.map embC
    have hAp_sub : Aplus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    have hAm_sub : Aminus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    have excluded (r : ↥(core D)) (hr : r ∈ ({i,j} : Finset ↥(core D))) : r.val ∉ Aplus := by
      intro mem
      obtain ⟨p,hp,eq⟩ := Finset.mem_map.mp mem
      have same : lift p = r := Subtype.ext eq
      obtain ⟨l,hl,par⟩ := Finset.mem_image.mp hp
      have h := Finset.subset_biUnion_of_mem choices (mem_filter.mp hl).1
      have le := Finset.card_le_card h
      rw [←hUS_eq] at le
      have hout := (mem_filter.mp hl).2
      change isOut l at hout
      simp only [choices,hout,↓reduceIte,par] at le
      have total := hsplit_out p
      have inner := hused_deg p
      have deg := high r hr
      change n-1 ≤ (univ.filter (G.Adj (g r))).card at deg
      have hrw : fc p = g r := congrArg g same
      rw [←hrw] at deg
      have hcand : k ≤ (F.filter (G.Adj (fc p))).card := by omega
      have hle7 : U_S.card < k := by omega
      exact (Nat.not_lt_of_ge (hcand.trans le)) hle7
    -- 5. Key bound: for every p ∈ Aplus_sub, |N^-_G(fc p) ∩ used| ≤ a - d - 1,
    --    and for every q ∈ Aminus_sub, |N^+_G(fc q) ∩ used| ≤ a - d - 1!
    have hin_used_le : ∀ p ∈ Aplus_sub,
        (used.filter (fun u => G.Adj u (fc p))).card ≤ a - d - 1 := by
      intro p hp
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      have hch_eq : (choices lp).card = (F.filter (G.Adj (fc p))).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par]
      have h1 := hsplit_out p
      have h2 := hused_deg p
      have h3 := (hSemi (fc p)).1
      omega
    have hout_used_le : ∀ q ∈ Aminus_sub,
        (used.filter (G.Adj (fc q))).card ≤ a - d - 1 := by
      intro q hq
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hq
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u (fc q))).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par]
      have h1 := hsplit_in q
      have h2 := hused_deg q
      have h3 := (hSemi (fc q)).2
      omega
    -- A cap on each parent's internal degree bounds the size of each sign class.
    have cap (B : Finset Csub) (R : V → V → Prop) [DecidableRel R]
        (tally : ∀ H : Finset V, 2*(∑ x ∈ H, (H.filter (R x)).card) = H.card*(H.card-1))
        (bound : ∀ q ∈ B, (used.filter (R (fc q))).card ≤ a-d-1) :
        B.card ≤ 2*(a-d-1)+1 := by
      let H := B.image fc
      have hs : H ⊆ used := Finset.image_subset_image (Finset.subset_univ _)
      have hcard : H.card = B.card := Finset.card_image_of_injective _ hfc_inj
      have le : (∑ x ∈ H, (H.filter (R x)).card) ≤ ∑ _x ∈ H, (a-d-1) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (bound q hq)
      simp only [Finset.sum_const,smul_eq_mul] at le
      have count := tally H
      rw [hcard] at le count
      apply parent_bound B.card (a-d-1) 0
      have assoc : 2*B.card*(a-d-1) = 2*(B.card*(a-d-1)) := Nat.mul_assoc _ _ _
      omega
    have capP : Aplus.card ≤ 2*(a-d-1)+1 := by
      rw [Finset.card_map]; exact cap Aplus_sub (fun x y => G.Adj y x) (two_mul_sum_inDeg_finset hG) hin_used_le
    have capM : Aminus.card ≤ 2*(a-d-1)+1 := by
      rw [Finset.card_map]; exact cap Aminus_sub G.Adj (two_mul_sum_outDeg_finset hG) hout_used_le
    -- 9. Bound Splus.card and Sminus.card by leaf counts of Aplus and Aminus!
    let embL : Lsub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    have hSp_le : Splus.card ≤ ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Splus.map embL ⊆ Aplus.biUnion (fun p => Lset.filter (fun l => D.Adj p l)) := by
        intro w hw
        obtain ⟨l, hlSp, rfl⟩ := Finset.mem_map.mp hw
        have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSp, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlOut⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    have hSm_le : Sminus.card ≤ ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Sminus.map embL ⊆ Aminus.biUnion (fun q => Lset.filter (fun l => D.Adj l q)) := by
        intro w hw
        obtain ⟨l, hlSm, rfl⟩ := Finset.mem_map.mp hw
        have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
        have hlIn : D.Adj l.val (parent l).val := by
          rcases adj_or_rev_orient hO (hparent l) with h1 | h2
          · exact h1
          · exact absurd h2 hlNout
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSm, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlIn⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    change Splus.card ≤ ∑ p ∈ Aplus, pos D p at hSp_le
    change Sminus.card ≤ ∑ p ∈ Aminus, neg D p at hSm_le
    have ni := excluded i (by simp)
    have nj := excluded j (by simp)
    have diff : i.val ≠ j.val := fun e => hij (Subtype.ext e)
    have sub : Aplus ⊆ (Cset.erase i.val).erase j.val := fun v hv =>
      mem_erase.mpr ⟨fun e => nj (e ▸ hv),mem_erase.mpr ⟨fun e => ni (e ▸ hv),hAp_sub hv⟩⟩
    have e1 := add_sum_erase Cset (pos D) i.property
    have e2 := add_sum_erase (Cset.erase i.val) (pos D) (mem_erase.mpr ⟨diff.symm,j.property⟩)
    have upper := sum_le_sum_of_subset (f := pos D) sub
    have mTot := sum_le_sum_of_subset (f := neg D) hAm_sub
    change (∑ p ∈ Cset, pos D p) = P at hp4
    change (∑ p ∈ Cset, neg D p) = Q at hm4
    have sizeP : Splus.card ≤ Aplus.card := hSp_le.trans (by
      calc _ ≤ ∑ _p ∈ Aplus, 1 := sum_le_sum fun p hp => by have := hunit p (hAp_sub hp); omega
           _ = _ := by simp)
    have sizeM : Sminus.card ≤ Aminus.card := hSm_le.trans (by
      calc _ ≤ ∑ _p ∈ Aminus, 1 := sum_le_sum fun p hp => by have := hunit p (hAm_sub hp); omega
           _ = _ := by simp)
    dsimp only [a] at capP capM hd_lt_a
    have pu := sizeP.trans capP
    have qu := sizeM.trans capM
    have cases' : P=4 ∧ d=2 ∧ Sminus.card=3 := by
      rcases profile with ⟨p,q⟩|⟨p,q⟩ <;> omega
    obtain ⟨xp,dd,sm⟩ := cases'
    have mg : 2 < Aminus_sub.card := by rw [← Finset.card_map (f:=embC)]; change 2<Aminus.card; omega
    obtain ⟨b,c,e,hb,hc',he,bc,be,ce⟩ := Finset.two_lt_card_iff.mp mg
    have cand (q : Csub) (hq : q∈Aminus_sub) :
        0<neg D (lift q).val ∧ F.filter (fun z => G.Adj z (fc q)) ⊆ U_S := by
      obtain ⟨l,hl,par⟩ := Finset.mem_image.mp hq
      have hnout : ¬isOut l := (Finset.mem_filter.mp hl).2
      have ein : D.Adj l.val (parent l).val := (adj_or_rev_orient hO (hparent l)).resolve_right hnout
      have ll : l.val∈leaves D := (hL_iff _).mpr l.property
      subst q
      constructor
      · exact Finset.card_pos.mpr ⟨l.val,Finset.mem_filter.mpr ⟨ll,ein⟩⟩
      · have sub := Finset.subset_biUnion_of_mem choices (Finset.mem_filter.mp hl).1
        rw [←hUS_eq] at sub
        simpa only [choices,hnout,↓reduceIte] using sub
    let R (v w : V) := decide (G.Adj v w)
    have opp (x y : V) (ne : x≠y) : R x y = !(R y x) := by
      by_cases h : G.Adj y x <;> simp [R,(hG.2 x y ne),h]
    have tally (A : Finset V) (f : V → Prop) [DecidablePred f] :
        A.toList.countP (fun v => decide (f v)) = (A.filter f).card := by
      rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (List.filter_sublist.nodup A.nodup_toList)]
      congr 1; ext v; simp
    have usedmem (q : Csub) : fc q ∈ used := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have facts (v : V) (hv : v=fc b ∨ v=fc c ∨ v=fc e) :
        v ∈ used ∧ 3+(used.filter (G.Adj v)).card ≤ (F.filter (fun z => G.Adj z v)).card ∧
          F.filter (fun z => G.Adj z v) ⊆ U_S := by
      have each (q : Csub) (qh : q ∈ Aminus_sub) :
          fc q ∈ used ∧ 3+(used.filter (G.Adj (fc q))).card ≤ (F.filter (fun z => G.Adj z (fc q))).card ∧
          F.filter (fun z => G.Adj z (fc q)) ⊆ U_S := by
        refine ⟨usedmem _,?_,(cand q qh).2⟩
        have := hsplit_in q; have := hused_deg q; have := (hs (fc q)).2; omega
      rcases hv with rfl|rfl|rfl
      · exact each b hb
      · exact each c hc'
      · exact each e he
    have bad := hallTriangle R opp used.toList F.toList U_S.toList F.nodup_toList
      (fun x => by by_cases h : x∈used <;> simp [F,h])
      (by rw [Finset.length_toList]; omega)
      (fc b) (fc c) (fc e) (fun x => bc (hfc_inj x)) (fun x => be (hfc_inj x)) (fun x => ce (hfc_inj x))
      (fun v hv => Finset.mem_toList.mpr (facts _ hv).1)
      (fun v hv => by simpa only [R,tally] using (facts v hv).2.1)
      (fun v hv z hz => by
        obtain ⟨hz',arc⟩ := List.mem_filter.mp hz
        exact Finset.mem_toList.mpr ((facts _ hv).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_toList.mp hz',of_decide_eq_true arc⟩)))
    apply safe xp (lift b) (lift c) (lift e) (cand _ hb).1 (cand _ hc').1 (cand _ he).1
    simpa only [R,decide_eq_true_eq] using bad
  -- Apply Hall's Marriage Theorem!
  obtain ⟨gL, hgL_inj, hgL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  have hgL_F : ∀ l : Lsub, gL l ∉ used := by
    intro l
    have h := hgL_mem l
    by_cases ho : isOut l
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
  have hgL_out : ∀ l : Lsub, isOut l → G.Adj (fc (parent l)) (gL l) := by
    intro l ho
    have h := hgL_mem l
    simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  have hgL_in : ∀ l : Lsub, D.Adj l.val (parent l).val → G.Adj (gL l) (fc (parent l)) := by
    intro l hin
    have hno : ¬ isOut l := (hO.2 _ _ (hparent l)).mp hin
    have h := hgL_mem l
    simp only [choices, hno, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  -- Glue core embedding fc and leaf matching gL!
  let g : W → V := fun w => if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc_ne (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ hxy)).elim
    · let l : Lsub := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ hxy) (hparent l)
      have e' : (⟨y, hy⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ hxy
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_in l h'
    · let l : Lsub := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ hxy).symm (hparent l)
      have e' : (⟨x, hx⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : isOut l := by change D.Adj (parent l).val y; rwa [← e]
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_out l h'
    · simp only [g, hx, hy, ↓reduceDIte]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  · intro x y hEq
    change g x = g y at hEq
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hgL_inj hEq)
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let y_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨y, hy⟩
      exact (hgL_F ⟨x, hx⟩ (hEq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ y_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let x_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨x, hx⟩
      exact (hgL_F ⟨y, hy⟩ (hEq.symm ▸ Finset.mem_image_of_mem fc (Finset.mem_univ x_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfc_inj hEq)





end Sumner.Seven.Repair
#print axioms Sumner.Seven.Repair.embeds_seven_pinned
