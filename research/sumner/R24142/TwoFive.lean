import Eight
import GrowFive
open Sumner.Eight
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient degree_sum_finset core_isTree leaf_parent_exists
  exists_outDeg_ge_n_sub_one exists_inDeg_ge_n_sub_one no_adjacent_leaves unique_neighbor
  adj_or_rev_tourn not_adj_rev_tourn ne_of_adj_tourn two_mul_sum_inDeg_finset two_mul_sum_outDeg_finset
  embeds_of_master_hall_criterion leaf_partition_sum from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Seven.Five
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj]

variable {D G} {n : ℕ} (hn : 2 ≤ n) (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2*n-2) (hG : G.IsTournament) (hc : 2 ≤ n-(leaves D).card)

private theorem dropOne {α : Type} [DecidableEq α] (f : α → ℕ) {C A : Finset α}
    (sub : A ⊆ C) {r : α} (hr : r ∈ C) (pos : 0 < f r) (away : r ∉ A) :
    (∑ p ∈ A, f p) < ∑ p ∈ C, f p := by
  have small : A ⊆ C.erase r := fun p hp => mem_erase.mpr ⟨fun eq => away (eq ▸ hp),sub hp⟩
  have le := sum_le_sum_of_subset (f := f) small
  have eq := add_sum_erase C f hr
  omega

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
private theorem fiveFromSeven (K T U : Finset V) (hG : G.IsTournament) (hc : T.card = 5)
    (sub : T ⊆ K) (hu : U.card ≤ 5)
    (cut : ∀ v ∈ T, (K.filter (G.Adj v)).card ≤ 2)
    (supply : ∀ v ∈ T, K.card + 2 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (choices : ∀ v ∈ T, ((Finset.univ \ K).filter (fun u => G.Adj u v)) ⊆ U) :
    five G T := by
  classical
  let b (v : V) := (T.filter (G.Adj v)).card
  have le (v) (hv : v ∈ T) : b v ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (cut _ hv)
  have total := two_mul_sum_outDeg_finset hG T
  change 2*(∑ v ∈ T, b v) = T.card*(T.card-1) at total
  rw [hc] at total
  have reg (v) (hv : v ∈ T) : b v = 2 := by
    have e := Finset.add_sum_erase T b hv
    have l : ∑ u ∈ T.erase v, b u ≤ ∑ _u ∈ T.erase v, 2 := Finset.sum_le_sum fun u h => le _ (Finset.mem_erase.mp h).2
    simp [Finset.card_erase_of_mem hv,hc] at l
    have := le v hv
    omega
  have eqInside (v) (hv : v ∈ T) : T.filter (G.Adj v) = K.filter (G.Adj v) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ sub) (by have := cut v hv; have := reg v hv; change (T.filter (G.Adj v)).card = 2 at this; omega)
  have eqOutside (v) (hv : v ∈ T) : (Finset.univ \ K).filter (fun u => G.Adj u v) = U := by
    refine Finset.eq_of_subset_of_card_le (choices _ hv) ?_
    have eq := degree_sum_finset hG K v (sub hv)
    rw [←eqInside v hv] at eq
    have hr := reg v hv
    change (T.filter (G.Adj v)).card = 2 at hr
    have part := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun u => G.Adj u v)) (p := fun z => z ∈ K)
    have e1 : (Finset.univ.filter (fun u => G.Adj u v)).filter (fun z => z ∈ K) = K.filter (fun u => G.Adj u v) := by ext; simp [and_comm]
    have e2 : (Finset.univ.filter (fun u => G.Adj u v)).filter (fun z => z ∉ K) = (Finset.univ \ K).filter (fun u => G.Adj u v) := by ext; simp [and_comm]
    rw [e1,e2] at part
    have := supply v hv
    omega
  refine ⟨hc,?_,balancedCuts T hG hc reg,reg⟩
  intro z hz p hp q hq
  have nz (v) (hv : v ∈ T) : v ≠ z := fun eq => hz (eq ▸ hv)
  have same : G.Adj z p ↔ G.Adj z q := by
    by_cases hK : z ∈ K
    · have forced (v) (hv : v ∈ T) : G.Adj z v := by
        apply (hG.2 _ _ (nz v hv).symm).mpr
        intro bad
        have mem : z ∈ K.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hK,bad⟩
        rw [←eqInside v hv] at mem
        exact hz (Finset.mem_filter.mp mem).1
      exact iff_of_true (forced _ hp) (forced _ hq)
    · have iffU (v) (hv : v ∈ T) : G.Adj z v ↔ z ∈ U := by
        rw [←eqOutside v hv]; simp [hK]
      exact (iffU _ hp).trans (iffU _ hq).symm
  exact ⟨same,(hG.2 _ _ (nz p hp)).trans (same.not.trans (hG.2 _ _ (nz q hq)).symm)⟩

end
set_option maxHeartbeats 2400000 in
include hn hW hD hV hG hc in
theorem embeds_two_five (hk7 : (leaves D).card = 7)
    (hs : semi G (n-5)) (hunit : ∀ v ∈ core D, pos D v + neg D v ≤ 1)
    (hp2 : (∑ v ∈ core D, pos D v) = 2) (hm5 : (∑ v ∈ core D, neg D v) = 5) : Embeds D G := by
  classical
  let a : ℕ := 4
  let signOut := true
  have hSemi : semi G (n-1-a) := by simpa [a,Nat.sub_sub] using hs
  have hcore2 := hc
  obtain ⟨r0,hr0C,hr0pos⟩ := supported (f := pos D) (C := core D) (by omega)
  have hr0_core := (Finset.mem_filter.mp hr0C).2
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
  have hr0_deg : T.degree r0 ≠ 1 := by rw [hdeg_eq]; exact hr0_core
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨r0, hr0_deg⟩⟩
  have hTc := core_isTree T hT hc_ne
  choose parent hparent using leaf_parent_exists T hT hc_ne
  let Dc : Digraph ({w : W | T.degree w ≠ 1} : Set W) := ⟨fun u v => D.Adj u.val v.val⟩
  have hDc : IsOrientedTree Dc :=
    ⟨T.induce ({w : W | T.degree w ≠ 1} : Set W), hTc,
     fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hcard_core : Fintype.card ({w : W | T.degree w ≠ 1} : Set W) = m :=
    Fintype.card_of_subtype Cset (fun w => hC_iff w)
  -- Choose anchor vertex v0 in V with degree >= n - 1 in direction signOut
  have hex_v0 : ∃ v0 : V,
      (signOut = true → n - 1 ≤ (Finset.univ.filter (G.Adj v0)).card) ∧
      (signOut = false → n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u v0)).card) := by
    by_cases hso : signOut = true
    · obtain ⟨v0, hv0⟩ := exists_outDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun _ => hv0, fun hf => by rw [hso] at hf; cases hf⟩
    · obtain ⟨v0, hv0⟩ := exists_inDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun ht => absurd ht hso, fun _ => hv0⟩
  obtain ⟨v0, hv0_out, hv0_in⟩ := hex_v0
  let r0_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨r0, hr0_deg⟩
  let K := univ.filter (fun w : {w : W | T.degree w ≠ 1} => 0<neg D w.val)
  have kval : K.card=5 := by
    let lift' (w : ↥(core D)) : {w : W | T.degree w ≠ 1} := ⟨w.val,(hC_iff _).mp w.property⟩
    let src := univ.filter (fun w : ↥(core D) => 0<neg D w.val)
    have im : src.image lift'=K := by
      ext w; constructor
      · intro h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      · intro h; exact mem_image.mpr ⟨⟨w.val,(hC_iff _).mpr w.property⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩
    rw [←im,card_image_of_injective _ (show Function.Injective lift' from fun _ _ h => Subtype.ext (congrArg (fun w : {w : W | T.degree w ≠ 1} => w.val) h))]
    rw [←hm5,←sum_attach (core D) (neg D)]
    dsimp only [src]; rw [card_filter]
    apply sum_congr rfl; intro x hx; have := hunit x.val x.property; split <;> omega
  let rootSet : Finset {w : W | T.degree w ≠ 1} := {r0_sub}
  have ori : Dc.IsOrientation (T.induce {w | T.degree w ≠ 1}) :=
    ⟨fun _ _ h => hO.1 _ _ h,fun _ _ e => hO.2 _ _ e⟩
  obtain ⟨f,hf_inj,root,hf_avoid⟩ := regrowFive hTc ori
    (show semi G (Fintype.card {w : W | T.degree w ≠ 1}+1) from fun v =>
      ⟨(show Fintype.card {w : W | T.degree w ≠ 1}+1≤n-5 by omega).trans (hs v).1,
        (show Fintype.card {w : W | T.degree w ≠ 1}+1≤n-5 by omega).trans (hs v).2⟩)
    hG K kval r0_sub rootSet (mem_singleton_self _)
    (by intro x hx; have eq := mem_singleton.mp hx; subst x; exact ⟨.nil,by simp [rootSet]⟩)
    (fun _ => v0) (by intro x hx y hy _; exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
    (by intro h; have := card_le_card h; simp [rootSet,kval] at this)
    (by intro x hx y hy arc; have eq := (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
        exact False.elim ((ori.1 _ _ arc).ne eq))
  have hf_r0 := root r0_sub (mem_singleton_self _)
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
    -- 4. Pinned r0 exclusion
    have hr0_not_Ap : signOut = true → r0 ∉ Aplus := by
      intro hso hr0mem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_map.mp hr0mem
      have hpr0 : p = r0_sub := Subtype.ext hpeq
      subst hpr0
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hfc_r0 : fc r0_sub = v0 := hf_r0
      have hv0_deg := hv0_out hso
      have h1 := hsplit_out r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_r0] at h1 h2
      have hch_eq : (choices lp).card = (F.filter (G.Adj v0)).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par, hfc_r0]
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      omega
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
    have pDrop := dropOne (pos D) hAp_sub hr0C hr0pos (hr0_not_Ap rfl)
    have mTot := Finset.sum_le_sum_of_subset (f := neg D) hAm_sub
    change (∑ p ∈ Cset, pos D p) = 2 at hp2
    change (∑ p ∈ Cset, neg D p) = 5 at hm5
    have sizeP : Splus.card ≤ Aplus.card := hSp_le.trans (by
      calc _ ≤ ∑ _p ∈ Aplus, 1 := sum_le_sum fun p hp => by have := hunit p (hAp_sub hp); omega
           _ = _ := by simp)
    have sizeM : Sminus.card ≤ Aminus.card := hSm_le.trans (by
      calc _ ≤ ∑ _p ∈ Aminus, 1 := sum_le_sum fun p hp => by have := hunit p (hAm_sub hp); omega
           _ = _ := by simp)
    dsimp only [a] at capP capM hd_lt_a
    have residual : d=1 ∧ Aminus.card=5 ∧ (∑ p ∈ Aminus, neg D p)=5 := by omega
    let H := Aminus_sub.image fc
    have cardH : H.card = 5 := by
      rw [show H.card = Aminus_sub.card from Finset.card_image_of_injective _ hfc_inj]
      simpa [Aminus] using residual.2.1
    have cover (p : Csub) (hp : 0 < neg D p.val) : p ∈ Aminus_sub := by
      by_contra hnmem
      have pn : p.val ∉ Aminus := by
        rintro hh; obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hh
        exact hnmem ((Subtype.ext he : q = p) ▸ hq)
      have h := dropOne (neg D) hAm_sub ((hC_iff _).mpr p.property) hp pn
      omega
    have hModule : five G H := by
      apply fiveFromSeven used H U_S hG cardH
      · exact Finset.image_subset_image (Finset.subset_univ _)
      · omega
      · intro v hv
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
        have h := hout_used_le q hq
        simpa [a,residual.1] using h
      · intro v _
        have h := (hs v).2
        rw [hused_card]; omega
      · intro v hv
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hq
        have hOut := (Finset.mem_filter.mp hl).2
        have hIn := (Finset.mem_filter.mp hl).1
        rw [hUS_eq]
        have sub := Finset.subset_biUnion_of_mem choices hIn
        simpa [choices,hOut,F] using sub
    exact hf_avoid H hModule (fun w hw => Finset.mem_image_of_mem _ (cover w (mem_filter.mp hw).2))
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




private abbrev rev {α : Type} (G : Digraph α) : Digraph α := ⟨fun x y => G.Adj y x⟩
include hn hW hD hV hG hc in
theorem embeds_two_five_both (hk : (leaves D).card=7) (hs : semi G (n-5))
    (unit : ∀ w ∈ core D, pos D w + neg D w ≤ 1)
    (profile : (∑ w ∈ core D, pos D w)=2 ∨ (∑ w ∈ core D, pos D w)=5) : Embeds D G := by
  classical
  have part := leaf_partition_sum D hW hD hc
  change (leaves D).card = ∑ p ∈ core D, (pos D p + neg D p) at part
  rw [sum_add_distrib] at part
  rcases profile with hp|hp
  · exact embeds_two_five hn hW hD hV hG hc hk hs unit hp (by omega)
  · have hm : (∑ w ∈ core D, neg D w)=2 := by omega
    let : DecidableRel (rev G).Adj := fun x y => inferInstanceAs (Decidable (G.Adj y x))
    let : DecidableRel (rev D).Adj := fun x y => inferInstanceAs (Decidable (D.Adj y x))
    have hgr : (rev G).IsTournament := ⟨hG.1,fun x y h => hG.2 y x h.symm⟩
    have l : leaves (rev D) = leaves D := by
      ext x; simp only [leaves,mem_filter,mem_univ,true_and]; simp only [or_comm]
    have c : core (rev D) = core D := by
      ext x; simp only [core,mem_filter,mem_univ,true_and]; simp only [or_comm]
    have p (x : W) : pos (rev D) x = neg D x := by unfold pos neg; rw [l]
    have q (x : W) : neg (rev D) x = pos D x := by unfold pos neg; rw [l]
    have tr : IsOrientedTree (rev D) := by
      obtain ⟨T,ht,ho⟩ := hD
      exact ⟨T,ht,(fun x y h => (ho.1 y x h).symm),fun x y e => ho.2 y x e.symm⟩
    obtain ⟨f,inj⟩ := embeds_two_five hn hW tr hV hgr (by rwa [l]) (by rwa [l])
      (fun x => ⟨(hs x).2,(hs x).1⟩) (by simpa only [c,p,q,Nat.add_comm] using unit)
      (by simpa only [c,p] using hm) (by simpa only [c,q] using hp)
    exact ⟨⟨f.toFun,fun {_ _} h => f.map_adj' h⟩,inj⟩
end Sumner.Seven.Five
#check Sumner.Seven.Five.embeds_two_five_both
#print axioms Sumner.Seven.Five.embeds_two_five_both
