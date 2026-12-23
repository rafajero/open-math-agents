import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel

/-!
# CL-KOTZIG-R5.T8

If some vertex `h` of a tree with `n` edges has at least `(n - 1) / 2` leaf
neighbours, the tree satisfies the conclusion of Kotzig's conjecture.

Written by Claude for @rafajero and validated by GPT.
Original was uncompiled by the author. Validated locally by GPT with Lean
and Mathlib v4.33.1. The exact integral condition is n ≤ 2 * leaf_count + 1.

`decomposition_of_differences` is copied from
`reductions/KotzigConjecture.kotzig_conjecture.R2.lean`, credit @perturbedmuffin.
The rest is new code. The greedy step follows the usual counting argument.
-/

namespace CLKotzigR5

open SimpleGraph

/-! ## Cyclic length -/

/-- Cyclic distance to zero. -/
def len {N : ℕ} (d : ZMod N) : ℕ := d.valMinAbs.natAbs

theorem len_eq_iff {N : ℕ} (a b : ZMod N) : len a = len b ↔ a = b ∨ a = -b :=
  ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs

theorem len_neg {N : ℕ} (a : ZMod N) : len (-a) = len a :=
  ZMod.natAbs_valMinAbs_neg a

theorem len_le {n : ℕ} (d : ZMod (2 * n + 1)) : len d ≤ n := by
  have h : len d ≤ (2 * n + 1) / 2 := ZMod.natAbs_valMinAbs_le d
  omega

theorem len_pos {N : ℕ} {d : ZMod N} (hd : d ≠ 0) : 1 ≤ len d := by
  have h : len d ≠ 0 := by
    intro h0
    exact hd ((ZMod.valMinAbs_eq_zero d).mp (Int.natAbs_eq_zero.mp h0))
  omega

theorem len_natCast {n i : ℕ} (hi : i ≤ n) : len ((i : ℕ) : ZMod (2 * n + 1)) = i := by
  have h : ((i : ℕ) : ZMod (2 * n + 1)).valMinAbs = (i : ℤ) :=
    ZMod.valMinAbs_natCast_of_le_half (by omega)
  exact (congrArg Int.natAbs h).trans (Int.natAbs_natCast i)

theorem natCast_ne_neg {n i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) :
    ((i : ℕ) : ZMod (2 * n + 1)) ≠ -((i : ℕ) : ZMod (2 * n + 1)) := by
  intro h
  have h2 : ((i + i : ℕ) : ZMod (2 * n + 1)) = 0 := by
    rw [Nat.cast_add]
    exact eq_neg_iff_add_eq_zero.mp h
  have h3 : 2 * n + 1 ∣ i + i := (ZMod.natCast_eq_zero_iff _ _).mp h2
  have h4 := Nat.le_of_dvd (by omega) h3
  omega

/-! ## Greedy labelling of the core -/

/-- A partial labelling on `W`, rooted at `h`, with parent map `p`. No label is the
opposite of another one, and the edges `p v - v` have distinct cyclic lengths. -/
structure Good {V : Type} [DecidableEq V] (T : SimpleGraph V) (n : ℕ) (h : V)
    (W : Finset V) (x : V → ZMod (2 * n + 1)) (p : V → V) : Prop where
  root : x h = 0
  inj : ∀ u ∈ W, ∀ v ∈ W, x u = x v → u = v
  opp : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → x u ≠ -x v
  par : ∀ v ∈ W, v ≠ h → p v ∈ W ∧ T.Adj (p v) v
  dist : ∀ u ∈ W, ∀ v ∈ W, u ≠ h → v ≠ h →
    len (x u - x (p u)) = len (x v - x (p v)) → u = v

theorem extend {V : Type} [DecidableEq V] (T : SimpleGraph V) (n : ℕ) (h : V)
    (W : Finset V) (x : V → ZMod (2 * n + 1)) (p : V → V) (hG : Good T n h W x p)
    (hh : h ∈ W) (hcard : 4 * W.card ≤ 2 * n + 2)
    (u v : V) (hu : u ∈ W) (hv : v ∉ W) (huv : T.Adj u v) :
    ∃ x' p', Good T n h (insert v W) x' p' := by
  classical
  let δ : V → ZMod (2 * n + 1) := fun w => x w - x (p w)
  let F₁ := W.image x
  let F₂ := W.image (fun w => -x w)
  let F₃ := (W.erase h).image (fun w => x u + δ w)
  let F₄ := (W.erase h).image (fun w => x u - δ w)
  have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨h, hh⟩
  have he : (W.erase h).card = W.card - 1 := Finset.card_erase_of_mem hh
  have c₁ : F₁.card ≤ W.card := Finset.card_image_le
  have c₂ : F₂.card ≤ W.card := Finset.card_image_le
  have c₃ : F₃.card ≤ (W.erase h).card := Finset.card_image_le
  have c₄ : F₄.card ≤ (W.erase h).card := Finset.card_image_le
  have d₁ := Finset.card_union_le F₁ F₂
  have d₂ := Finset.card_union_le (F₁ ∪ F₂) F₃
  have d₃ := Finset.card_union_le (F₁ ∪ F₂ ∪ F₃) F₄
  have huniv : (Finset.univ : Finset (ZMod (2 * n + 1))).card = 2 * n + 1 := by
    rw [Finset.card_univ]
    exact ZMod.card _
  have hlt : (F₁ ∪ F₂ ∪ F₃ ∪ F₄).card <
      (Finset.univ : Finset (ZMod (2 * n + 1))).card := by
    omega
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have y₁ : ∀ w ∈ W, y ≠ x w := by
    intro w hw hyw
    apply hy
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨w, hw, hyw.symm⟩)))
  have y₂ : ∀ w ∈ W, y ≠ -x w := by
    intro w hw hyw
    apply hy
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨w, hw, hyw.symm⟩)))
  have y₃ : ∀ w ∈ W, w ≠ h → y ≠ x u + δ w := by
    intro w hw hwh hyw
    apply hy
    simp only [Finset.mem_union]
    exact Or.inl (Or.inr
      (Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwh, hw⟩, hyw.symm⟩))
  have y₄ : ∀ w ∈ W, w ≠ h → y ≠ x u - δ w := by
    intro w hw hwh hyw
    apply hy
    simp only [Finset.mem_union]
    exact Or.inr
      (Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwh, hw⟩, hyw.symm⟩)
  have hne : ∀ w ∈ W, w ≠ v := fun w hw hwv => hv (hwv ▸ hw)
  let x' := Function.update x v y
  let p' := Function.update p v u
  have xv : x' v = y := Function.update_self v y x
  have pv : p' v = u := Function.update_self v u p
  have xW : ∀ w ∈ W, x' w = x w := fun w hw => Function.update_of_ne (hne w hw) y x
  have pW : ∀ w ∈ W, p' w = p w := fun w hw => Function.update_of_ne (hne w hw) u p
  have hhv : h ≠ v := hne h hh
  have δv : x' v - x' (p' v) = y - x u := by rw [xv, pv, xW u hu]
  have δW : ∀ w ∈ W, w ≠ h → x' w - x' (p' w) = δ w := by
    intro w hw hwh
    change x' w - x' (p' w) = x w - x (p w)
    rw [pW w hw, xW w hw, xW (p w) (hG.par w hw hwh).1]
  have hnew : ∀ w ∈ W, w ≠ h → len (y - x u) ≠ len (δ w) := by
    intro w hw hwh hl
    rcases (len_eq_iff _ _).mp hl with h1 | h1
    · apply y₃ w hw hwh
      rw [← h1]
      abel
    · apply y₄ w hw hwh
      rw [sub_eq_add_neg, ← h1]
      abel
  refine ⟨x', p', ?_, ?_, ?_, ?_, ?_⟩
  · rw [xW h hh]
    exact hG.root
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with ha' | ha' <;>
      rcases Finset.mem_insert.mp hb with hb' | hb'
    · exact ha'.trans hb'.symm
    · rw [ha', xv, xW b hb'] at hab
      exact absurd hab (y₁ b hb')
    · rw [hb', xv, xW a ha'] at hab
      exact absurd hab.symm (y₁ a ha')
    · rw [xW a ha', xW b hb'] at hab
      exact hG.inj a ha' b hb' hab
  · intro a ha b hb hne' hab
    rcases Finset.mem_insert.mp ha with ha' | ha' <;>
      rcases Finset.mem_insert.mp hb with hb' | hb'
    · exact hne' (ha'.trans hb'.symm)
    · rw [ha', xv, xW b hb'] at hab
      exact y₂ b hb' hab
    · rw [hb', xv, xW a ha'] at hab
      apply y₂ a ha'
      rw [hab, neg_neg]
    · rw [xW a ha', xW b hb'] at hab
      exact hG.opp a ha' b hb' hne' hab
  · intro a ha hah
    rcases Finset.mem_insert.mp ha with ha' | ha'
    · rw [ha', pv]
      exact ⟨Finset.mem_insert_of_mem hu, huv⟩
    · rw [pW a ha']
      exact ⟨Finset.mem_insert_of_mem (hG.par a ha' hah).1, (hG.par a ha' hah).2⟩
  · intro a ha b hb hah hbh hab
    rcases Finset.mem_insert.mp ha with ha' | ha' <;>
      rcases Finset.mem_insert.mp hb with hb' | hb'
    · rw [ha', hb']
    · rw [ha', δv, δW b hb' hbh] at hab
      exact absurd hab (hnew b hb' hbh)
    · rw [hb', δv, δW a ha' hah] at hab
      exact absurd hab.symm (hnew a ha' hah)
    · rw [δW a ha' hah, δW b hb' hbh] at hab
      exact hG.dist a ha' b hb' hah hbh hab

theorem grow {V : Type} [DecidableEq V] (T : SimpleGraph V) (n : ℕ) (h : V)
    (C : Finset V) (hhC : h ∈ C) (hcard : 4 * C.card ≤ 2 * n + 6)
    (hcross : ∀ W ⊆ C, h ∈ W → W ≠ C → ∃ u ∈ W, ∃ v ∈ C, v ∉ W ∧ T.Adj u v) :
    ∃ x p, Good T n h C x p := by
  have key : ∀ m : ℕ, m + 1 ≤ C.card →
      ∃ W ⊆ C, h ∈ W ∧ W.card = m + 1 ∧ ∃ x p, Good T n h W x p := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨{h}, Finset.singleton_subset_iff.mpr hhC, Finset.mem_singleton_self h,
        Finset.card_singleton h, fun _ => 0, fun _ => h, rfl, ?_, ?_, ?_, ?_⟩
      · intro a ha b hb _
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      · intro a ha b hb hab _
        exact hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
      · intro a ha hah
        exact absurd (Finset.mem_singleton.mp ha) hah
      · intro a ha b hb _ _ _
        exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
    | succ m ih =>
      intro hm
      obtain ⟨W, hWC, hhW, hWcard, x, p, hG⟩ := ih (by omega)
      have hWne : W ≠ C := by
        intro hEq
        rw [hEq] at hWcard
        omega
      obtain ⟨u, hu, v, hvC, hvW, huv⟩ := hcross W hWC hhW hWne
      obtain ⟨x', p', hG'⟩ := extend T n h W x p hG hhW (by omega) u v hu hvW huv
      refine ⟨insert v W, Finset.insert_subset hvC hWC, Finset.mem_insert_of_mem hhW, ?_,
        x', p', hG'⟩
      rw [Finset.card_insert_of_notMem hvW, hWcard]
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨h, hhC⟩
  obtain ⟨W, hWC, -, hWcard, x, p, hG⟩ := key (C.card - 1) (by omega)
  have hWC' : W = C := Finset.eq_of_subset_of_card_le hWC (by omega)
  rw [hWC'] at hG
  exact ⟨x, p, hG⟩

/-! ## Leaves at one vertex -/

theorem cover_zmod {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (hT : T.Connected) (n : ℕ) (hV : Fintype.card V = n + 1) (h : V) (L : Finset V)
    (hL : ∀ v ∈ L, T.Adj h v ∧ ∀ w, T.Adj v w → w = h) (hcard : n ≤ 2 * L.card + 1) :
    ∃ g : V → ZMod (2 * n + 1), Function.Injective g ∧
      ∀ d : ZMod (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g v - g u = d := by
  classical
  let C : Finset V := Finset.univ \ L
  have memC : ∀ v, v ∈ C ↔ v ∉ L := by
    intro v
    simp [C]
  have hhL : h ∉ L := fun hh => T.loopless.irrefl h (hL h hh).1
  have hhC : h ∈ C := (memC h).mpr hhL
  have hCL : C.card + L.card = n + 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    rw [Finset.card_univ, hV] at h1
    exact h1
  have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨h, hhC⟩
  have hcross : ∀ W ⊆ C, h ∈ W → W ≠ C → ∃ u ∈ W, ∃ v ∈ C, v ∉ W ∧ T.Adj u v := by
    intro W hWC hhW hWne
    obtain ⟨v₀, hv₀C, hv₀W⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hWC, hWne⟩)
    let S : Set V := {v | v ∈ W ∨ v ∈ L}
    have hhS : h ∈ S := Or.inl hhW
    have hv₀S : v₀ ∉ S := by
      intro h0
      rcases (show v₀ ∈ W ∨ v₀ ∈ L from h0) with h1 | h1
      · exact hv₀W h1
      · exact (memC v₀).mp hv₀C h1
    obtain ⟨q⟩ := hT.preconnected h v₀
    obtain ⟨d, -, hd₁, hd₂⟩ := q.exists_boundary_dart S hhS hv₀S
    have hsnd : d.snd ∉ W ∧ d.snd ∉ L :=
      not_or.mp (show ¬ (d.snd ∈ W ∨ d.snd ∈ L) from hd₂)
    rcases (show d.fst ∈ W ∨ d.fst ∈ L from hd₁) with h1 | h1
    · exact ⟨d.fst, h1, d.snd, (memC _).mpr hsnd.2, hsnd.1, d.adj⟩
    · have h2 : d.snd = h := (hL d.fst h1).2 d.snd d.adj
      exact absurd (h2.symm ▸ hhW : d.snd ∈ W) hsnd.1
  obtain ⟨x, p, hG⟩ := grow T n h C hhC (by omega) hcross
  let δ : V → ZMod (2 * n + 1) := fun w => x w - x (p w)
  let A : Finset ℕ := (C.erase h).image (fun w => len (δ w))
  have hAcard : A.card = C.card - 1 := by
    rw [← Finset.card_erase_of_mem hhC]
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha' := Finset.mem_erase.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_erase.mp (Finset.mem_coe.mp hb)
    exact hG.dist a ha'.2 b hb'.2 ha'.1 hb'.1 hab
  have hAsub : A ⊆ Finset.Icc 1 n := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
    have hw' := Finset.mem_erase.mp hw
    refine Finset.mem_Icc.mpr ⟨len_pos ?_, len_le _⟩
    intro h0
    have hpar := hG.par w hw'.2 hw'.1
    have h1 : w = p w := hG.inj w hw'.2 (p w) hpar.1 (sub_eq_zero.mp h0)
    exact hpar.2.ne h1.symm
  let I : Finset ℕ := Finset.Icc 1 n \ A
  have hIcard : I.card = L.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hAsub
    rw [Nat.card_Icc] at h1
    change I.card + A.card = n + 1 - 1 at h1
    omega
  let e : L ≃ I := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hIcard.symm)
  let y : ℕ → ZMod (2 * n + 1) := fun i =>
    if ((i : ℕ) : ZMod (2 * n + 1)) ∈ C.image x then -((i : ℕ) : ZMod (2 * n + 1))
    else ((i : ℕ) : ZMod (2 * n + 1))
  have hylen : ∀ i, i ≤ n → len (y i) = i := by
    intro i hi
    by_cases hc : ((i : ℕ) : ZMod (2 * n + 1)) ∈ C.image x
    · have : y i = -((i : ℕ) : ZMod (2 * n + 1)) := if_pos hc
      rw [this, len_neg, len_natCast hi]
    · have : y i = ((i : ℕ) : ZMod (2 * n + 1)) := if_neg hc
      rw [this, len_natCast hi]
  have hyfree : ∀ i, 1 ≤ i → i ≤ n → ∀ w ∈ C, y i ≠ x w := by
    intro i hi1 hi w hw hyw
    by_cases hc : ((i : ℕ) : ZMod (2 * n + 1)) ∈ C.image x
    · have hyi : y i = -((i : ℕ) : ZMod (2 * n + 1)) := if_pos hc
      obtain ⟨z, hz, hzi⟩ := Finset.mem_image.mp hc
      have hwz : x w = -x z := by rw [← hyw, hyi, hzi]
      by_cases hwz' : w = z
      · apply natCast_ne_neg hi1 hi
        rw [← hzi]
        rw [hwz'] at hwz
        exact hwz
      · exact hG.opp w hw z hz hwz' hwz
    · have hyi : y i = ((i : ℕ) : ZMod (2 * n + 1)) := if_neg hc
      apply hc
      rw [← hyi, hyw]
      exact Finset.mem_image_of_mem x hw
  have hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ n := fun i hi =>
    Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1
  let g : V → ZMod (2 * n + 1) := fun v =>
    if hv : v ∈ L then y (e ⟨v, hv⟩).val else x v
  have gL : ∀ v (hv : v ∈ L), g v = y (e ⟨v, hv⟩).val := fun v hv => dif_pos hv
  have gC : ∀ v, v ∉ L → g v = x v := fun v hv => dif_neg hv
  have gh : g h = 0 := by rw [gC h hhL]; exact hG.root
  have hcov : ∀ (d : ZMod (2 * n + 1)) (a b : V), T.Adj a b →
      len (g b - g a) = len d → ∃ u v, T.Adj u v ∧ g v - g u = d := by
    intro d a b hab hl
    rcases (len_eq_iff _ _).mp hl with h1 | h1
    · exact ⟨a, b, hab, h1⟩
    · refine ⟨b, a, hab.symm, ?_⟩
      rw [← neg_sub, h1, neg_neg]
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ L <;> by_cases hb : b ∈ L
    · rw [gL a ha, gL b hb] at hab
      have h1 := congrArg len hab
      rw [hylen _ (hI _ (e ⟨a, ha⟩).property).2,
        hylen _ (hI _ (e ⟨b, hb⟩).property).2] at h1
      have h2 := e.injective (Subtype.ext h1)
      exact congrArg Subtype.val h2
    · rw [gL a ha, gC b hb] at hab
      have hr := hI _ (e ⟨a, ha⟩).property
      exact absurd hab (hyfree _ hr.1 hr.2 b ((memC b).mpr hb))
    · rw [gC a ha, gL b hb] at hab
      have hr := hI _ (e ⟨b, hb⟩).property
      exact absurd hab.symm (hyfree _ hr.1 hr.2 a ((memC a).mpr ha))
    · rw [gC a ha, gC b hb] at hab
      exact hG.inj a ((memC a).mpr ha) b ((memC b).mpr hb) hab
  · intro d hd
    have hdI : len d ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨len_pos hd, len_le d⟩
    by_cases hA : len d ∈ A
    · obtain ⟨w, hw, hwd⟩ := Finset.mem_image.mp hA
      have hw' := Finset.mem_erase.mp hw
      have hpar := hG.par w hw'.2 hw'.1
      apply hcov d (p w) w hpar.2
      rw [gC w ((memC w).mp hw'.2), gC (p w) ((memC (p w)).mp hpar.1)]
      exact hwd
    · have hdI' : len d ∈ I := Finset.mem_sdiff.mpr ⟨hdI, hA⟩
      let l := e.symm ⟨len d, hdI'⟩
      apply hcov d h l.val (hL l.val l.property).1
      have h1 : e ⟨l.val, l.property⟩ = ⟨len d, hdI'⟩ := e.apply_symm_apply _
      rw [gh, sub_zero, gL l.val l.property, h1]
      exact hylen _ (len_le d)

/-- Transport from `ZMod` to the type used in the official statement. -/
theorem cover_fin {V : Type} [Finite V] (T : SimpleGraph V) (hT : T.IsTree) (n : ℕ)
    (hn : T.edgeSet.ncard = n) (h : V)
    (hleaves : n ≤ 2 * {v | T.Adj h v ∧ ∀ w, T.Adj v w → w = h}.ncard + 1) :
    ∃ f : V ↪ Fin (2 * n + 1), ∀ d : Fin (2 * n + 1), d ≠ 0 →
      ∃ u v, T.Adj u v ∧ f v - f u = d := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hV : Fintype.card V = n + 1 := by
    have h1 := hT.card_edgeFinset
    have h2 : T.edgeSet.ncard = T.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    omega
  let P : V → Prop := fun v => T.Adj h v ∧ ∀ w, T.Adj v w → w = h
  let L : Finset V := Finset.univ.filter P
  have hLcard : {v | P v}.ncard = L.card := by
    rw [← Set.ncard_coe_finset L]
    congr 1
    ext v
    simp [L]
  have hL : ∀ v ∈ L, T.Adj h v ∧ ∀ w, T.Adj v w → w = h := by
    intro v hv
    exact (Finset.mem_filter.mp hv).2
  have hcard : n ≤ 2 * L.card + 1 := by
    rw [← hLcard]
    exact hleaves
  obtain ⟨g, hg, hcov⟩ := cover_zmod T hT.connected n hV h L hL hcard
  let E := ZMod.finEquiv (2 * n + 1)
  refine ⟨⟨fun v => E.symm (g v), fun a b hab => hg (E.symm.injective hab)⟩, ?_⟩
  intro d hd
  have hd' : E d ≠ 0 := fun h0 => hd (E.injective (h0.trans (map_zero E).symm))
  obtain ⟨u, v, huv, hdiff⟩ := hcov (E d) hd'
  refine ⟨u, v, huv, ?_⟩
  change E.symm (g v) - E.symm (g u) = d
  rw [← map_sub, hdiff]
  exact E.symm_apply_apply d

/-- Copied without change. Credit: @perturbedmuffin, reduction R2 of
`KotzigConjecture.kotzig_conjecture`. -/
theorem decomposition_of_differences {V : Type} [Finite V] (T : SimpleGraph V)
    (n : ℕ) (hn : T.edgeSet.ncard = n) (g : V ↪ Fin (2 * n + 1))
    (hg : ∀ d : Fin (2 * n + 1), d ≠ 0 →
      ∃ u v, T.Adj u v ∧ g v - g u = d) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let δ : T.Dart → {d : Fin (2 * n + 1) // d ≠ 0} :=
    fun a => ⟨g a.snd - g a.fst, sub_ne_zero.mpr (fun h => a.snd_ne_fst (g.injective h))⟩
  have hsurj : Function.Surjective δ := by
    intro d
    obtain ⟨u, v, huv, hd⟩ := hg d.val d.property
    exact ⟨⟨(u, v), huv⟩, Subtype.ext hd⟩
  have hcard₁ : Fintype.card T.Dart = 2 * n := by
    rw [T.dart_card_eq_twice_card_edges, ← hn, Set.ncard_eq_toFinset_card']
    rfl
  have hcard₂ : Fintype.card {d : Fin (2 * n + 1) // d ≠ 0} = 2 * n := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp
  have hinj := ((Fintype.bijective_iff_surjective_and_card δ).mpr
    ⟨hsurj, hcard₁.trans hcard₂.symm⟩).injective
  let f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)) := fun i =>
    ⟨fun v => g v + i, fun _ _ h => g.injective (add_right_cancel h)⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i v
    change g v + i = g v + 0 + i
    simp
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet, map_adj] at he₁ he₂
      obtain ⟨u, v, huv, rfl, rfl⟩ := he₁
      obtain ⟨u', v', huv', hu, hv⟩ := he₂
      change g u' + j = g u + i at hu
      change g v' + j = g v + i at hv
      have hd : δ ⟨(u, v), huv⟩ = δ ⟨(u', v'), huv'⟩ := by
        apply Subtype.ext
        change g v - g u = g v' - g u'
        calc
          g v - g u = (g v + i) - (g u + i) := by abel
          _ = (g v' + j) - (g u' + j) := by rw [hu, hv]
          _ = g v' - g u' := by abel
      have he := congrArg (fun d : T.Dart => d.fst) (hinj hd)
      change u = u' at he
      rw [← he] at hu
      exact hij (add_left_cancel hu).symm
  · ext a b
    simp only [iSup_adj, top_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact (T.map (f i)).ne_of_adj hi
    · intro hab
      obtain ⟨u, v, huv, hd⟩ := hg (b - a) (sub_ne_zero.mpr hab.symm)
      refine ⟨a - g u, ?_⟩
      rw [map_adj]
      refine ⟨u, v, huv, ?_, ?_⟩
      · change g u + (a - g u) = a
        abel
      · change g v + (a - g u) = b
        calc
          g v + (a - g u) = (g v - g u) + a := by abel
          _ = b := by rw [hd]; abel

/-- CL-KOTZIG-R5.T8. A tree with `n` edges in which one vertex has at least
`(n - 1) / 2` leaf neighbours decomposes the complete graph cyclically. -/
theorem kotzig_of_many_leaves {V : Type} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (n : ℕ) (hn : T.edgeSet.ncard = n) (h : V)
    (hleaves : n ≤ 2 * {v | T.Adj h v ∧ ∀ w, T.Adj v w → w = h}.ncard + 1) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  obtain ⟨g, hg⟩ := cover_fin T hT n hn h hleaves
  exact decomposition_of_differences T n hn g hg

end CLKotzigR5

