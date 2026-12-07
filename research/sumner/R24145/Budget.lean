import AllEight
open SimpleGraph Digraph SumnerUniversalTournamentConjecture Finset
open private adj_or_rev_orient from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Eight
theorem rootedAvoidBudget (budget : ℕ) :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m + budget ≤ d + 1 →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V) (link : W → W → Prop), (∀ x, ¬link x x) →
          (∀ x y, link x y → link y x) → (∀ x y z, link x y → link x z → y=z) →
          ∀ (block : V → Finset V), (∀ x, (block x).card ≤ budget) →
          (∀ x y, x ∈ block y → y ∈ block x) →
          ∃ f : D →g G, Function.Injective f ∧ f r = v0 ∧ ∀ x y, link x y → f x ∉ block (f y) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r V _ _ G _ hirr d hmd hdeg v0 link irr sym uniq block size flip
    classical
    obtain ⟨T, hT, hO⟩ := hD
    by_cases hm' : m' = 0
    · subst hm'
      have hall_r : ∀ w : W, w = r := by
        intro w; by_contra hne
        have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨w, r, hne⟩
        omega
      refine ⟨⟨fun _ => v0, ?_⟩, ?_, rfl, ?_⟩
      · intro a b hab
        exact absurd ((hall_r a).trans (hall_r b).symm) (T.ne_of_adj (hO.1 a b hab))
      · intro a b _; exact (hall_r a).trans (hall_r b).symm
      · intro x y h; rw [hall_r x,hall_r y] at h; exact (irr r h).elim
    · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective
            (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l))
            ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      obtain ⟨f', hf'_inj, hf'_r, hf'_avoid⟩ := ih (by omega) D' hcardS ⟨T.induce S, hT', hO'⟩
        ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
        (fun x y => link x.val y.val) (fun x => irr x.val) (fun x y => sym x.val y.val)
        (fun x y z h1 h2 => Subtype.ext (uniq x.val y.val z.val h1 h2)) block size flip
      let img : Finset V := Finset.univ.image f'
      have himg_card : img.card = m' := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
      have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
      let partner := Finset.univ.filter (fun y : S => link l y.val)
      let ban : Finset V := if h : partner.Nonempty then block (f' h.choose) else ∅
      have small : ban.card ≤ budget := by dsimp only [ban]; split_ifs with h <;> first | exact size _ | simp
      have avoid (z : V) (hz : z ∉ ban) (y : S) (hy : link l y.val) : z ∉ block (f' y) := by
        have hym : y ∈ partner := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
        have ne : partner.Nonempty := ⟨y,hym⟩
        have eq : ne.choose = y := Subtype.ext (uniq l _ _ (Finset.mem_filter.mp ne.choose_spec).2 hy)
        simpa [ban,ne,eq] using hz
      have pick (N : Finset V) (hN : d ≤ N.card) (hnp : f' ⟨p,hpS⟩ ∉ N) :
          ∃ z ∈ N, z ∉ img ∧ z ∉ ban := by
        let forbid := img.erase (f' ⟨p,hpS⟩) ∪ ban
        have h1 := Finset.card_union_le (img.erase (f' ⟨p,hpS⟩)) ban
        rw [Finset.card_erase_of_mem hfp_mem,himg_card] at h1
        have h2 := Finset.le_card_sdiff forbid N
        obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (N \ forbid).card by dsimp [forbid] at h2 ⊢; omega)
        obtain ⟨hzN,hzF⟩ := Finset.mem_sdiff.mp hz
        have hne : z ≠ f' ⟨p,hpS⟩ := fun eq => hnp (eq ▸ hzN)
        exact ⟨z,hzN,fun h => hzF (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,h⟩)),
          fun h => hzF (Finset.mem_union_right _ h)⟩
      have hex_z : ∃ z : V, z ∉ img ∧ z ∉ ban ∧
          (D.Adj p l → G.Adj (f' ⟨p,hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p,hpS⟩)) := by
        rcases adj_or_rev_orient hO hTlp.symm with hab | hba
        · obtain ⟨z,hz,hi,hb⟩ := pick _ (hdeg (f' ⟨p,hpS⟩)).1
            (fun h => hirr _ (Finset.mem_filter.mp h).2)
          exact ⟨z,hi,hb,fun _ => (Finset.mem_filter.mp hz).2, fun rev => absurd rev ((hO.2 _ _ hTlp.symm).mp hab)⟩
        · obtain ⟨z,hz,hi,hb⟩ := pick _ (hdeg (f' ⟨p,hpS⟩)).2
            (fun h => hirr _ (Finset.mem_filter.mp h).2)
          exact ⟨z,hi,hb,fun rev => absurd rev ((hO.2 _ _ hTlp).mp hba),fun _ => (Finset.mem_filter.mp hz).2⟩
      obtain ⟨z,hz_not,hz_ban,hz_out,hz_in⟩ := hex_z
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
          simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
        · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
          simp only [f, hal, ↓reduceDIte]; exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r

      · intro x y h
        change f x ∉ block (f y)
        by_cases hx : x = l <;> by_cases hy : y = l
        · rw [hx,hy] at h; exact (irr l h).elim
        · subst x; simpa [f,hy] using avoid z hz_ban ⟨y,hy⟩ h
        · subst y; simpa [f,hx] using (fun hz => avoid z hz_ban ⟨x,hx⟩ (sym _ _ h) (flip _ _ hz))
        · simpa [f,hx,hy] using hf'_avoid ⟨x,hx⟩ ⟨y,hy⟩ h

end Sumner.Eight
