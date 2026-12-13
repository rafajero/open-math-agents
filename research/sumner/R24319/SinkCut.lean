import Sink
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Leaves
open Mixed Branches Degrees Triple
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

structure Cut (D : Digraph W) (o : W) (L : Finset W) (r : ℕ) : Prop where
  data : ∃ s ∈ L, s ≠ o ∧ (∀ j ∈ L, ¬ D.Adj s j) ∧
    ∃ R ⊆ L, R.card=r ∧ o ∉ R ∧ s ∉ R ∧ ∀ i ∈ L, ∀ j ∈ L, D.Adj i j → j ≠ s → (i ∈ R ↔ j ∈ R)

set_option maxHeartbeats 2600000 in
theorem splitSink {n r : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    {L Z : Finset W} {o : W} (ho : o ∈ L) (cut : Cut D o L r) (sep : Disjoint L Z)
    (lt : L.card+Z.card ≤ n) {p : V} {I : Finset V} (pre : ∀ i ∈ I, G.Adj i p)
    (room : max 1 (2*(L.card-r+Z.card)-4) ≤ I.card)
    (room' : L.card+r+Z.card ≤ I.card+2) :
    ∃ f : W → V, MapOn D G L f ∧ (∀ i ∈ L, f i ∈ insert p I) ∧
      ∃ K ⊆ I, K.card=Z.card ∧ (∀ y ∈ K, G.Adj (f o) y) ∧ ∀ i ∈ L, f i ∉ K := by
  classical
  obtain ⟨s,hs,ne,sink,R,rl,rc,or',sr,cross⟩ := cut.data
  have pi : p ∉ I := fun h => tour.1 _ (pre _ h)
  let S := (L \ R).erase s
  have os : o ∈ S := mem_erase.mpr ⟨ne.symm,mem_sdiff.mpr ⟨ho,or'⟩⟩
  have sl : S ⊆ L := (erase_subset _ _).trans sdiff_subset
  have sz : S.card+r+1=L.card := by
    have := card_erase_add_one (mem_sdiff.mpr ⟨hs,sr⟩ : s ∈ L \ R)
    rw [card_sdiff_of_subset rl] at this
    have := card_le_card rl
    unfold S;omega
  obtain ⟨f,⟨fi,fa⟩,fm,K,ki,kc,ko,avoid⟩ := extra ih tree tour os (sep.mono_left sl)
    (by omega) (U:=I) (by omega)
  let U := I \ (S.image f ∪ K)
  have ui : U ⊆ I := sdiff_subset
  have aux : ∃ g : W → V, MapOn D G R g ∧ ∀ i ∈ R, g i ∈ U := by
    rcases eq_empty_or_nonempty R with e|⟨x,hx⟩
    · exact ⟨f,by simp [MapOn,e],by simp [e]⟩
    have h := card_pos.mpr (show R.Nonempty from ⟨x,hx⟩)
    have z := (card_union_le (S.image f) K).trans (Nat.add_le_add_right (card_image_le) K.card)
    have u := diff_room I (S.image f ∪ K)
    obtain ⟨_,sub,_,_,_,g,_,gm,gi,ga⟩ := fit ih tree tour hx (by omega) (U:=U)
      (by unfold U;omega)
    exact ⟨g,⟨gi,ga⟩,fun i hi => sub (gm i hi)⟩
  obtain ⟨g,⟨gi,ga⟩,gm⟩ := aux
  let h (i : W) := if i ∈ R then g i else f i
  have same (i : W) (hi : i ∈ L) (e : i ≠ s) (nr : i ∉ R) : i ∈ S :=
    mem_erase.mpr ⟨e,mem_sdiff.mpr ⟨hi,nr⟩⟩
  have mem (i : W) (hi : i ∈ L) (e : i ≠ s) : h i ∈ I := by
    by_cases a : i ∈ R
    · rw [show h i = g i from if_pos a];exact ui (gm i a)
    rw [show h i = f i from if_neg a];exact fm i (same i hi e a)
  let F (i : W) := if i=s then p else h i
  have fo : F o=f o := by simp [F,h,ne.symm,or']
  refine ⟨F,⟨?_,?_⟩,?_,K,ki,kc,by rw [fo];exact ko,?_⟩
  · intro i hi j hj eq
    by_cases a : i=s
    · by_cases b : j=s
      · exact a.trans b.symm
      simp only [F,if_pos a,if_neg b] at eq
      exact (pi (eq.symm ▸ mem j hj b)).elim
    by_cases b : j=s
    · simp only [F,if_neg a,if_pos b] at eq
      exact (pi (eq ▸ mem i hi a)).elim
    simp only [F,if_neg a,if_neg b,h] at eq
    split_ifs at eq with ir jr jr
    · exact gi i ir j jr eq
    · exact ((mem_sdiff.mp (gm i ir)).2 (mem_union_left _ (eq.symm ▸ mem_image_of_mem f
        (same j hj b jr)))).elim
    · exact ((mem_sdiff.mp (gm j jr)).2 (mem_union_left _ (eq ▸ mem_image_of_mem f
        (same i hi a ir)))).elim
    exact fi i (same i hi a ir) j (same j hj b jr) eq
  · intro i hi j hj arc
    have a : i ≠ s := fun e => sink j hj (e ▸ arc)
    by_cases b : j=s
    · simp only [F,if_neg a,if_pos b]; exact pre _ (mem i hi a)
    have cr := cross i hi j hj arc b
    by_cases ir : i ∈ R
    · simpa only [F,h,if_neg a,if_neg b,if_pos ir,if_pos (cr.mp ir)] using ga i ir j (cr.mp ir) arc
    have jr := mt cr.mpr ir
    simpa only [F,h,if_neg a,if_neg b,if_neg ir,if_neg jr] using
      fa i (same i hi a ir) j (same j hj b jr) arc
  · intro i hi
    by_cases a : i=s
    · simp [F,a]
    simp only [F,if_neg a]; exact mem_insert_of_mem (mem i hi a)
  intro i hi
  by_cases a : i=s
  · simp only [F,if_pos a];exact fun h => pi (ki h)
  by_cases ir : i ∈ R
  · simp only [F,h,if_neg a,if_pos ir]
    exact fun e => (mem_sdiff.mp (gm i ir)).2 (mem_union_right _ e)
  simp only [F,h,if_neg a,if_neg ir]
  exact avoid i (same i hi a ir)
#print axioms splitSink
end SumnerLowDegree.Leaves
