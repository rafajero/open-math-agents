import AWFrame
namespace BurrP1.Twin.Spine.ArmFree
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

/-- One full path list pays for every lower list. The tip only
    needs to see its own multiplicity. No prices or prefix remain. -/
theorem assemble (b : Frame A f r p w) (hit : ∃ z i, u z=Sum.inl i ∧ r.val≤ i.val)
    (ready : ∀ i, d ≤ (inc A univ (p i) \ insert w (univ.image p)).card +
      (if i.val<r.val then 1 else 0))
    (hw : (tips u).card≤(inc A univ w \ insert w (univ.image p)).card) :
    Trio.FitsHere A r u := by
  let S := univ \ tips u
  let F (z : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  let L (z : Fin d) := Sum.elim (fun i : Fin c => if i.val<r.val then 1 else 0) (fun _ => 0) (u z)
  have path (z) (hz : z∈S) : ∃ i, u z=Sum.inl i := by
    cases e : u z with
    | inl i => exact ⟨i,rfl⟩
    | inr a => exact False.elim ((mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
  have av (z) (hz : z∈S) : d ≤ (F z).card+L z := by
    obtain ⟨i,eq⟩ := path z hz
    unfold F L;rw [eq];exact ready i
  have cheaper (z) (hz : z∈S) : L z≤(S.filter fun j => L j<L z).card := by
    obtain ⟨i,eq⟩ := path z hz
    obtain ⟨x,j,e,gt⟩ := hit
    have zero : L x=0 := by simp only [L,e,Sum.elim_inl,if_neg (not_lt.mpr gt)]
    have small : L z≤1 := by simp only [L,eq,Sum.elim_inl];split <;> omega
    by_cases pos : 0<L z
    · exact small.trans (card_pos.mpr ⟨x,mem_filter.mpr ⟨by simp [S,tips,e],by omega⟩⟩)
    omega
  have rest (J : Finset (Fin d)) (dis : Disjoint J S) : J.card ≤ (J.biUnion F).card := by
    have sub : J⊆tips u := by
      intro z hz
      by_contra h
      exact Finset.disjoint_left.mp dis hz (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    by_cases h : J.Nonempty
    · obtain ⟨z,hz⟩ := h
      have eq := (mem_filter.mp (sub hz)).2
      have a : (tips u).card≤(F z).card := by unfold F;rw [eq,Sum.elim_inr];exact hw
      have := card_le_card sub
      exact le_trans (by omega : J.card≤(F z).card) (card_le_card (subset_biUnion_of_mem F hz))
    simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨l,li,le⟩ := Ascent.restore F S L av cheaper rest
  exact ⟨p,w,l,Function.Injective.of_comp b.base.inj,b.sep,b.path,b.br,li,le⟩
#print axioms assemble

def Room (r : Fin c) (u : Fin d → Wide.Base c) :=
  (tips u).card=0 ∨ (tips u).card+(r.val-1)/2≤d

theorem occupied (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (hit : ∃ z i, u z=Sum.inl i ∧ r.val≤ i.val)
    (room : Room r u) : Trio.FitsHere A r u := by
  obtain ⟨f,p,w,b,best,lex,good,full⟩ := frame ori chi hr
  have budget : c+d=c+d-2+2 := by omega
  have hw := tipSlots ori good full budget hr b best
  unfold Room at room
  exact assemble b hit (slots ori good full budget hr b best lex) (by omega)
#print axioms occupied

theorem cropCount {v : Fin (d+1) → Wide.Base n} (eq : c=n+1)
    (src : ∃ i, v 0=Sum.inl i ∧ i.val+1=n)
    (same : ∀ z : Fin d, Sum.map (Fin.castLE (show n≤c by omega)) id (v z.succ)=u z) :
    (tips v).card≤(tips u).card := by
  have sub : tips v ⊆ (tips u).image Fin.succ := by
    intro z hz
    have e := (mem_filter.mp hz).2
    induction z using Fin.cases with
    | zero => obtain ⟨j,h,_⟩ := src;rw [h] at e;contradiction
    | succ i =>
      have h := same i
      rw [e] at h
      exact mem_image_of_mem Fin.succ (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
  exact (card_le_card sub).trans card_image_le
#print axioms cropCount

theorem fit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (room : Room r u) : Trio.FitsHere A r u := by
  by_cases short : r.val=3 ∨ c≤r.val+1
  · exact Chord.fit A ori r hr u chi (by unfold Chord.eligible;omega)
  by_cases hit : ∃ z i, u z=Sum.inl i ∧ i.val+1=c
  · obtain ⟨x,i,e,h⟩ := hit
    exact occupied ori chi (by omega) ⟨x,i,e,by omega⟩ room
  apply Notch.crop A r u 0 chi (by omega) _ (fun z i e h => hit ⟨z,i,e,h⟩)
  intro n eq R he v ch src same
  have le := cropCount eq src same
  obtain ⟨j,h,l⟩ := src
  exact occupied ori ch (by omega) ⟨0,j,h,by omega⟩ (by unfold Room at *;omega)
#print axioms fit

/-- F2 and F3, with no restriction at all on the path requests. -/
theorem pathOnly (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (noTip : ∀ z, ∃ i, u z=Sum.inl i) : Trio.FitsHere A r u := by
  apply fit ori chi hr
  left
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨i,e⟩ := noTip z
  have g := (mem_filter.mp hz).2
  rw [e] at g;contradiction
#print axioms pathOnly
end BurrP1.Twin.Spine.ArmFree
