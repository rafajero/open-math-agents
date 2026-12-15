import AZMain
namespace BurrP1.Twin.Spine.Retry
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5500000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

/-- No source request is assumed. The small-h case uses AY. -/
def Lane (r : Fin c) (u : Fin d → Wide.Base c) :=
  let t := (tips u).card
  let h := (r.val-1)/2-(d-t)
  h≤3 ∨ Window r u t h (h-3)

theorem anchored (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (rg : Lane r u) : Trio.FitsHere A r u := by
  rcases rg with low|rg
  · exact Rebook.universal ori chi hr (.inl low)
  by_cases old : Side.Range r u
  · exact Side.fit ori chi hr old
  by_cases nil : (tips u).card=0
  · exact ArmFree.fit ori chi hr (.inl nil)
  have := Side.tipCount src
  unfold Side.Range at old
  exact Retry.main ori chi (by omega) src rfl this (by omega) rfl (by omega) rg

theorem lane (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (rg : Lane r u) : Trio.FitsHere A r u := by
  by_cases easy : c≤r.val+1
  · exact Chord.fit A ori r hr u chi (by unfold Chord.eligible;omega)
  by_cases src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c
  · exact anchored ori chi hr src rg
  apply Notch.crop A r u 0 chi (by omega) _ (fun z i e h => src ⟨z,i,e,h⟩)
  intro n eq R he v ch first same
  have le := ArmFree.cropCount eq first same
  have ge : (tips u).card≤(tips v).card := by
    rw [←card_image_of_injective _ (Fin.succ_injective d)]
    apply card_le_card
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have a := same y
    rw [(mem_filter.mp hy).2] at a
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases e : v y.succ with
    | inl i => rw [e] at a;contradiction
    | inr z => rfl
  obtain ⟨j,h,l⟩ := first
  apply anchored (r:=R) (u:=v) (d:=d+1) ori ch (by omega) ⟨0,j,h,l⟩
  have tc : (tips u).card≤d := by simpa using card_le_univ (tips u)

  unfold Lane Window at rg ⊢
  dsimp only at rg ⊢
  by_cases low : (R.val-1)/2-(d+1-(tips v).card)≤3
  · exact .inl low
  obtain ⟨room,g⟩ := rg.resolve_left (by omega)
  refine .inr ⟨by omega,?_⟩
  intro z i hz
  cases z using Fin.cases with
  | zero =>
    rw [h] at hz
    have := Sum.inl.inj hz
    omega
  | succ y =>
    have z := same y
    rw [hz,Sum.map_inl] at z
    have u := g y _ z.symm
    simp only [Fin.val_castLE] at u
    omega

/-- With this much room on the upper arm, the requests are unrestricted. -/
def Long (r : Fin c) (u : Fin d → Wide.Base c) :=
  let t := (tips u).card
  let h := (r.val-1)/2-(d-t)
  let a := c-1-r.val
  h≤3 ∨ (2*t+2*h≤a+3 ∧ t+4*h≤a+9)

theorem allTargets (r : Fin c) (u : Fin d → Wide.Base c) (l : Long r u) :
    Lane r u := by
  unfold Long at l
  unfold Lane Window
  dsimp only at *
  rcases l with le|⟨l,v⟩
  · exact .inl le
  by_cases low : (r.val-1)/2-(d-(tips u).card)≤3
  · exact .inl low
  refine .inr ⟨by omega,?_⟩
  intro z i _
  omega

theorem second {b : ℕ} (rv : r.val=2*b+1) (sz : c=r.val+r.val+6)
    (u : Fin 4 → Wide.Base c) (tt : (tips u).card=1)
    (near : ∀ z i, u z=Sum.inl i → i.val+1<c → i.val≤r.val+7) :
    Lane r u := by
  unfold Lane Window
  rw [tt]
  dsimp only
  by_cases low : (r.val-1)/2-(4-1)≤3
  · exact .inl low
  refine .inr ⟨by omega,?_⟩
  intro z i ez
  by_cases endpt : i.val+1=c
  · omega
  have := near z i ez (by omega)
  omega

#print axioms anchored
#print axioms lane
#print axioms allTargets
#print axioms second

end BurrP1.Twin.Spine.Retry
