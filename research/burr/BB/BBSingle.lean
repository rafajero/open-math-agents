import BBFour
namespace BurrP1.Twin.Spine.Detour
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


/-- The extra seven units pay for shortening an unoccupied source
and replacing it by a new leaf. -/
def Within (i : Fin c) (u : Fin d → Wide.Base c) :=
  let t := (tips u).card
  c-1-i.val+8*d≤16*t+24 ∧
    ((¬∃ z j,u z=Sum.inl j ∧ j.val+1=c) → c-1-i.val+8*d+7≤16*t+24)

def One (r : Fin c) (u : Fin d → Wide.Base c) :=
  let t := (tips u).card
  let h := (r.val-1)/2-(d-t)
  ∃ i : Fin c, Single i u ∧ (i.val<r.val ∨ 2*(c-1-i.val)≤r.val+2*t+4 ∨
    (4*(i.val+h+1)+5*t≤4*c ∧ Within i u))

theorem occupied (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (rg : One r u) : Trio.FitsHere A r u := by
  by_cases old : Side.Range r u
  · exact Side.fit ori chi hr old
  by_cases easy : Rebate.Near r u
  · exact Rebate.near ori chi hr easy
  obtain ⟨i,one,scope⟩ := rg
  have few := Side.tipCount src
  unfold Side.Range at old
  unfold Rebate.Near at easy
  push Not at easy
  obtain ⟨z,j,e,big,long⟩ := easy
  rw [one z j e (by omega)] at big long
  by_cases many : 2*(tips u).card+2<d
  · apply Side.combined ori chi hr (.inr ⟨src,.inl ?_⟩)
    unfold Side.Bridge
    dsimp only
    intro v l a h
    rw [one v l a h]
    refine .inr ⟨big,by omega,?_⟩
    intro y j f t;rw [one y j f t];omega
  have own : Within i u := by rcases scope with a|a|a <;> first | exact a.2 | omega
  exact quadruple ori chi (by omega) src rfl few rfl (by omega) one big (by omega)
    (by omega) (by omega) own.1
#print axioms occupied

theorem single (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (scope : One r u) : Trio.FitsHere A r u := by
  by_cases easy : c≤r.val+1
  · exact Chord.fit A ori r hr u chi (by unfold Chord.eligible;omega)
  by_cases src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c
  · exact occupied ori chi hr src scope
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
  by_cases sm : Side.Range R v
  · exact Side.fit ori ch (by omega) sm
  unfold Side.Range at sm
  apply occupied (r:=R) (u:=v) (d:=d+1) ori ch (by omega) ⟨0,j,h,l⟩
  obtain ⟨i,one,rg⟩ := scope
  let I : Fin n := ⟨min i.val (n-1),by omega⟩
  have iv : I.val=min i.val (n-1) := rfl
  have tc : (tips u).card≤d := by simpa using card_le_univ (tips u)
  refine ⟨I,?_,?_⟩
  · intro z k hz non
    cases z using Fin.cases with
    | zero =>
      rw [h] at hz
      have := Sum.inl.inj hz
      omega
    | succ y =>
      have z := same y
      rw [hz,Sum.map_inl] at z
      have p := one y _ z.symm (by simp only [Fin.val_castLE];omega)
      have := congrArg Fin.val p
      simp only [Fin.val_castLE] at this
      omega
  rcases rg with a|a|⟨wide,arm⟩
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  have bound := arm.2 src
  refine .inr (.inr ⟨by omega,by omega,?_⟩)
  exact fun miss => (miss ⟨0,j,h,l⟩).elim
#print axioms single


def Scope (r : Fin c) (u : Fin d → Wide.Base c) :=
  Cross.Scope r u ∨ One r u

/-- All positions within the width bound if t ≤ 4p+12. -/
theorem bounded (one : Single i u) (budget : (tips u).card≤4*(d-(tips u).card)+12)
    (arm : Within i u) : Scope r u := by
  by_cases prev : Side.Range r u
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl prev))))))
  unfold Side.Range at prev
  refine .inr ⟨i,one,?_⟩
  by_cases hi : i.val<r.val
  · exact .inl hi
  by_cases near : 2*(c-1-i.val)≤r.val+2*(tips u).card+4
  · exact .inr (.inl near)
  exact .inr (.inr ⟨by omega,arm⟩)
#print axioms bounded

theorem combined (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (rg : Scope r u) : Trio.FitsHere A r u := by
  rcases rg with h|h
  · exact Cross.combined ori chi hr h
  exact single ori chi hr h
#print axioms combined

end BurrP1.Twin.Spine.Detour
