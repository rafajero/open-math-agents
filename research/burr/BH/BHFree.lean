import BHJoin
/- BE, adaptação de BCFit com a conta de BD para vários destinos. -/
namespace BurrP1.Twin.Spine.Many
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 7500000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

def Free (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∃ b t G p : ℕ, d=t+p ∧ (tips u).card=t ∧ 6≤G ∧ p+4≤b ∧ 3*G+1≤t ∧ t≤3*G+6 ∧
    p+3≤t ∧ r.val/2=b ∧ c+p=r.val+b+t+G ∧ 1≤p ∧
    (∀ z j, u z=Sum.inl j → j=r) ∧
    (t≤3*p+15 ∨ b+7*p≤14*t+16*G+31 ∨ b+7*p=14*t+16*G+33 ∨ b+7*p=14*t+16*G+34)

theorem free (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (shape : Free r u) : Trio.FitsHere A r u := by
  obtain ⟨b,t,G,p,eqd,tt,gg,bt,lo,hi,budget,rv,sz,pos,one,ok⟩ := shape
  subst d
  apply Notch.crop A r u 0 chi (by clear ok;omega) _ (by
    intro z j e l
    rw [one z j e] at l
    clear ok;omega)
  intro n eq R he v ch first same
  have le := ArmFree.cropCount eq first same
  have ge : (tips u).card≤(tips v).card := by
    rw [←card_image_of_injective _ (Fin.succ_injective (t+p))]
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
  have edge : R.val+1<n := by clear ok;omega
  have tv : (tips v).card=t := by omega
  have succ (z : Fin (t+p)) (k) (e : v z.succ=Sum.inl k) : k=R := by
    have ee := same z
    rw [e,Sum.map_inl] at ee
    have := congrArg Fin.val (one z _ ee.symm)
    simp only [Fin.val_castLE] at this
    apply Fin.ext
    omega
  have single : Single R v := by
    intro z k e non
    cases z using Fin.cases with
    | zero =>
      rw [h] at e
      have := Sum.inl.inj e
      omega
    | succ y => exact succ _ _ e
  have diff : ((univ \ tips v) \ (univ.filter fun z => v z=Sum.inl R))=({0} : Finset (Fin (t+p+1))) := by
    ext z
    cases z using Fin.cases with
    | zero =>
      have ne : j ≠ R := by intro eq;subst j;omega
      simp [tips,h,ne]
    | succ y =>
      cases e : v y.succ with
      | inl k => simp [e,succ _ _ e]
      | inr k => simp [tips,e]
  have mc : ArcBand.copies v R+1=p+1 := by
    have sub : (univ.filter fun z => v z=Sum.inl R)⊆univ \ tips v := by
      intro z hz
      simp [tips,(mem_filter.mp hz).2]
    have aux := card_sdiff_add_card_eq_card sub
    rw [diff,card_singleton] at aux
    have total := card_sdiff_add_card_eq_card (subset_univ (tips v))
    rw [card_univ,Fintype.card_fin,tv] at total
    unfold ArcBand.copies
    omega
  apply Many.combined (r:=R) (u:=v) (d:=t+p+1) ori ch (by omega)
  exact included (b:=b) (p:=p+1) gg (by omega) lo hi (by omega) R (by omega) (by omega)
    v tv single ⟨0,j,h,l⟩ mc le_rfl (by omega) (by clear * - ok;omega)
#print axioms free

def Covered (r : Fin c) (u : Fin d → Wide.Base c) := Scope r u ∨ Free r u

theorem cover (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (rg : Covered r u) : Trio.FitsHere A r u := by
  rcases rg with a|a
  · exact combined ori chi hr a
  exact free ori chi hr a
#print axioms cover
end BurrP1.Twin.Spine.Many
