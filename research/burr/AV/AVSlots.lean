import AVUnion
namespace BurrP1.Twin.Spine.Unified
open Finset SimpleGraph Wide Notch Tier Nine Ascent Prefix
open scoped Classical
variable {V : Type} [Fintype V] {c d m l n q L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {r : Fin c} {u : Fin d → Wide.Base c}
variable {f : V → ℕ} {p : Fin c → V} {w : V} {i : Fin c}
set_option maxHeartbeats 3200000

/-- Every position of low rank gets the original one-unit allowance,
    uniformly in the pivot, arm length and number of repeated requests. -/
theorem lowSlots (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Full A m f) (budget : c+d=m+2) (b : Frame A f r p w)
    (lex : Optimal A f r p w) (i : Fin c) (low : f (p i)<r.val) :
    d≤(inc A univ (p i) \ insert w (univ.image p)).card+1 := by
  by_contra! bad
  obtain ⟨q,cut,cert⟩ := full _ (b.pos i)
  have pos : 0<q := by
    by_contra! z
    let B := insert w (univ.image p)
    let I := inc A univ (p i)
    have sub : I ∩ B ⊆ B.erase (p i) := by
      intro x hx
      obtain ⟨h,g⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨by rintro rfl;have a := (mem_filter.mp h).2;exact ori _ _ a a,g⟩
    have card : B.card≤c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
    have er := card_erase_add_one (show p i ∈ B from mem_insert_of_mem (mem_image_of_mem p (mem_univ i)))
    have eq := card_sdiff_add_card_inter I B
    have := card_le_card sub
    change (I \ B).card+1<d at bad
    have le : (inc A (pool f q) (p i)).card≤I.card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    have := cert.1.1.1
    omega
  obtain ⟨L,dl,il,lt,hw,mx,_⟩ := longest good b i
  have a := highCount ori b lex dl (by omega) il q
  dsimp only at a
  have u := unionBound good b cut hw mx
  have h := discount b i q
  have e := external A f q (p i) (insert w (univ.image p))
  have charge := cert.2 pos
  by_cases tip : q<f w
  · rw [if_pos tip] at a u
    omega
  rw [if_neg tip] at a u
  omega
#print axioms lowSlots
end BurrP1.Twin.Spine.Unified
