import StarDegree
import Peel
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Round54 Sumner.Repeated
open private tour from CopyHall
open private degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round55
variable {W : Type} [Fintype W] [DecidableEq W]
structure Pivot (D : Digraph W) (a b : ℕ) where
  root : W
  side : W → Bool
  same : ∀ {u v},u≠root → v≠root → D.Adj u v → side u=side v
  incoming : ∀ {u},D.Adj u root → u≠root ∧ side u=false
  outgoing : ∀ {v},D.Adj root v → v≠root ∧ side v=true
  branches : ∀ bit : Bool, Bound (restrict D (univ.filter (fun w => w≠root ∧ side w=bit))) (if bit then b else a)

theorem degreeSplit {D : Digraph W} (h : ℕ) (bad : Finset ℕ)
    (reject : h*(h-1)/2∉possible bad h)
    (cuts : ∀ d<h,d∉bad → ∃ a b, a+d<h ∧ b≤d ∧ Nonempty (Pivot D a b)) : Bound D h := by
  apply degreeRule h bad reject
  intro V _ _ G _ t size x ok
  let d := (univ.filter (G.Adj x)).card
  have total := degree_sum_finset t univ x (mem_univ _)
  rw [card_univ,size] at total
  have pos : 0<h := size ▸ Fintype.card_pos_iff.mpr ⟨x⟩
  change d+(univ.filter (fun u => G.Adj u x)).card=h-1 at total
  obtain ⟨a,b,ca,cb,⟨w⟩⟩ := cuts d (by omega) ok
  apply splitEmbedding D G t w.root x w.side w.same w.incoming w.outgoing
  intro bit
  let N := univ.filter ((signed G bit).Adj x)
  have lb : (if bit then b else a)≤Fintype.card ↥N := by
    rw [Fintype.card_coe]
    cases bit
    · change a≤(univ.filter (fun u => G.Adj u x)).card; omega
    · exact cb
  exact monoBound (w.branches bit) lb (restrict G N) (subTour t N) rfl
end Sumner.Round55
