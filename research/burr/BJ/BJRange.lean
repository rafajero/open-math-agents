import BJGap
namespace BurrP1.Twin.Spine.Harvest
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

def Extra (r : Fin c) (u : Fin d → Wide.Base c) (s t h' : ℕ) :=
  let δ := c-1-(r.val+s)+2*t+2
  ∃ (h K l z : ℕ) (prices : Fin d → ℕ),
    1≤l ∧ Single r u ∧ 1≤z ∧ z≤t ∧ d≤2*(t-z)+2 ∧ h+z+1+(d-t)=r.val/2 ∧
    3*(r.val+h+2)+4*t≤3*c+3 ∧ r.val+(h+z)+z+(t+K)≤c ∧
    r.val+s+1<c ∧ 2*t+2+K<s ∧
    Packing.Order r r u s t h' l δ prices ∧ ArcBand.copies u r+l=d-t ∧ ArcBand.copies u r<Packing.count r r s t l ∧ s+(d-t-l-1)<Packing.count r r s t l+δ+K+2*ArcBand.copies u r

def Range (r : Fin c) (u : Fin d → Wide.Base c) :=
  let t := (tips u).card
  let h' := r.val/2-(d-t)-1
  1≤ArcBand.copies u r ∧ t+ArcBand.copies u r<d ∧ r.val+(t+h')<c ∧ ∀ s,t≤s → s≤t+h' → Packing.Direct r u s t h' ∨ Packing.PlusLast r u s t h' ∨ Extra r u s t h'

end BurrP1.Twin.Spine.Harvest
