import AZNear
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
variable {g : Fin c → V}
/-- Positive cuts charge the entire longer path. At cut zero only
    the booked vertices and actual copy are unavailable. -/
theorem slots (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+s) (hr : 1≤R.val)
    (j : Fin n) (idx : j.val=i.val+s) (gi : Function.Injective g)
    (path : ∀ i j : Fin c, i.val+1=j.val → A (g j) (g i))
    (eq : g i=P j) (B : Finset V) (sub : univ.image g ⊆ B)
    (bound : B ⊆ insert w (univ.image P)) (size : B.card≤c+1+t)
    (loss : ℕ) (nz : i.val=0 → 1≤loss)
    (low : f w<R.val)
    (l e : ℕ) (jl : j.val<l) (le : l≤e) (en : e≤n)
    (miss : ∀ y : Fin n, l≤y.val → y.val<e → ¬A (P y) (P j))
    (cost : R.val+s ≤ i.val+2*(t+loss+(e-l))) :
    d ≤ (inc A univ (g i) \ B).card + t + loss := by
  obtain ⟨q,cut,cert⟩ := full _ (b.pos j)
  by_cases pos : 0<q
  · have loose : Loose A f 0 R P w :=
      ⟨b.wp,low,fun u => b.cap u,b.pos,b.mono,b.sep,b.path,b.br⟩
    have ct := forbidBand ori loose j q l e jl le en miss
    have := ArmFree.ranks b cut
    have := Unified.discount b j q
    have := b.cap j
    have := cert.2 pos
    rw [eq]
    have le : (inc A (pool f q) (P j) \ insert w (univ.image P)).card ≤
        (inc A univ (P j) \ B).card := card_le_card (sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) bound)
    split at ct <;> omega
  let I := inc A univ (g i)
  have le : (inc A (pool f q) (P j)).card ≤ I.card := by
    unfold I;rw [eq];exact card_le_card (filter_subset_filter _ (subset_univ _))
  have := cert.1.1.1
  have hit (v : Fin c) : g v∈B := sub (mem_image_of_mem _ (mem_univ _))
  have er := card_erase_add_one (hit i)
  have ct := card_sdiff_add_card_inter I B
  have safe : I ∩ B ⊆ B.erase (g i) := by
    intro x h
    obtain ⟨a,z⟩ := mem_inter.mp h
    exact mem_erase.mpr ⟨by rintro rfl;have e := (mem_filter.mp a).2;exact ori _ _ e e,z⟩
  have := card_le_card safe
  change d≤(I \ B).card+t+loss
  by_cases z : i.val=0
  · have := nz z;omega
  let l : Fin c := ⟨i.val-1,by omega⟩
  have lv : l.val+1=i.val := by dsimp [l];omega
  have := card_erase_add_one (show g l∈B.erase (g i) from
    mem_erase.mpr ⟨fun e => by have := gi e;omega,hit l⟩)
  have h : I ∩ B ⊆ (B.erase (g i)).erase (g l) := by
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ (mem_filter.mp (mem_inter.mp hx).1).2 (path l i lv),safe hx⟩
  have := card_le_card h
  omega
#print axioms slots

/-- Payment for a target i shifted by s, using only chords on the
    common reference path. The empty band gives the direct estimate. -/
def Paid (A : V → V → Prop) (P : Fin n → V) (r i : Fin c) (s t : ℕ) :=
  ∃ l e : ℕ, i.val<l ∧ l≤e ∧ e≤c ∧
    (∀ x y : Fin n, x.val=i.val+s → l+s≤y.val → y.val<e+s → ¬ A (P y) (P x)) ∧
    r.val+s ≤ i.val+2*(t+1+(e-l))


end BurrP1.Twin.Spine.Retry
