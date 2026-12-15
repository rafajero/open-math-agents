import BCRecover
namespace BurrP1.Twin.Spine.Packing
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


/-- A request can pay the direct price or rely on enough starts.
The allowance δ covers any extra shift in the upper tail. -/
def Step (r i : Fin c) (u : Fin d → Wide.Base c) (s t h l δ : ℕ) :=
  r.val+s+δ≤ i.val+2*(t+l) ∨ (i=r ∧ s+δ≤2*(t+l)+2) ∨
    (r.val≤ i.val+s ∧ i.val+s+1<c ∧ s < count r i s t l) ∨
    Window r i u s t h (count r i s t l-δ)

def Blocked (A : V → V → Prop) (P : Fin n → V) (r : Fin c)
    (u : Fin d → Wide.Base c) (s t h : ℕ) :=
  ∀ (i : Fin c) W (x : Fin n), x.val=i.val+s → Window r i u s t h W →
    (∀ L≤s, ∃ Y : Finset (Fin n),
      (∀ y∈Y, c≤y.val ∧ y.val<c+L ∧ A (P y) (P x)) ∧ W≤Y.card+(s-L)) → False

variable {Q : Finset V} {h l δ v : ℕ}

theorem pay (ori : ∀ x y,A x y → ¬ A y x)
    (full : Unified.Full A m f) (bd : c+d=m+2) (b : Loose A f v r p w)
    (st : Stock A f r p w t Q) (hr : 4≤r.val)
    (prior : ∀ x∈Q, f x<f (p i))
    (cap : f (p i)≤r.val-1+i.val+s)
    (pos : 1≤l) (limit : v≤s+δ)
    (idx : Fin c → Fin n) (inj : Function.Injective idx)
    (xe : (idx i).val=i.val+s) (eq : p i=P (idx i))
    (after : ∀ j : Fin c, i.val<j.val → (idx i).val<(idx j).val ∧
      (idx j).val<c+s+δ ∧ p j=P (idx j))
    (stop : Blocked A P r u s t h)
    (step : Step r i u s t h l δ) :
    d ≤ (inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card + t + l := by
  by_cases cheap : r.val+v≤ i.val+2*(t+l) ∨ (i=r ∧ v≤2*(t+l)+2)
  · exact Rebook.band ori full bd b st hr i l (fun _ => pos) prior c c i.isLt le_rfl le_rfl
      (by intros;omega) (by simpa using cheap)
  by_contra! poor
  have win : Window r i u s t h (count r i s t l-δ) := by
    rcases step with e|e|big|w
    · exact (cheap (.inl (by omega))).elim
    · exact (cheap (.inr ⟨e.1,by have := e.2;omega⟩)).elim
    · exfalso
      have bound := excess ori full bd b st hr i l pos prior cap big.1 big.2.1 poor
      let T := univ.filter fun j : Fin c => i.val<j.val ∧ A (p j) (p i)
      have len := Ascent.width T (i.val+1) c (fun j hj => ⟨(mem_filter.mp hj).2.1,j.isLt⟩)
      change _+_ ≤ T.card at bound
      omega
    exact w
  have bound := excess ori full bd b st hr i l pos prior cap win.1 win.2.1 poor
  apply stop i _ (idx i) xe win
  intro L ls
  obtain ⟨Y,arcs,many⟩ := starts idx inj P i (idx i) xe eq (s+δ) (by omega : L≤s+δ)
    (fun j ij => ⟨(after j ij).1,by have := (after j ij).2.1;omega,(after j ij).2.2⟩) bound
  exact ⟨Y,arcs,by omega⟩
#print axioms pay

end BurrP1.Twin.Spine.Packing
