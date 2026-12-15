import BAReserve
namespace BurrP1.Twin.Spine.Cross
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


noncomputable def used (w : V) (g : Fin c → V) := insert w (univ.image g)
omit [Fintype V] in
theorem cost (w : V) (g : Fin c → V) : (used w g).card≤c+1 :=
  (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (by simp : (univ : Finset (Fin c)).card≤c)) _)

structure Walk (A : V → V → Prop) [DecidableRel A] (w : V) (r : Fin c) (d : ℕ) (g : Fin c → V) : Prop where
  inj : Function.Injective g
  sep : ∀ i,g i≠w
  path : ∀ i j : Fin c,i.val+1=j.val → A (g j) (g i)
  br : A (g r) w
  last : ∀ i : Fin c,i.val+1=c → d≤(inc A univ (g i) \ used w g).card

theorem jump (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (hr : 4≤r.val) (rv : R.val=r.val)
    (low : f w<r.val) (k : ℕ) (rk : r.val≤k) (sm : k+1<c)
    (x y : Fin n) (xe : x.val=k+s) (xy : x.val<y.val)
    (chord : A (P y) (P x)) (fit : c+(y.val-k-1)≤n) (cost0 : r.val+(y.val-k-1)<c)
    (branch : ∀ j : Fin n,j.val=r.val+s → A (P j) w) :
    ∃ g : Fin c → V, Walk A w r d g ∧
      (∀ (l : Fin c) (j : Fin n),l.val≤k → j.val=l.val+s → g l=P j) ∧
      (∀ l : Fin c,k<l.val → ∃ j : Fin n,j.val=y.val+(l.val-k-1) ∧ g l=P j) ∧
      (∀ l : Fin c,k<l.val → r.val+y.val≤l.val+k+3 →
        d≤(inc A univ (g l) \ used w g).card+1) := by
  let v := y.val-k-1
  have ve : y.val=k+1+v := by unfold v;omega
  let idx (l : Fin c) : Fin n := ⟨if l.val≤k then l.val+s else l.val+v,by split <;> omega⟩
  let g := P ∘ idx
  have lt (l : Fin c) (h : l.val≤k) : (idx l).val=l.val+s := if_pos h
  have gt (l : Fin c) (h : k<l.val) : (idx l).val=l.val+v := if_neg (by omega)
  have inj : Function.Injective idx := by
    intro i j h;have := congrArg Fin.val h;dsimp only [idx] at this;split_ifs at this <;> omega
  have gi : Function.Injective g := (Function.Injective.of_comp b.base.inj : Function.Injective P).comp inj
  have path (i j : Fin c) (ij : i.val+1=j.val) : A (P (idx j)) (P (idx i)) := by
    by_cases z : i.val=k
    · rw [show idx i=x from Fin.ext (by rw [lt i z.le];omega),
          show idx j=y from Fin.ext (by rw [gt j (by omega)];omega)];exact chord
    apply b.path
    dsimp only [idx];split_ifs <;> omega
  have pay (l : Fin c) (a : k<l.val) (loss : ℕ) (credit : r.val+v≤l.val+2*loss) :
      d≤(inc A univ (g l) \ used w g).card+loss := by
    let T : Fin (c+v) := ⟨R.val,by omega⟩
    let H := Fin.castLE (show c+v≤n from fit)
    have bt := Side.trim (r:=T) b fit rfl (by omega)
    let j : Fin (c+v) := ⟨(idx l).val,by rw [gt l (by omega)];omega⟩
    have bound : used w g ⊆ insert w (univ.image (P ∘ H)) := by
      apply insert_subset (mem_insert_self _ _)
      intro z hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      let y' : Fin (c+v) := ⟨(idx a).val,by dsimp only [idx];split <;> omega⟩
      exact mem_insert_of_mem (mem_image.mpr ⟨y',mem_univ _,rfl⟩)
    have tv : T.val=R.val := rfl
    exact Side.bookedSlots (t:=0) (i:=l) ori full bd bt rfl (by omega) j (gt l (by omega))
      gi path rfl (used w g) (subset_insert _ _) bound (cost _ _) loss (by omega) (by omega)
  refine ⟨g,⟨gi,fun i => b.sep _,path,branch (idx r) (lt r rk),?_⟩,?_,?_,?_⟩
  · intro l h;exact pay l (by omega) 0 (by omega)
  · intro l j h e
    change P (idx l)=P j
    rw [show idx l=j from Fin.ext ((lt l h).trans e.symm)]
  · intro l h; exact ⟨idx l,by rw [gt l h];omega,rfl⟩
  intro l h a;exact pay l h 1 (by omega)
#print axioms cost
#print axioms jump

end BurrP1.Twin.Spine.Cross
