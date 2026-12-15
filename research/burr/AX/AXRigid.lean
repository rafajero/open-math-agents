import AXHigh
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000
/-- In the first range outside Room the only possible deficiency
    forces a consecutive sequence and an almost universal tip. -/
theorem rigid (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Unified.Full A m f) (budget : c+d=m+2) (hr : 4≤r.val)
    (b : Frame A f r p w) (best : Best A f r p)
    (one : 1≤n) (band : r.val≤2*n+3)
    (bad : (inc A univ w \ insert w (univ.image p)).card+n<d) :
    r.val=2*n+3 ∧ f w+1=r.val ∧
      ∀ j : Fin c, 0<j.val → A (p j) w ∧ f (p j)=r.val-1+j.val := by
  have low : f w<r.val := by
    by_contra! hi
    have := highTip ori good full budget hr b best hi
    omega
  obtain ⟨q,D,S,cut,pos,_,_,_,hit,dc,credit⟩ := count ori full budget b bad one
  let o : Fin c := ⟨0,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  have ol : o.val=0 := rfl
  have ll : l.val+1=r.val := by dsimp [l];omega
  have miss : S.card<c := by
    by_contra! h
    have eq : S=univ := eq_of_subset_of_card_le (subset_univ S) (by simpa)
    have := (hit o (by rw [eq];simp)).1
    exact ArmFree.avoid good hr b best o l ol ll (by omega) (hit l (by rw [eq];simp)).2
  have z : (S.filter fun j => f (p j)≤f w).card=0 := by omega
  have above (j) (hj : j∈S) : f w<f (p j) := by
    by_contra! e
    have := card_pos.mpr (show (S.filter fun j => f (p j)≤f w).Nonempty from
      ⟨j,mem_filter.mpr ⟨hj,e⟩⟩)
    omega
  have off : o∉S := fun h => by have := above o h;have := b.cap o;omega
  have eq : S=univ.erase o :=
    eq_of_subset_of_card_le (fun j hj => mem_erase.mpr ⟨by rintro rfl;contradiction,mem_univ _⟩) (by
      have := card_erase_add_one (mem_univ o)
      rw [card_univ,Fintype.card_fin] at this;omega)
  have yes (j : Fin c) (l : 0<j.val) : j∈S := by rw [eq];simp;omega
  have grow (k : ℕ) (h : k+1<c) : r.val+k≤f (p ⟨k+1,h⟩) := by
    induction k with
    | zero =>
      have := above _ (yes ⟨0+1,h⟩ (by simp))
      omega
    | succ k ih =>
      have := ih (by omega)
      have := b.mono ⟨k+1,by omega⟩ ⟨k+1+1,h⟩ (by simp)
      omega
  refine ⟨by omega,by omega,fun j l => ⟨(hit j (yes j l)).2,?_⟩⟩
  have a := grow (j.val-1) (by omega)
  rw [show (⟨j.val-1+1,by omega⟩ : Fin c)=j by apply Fin.ext;dsimp;omega] at a
  have := b.cap j
  omega
#print axioms rigid
end BurrP1.Twin.Spine.Side
