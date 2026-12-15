import BDPair
namespace BurrP1.Twin.Spine.PairStage
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

/- Notch.makeFrame with the dominance alternative of Notch.pair preserved. -/
set_option maxHeartbeats 2800000 in
omit [DecidableRel A] in
theorem balanced (good : PairStage.Good A f) (r : Fin c) (pos : 3≤r.val)
    (reach : ∃ v, c+r.val-2 ≤ f v) : ∃ p w, Frame A f r p w ∧ f w < 2*r.val-1 ∧ (f w<r.val ∨ ∀ j : Fin c, j.val<r.val → f (p j)≤f w) := by
  obtain ⟨v,h⟩ := reach
  obtain ⟨q,_,qr,qe⟩ := traceRank _ _ _ _ (rankValid good) (f v-1) v (by omega)
  let a := 2*r.val-2
  have top : f (q a)=2*r.val-1 := by rw [qr _ (by unfold a;omega)];unfold a;omega
  obtain ⟨y,w,b,d,g,l,fw,tw,ny,avoid,dom⟩ := PairStage.pair good (q a) r.val (by omega) top
  obtain ⟨u,uy,ur,ue⟩ := traceRank _ _ _ _ (rankValid good) (f y-1) y (by omega)
  let i : Fin c := ⟨1,by omega⟩
  have ii : i.val=1 := rfl
  let t (j : Fin c) := if j.val < r.val then u (f y-r.val+j.val) else q (r.val-2+j.val)
  have lo (j : Fin c) (e : j.val<r.val) : f (t j)=f y-r.val+j.val+1 := by
    unfold t;rw [if_pos e,ur _ (by omega)]
  have hi (j : Fin c) (e : r.val≤j.val) : f (t j)=r.val-1+j.val := by
    unfold t;rw [if_neg (by omega),qr _ (by omega)];omega
  have tr : t r=q a := by simp [t,a,show r.val-2+r.val=2*r.val-2 by omega]
  have choose : ∃ z,A (t i) z ∧ 0<f z ∧ f z<f (t i) ∧ z≠w := by
    have atI := lo i (by omega)
    by_cases big : 2<f (t i)
    · exact PairStage.lower good _ _ big
    obtain ⟨z,ez,kz⟩ := (good (t i) (by omega)).1
    refine ⟨z,ez,by omega,by omega,?_⟩
    intro eq
    subst z
    omega
  obtain ⟨z,ez,pz,kz,nz⟩ := choose
  let p (j : Fin c) := if j.val=0 then z else t j
  have same (j : Fin c) (e : 0<j.val) : p j=t j := if_neg (by omega)
  have pr : p r=q a := (same _ (by omega)).trans tr
  have lb (j : Fin c) (e : 0<j.val) (k : j.val<r.val) :
      f (p j)=f y-r.val+j.val+1 := by rw [same _ e,lo _ k]
  have hb (j : Fin c) (e : r.val≤j.val) : f (p j)=r.val-1+j.val := by
    rw [same _ (by omega),hi _ e]
  have start := lo i (by omega)
  have lim (j : Fin c) (e : j.val=0) : p j=z := if_pos e
  refine ⟨p,w,⟨fw,by omega,?_,?_,?_,?_,?_,by rw [pr];exact d⟩,by omega,?_⟩
  · intro j
    by_cases k : j.val=0
    · rw [lim j k];omega
    rcases lt_or_ge j.val r.val with o|o
    · rw [lb j (by omega) o];omega
    rw [hb j o]
  · intro j
    by_cases k : j.val=0
    · rw [lim j k];omega
    rcases lt_or_ge j.val r.val with o|o
    · rw [lb j (by omega) o];omega
    rw [hb j o];omega
  · intro j k jk
    by_cases a : j.val=0
    · rw [lim j a]
      rcases lt_or_ge k.val r.val with o|o
      · rw [lb k (by omega) o];omega
      rw [hb k o];omega
    rcases lt_or_ge k.val r.val with o|o
    · rw [lb j (by omega) (by omega),lb k (by omega) o];omega
    rw [hb k o]
    rcases lt_or_ge j.val r.val with b|b
    · rw [lb j (by omega) b];omega
    rw [hb j b];omega
  · intro j eq
    by_cases k : j.val=0
    · rw [lim j k] at eq;exact nz eq
    have fe := congrArg f eq
    rcases lt_or_ge j.val r.val with o|o
    · rw [lb j (by omega) o] at fe
      have jj : f y-r.val+j.val=f y-1 := by omega
      rw [same _ (by omega)] at eq;unfold t at eq
      rw [if_pos o,jj,uy] at eq;exact ny eq
    rw [hb j o] at fe;omega
  intro j k e
  by_cases z' : j.val=0
  · rw [lim j z',same k (by omega),show k=i by apply Fin.ext;omega]
    exact ez
  by_cases u' : k.val < r.val
  · rw [same k (by omega),same j (by omega)]
    unfold t
    rw [if_pos u',if_pos (by omega),← e,← Nat.add_assoc]
    exact ue _ (by omega)
  by_cases v' : j.val < r.val
  · rw [show k=r by exact Fin.ext (by omega),pr,same j (by omega)]
    unfold t
    rw [if_pos v',show f y-r.val+j.val=f y-1 by omega,uy]
    exact b
  rw [same k (by omega),same j (by omega)]
  unfold t
  rw [if_neg u',if_neg v',← e,← Nat.add_assoc]
  exact qe _ (by omega)

  by_cases k : f w<r.val
  · exact .inl k
  refine .inr (fun j h => ?_)
  by_cases v : j.val=0
  · rw [lim j v];omega
  rw [lb j (by omega) h];omega
#print axioms balanced

end BurrP1.Twin.Spine.PairStage
