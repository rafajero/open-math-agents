import BNTrace
namespace BurrP1.Twin.Spine.Fresh
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A]
  {c m a r s j : ℕ} {K f L G : V → ℕ} {H : V → Prop}
set_option maxHeartbeats 4800000
variable {r : Fin c}

theorem build (ok : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f)
    (stg : Layers A (P A f r.val) (C A f r.val) f c m s L)
    (size : r.val+a+1=c) (big : 4≤r.val) {v : V} (hit : a<L v) :
    ∃ p w, Base A (lift f L) r p w ∧
      (∀ i : Fin c,i.val< r.val → 0<f (p i) ∧ L (p i)=0) ∧
      (0<f w ∧ L w=0) ∧
      (∀ i : Fin c,r.val≤ i.val → L (p i)=i.val-r.val+1) := by
  obtain ⟨b,bl,be,_⟩ := trace A stg a v hit
  let x := b 0
  obtain ⟨y,w,xy,xw,yw,ry,fw,ly,lw,mn⟩ := exitPair A stg (show L x=1 from bl 0 (by omega))
  let n := r.val-1
  have N : n+1=r.val := by unfold n;omega
  obtain ⟨q,qy,qr,st,qe,sk⟩ := AllCuts.precise A ok n y (by omega)
  let p (i : Fin c) := if i.val< r.val then q i.val else b (i.val-r.val)
  have er : p r=x := by simp [p,x]
  have low (i : Fin c) (l : i.val< r.val) : p i=q i.val := if_pos l
  have high (i : Fin c) (l : r.val ≤ i.val) : p i=b (i.val-r.val) := if_neg (by omega)
  have diff (i : Fin c) (l : i.val<n) : f (p i)<f y := by
    rw [low i (by omega),← qy]
    exact st i.val n l le_rfl
  have up (i : Fin c) (l : i.val< r.val) : 0 < f (p i) ∧ f (p i) ≤ f y := by
    by_cases h : i.val=n
    · rw [low i l,h,qy];omega
    exact ⟨by rw [low i l];exact qr _ (by omega),(diff i (by omega)).le⟩
  have q0 (i) (h : i≤n) : L (q i)=0 := by
    induction h using Nat.decreasingInduction with
    | self => rw [qy,ly]
    | of_succ i hi ih =>
      by_contra! pos
      have := stg.descent _ _ (qe i hi) (qr i hi.le) (st i (i+1) (by omega) hi) (by omega)
      omega
  have small (i : Fin c) (h : i.val< r.val) : L (p i)=0 := by rw [low i h];exact q0 _ (by omega)
  have lev (i : Fin c) (h : r.val≤ i.val) : L (p i)=i.val-r.val+1 := by
    rw [high i h,bl _ (by omega)]
  have ls (i : Fin c) (h : i.val< r.val) : lift f L (p i)=f (p i) := if_pos (small _ h)
  have lg (i : Fin c) (h : r.val≤ i.val) : lift f L (p i)=univ.sup f+(i.val-r.val+1) := by
    unfold lift;rw [lev _ h,if_neg (by omega)]
  have ws : lift f L w=f w := if_pos lw
  have sep (i : Fin c) : p i ≠ w := by
    by_cases l : i.val< r.val
    · by_cases g : i.val=n
      · rw [low i l,g,qy];exact yw
      have := diff i (by omega)
      intro e;rw [e] at this;omega
    have := lev i (by omega);intro e;rw [e] at this;omega
  have path (i j : Fin c) (l : i.val+1=j.val) : A (p j) (p i) := by
    by_cases g : j=r
    · subst j;rw [er,low i (by omega),show i.val=n by omega,qy];exact xy
    by_cases u : j.val< r.val
    · rw [low i (by omega),low j u,← l]
      exact qe _ (by omega)
    rw [high i (by omega),high j (by omega),show j.val-r.val=i.val-r.val+1 by omega]
    exact be _ (by omega)
  have strict (i j : Fin c) (lt : i.val<j.val) : lift f L (p i)<lift f L (p j) := by
    by_cases u : j.val< r.val
    · rw [ls i (by omega),ls j u,low i (by omega),low j u];exact st _ _ lt (by omega)
    rw [lg j (by omega)]
    by_cases z : i.val< r.val
    · have : f (p i)≤univ.sup f := le_sup (mem_univ _)
      rw [ls i z];omega
    rw [lg i (by omega)];omega
  have inj : Function.Injective p := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim ((strict _ _ h).ne (congrArg (lift f L) eq))
    · exact Fin.ext h
    exact False.elim ((strict _ _ h).ne (congrArg (lift f L) eq.symm))
  refine ⟨p,w,⟨inj,sep,path,by rw [er];exact xw,by omega,?_,strict,?_,?_,?_⟩,
    fun i h => ⟨(up i h).1,small i h⟩,⟨by omega,lw⟩,lev⟩
  · intro i
    rcases lt_or_ge i.val r.val with h|h
    · rw [ls i h];exact (up i h).1
    rw [lg i h];omega
  · intro i j gap l e
    rw [ls i (by omega)]
    rw [low i (by omega)] at e ⊢
    rw [low j l] at e
    have h := st i.val (j.val-1) (by omega) (by omega)
    rw [← show j.val-1+1=j.val by omega] at e
    by_contra! big
    exact h.not_ge (sk (j.val-1) (by omega) _ e (by omega))
  · intro i gap e
    rw [ls i (by omega)]
    rw [er] at e
    by_contra! h
    exact (diff i (by omega)).not_ge (mn _ e (sep i) (small i (by omega)) h)
  intro i h
  rw [ls i h,ws];exact (up i h).2.trans fw
#print axioms build
end BurrP1.Twin.Spine.Fresh
