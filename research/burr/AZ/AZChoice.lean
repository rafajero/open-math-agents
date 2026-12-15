import AYLimit
namespace BurrP1.Twin.Spine.Rebate
open Secure
open Ascent Finset SimpleGraph Thirteen
open DownCut (Line Stage down thin Prefer)
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A] {c a m : ℕ}
variable {r : Fin c} {p : Fin c → V} {w : V} {f : V → ℕ}


/-- When the tip points down into the upper arm, the target has at
most one descending high exit on this choice of the fork. -/
def ReturnSafe (f : V → ℕ) (r : Fin c) (p : Fin c → V) (w : V) :=
  ∀ i, r.val ≤ (i : Fin c).val → A w (p i) → f (p i) < f w → down A f r.val (p i) ≤ 1

set_option maxHeartbeats 3800000 in
/-- Minimize the pivot rank among preferred forks, then minimize the
    lower entrance rank at that pivot. This bounds descending exits both
    below the pivot and at a tip supporting a full ascending chain. -/
theorem chooseSafe (_ori : ∀ x y, A x y → ¬ A y x) {f : V → ℕ}
    (r : Fin c) (ok : DownCut.Stage A r.val a m r.val f)
    (size : r.val+a+1=c) (big : 4≤r.val) (_arm : 2≤a)
    (ex : ∃ x y w, Promising A f r.val a x y w) :
    ∃ p w, Line A f r a p w ∧ Secure.Safe A f r p w ∧ ReturnSafe A f r p w := by
  let X := univ.filter fun x => ∃ y w, Forked A f r.val a x y w ∧ Prefer A f r.val a x w ∧ Useful A f a x w
  obtain ⟨x₀,h₀⟩ := Secure.eligible A ex
  obtain ⟨x,hx,pmin⟩ := X.exists_min_image f ⟨x₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  have rootMin (u v z) (hv : Forked A f r.val a u v z) (desc : f z<f u) : f x ≤ f u :=
    pmin _ (mem_filter.mpr ⟨mem_univ _,v,z,hv,.inl desc,.inl desc⟩)
  let Y := univ.filter fun y => ∃ w, Forked A f r.val a x y w ∧ Prefer A f r.val a x w ∧ Useful A f a x w
  obtain ⟨y₁,h₁⟩ := (mem_filter.mp hx).2
  obtain ⟨y,hy,mn⟩ := Y.exists_min_image f ⟨y₁,mem_filter.mpr ⟨mem_univ _,h₁⟩⟩
  obtain ⟨w,⟨⟨xy,xw,yw,ry,fw,fx⟩,px,b,cb,miss⟩,pref,useful⟩ := (mem_filter.mp hy).2
  have min' (v) (hv : Forked A f r.val a x v w) : f y≤f v :=
    mn _ (mem_filter.mpr ⟨mem_univ _,w,hv,pref,useful⟩)
  let n := r.val-1
  have N : n+1=r.val := by unfold n;omega
  obtain ⟨q,qy,qr,st,qe,sk⟩ := AllCuts.precise A ok.path n y (by omega)
  let p (i : Fin c) := if i.val<r.val then q i.val else b (i.val-r.val)
  have er : p r=x := by simp [p,cb.root]
  have low (i : Fin c) (l : i.val<r.val) : p i=q i.val := if_pos l
  have high (i : Fin c) (l : r.val ≤ i.val) : p i=b (i.val-r.val) := if_neg (by omega)
  have diff (i : Fin c) (l : i.val<n) : f (p i)<f y := by
    rw [low i (by omega),← qy]
    exact st i.val n l le_rfl
  have up (i : Fin c) (l : i.val<r.val) : 0 < f (p i) ∧ f (p i) ≤ f y := by
    by_cases h : i.val=n
    · rw [low i l,h,qy];omega
    exact ⟨by rw [low i l];exact qr _ (by omega),(diff i (by omega)).le⟩
  have upper (i : Fin c) (l : r.val ≤ i.val) : f x≤f (p i) := by
    by_cases h : i=r
    · rw [h,er]
    have t := cb.rise 0 (i.val-r.val) (by omega) (by omega)
    rw [cb.root,← high i l] at t;omega
  have sep (i : Fin c) : p i ≠ w := by
    by_cases l : i.val<r.val
    · by_cases g : i.val=n
      · rw [low i l,g,qy];exact yw
      have := diff i (by omega)
      intro e;rw [e] at this;omega
    rw [high i (by omega)];exact miss _ (by omega)
  have path (i j : Fin c) (l : i.val+1=j.val) : A (p j) (p i) := by
    by_cases g : j=r
    · subst j;rw [er,low i (by omega),show i.val=n by omega,qy];exact xy
    by_cases u : j.val<r.val
    · rw [low i (by omega),low j u,← l]
      exact qe _ (by omega)
    rw [high i (by omega),high j (by omega),show j.val-r.val=i.val-r.val+1 by omega]
    exact cb.link _ (by omega)
  have strict (i j : Fin c) (lt : i.val<j.val) : f (p i)<f (p j) := by
    by_cases u : j.val<r.val
    · rw [low i (by omega),low j u];exact st _ _ lt (by omega)
    by_cases v : i.val<r.val
    · have := up i v;have := upper j (by omega);omega
    rw [high i (by omega),high j (by omega)]
    exact cb.rise _ _ (by omega) (by omega)
  have inj : Function.Injective p := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim ((strict _ _ h).ne (congrArg f eq))
    · exact Fin.ext h
    exact False.elim ((strict _ _ h).ne (congrArg f eq.symm))
  let d (i : Fin c) (l : ℕ) : Fin c := ⟨min (i.val+l) (c-1),by omega⟩
  have dv (i : Fin c) (u : i.val<r.val) (l) (b : l≤a) : (d i l).val=i.val+l := by dsimp [d];omega
  have deep (cy : Has A f a w) : down A f r.val w ≤ 1 := by
    apply thin A cy
    intro v z fork desc
    rcases pref with less|all
    · exact less.not_ge (rootMin _ _ _ fork desc)
    exact desc.not_ge (all _ _ _ fork)
  have back : ReturnSafe A f r p w := by
    intro i hi arc fall
    have hi' := upper i hi
    rcases pref with less|all
    · omega
    have chain : Has A f a (p i) := by
      rcases useful with lt|has|full
      · omega
      · obtain ⟨q,cq⟩ := has
        exact ⟨_,DownCut.attach A arc fall cq (by omega)⟩
      rw [high i hi]
      exact full b cb _ (by omega)
    apply thin A chain
    intro v z fork desc
    exact desc.not_ge (all _ _ _ fork)
  refine ⟨p,w,?_,?_,back⟩
  case refine_2 =>
    intro highW
    rcases pref with less|all
    · left
      apply deep
      exact ⟨_,DownCut.attach A xw less cb (by omega)⟩
    have lx := all x y w ⟨⟨xy,xw,yw,ry,fw,fx⟩,px,b,cb,miss⟩
    rcases useful with lt|has|full
    · omega
    · exact .inl (deep has)
    right
    intro i hi
    rw [high i hi]
    exact Secure.block A all full cb miss (by omega) highW lx _ (by omega)
  refine ⟨inj,sep,path,by rw [er];exact xw,by omega,?_,strict,?_,?_,?_,?_,?_⟩
  · intro i
    rcases lt_or_ge i.val r.val with h|h
    · exact (up i h).1
    have := upper i h;omega
  · intro i j gap l e
    rw [low i (by omega)] at e ⊢
    rw [low j l] at e
    have h := st i.val (j.val-1) (by omega) (by omega)
    rw [← show j.val-1+1=j.val by omega] at e
    by_contra! big
    exact h.not_ge (sk (j.val-1) (by omega) _ e (by omega))
  · intro i gap e
    by_contra! big
    have h := diff i (by omega)
    rw [er] at e
    exact h.not_ge (min' (p i) ⟨⟨e,xw,sep i,big,by omega,.inr (by omega)⟩,px,b,cb,miss⟩)
  · intro i u _
    have cy : Chain A f a (p i) (p ∘ d i) := by
      refine ⟨congrArg p (Fin.ext (by rw [dv i u 0 (by omega),Nat.add_zero])),?_,?_⟩
      · intro l hl;apply path;rw [dv i u l hl.le,dv i u _ hl];omega
      intro l j lj hj;apply strict;rw [dv i u l (by omega),dv i u _ hj];omega
    apply thin A ⟨_,cy⟩
    intro v z fork desc
    have less := strict i r u
    rw [er] at less
    exact less.not_ge (rootMin _ _ _ fork desc)
  · intro i u
    exact (up i u).2.trans fw
  exact fun cy _ => deep cy
#print axioms chooseSafe

end BurrP1.Twin.Spine.Rebate
