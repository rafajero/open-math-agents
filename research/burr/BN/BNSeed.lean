import AUFull

/- Altura de uma bifurcação, contada para cima ao longo de arcos de
   posto estritamente decrescente. O vértice de bifurcação conta um. -/
namespace BurrP1.Twin.Spine.Fresh
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} (A : V → V → Prop) {f : V → ℕ} {r a m n : ℕ} {x y : V}
set_option maxHeartbeats 3000000

inductive Descent (f : V → ℕ) (r : ℕ) : V → ℕ → Prop
  | fork {x y w : V} (e : A x y) (g : A x w) (ne : y≠w)
      (hy : r<f y) (hw : r<f w) (ly : f y<f x) (lw : f w<f x) :
      Descent f r x 1
  | step {x y : V} {n : ℕ} (e : A x y) (lt : f y<f x) (d : Descent f r y n) :
      Descent f r x (n+1)

theorem span (d : Descent A f r x n) : 0<n ∧ r+n<f x := by
  induction d <;> omega
#print axioms span

noncomputable def P (f : V → ℕ) (r : ℕ) (x : V) :=
  ((range (f x)).filter (Descent A f r x)).sup id

def C (f : V → ℕ) (r : ℕ) (x : V) := r<f x ∧ P A f r x=0

theorem bound (d : Descent A f r x n) : n≤P A f r x := by
  have := span A d
  exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (by omega : n<f x),d⟩)
#print axioms bound

theorem attained (pos : 0<P A f r x) : Descent A f r x (P A f r x) := by
  let S := (range (f x)).filter (Descent A f r x)
  have ne : S.Nonempty := by
    by_contra h
    change 0<S.sup id at pos
    rw [not_nonempty_iff_eq_empty.mp h,sup_empty] at pos
    exact lt_irrefl _ pos
  obtain ⟨n,mem,maximal⟩ := S.exists_max_image id ne
  have dn := (mem_filter.mp mem).2
  have eq : P A f r x=n := le_antisymm (Finset.sup_le_iff.mpr maximal) (bound A dn)
  rw [eq]
  exact dn
#print axioms attained

theorem high (px : 0<P A f r x) : r<f x := by
  have := span A (attained A px)
  omega
#print axioms high

theorem rise (e : A x y) (lt : f y<f x) (py : 0<P A f r y) :
    P A f r y<P A f r x :=
  bound A (.step e lt (attained A py))
#print axioms rise

theorem two (px : P A f r x=1) :
    ∃ y w, A x y ∧ A x w ∧ y≠w ∧ C A f r y ∧ C A f r w ∧ f y<f x ∧ f w<f x := by
  have d := attained A (show 0<P A f r x by omega)
  rw [px] at d
  cases d with
  | fork e g ne hy hw ly lw =>
    refine ⟨_,_,e,g,ne,⟨hy,?_⟩,⟨hw,?_⟩,ly,lw⟩
    · by_contra! pos
      have := rise A e ly (Nat.pos_of_ne_zero pos)
      omega
    by_contra! pos
    have := rise A g lw (Nat.pos_of_ne_zero pos)
    omega
  | step _ _ d =>
    have := span A d
    omega
#print axioms two

theorem prev (px : 1<P A f r x) :
    ∃ y, A x y ∧ f y<f x ∧ P A f r y+1=P A f r x := by
  have d := attained A (show 0<P A f r x by omega)
  generalize h : P A f r x=n at d
  cases d with
  | fork => omega
  | step e lt d =>
    have := (span A d).1
    have := bound A d
    have := rise A (r:=r) e lt (by omega)
    exact ⟨_,e,lt,by omega⟩
#print axioms prev

theorem walkRise (walk : Terminal.Walk A f x y) (px : 0<P A f r x) (ne : x≠y) :
    P A f r x<P A f r y := by
  have all (v) (path : Terminal.Walk A f x v) : v=x ∨ P A f r x<P A f r v := by
    unfold Terminal.Walk at path
    induction path with
    | refl => exact .inl rfl
    | @tail u v _ st ih =>
      right
      rcases ih with eq|lt
      · subst u
        exact rise A st.1 st.2.2 px
      exact lt.trans (rise A st.1 st.2.2 (px.trans lt))
  exact (all y walk).resolve_left ne.symm
#print axioms walkRise

variable [Fintype V] [DecidableRel A]

theorem seed (ori : ∀ x y,A x y → ¬ A y x) (r a m : ℕ) :
    ∃ f, DownCut.Peak A r a m (r-1) f :=
  DownCut.peakAt A ori r a m (r-1) (by omega)
#print axioms seed

theorem bill (peak : DownCut.Peak A r a m (r-1) f) (hr : 4≤r) (x : V) (hx : 0<f x) :
    ∃ q≤r-1, q<f x ∧
      2*m+1+Terminal.debit A f q x ≤ 2*(inc A (pool f q) x).card + q := by
  obtain ⟨q,b,lt,c,_⟩ := peak.1.strong x hx
  rw [TightStage.cost,if_neg (show q≠r by omega)] at c
  exact ⟨q,b,lt,by omega⟩
#print axioms bill

theorem indep (ori : ∀ x y,A x y → ¬ A y x) (peak : DownCut.Peak A r a m (r-1) f)
    (e : A x y) (px : 0<P A f r x) : P A f r x ≠ P A f r y := by
  intro eq
  rcases lt_or_ge (f y) (f x) with lt|le
  · exact (rise A e lt (by omega : 0<P A f r y)).ne eq.symm
  have ne : x≠y := by rintro rfl;exact ori _ _ e e
  have := high A px
  have walk := DownCut.forceWalk A peak (by omega) e ne (by omega) le
  exact (walkRise A walk px ne).ne eq
#print axioms indep

theorem unit (peak : DownCut.Peak A r a m (r-1) f)
    (cx : C A f r x) (hy : r<f y) (e : A x y) (lt : f y<f x) :
    f y+1=f x := by
  obtain ⟨v,g,l⟩ := (peak.1.path x (by omega)).2.2 (by omega)
  by_contra ne
  have d : Descent A f r x 1 := .fork e g (by rintro rfl;omega) hy (by omega) lt (by omega)
  have := bound A d
  have := cx.2
  omega
#print axioms unit

/-- Na parte sem bifurcação, cada descida do passeio é unitária. -/
theorem unitWalk (peak : DownCut.Peak A r a m (r-1) f)
    (hx : r<f x) (cy : C A f r y) (walk : Terminal.Walk A f x y) :
    ∃ q, Chain A f (f y-f x) x q ∧ q (f y-f x)=y := by
  unfold Terminal.Walk at walk
  induction walk using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨fun _ => y,⟨rfl,by intros;omega,by intros;omega⟩,rfl⟩
  | @head v w st walk ih =>
    obtain ⟨e,_,lt⟩ := st
    have hw : r<f w := hx.trans lt
    have cw : C A f r w := by
      refine ⟨hw,?_⟩
      by_cases eq : w=y
      · rw [eq,cy.2]
      by_contra! bad
      have := walkRise A walk (Nat.pos_of_ne_zero bad) eq
      have := cy.2
      omega
    have eq := unit A peak cw hx e lt
    have le : f w≤f y := by
      by_cases z : w=y
      · rw [z]
      exact (Terminal.walkGrow A walk z).le
    obtain ⟨q,chain,last⟩ := ih hw
    refine ⟨_,Secure.attach A e lt chain (by omega : f y-f v≤f y-f w+1),?_⟩
    rw [if_neg (by omega : f y-f v≠0),show f y-f v-1=f y-f w by omega,last]
#print axioms unitWalk

/-- O arco ascendente longo, junto à descida unitária, produz uma
    bifurcação com ponta no alto, fora dos a passos iniciais. -/
theorem gap (peak : DownCut.Peak A r a m (r-1) f) (hr : 4≤r)
    (no : ¬∃ x y w, Forked A f r a x y w)
    (e : A x y) (cx : C A f r x) (cy : C A f r y) :
    f y≤f x+a := by
  by_contra! big
  have hx := cx.1
  have walk := DownCut.forceWalk A peak (by omega) e (by rintro rfl;omega) (by omega) (by omega)
  obtain ⟨q,chain,last⟩ := unitWalk A peak hx cy walk
  obtain ⟨v,g,l⟩ := (peak.1.path x (by omega)).2.2 (by omega)
  apply no
  refine ⟨x,v,y,⟨g,e,by rintro rfl;omega,by omega,by omega,.inr (by omega)⟩,
    by omega,q,⟨chain.root,fun i hi => chain.link i (by omega),
    fun i j h b => chain.rise i j h (by omega)⟩,?_⟩
  intro i hi eq
  have := chain.rise i (f y-f x) (by omega) le_rfl
  rw [eq,last] at this
  exact lt_irrefl _ this
#print axioms gap

theorem proper (ori : ∀ x y,A x y → ¬ A y x) (peak : DownCut.Peak A r a m (r-1) f)
    (hr : 4≤r) (arm : 2≤a) (no : ¬∃ x y w, Forked A f r a x y w)
    (e : A x y) (cx : C A f r x) (cy : C A f r y) :
    f x % (a+1) ≠ f y % (a+1) := by
  rcases lt_trichotomy (f x) (f y) with lt|eq|gt
  · exact different lt (gap A peak hr no e cx cy)
  · have := cx.1
    exact (DownCut.breakTie A peak (by omega) e (by rintro rfl;exact ori _ _ e e) (by omega) eq).elim
  have := unit A peak cx cy.1 e gt
  exact (different (a:=a) gt (by omega)).symm
#print axioms proper
end BurrP1.Twin.Spine.Fresh
