/- Rafael Jerônimo de Lima e Silva and Codex. Initial placements for R2
   (@minimumnz after @davmy). Simultaneous splitting into one new vertex.
   Old sites encode the injections of the pruned trees. -/
namespace Split743
variable {I X : Type}
def Inj {A C : Type} (f : A → C) := ∀ ⦃a b⦄, f a = f b → a = b

structure Base (I X : Type) where
  used : I → X → Prop
  root : I → X
  edge : I → X → X → Prop
  present : ∀ i, used i (root i)
  symm : ∀ {i x y}, edge i x y → edge i y x
  loop : ∀ {i x y}, edge i x y → x ≠ y
  owner : ∀ {i j x y}, edge i x y → edge j x y → i = j

variable (B : Base I X)
def Hit (M : I → X → Prop) (x y : X) : Prop := ∃ i, M i x ∧ B.edge i x y

structure Plan (M : I → X → Prop) : Prop where
  single : ∀ {i x y}, M i x → M i y → x = y
  unique : ∀ {x z y}, Hit B M x y → Hit B M z y → x = z
  cause : ∀ {i x}, M i x → x ≠ B.root i → Hit B M x (B.root i)
  respond : ∀ {i x}, Hit B M x (B.root i) → B.used i x → M i x
  clear : ∀ {i x}, M i (B.root i) → ¬ Hit B M x (B.root i)
  separate : ∀ {i j}, B.root i = B.root j →
    (M i (B.root i) ↔ M j (B.root j)) → i = j

def Placed (f : I → X → Option X) (z : I → Option X) : Prop :=
  (∀ i, Inj (f i)) ∧
  (∀ i x, B.used i x → f i x ≠ z i) ∧
  (∀ i j a b c d, B.edge i a b → B.edge j c d →
    f i a = f j c → f i b = f j d → i = j) ∧
  (∀ i j a b, B.edge j a b → f i (B.root i) = f j a → z i ≠ f j b) ∧
  Inj (fun i => (f i (B.root i), z i))

variable {B} {M : I → X → Prop}

theorem install (p : Plan B M) :
    ∃ f z, Placed B f z ∧ ∀ i, M i (B.root i) →
      f i (B.root i) = none ∧ z i = some (B.root i) := by
  classical
  let f (i : I) (x : X) := if M i x then (none : Option X) else some x
  have inj (i : I) : Inj (f i) := by
    intro a b h
    by_cases ha : M i a
    · by_cases hb : M i b
      · exact p.single ha hb
      · simp [f,ha,hb] at h
    · by_cases hb : M i b
      · simp [f,ha,hb] at h
      · simpa [f,ha,hb] using h
  have recover (u v : I) (a b c d : X) (ab : B.edge u a b) (cd : B.edge v c d)
      (ac : f u a = f v c) (bd : f u b = f v d) : a = c := by
    by_cases ma : M u a
    · have mc : M v c := by apply Classical.byContradiction; intro h; simp [f,ma,h] at ac
      have mb : ¬ M u b := fun h => B.loop ab (p.single ma h)
      have md : ¬ M v d := fun h => B.loop cd (p.single mc h)
      have eq : b = d := by simpa [f,mb,md] using bd
      subst d
      exact p.unique ⟨u,ma,ab⟩ ⟨v,mc,cd⟩
    · by_cases mc : M v c
      · simp [f,ma,mc] at ac
      simpa [f,ma,mc] using ac
  have core (i j : I) (a b c d : X) (hab : B.edge i a b) (hcd : B.edge j c d)
      (e : f i a = f j c) (g : f i b = f j d) : i = j := by
    have ac := recover i j a b c d hab hcd e g
    have bd := recover i j b a d c (B.symm hab) (B.symm hcd) g e
    subst c
    subst d
    exact B.owner hab hcd
  have chooseEnd (i : I) : ∃ z : Option X, (∀ t, B.used i t → f i t ≠ z) ∧
      (∀ j a b, B.edge j a b → f i (B.root i) = f j a → z ≠ f j b) ∧
      (M i (B.root i) → z = some (B.root i)) := by
    by_cases r : M i (B.root i)
    · refine ⟨some (B.root i),?_,?_,fun _ => rfl⟩
      · intro t _ h
        by_cases mt : M i t
        · simp [f,mt] at h
        have e : t = B.root i := by simpa [f,mt] using h
        exact mt (e.symm ▸ r)
      · intro j a b ab ea eb
        have ma : M j a := by apply Classical.byContradiction; intro h; simp [f,r,h] at ea
        have mb : ¬ M j b := fun h => B.loop ab (p.single ma h)
        have e : B.root i = b := by simpa [f,mb] using eb
        subst b
        exact p.clear r (x := a) ⟨j,ma,ab⟩
    by_cases h : ∃ x, Hit B M x (B.root i)
    · obtain ⟨x,hx⟩ := h
      refine ⟨some x,?_,?_,fun h => (r h).elim⟩
      · intro t ht e
        have mt : ¬ M i t := by intro m; simp [f,m] at e
        have et : t = x := by simpa [f,mt] using e
        subst t
        exact mt (p.respond hx ht)
      · intro j a b ab ea eb
        have ma : ¬ M j a := by intro m; simp [f,r,m] at ea
        have mb : ¬ M j b := by intro m; simp [f,m] at eb
        have ae : B.root i = a := by simpa [f,r,ma] using ea
        have be : x = b := by simpa [f,mb] using eb
        subst a
        subst b
        obtain ⟨u,mu,hu⟩ := hx
        exact mb (B.owner hu (B.symm ab) ▸ mu)
    · refine ⟨none,?_,?_,fun m => (r m).elim⟩
      · intro t _ e
        have mt : M i t := by apply Classical.byContradiction; intro m; simp [f,m] at e
        exact h ⟨t,p.cause mt (fun eq => r (eq ▸ mt))⟩
      · intro j a b ab ea eb
        have ma : ¬ M j a := by intro m; simp [f,r,m] at ea
        have mb : M j b := by apply Classical.byContradiction; intro m; simp [f,m] at eb
        have ae : B.root i = a := by simpa [f,r,ma] using ea
        subst a
        exact h ⟨b,j,mb,B.symm ab⟩
  let z := fun i => Classical.choose (chooseEnd i)
  have hz := fun i => Classical.choose_spec (chooseEnd i)
  refine ⟨f,z,⟨inj,fun i => (hz i).1,core,fun i => (hz i).2.1,?_⟩,
    fun i h => ⟨if_pos h,(hz i).2.2 h⟩⟩
  intro i j e
  obtain ⟨ea,eb⟩ := Prod.mk.inj e
  by_cases mi : M i (B.root i)
  · have mj : M j (B.root j) := by apply Classical.byContradiction; intro h; simp [f,mi,h] at ea
    unfold z at eb
    rw [(hz i).2.2 mi,(hz j).2.2 mj] at eb
    exact p.separate (Option.some.inj eb) (⟨fun _ => mj,fun _ => mi⟩)
  · have mj : ¬ M j (B.root j) := by intro h; simp [f,mi,h] at ea
    exact p.separate (by simpa [f,mi,mj] using ea) (⟨fun h => (mi h).elim,fun h => (mj h).elim⟩)
end Split743

namespace Split743
variable {I X : Type} (B : Base I X)

inductive Move (s : I → Prop) : I → X → Prop
| start (i : I) (h : s i) : Move s i (B.root i)
| step {i j : I} {x : X} (m : Move s i x) (h : B.edge i x (B.root j))
    (u : B.used j x) : Move s j x

variable {B} {s : I → Prop}
theorem origin {i : I} {x : X} (h : Move B s i x) :
    ∃ j, s j ∧ x = B.root j := by
  induction h with
  | start j h => exact ⟨j,h,rfl⟩
  | step _ _ _ ih => exact ih

theorem activated {i : I} (h : Move B s i (B.root i)) : s i := by
  generalize e : B.root i = x at h
  cases h with
  | start _ h => exact h
  | step m h _ => exact (B.loop h e.symm).elim

theorem makePlan (distinct : ∀ {i j}, B.root i = B.root j → (s i ↔ s j) → i = j)
    (sep : ∀ {x z y}, Hit B (Move B s) x y → Hit B (Move B s) z y → x = z)
    (avoids : ∀ {i x}, s i → ¬ Hit B (Move B s) x (B.root i)) :
    Plan B (Move B s) := by
  have cause : ∀ {i x}, Move B s i x → x ≠ B.root i → Hit B (Move B s) x (B.root i) := by
    intro i x h ne
    cases h with
    | start => exact (ne rfl).elim
    | step m a _ => exact ⟨_,m,a⟩
  refine ⟨?_,@sep,@cause,?_,fun m => avoids (activated m),?_⟩
  · intro i x y hx hy
    by_cases a : x = B.root i
    · subst x
      by_cases b : y = B.root i
      · exact b.symm
      exact (avoids (activated hx) (cause hy b)).elim
    by_cases b : y = B.root i
    · subst y
      exact (avoids (activated hy) (cause hx a)).elim
    exact sep (cause hx a) (cause hy b)
  · rintro i x ⟨j,m,h⟩ u
    exact Move.step m h u
  · intro i j e h
    exact distinct e ⟨fun a => activated (h.mp (.start i a)),
      fun b => activated (h.mpr (.start j b))⟩

theorem oneRepeat (a : I)
    (h : ∀ i j, i ≠ a → j ≠ a → B.root i = B.root j → i = j) :
    ∃ f z, Placed B f z := by
  let s : I → Prop := fun i => i = a
  have eq : ∀ {i x}, Move B s i x → x = B.root a := by
    intro i x m
    obtain ⟨j,hj,e⟩ := origin m
    exact e.trans (congrArg B.root (show j = a from hj))
  have p : Plan B (Move B s) := by
    apply makePlan
    · intro i j e t
      by_cases hi : i = a
      · exact hi.trans (show j = a from t.mp hi).symm
      exact h i j hi (fun hj => hi (t.mpr hj)) e
    · rintro x z y ⟨_,mx,_⟩ ⟨_,mz,_⟩
      exact (eq mx).trans (eq mz).symm
    · rintro i x hi ⟨_,m,e⟩
      exact B.loop e ((eq m).trans (congrArg B.root (show i = a from hi)).symm)
  obtain ⟨f,z,g,_⟩ := install p
  exact ⟨f,z,g⟩
end Split743

/- Lifting from a lower witness which may itself contain overlaps.
   The lifted cores are described by their surviving old edges and one
   new edge per active row. The original graphs need not be disjoint. -/
namespace Split743
variable {I X : Type}

structure Pruning (I X : Type) where
  active : I → Prop
  root : I → X
  kept : I → X → Prop
  old : I → X → X → Prop
  symm : ∀ {i x y}, old i x y → old i y x
  owner : ∀ {i j x y}, old i x y → old j x y → i = j
  pins : ∀ {i j}, active i → active j → root i = root j → i = j

variable (P : Pruning I X)
def core (i : I) : Option X → Option X → Prop
  | some x, some y => P.old i x y
  | some x, none => P.active i ∧ x = P.root i
  | none, some x => P.active i ∧ x = P.root i
  | none, none => False

def Legal (i : I) : Option X → Prop
  | some x => ¬ P.kept i x ∧ ∀ j, ¬ P.old j (P.root i) x
  | none => ∀ j, P.active j → P.root i ≠ P.root j

def Extended (z : I → Option X) : Prop :=
  (∀ i j a b, core P i a b → core P j a b → i = j) ∧
  (∀ i, match z i with
    | none => ¬ P.active i
    | some x => ¬ P.kept i x) ∧
  (∀ i j, ¬ core P j (some (P.root i)) (z i)) ∧
  Inj (fun i => (P.root i, z i))

theorem exactLists (z : I → Option X) :
    Extended P z ↔ (∀ i, Legal P i (z i)) ∧ Inj (fun i => (P.root i, z i)) := by
  constructor
  · rintro ⟨_,fresh,free,inj⟩
    refine ⟨fun i => ?_,inj⟩
    have h := fresh i
    have g := free i
    cases e : z i with
    | none =>
      rw [e] at g
      exact fun j a t => g j ⟨a,t⟩
    | some x =>
      rw [e] at h g
      exact ⟨h,g⟩
  · rintro ⟨legal,inj⟩
    refine ⟨?_,?_,?_,inj⟩
    · intro i j a b
      cases a <;> cases b
      · intro h
        exact False.elim h
      · intro hi hj
        exact P.pins hi.1 hj.1 (hi.2.symm.trans hj.2)
      · intro hi hj
        exact P.pins hi.1 hj.1 (hi.2.symm.trans hj.2)
      · exact fun hi hj => P.owner hi hj
    · intro i
      have h := legal i
      cases e : z i <;> rw [e] at h
      · exact fun a => h i a rfl
      · exact h.1
    · intro i j
      have h := legal i
      cases e : z i <;> rw [e] at h
      · exact fun a => h j a.1 a.2
      · exact h.2 j

/-- Each active row receives a payment at the root of another active
row. A two-cycle of payments uses opposite directions of one free edge. -/
theorem paired (inj : Inj P.root) (mate : I → I)
    (fresh : ∀ i, P.active i → ¬ P.kept i (P.root (mate i)))
    (free : ∀ i, P.active i → ∀ j, ¬ P.old j (P.root i) (P.root (mate i))) :
    ∃ z, Extended P z := by
  classical
  let z (i : I) : Option X := if P.active i then some (P.root (mate i)) else none
  refine ⟨z,(exactLists P z).mpr ⟨?_,fun _ _ h => inj (Prod.mk.inj h).1⟩⟩
  intro i
  by_cases hi : P.active i
  · rw [show z i = some (P.root (mate i)) from if_pos hi]
    exact ⟨fresh i hi,free i hi⟩
  · rw [show z i = none from if_neg hi]
    intro j hj h
    exact hi ((inj h).symm ▸ hj)
end Split743
