/- Erdős 628 P92. Rafael Jerônimo de Lima e Silva with Codex.
Finite recolouring criteria. Partial results, no assumption that the split is proved. -/
import Mathlib.Data.Finset.Card
namespace E628.P92
variable {V C : Type} (L : V → Prop) (B : V → V → Prop) (D : V → C → Prop)
  (J : V → C → Prop) (g : V → C)

def Hit (r : V) (T : V → Prop) :=
  ∀ j, D r j → ∃ t, B r t ∧ T t ∧ g t = j
def Closed (T : V → Prop) :=
  ∀ r, L r → Hit B D g r T → ∀ t, B r t → T t

def Need (x : V) := ∀ T, Closed L B D g T → T x

theorem needClosed : Closed L B D g (Need L B D g) := by
  intro r l a t b T c
  apply c r l _ t b
  intro j d
  obtain ⟨u,k,n,e⟩ := a j d
  exact ⟨u,k,n T c,e⟩

theorem least {T : V → Prop} (a : Closed L B D g T) (x : V) (n : Need L B D g x) : T x :=
  n T a

theorem feasible :
    (∃ T, Closed L B D g T ∧ ∀ t, T t → J t (g t)) ↔
    ∀ t, Need L B D g t → J t (g t) := by
  constructor
  · rintro ⟨T,a,w⟩ t n
    exact w t (least L B D g a t n)
  · exact fun w => ⟨_,needClosed L B D g,w⟩

variable (h : V → C)
def Safe (T : V → Prop) :=
  ∀ t, T t → ∃ j, J t j ∧ ∀ r, L r → B r t → h r = j → ∀ u, B r u → T u

def Live (t : V) := ∃ T, Safe L B J h T ∧ T t

theorem greatest {T : V → Prop} (s : Safe L B J h T) (t : V)
    (k : T t) : Live L B J h t := ⟨T,s,k⟩

theorem safeRest : Safe L B J h (Live L B J h) := by
  rintro t ⟨T,s,k⟩
  obtain ⟨j,b,w⟩ := s t k
  exact ⟨j,b,fun r l c e u d => ⟨T,s,w r l c e u d⟩⟩

def Opens (r : V) (T : V → Prop) :=
  (∀ t, B r t → T t) ∨ ∃ j, D r j ∧ ∀ t, B r t → T t → g t ≠ j

theorem closedIff (T : V → Prop) :
    Closed L B D g T ↔ ∀ r, L r → Opens B D g r T := by
  classical
  constructor
  · intro a r l
    by_cases k : Hit B D g r T
    · exact .inl (a r l k)
    · unfold Hit at k
      push Not at k
      exact .inr k
  · intro a r l k
    rcases a r l with b|⟨j,d,w⟩
    · exact b
    obtain ⟨t,c,m,e⟩ := k j d
    exact (w t c m e).elim
variable [Inhabited C]

theorem dual :
    (∃ g T, Closed L B D g T ∧ ∀ t, T t → J t (g t)) ↔
    ∃ h : V → C, (∀ r, L r → (∃ j, D r j) → D r (h r)) ∧
      ∀ r, L r → (¬ ∃ j, D r j) → ∀ t, B r t →
        Live (fun v => L v ∧ ∃ j, D v j) B J h t := by
  classical
  constructor
  · rintro ⟨g,T,c,k⟩
    have aux (r : V) : ∃ j, L r → (∃ a, D r a) →
        D r j ∧ (∀ t, B r t → T t → g t = j → ∀ u, B r u → T u) := by
      by_cases l : L r ∧ ∃ a, D r a
      · rcases (closedIff L B D g T).mp c r l.1 with w|⟨j,d,w⟩
        · obtain ⟨j,d⟩ := l.2
          exact ⟨j,fun _ _ => ⟨d,fun _ _ _ _ => w⟩⟩
        · exact ⟨j,fun _ _ => ⟨d,fun t b m e => (w t b m e).elim⟩⟩
      exact ⟨default,fun a b => (l ⟨a,b⟩).elim⟩
    choose h a using aux
    refine ⟨h,fun r l d => (a r l d).1,?_⟩
    intro r l d t b
    refine ⟨T,?_,c r l (fun j m => (d ⟨j,m⟩).elim) t b⟩
    intro u m
    exact ⟨g u,k u m,fun v q w e => (a v q.1 q.2).2 u w m e.symm⟩
  · rintro ⟨h,a,k⟩
    let R := fun v => L v ∧ ∃ j, D v j
    let T := Live R B J h
    have aux (t : V) : ∃ j, T t → J t j ∧ ∀ r, R r → B r t → h r = j → ∀ u, B r u → T u := by
      by_cases m : T t
      · obtain ⟨j,w⟩ := safeRest R B J h t m
        exact ⟨j,fun _ => w⟩
      exact ⟨default,fun u => (m u).elim⟩
    choose g w using aux
    refine ⟨g,T,?_,fun t m => (w t m).1⟩
    intro r l hit
    by_cases d : ∃ j, D r j
    · obtain ⟨t,b,m,e⟩ := hit _ (a r l d)
      exact (w t m).2 r ⟨l,d⟩ b e.symm
    exact k r l d

end E628.P92


namespace E628.P92
variable {V C : Type} (L : V → Prop) (B : V → V → Prop)
  (D J : V → C → Prop) (u v : C)
def Mobile (t : V) := ∃ j, J t j
def Risk (r : V) :=
  L r ∧ (∃ t, B r t ∧ ¬ Mobile J t) ∧ ∀ j, D r j → j = u ∨ j = v

inductive Chain : V → Prop where
  | start (t : V) (m : Mobile J t) (only : ¬ J t v) : Chain t
  | step (s : V) (h : Chain s) (r : V) (q : Risk L B D J u v r)
      (a : B r s) (t : V) (b : B r t) (m : Mobile J t) : Chain t

theorem pathBarrier
    (ne : u ≠ v) (bad : ¬ ∃ g T, Closed L B D g T ∧ ∀ t, T t → J t (g t))
    (pair : ∀ r, Risk L B D J u v r → D r u ∧ D r v) :
    ∃ t, Chain L B D J u v t ∧ ¬ J t u := by
  classical
  by_contra! h
  let g := fun t => if Chain L B D J u v t then u else v
  apply bad
  refine ⟨g,Mobile J,?_,?_⟩
  · intro r l hit t b
    by_contra n
    have q : Risk L B D J u v r := by
      refine ⟨l,⟨t,b,n⟩,?_⟩
      intro j d
      obtain ⟨s,_,_,e⟩ := hit j d
      rw [← e]
      unfold g
      split <;> simp
    obtain ⟨s,a,_,e⟩ := hit u (pair r q).1
    obtain ⟨w,d,m,f⟩ := hit v (pair r q).2
    have k : Chain L B D J u v s := by
      by_contra n'
      exact ne (e.symm.trans (if_neg n'))
    exact ne ((show g w = u from if_pos (Chain.step s k r q a w d m)).symm.trans f)
  · intro t m
    unfold g
    split
    · next e => exact h t e
    · next e => exact Classical.byContradiction fun n => e (.start t m n)
end E628.P92
