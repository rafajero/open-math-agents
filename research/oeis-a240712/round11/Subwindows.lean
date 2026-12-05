import Mathlib.Data.Fintype.Basic

namespace A240712.Round11
abbrev Edge := ℕ × ℕ -- (anchor or relative offset, branch)
def Hit (q a b : ℕ) (e : Edge) : Prop :=
  a=e.1%q ∨ a=(e.1+6)%q ∨ b=(e.1+6*e.2)%q ∨ b=(e.1+6*e.2+12)%q
instance (q a b : ℕ) (e : Edge) : Decidable (Hit q a b e) := by unfold Hit; infer_instance
-- Nat.mod by zero is the identity, so q=0 tests integer covers.
theorem any_two (e f : Edge) (q : ℕ) : ∃ a b, Hit q a b e ∧ Hit q a b f :=
  ⟨e.1%q,(f.1+6*f.2)%q,Or.inl rfl,Or.inr (Or.inr (Or.inl rfl))⟩
theorem three_integer : ¬ ∃ a b, Hit 0 a b (246,3) ∧ Hit 0 a b (372,3) ∧ Hit 0 a b (402,2) := by
  rintro ⟨a,b,h1,h2,h3⟩
  simp [Hit] at h1 h2 h3
  omega

def old : List Edge := [(246,3),(252,2),(372,3),(402,0),(402,2),(486,1),
  (492,0),(630,2),(636,1),(636,3),(750,0)]
def allHit (a b : ℕ) := old.all (fun e => decide (Hit 19 a b e))
set_option maxRecDepth 12000
theorem unique_cover : ∀ a b : Fin 19, allHit a.val b.val = true ↔
    a.val=9 ∧ b.val=10 := by decide
def passOld (i j : ℕ) : Bool :=
  let x := 8152511+i
  let y := 2*6639326-6*j-x
  [x,x+6,y,y+12].all (fun v => Nat.gcd v 510510 == 1)
set_option maxHeartbeats 0
theorem old_complete : ∀ i : Fin 779, ∀ j : Fin 4,
  passOld (i.val+1) j.val = old.contains (i.val+1,j.val) := by decide

/-- Coordinates are absolute and E is the old edge predicate for a fixed target. -/
def Bad (E : Edge → Prop) (q s B : ℕ) : Prop :=
  ∃ a b, ∀ e, E e → s≤e.1 → e.1<s+B → Hit q a b e
theorem restrict_cover {E q s H t B} (lo : s≤t) (hi : t+B≤s+H) :
    Bad E q s H → Bad E q t B := by
  rintro ⟨a,b,h⟩
  exact ⟨a,b,fun e he hl hu => h e he (lo.trans hl) (lt_of_lt_of_le hu hi)⟩
theorem two_subwindows {E s H t u B} (lt₁ : s≤t) (ht : t+B≤s+H)
    (lu : s≤u) (hu : u+B≤s+H) (eligible : ℕ → Prop)
    (disjoint : ∀ q, eligible q → Bad E q t B → ¬ Bad E q u B) :
    ∀ q, eligible q → ¬ Bad E q s H := by
  intro q hq h
  exact disjoint q hq (restrict_cover lt₁ ht h) (restrict_cover lu hu h)

theorem run_bound {E : Edge → Prop} {q B R : ℕ}
    (noRun : ∀ s, ∃ i ≤ R, ¬ Bad E q (s+i) B) :
    ∀ s, ¬ Bad E q s (B+R) := by
  intro s h
  obtain ⟨i,hi,hbad⟩ := noRun s
  exact hbad (restrict_cover (by omega) (by omega) h)
#print axioms run_bound
#print axioms any_two
#print axioms three_integer
#print axioms unique_cover
#print axioms old_complete
#print axioms two_subwindows
end A240712.Round11
