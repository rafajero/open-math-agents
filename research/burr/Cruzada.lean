/- Rafael Jerônimo de Lima e Silva and Codex. Burr REC13.
   Repair between two parts. The towers are from Claude R115.
   The geometry furnishing the hypotheses is proved separately. -/
namespace BurrREC13
variable {X Y : Type}
def hit (L : X → Y → Prop) (f : X → Nat) (g : Y → Nat) (x : X) :=
  ∃ y, L x y ∧ f x = g y

theorem independent (A : X → X → Prop) (L : X → Y → Prop)
    (f : X → Nat) (g : Y → Nat)
    (proper : ∀ x z, A x z → f x ≠ f z)
    (rigid : ∀ x z y w, A x z → L x y → L z w → y = w)
    (x z : X) (e : A x z) (hx : hit L f g x) (hz : hit L f g z) : False := by
  obtain ⟨y,h,l⟩ := hx
  obtain ⟨w,k,m⟩ := hz
  exact proper x z e (l.trans ((congrArg g (rigid x z y w e h k)).trans m.symm))

theorem crossed (A : X → X → Prop) (D : Y → Y → Prop)
    (L : X → Y → Prop) (R : Y → X → Prop)
    (f : X → Nat) (g : Y → Nat) (n : Nat)
    (bf : ∀ x, f x < n) (bg : ∀ y, g y < n)
    (pf : ∀ x z, A x z → f x ≠ f z) (pg : ∀ y w, D y w → g y ≠ g w)
    (rl : ∀ x z y w, A x z → L x y → L z w → y = w)
    (rr : ∀ y w x z, D y w → R y x → R w z → x = z) :
    ∃ p : X → Nat, ∃ q : Y → Nat,
      (∀ x, p x < n+2) ∧ (∀ y, q y < n+2) ∧
      (∀ x z, A x z → p x ≠ p z) ∧ (∀ y w, D y w → q y ≠ q w) ∧
      (∀ x y, L x y ∨ R y x → p x ≠ q y) ∧
      (∀ x, p x = n → ∃ y, L x y) := by
  classical
  refine ⟨fun x => if hit L f g x then n else f x,
    fun y => if hit R g f y then n+1 else g y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have := bf x
    dsimp only
    split <;> omega
  · intro y
    have := bg y
    dsimp only
    split <;> omega
  · intro x z e
    have h := independent A L f g pf rl x z e
    have p := pf x z e
    have a := bf x
    have b := bf z
    dsimp only
    split <;> split
    · exact (h ‹_› ‹_›).elim
    all_goals omega
  · intro y w e
    have h := independent D R g f pg rr y w e
    have p := pg y w e
    have a := bg y
    have b := bg w
    dsimp only
    split <;> split
    · exact (h ‹_› ‹_›).elim
    all_goals omega
  · intro x y e
    have a := bf x
    have b := bg y
    dsimp only
    split <;> split
    · omega
    · omega
    · omega
    · rename_i u v
      intro eq
      rcases e with h|h
      · exact u ⟨y,h,eq⟩
      · exact v ⟨x,h,eq.symm⟩
  · intro x
    have := bf x
    dsimp only
    split
    · rename_i h
      obtain ⟨y,e,_⟩ := h
      exact fun _ => ⟨y,e⟩
    · omega

theorem budget (r n b : Nat) (hr : 5 ≤ r + (b-n)) (hb : n ≤ b) :
    n+b + (r+n) + n + (n+2) + (n+2) + 1 ≤ 2*(1+r+n+n+b)-2 := by
  omega
end BurrREC13
