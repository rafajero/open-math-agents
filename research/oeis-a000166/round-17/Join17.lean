import Both
namespace A000166.Quad.R17
open QuadLift R13 R14 R15 R16

def deep17 := visit 1260 2 set2 (visit 2520 3 set3 (fun a b c d =>
  checkChildren 7560 11 a b c d pre11 dest))

theorem deep_eq : deep17 = run dest 1260 path14 := by
  unfold deep17
  rw [eq2,eq3,visit_eq 1260 2 (by decide) _ (verified 2520 _ valid2520),
      visit_eq 2520 3 (by decide) _ (verified 7560 _ valid7560)]
  rfl

def join180 (q : Check4) (a b c d : ℕ) :=
  walkBits (fun n =>
    let u := decode4 7 n
    q (a+180*u.1) (b+180*u.2.1) (c+180*u.2.2.1) (d+180*u.2.2.2))
    2401 ((scan a b c d allRows (2^2401-1)) % 2^2401)

def block17 (a b c d : ℕ) :=
  checkChildren 36 5 a b c d (pack 5 rules180) (gated (join180 deep17))

theorem block17_eq : block17 = block := by
  rw [← allRowsEq]
  unfold block17
  rw [deep_eq]
  rfl
end A000166.Quad.R17
