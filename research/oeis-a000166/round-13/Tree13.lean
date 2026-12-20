import Early13
import Bridge13
namespace A000166.Quad.R13
abbrev Check4 := ℕ → ℕ → ℕ → ℕ → Bool
abbrev Step := ℕ × List Filter
def run (last : Check4) (M : ℕ) : List Step → Check4
  | [] => last
  | (t,rs)::rest => fun a b c d =>
    checkChildren M t a b c d (pack t rs) (run last (M*t) rest)
inductive Good : ℕ → List Step → ℕ → Prop
  | done (M) : Good M [] M
  | step {M t rs rest N} (hm : 0 < M) (ht : 0 < t)
      (hv : valid (M*t) rs) (tail : Good (M*t) rest N) :
      Good M ((t,rs)::rest) N

theorem propagate (q : Check4) {M N : ℕ} {path : List Step} (g : Good M path N)
    (h : covers M (fun a b c d => run q M path a b c d = true)) :
    covers N (fun a b c d => q a b c d = true) := by
  induction g with
  | done => exact h
  | @step M t rs rest N hm ht hv tail ih =>
    apply ih
    exact advance_sparse (P := fun a b c d => run q M ((t,rs)::rest) a b c d = true)
      (run q (M*t) rest) hm ht hv h (fun _ _ _ _ e => e)

def beginPath : List Step := [(12,rules12),(3,rules36),(5,rules180)]
theorem appendStart {path : List Step} {N : ℕ} (g : Good 180 path N) :
    Good 1 (beginPath ++ path) N :=
  Good.step (by decide) (by decide) ok12
    (Good.step (by decide) (by decide) ok36
      (Good.step (by decide) (by decide) ok180 g))

def dest : Check4 := fun a b c d => front.contains (a,b,c,d)

theorem closePath {path : List Step} (g : Good 180 path 83160)
    (test : run dest 1 (beginPath ++ path) 0 0 0 0 = true) : FrontCover := by
  have init : covers 1 (fun a b c d => run dest 1 (beginPath ++ path) a b c d = true) := by
    intro i j k l _
    simpa only [Nat.mod_one] using test
  have hf := propagate dest (appendStart g) init
  intro i j k l hc
  simpa only [dest,List.contains_eq_mem,decide_eq_true_eq] using hf i j k l hc
end A000166.Quad.R13
