import Repeated
import Regular
import LowTen
/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex.
   Uses the colouring interface of @rautej1 for R3 of @yuka30240. -/
namespace E628.Eleven
open Finset E628.Block E628.Partners E628.Eight
open TihanySeparator (paint)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B : Finset V}

theorem tenGlue (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card ≤ 10)
    (left : rk G (W \ B) ≤ 5) (right : rk G (W \ A) ≤ 5) : rk G W ≤ 7 := by
  let S := W \ (A ∪ B)
  change S.card ≤ 10 at sz
  by_cases small : S.card ≤ 9
  · exact Nine.nineGlue G dis anti small left right
  have size : S.card = 10 := by omega
  obtain ⟨f,hf,_,_⟩ := paint G (by decide : 0 < 5) univ
    (S:=W \ B) (by simpa [rk] using left)
  obtain ⟨g,hg,_,_⟩ := paint G (by decide : 0 < 5) univ
    (S:=W \ A) (by simpa [rk] using right)
  by_cases lf : ∀ c, (S.filter fun x => f x = c).card ≤ 2
  · by_cases lg : ∀ c, (S.filter fun x => g x = c).card ≤ 2
    · by_cases uniq : Set.InjOn (fun x => (f x,g x)) (S : Set V)
      · obtain ⟨U,us,J,ju,a,b,i,j⟩ := Regular.classes f g size lf lg uniq
        exact Align.alignTwo G dis anti hf hg us ju a b i j
      exact Repeated.compress G dis anti hf hg size uniq
    · obtain ⟨U,us,J,ju,a,b,i,j⟩ := Large.large g f sz lg
      have eq : W \ (B ∪ A) = S := by rw [union_comm]
      exact Align.alignTwo G dis.symm (fun _ y _ x e => anti _ x _ y e.symm) hg hf
        (by rw [eq]; exact us) ju (by rw [eq]; exact a) b i j
  · obtain ⟨U,us,J,ju,a,b,i,j⟩ := Large.large f g sz lf
    exact Align.alignTwo G dis anti hf hg us ju a b i j

theorem highSplit (rank : 8 ≤ rk G W) (aw : A ⊆ W) (bw : B ⊆ W)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card ≤ 10)
    (la : 3 ≤ rk G A) (lb : 3 ≤ rk G B) : Split G W 6 3 := by
  by_contra ns
  have up := tenGlue G dis anti sz (Nat.le_of_lt_succ (lowOutside G ns bw lb))
    (Nat.le_of_lt_succ (lowOutside G ns aw la))
  omega

/-- All vertex separations of a minimum counterexample with chromatic
number eight and clique number at most four have order at least eleven. -/
theorem eleven (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty) (bn : B.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    11 ≤ (W \ (A ∪ B)).card :=
  LowTen.liftHigh G rank ns cap mn aw bw an bn dis anti
    (fun eq la lb => highSplit G rank.ge aw bw dis anti eq.le la lb)
#print axioms tenGlue
#print axioms highSplit
#print axioms eleven
end E628.Eleven
