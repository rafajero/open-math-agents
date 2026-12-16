import BSJoin
import BSRoute
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 2200000

def OpenTail (U : Finset V) (x : V) (b c n : ℕ) (hn : n=5 ∨ n=6) (hc : 7 ≤ c) :=
  ∃ (z : V), z ∈ U ∧ b+c ≤ (out A U z).card + n ∧
    ∃ q : Fin (c-n) → V, Function.Injective q ∧
    (∀ i, q i ∈ U) ∧ (∀ i j,i.val+1=j.val → A (q i) (q j)) ∧
    q ⟨0,by omega⟩ = x ∧ z ∉ univ.image q ∧ A z (q ⟨6-n,by omega⟩)

include ori in
theorem withTail (Z F U : Finset V) (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 7≤c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < 7)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (reach : Reached A Z F U (b+c-1)) (x : V) (xu : x ∈ U)
    (eq : (inc A U x).card + 1 = b+c-1)
    (tails : ∀ n (hn : n=5 ∨ n=6), OpenTail A U x b c n hn hc) :
    Placed A a w := by
  obtain ⟨n,hn,one,p,pi,ps,pe,link⟩ := reach.2.2 x xu eq
  obtain ⟨z,zu,outz,q,qi,qs,qe,beg,fresh,yz⟩ := tails n hn
  exact joinPair A ori Z F U reach.1 hc hn a ai pos w onto exp high x one p pi ps pe link
    q qi qs qe beg z zu fresh yz outz
#print axioms withTail
end BurrP1.Twin.Spine.Multi.Seven
