import BSTail
import BSClose
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 2200000

omit [Fintype V] in
theorem easyTail (U : Finset V) (x : V) (xu : x∈U)
    (hb : 2≤b) (hc : 7≤c) (hn : n=5 ∨ n=6)
    (low : ∀ y∈U,b+c-1 ≤ (inc A U y).card+1 ∧ b+c-1 ≤ (out A U y).card+1) :
    OpenTail A U x b c n hn hc := by
  obtain ⟨q,qi,qs,qe,beg⟩ := walkFrom A U x xu (c-n) (by omega)
    (fun y hy => by have := low _ hy; omega)
  let i : Fin (c-n) := ⟨6-n,by omega⟩
  have sm : (univ.image q).card ≤ c-n := card_image_le.trans (by simp)
  have := low _ (qs i)
  obtain ⟨z,hz,off⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image q).card < (inc A U (q i)).card by omega)
  obtain ⟨zu,e⟩ := mem_filter.mp hz
  exact ⟨z,zu,by have := low z zu;omega,q,qi,qs,qe,beg,off,e⟩
#print axioms easyTail

include ori in
theorem shortTail (U : Finset V) (gap : Gap A (b+c-1) U) (hb : 2≤b)
    (hc : 7≤c) (hn : n=5 ∨ n=6)
    (size : U.card ≤ 2*(b+c-1)) (x : V) (xu : x∈U)
    (full : (out A U x).card=b+c-1) : OpenTail A U x b c n hn hc := by
  have hd : 8≤b+c-1 := by omega
  rcases hn with eq|eq
  · obtain ⟨z,zu,ne,share,big⟩ := commonFour A U gap hd size x xu full
    exact ⟨z,zu,by omega,avoidPair A ori U x z xu zu ne (.inl eq) hc gap hb size
      (fun _ => share) (by intro h;omega)⟩
  obtain ⟨z,zu,ne,e,big⟩ := richIn A ori U gap hd size x xu
  exact ⟨z,zu,by omega,avoidPair A ori U x z xu zu ne (.inr eq) hc gap hb size
    (by intro h;omega) (fun _ => ⟨e,by omega⟩)⟩
#print axioms shortTail

/-- Every positive excess vertex can be entered from outside.
If a copy is missing, at least one length fails at each such vertex. -/
def Fault (c b : ℕ) (U : Finset V) :=
  Residual A c b U ∧ 2*(b+c-1) < U.card ∧
    (∃ x ∈ U,(inc A U x).card+1 = b+c-1 ∧ (out A U x).card = b+c-1) ∧
    ∀ x ∈ U,(inc A U x).card+1 = b+c-1 → ∀ hc : 7≤c,
      ¬∀ n (hn : n=5 ∨ n=6), OpenTail A U x b c n hn hc

include ori in
theorem narrow (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 0<c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < 7)
    (chi : ((2*(c+2+b+1)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a w ∨ ∃ U, Fault A c b U := by
  by_cases short : c≤6
  · exact .inl (widened A ori a w hc ai onto (s:=0) (fun z => by have := (a z).isLt;omega) chi)
  have h7 : 7 ≤ c := by omega
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  rcases route A ori a w hc ai onto pos chi with ok|⟨Z,F,U,exp,high,reach⟩
  · exact .inl ok
  apply or_iff_not_imp_left.mpr
  intro fail
  have gap := reach.2.1
  have impossible (x) (hx : x∈U) (i : (inc A U x).card+1=b+c-1) :
      ∀ h : 7≤c, ¬∀ n (hn : n=5 ∨ n=6), OpenTail A U x b c n hn h :=
    fun h tails => fail (withTail A ori Z F U a w h ai onto pos exp high reach x hx i tails)
  rcases splitDegree A U gap with reg|⟨x,xu,i,o⟩|⟨x,xu,i,good⟩
  · exfalso
    exact fail (firstRegular A ori U gap.1 reg (m:=c+2+b-1)
      (fun x hx => by have := high x (reach.1 hx);omega) (by omega)
      a w Fin.elim0 ai (by omega) onto (fun x hx => (gap.2 x hx).1))
  · have size : 2*(b+c-1)<U.card := by
      by_contra! small
      exact impossible _ xu i h7 (fun _ hn => shortTail A ori U gap hb h7 hn small x xu o)
    exact ⟨U,residual A ori a w (by omega) ai onto fail U gap,size,⟨x,xu,i,o⟩,impossible⟩
  exfalso
  exact impossible _ xu i h7 (fun _ hn => easyTail A U x xu hb h7 hn
    (fun y hy => ⟨by have := (gap.2 y hy).1;have := (gap.2 y hy).2.1;omega,good y hy⟩))
#print axioms narrow
end BurrP1.Twin.Spine.Multi.Seven
