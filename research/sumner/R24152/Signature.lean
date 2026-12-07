import DistinctTriples
open Finset
namespace Sumner.Round52
abbrev Mass := ℕ × ℕ
abbrev Shape := Multiset Mass
def tally {L A : Type} [Fintype L] [DecidableEq A] (k : L → A) (a : A) :=
  (univ.filter fun l => k l = a).card
def weight {L P : Type} [Fintype L] [DecidableEq P] (k : L → P × Bool) (p : P) : Mass :=
  (tally k (p,false),tally k (p,true))
def shape {L P : Type} [Fintype L] [Fintype P] [DecidableEq P] (k : L → P × Bool) : Shape :=
  univ.val.map (weight k)
private theorem equivTallies {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]
    (f : X → Z) (g : Y → Z) (h : ∀ z, tally f z = tally g z) :
    ∃ e : X ≃ Y, ∀ x, g (e x) = f x := by
  classical
  have eqc (z : Z) : Fintype.card {x // f x = z} = Fintype.card {y // g y = z} := by
    simpa only [Fintype.card_subtype,tally] using h z
  let eqv (z : Z) := Fintype.equivOfCardEq (eqc z)
  exact ⟨Equiv.ofFiberEquiv eqv, Equiv.ofFiberEquiv_map eqv⟩

theorem matchShape {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (k : X → A × Bool) (g : Y → B × Bool)
    (h : shape k = shape g) :
    ∃ (p : A ≃ B) (e : X ≃ Y), ∀ i, g (e i) = (p (k i).1,(k i).2) := by
  classical
  have parentCounts (w : Mass) := congrArg (Multiset.count w) h
  obtain ⟨p,hp⟩ := equivTallies (weight k) (weight g) (fun w => by
    simpa only [shape,Multiset.count_map,←filter_val,tally,eq_comm (a := w),Finset.card] using parentCounts w)
  let f (x : X) := (p (k x).1,(k x).2)
  have counts (a : A) (b : Bool) : tally f (p a,b) = tally k (a,b) := by
    unfold tally
    congr 1
    ext x
    simp [f,Prod.ext_iff]
  obtain ⟨e,he⟩ := equivTallies f g (fun ⟨v,b⟩ => by
    obtain ⟨a,rfl⟩ := p.surjective v
    rw [counts]
    cases b
    · exact (congrArg Prod.fst (hp a)).symm
    · exact (congrArg Prod.snd (hp a)).symm)
  exact ⟨p,e,he⟩

def total (w : Mass) := w.1+w.2
theorem totalShape {L P : Type} [Fintype L] [Fintype P] [DecidableEq P] (k : L → P × Bool) :
    ((shape k).map total).sum = Fintype.card L := by
  classical
  have h := card_eq_sum_card_fiberwise (s:=@univ L _) (t:=@univ (P × Bool) _) (f:=k) (fun x _ => mem_univ _)
  rw [Fintype.sum_prod_type] at h
  change (univ.val.map (weight k) |>.map total).sum = _
  rw [Multiset.map_map]
  change (∑ p, (tally k (p,false) + tally k (p,true))) = _
  simpa only [Fintype.sum_bool,add_comm,card_univ,tally] using h.symm

def pool : ℕ → ℕ → Finset Shape
  | 0, n => if n=0 then {0} else ∅
  | m+1,n => (range n).biUnion fun i => (range (i+2)).biUnion fun a =>
      (pool m (n-(i+1))).image (Multiset.cons (a,i+1-a))

theorem memPool (s : Shape) (pos : ∀ w∈s, 0<total w) : s∈pool s.card (s.map total).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [pool]
  | @cons w s ih =>
    obtain ⟨a,b⟩ := w
    have hp := pos (a,b) (Multiset.mem_cons_self ..)
    change 0<a+b at hp
    have tail := ih (fun w hw => pos w (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons,pool,mem_biUnion,mem_range]
    refine ⟨a+b-1,?_,a,by omega,?_⟩
    · dsimp [total]; omega
    · apply mem_image.mpr
      exact ⟨s,by simpa [total,show a+b-1+1=a+b by omega] using tail,by simp [show a+b-1+1-a=b by omega]⟩
end Sumner.Round52
