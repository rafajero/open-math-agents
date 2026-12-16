import BSCost
import BSRank
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 2200000
variable {D : ℕ}

/- At a source of positive imbalance the degree inequality forces
an exact entry. In its absence every vertex is balanced. -/
omit [DecidableEq V] in
theorem splitDegree (U : Finset V) (gap : Gap A D U) :
    (∀ x ∈ U, D ≤ (inc A U x).card ∧ D ≤ (out A U x).card) ∨
    (∃ x ∈ U,(inc A U x).card+1 = D ∧ (out A U x).card = D) ∨
    (∃ x ∈ U,(inc A U x).card+1 = D ∧ ∀ y∈U,D ≤ (out A U y).card+1) := by
  have hi (x) (hx : x∈U) : (out A U x).card ≤ D :=
    (liftOut A x U).trans (gap.2 x hx).1
  have lo (x) (hx : x∈U) : D ≤ (inc A U x).card+1 := by
    have := (gap.2 x hx).1
    have := (gap.2 x hx).2.1
    omega
  by_cases reg : ∀ x∈U,D ≤ (inc A U x).card
  · exact .inl (balance A U D (fun x hx => ⟨reg _ hx,hi _ hx⟩))
  push Not at reg
  obtain ⟨x,hx,h⟩ := reg
  right
  by_cases some : ∃ y∈U,(inc A U y).card < (out A U y).card
  · obtain ⟨y,hy,d⟩ := some
    have := hi _ hy
    have := lo _ hy
    exact .inl ⟨y,hy,by omega,by omega⟩
  push Not at some
  refine .inr ⟨x,hx,by have := lo _ hx;omega,?_⟩
  intro y hy
  by_contra! bad
  have := lo _ hy
  have lt : ∑ z ∈ U, (out A U z).card < ∑ z ∈ U, (inc A U z).card :=
    sum_lt_sum some ⟨y,hy,by omega⟩
  exact lt.ne (crossing A U U)
#print axioms splitDegree

/-- Uncharged colors give access at every vertex of minimum indegree. -/
def Reached (Z F U : Finset V) (D : ℕ) :=
  U ⊆ Z \ F ∧ Gap A D U ∧ ∀ x ∈ U,(inc A U x).card+1=D → Entry A Z F U x

include ori in
theorem route (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 0<c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < 7)
    (chi : ((2*(c+2+b+1)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a w ∨ ∃ Z F U,
      Expand (Thirteen.flip A) (b+c-1) 2 F ∧
      (∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card) ∧ Reached A Z F U (b+c-1) := by
  have ht : 0<2 := by decide
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  have sz : (c+2+b-1)+2=c+2+b+1 := by omega
  obtain ⟨F,exp,thin⟩ := reserve A ori (D:=b+c-1) ht
  by_cases pal : Density.colours A F (c+2*(2+b))
  · rw [show 2*(c+2+b+1)-2=2*(b+c-1)+5+1 by omega] at chi
    obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=2*(b+c-1)+5) (by omega) chi
    have allDeg (x) (hx : x∈Z) :
        2*(b+c-1)+5 ≤ (inc A univ x).card+(out A univ x).card :=
      (deg _ hx).trans (Nat.add_le_add (liftOut (Thirteen.flip A) x Z) (liftOut A x Z))
    have hi : ∀ x∉F,(out A univ x).card ≤ b+c-1 := fun x hx => (thin x hx).2
    have high : ∀ x ∈ Z \ F,c+b+2 ≤ (inc A univ x).card := by
      intro x hx
      obtain ⟨xZ,xF⟩ := mem_sdiff.mp hx
      have := allDeg x xZ
      have := hi x xF
      omega
    rcases access A ori Z F a hc ai pos high hi bad pal with ok|⟨U,sub,ne,pay⟩
    · exact .inl (restoreLate A F a w Fin.elim0 hc onto exp ok)
    refine .inr ⟨Z,F,U,exp,high,sub,⟨ne,?_⟩,fun x hx => (pay x hx).2⟩
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp (sub hx)
    exact ⟨hi x v,(pay x hx).1,allDeg x u⟩
  exact .inl (restoreLate A F a w Fin.elim0 hc onto exp
    (inside A ori F a hc (s:=0) (fun z => by have := pos z;omega) pal))
#print axioms route
end BurrP1.Twin.Spine.Multi.Seven
