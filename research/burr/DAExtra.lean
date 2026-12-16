import DABundle
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option maxHeartbeats 3000000

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {c t k n m d s r b l h p : ℕ}

variable {a : Fin t → Fin c} {u : Fin 0 → Fin c} {w : Fin t → Fin t}
  {H X P F K M N : Finset V} {q : Fin c → V}

variable {v : V} {J : Finset (Fin t)} {p₀ l₀ : Fin t → V} {G I D S : Finset V} {e : ℕ}
variable {Y U W : Finset V}


include ori in
theorem Level.sparseColumns (st : Level A a u w H X s) (thin : LocalCap A 6)
    (ht : 39≤t) (full : X.card=t)
    (few : ∀ v∈H, (X.filter fun x => ¬A x v).card≤(t+2)/3) :
    Placed A a u w := by
  apply Level.sixGroups A ori st thin (Y:=∅) (k:=(t+5)/6) (h:=0) (r:=(t+2)/3)
  all_goals try simp only [empty_subset,sdiff_empty,card_empty]
  all_goals try unfold NeedRow
  all_goals try omega
  · intro P px _
    exact reuseColors A ori _ _ st.paid st.back _ px (e:=6) (fun _ hx => Level.localCaps A st thin _ (px hx))

include ori in
theorem sevenExtraPlaced (hc : 1<c) (ht : t=68 ∨ 70≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A 6) : Placed A a u w := by
  by_cases ht0 : 73≤t
  · exact sevenFreePlaced A ori hc ht0 inj onto chi thin
  by_contra no
  obtain ⟨H,X,s,st,bd,par⟩ := sevenShort A ori hc (by omega) inj onto chi thin no
  have := st.mt
  apply no
  by_cases g0 : t-X.card=0 ∧ t=71
  · apply Level.divide A ori st thin (n:=18) (h:=11) (j:=0) (k:=11) (r:=24) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  by_cases g1 : t-X.card=0
  · apply Level.divide A ori st thin (n:=15) (h:=8) (j:=0) (k:=7) (r:=22) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  by_cases g2 : t-X.card=1 ∧ t=71
  · apply Level.divide A ori st thin (n:=13) (h:=6) (j:=0) (k:=7) (r:=18) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  by_cases g3 : t-X.card=1
  · apply Level.divide A ori st thin (n:=16) (h:=9) (j:=0) (k:=9) (r:=22) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  by_cases g4 : t-X.card=2
  · apply Level.divide A ori st thin (n:=15) (h:=8) (j:=0) (k:=8) (r:=21) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  by_cases g5 : t-X.card=3
  · apply Level.divide A ori st thin (n:=14) (h:=7) (j:=1) (k:=7) (r:=20) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  by_cases g6 : t-X.card=4
  · apply Level.divide A ori st thin (n:=13) (h:=6) (j:=2) (k:=7) (r:=18) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  by_cases g7 : t-X.card≤7
  · apply Level.divide A ori st thin (n:=13) (h:=6) (j:=2) (k:=9) (r:=16) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  by_cases g8 : t-X.card≤11
  · apply Level.divide A ori st thin (n:=11) (h:=4) (j:=4) (k:=9) (r:=12) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  apply Level.divide A ori st thin (n:=9) (h:=2) (j:=6) (k:=9) (r:=8) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega

theorem sevenExtraHost (D : Digraph V) (T : Digraph (Fin k)) (ht : t=68 ∨ 70≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 7) : ContainsSubdigraph D T := by
  apply liftCap D T (d:=6) (by omega : 1<t) _ shape chi small
  intro R inst asym a' u' w' hc inj onto col cap
  rw [show c+t+0+t=c+2*t by omega] at col
  exact sevenExtraPlaced R asym hc ht inj onto col cap


#print axioms Level.sparseColumns
#print axioms sevenExtraPlaced
#print axioms sevenExtraHost
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
