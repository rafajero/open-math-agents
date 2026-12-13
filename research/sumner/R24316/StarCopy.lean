import Stars
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Sequence
open Triple Degrees Mixed Run Pivot
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

def IsFan (D : Digraph W) (B : Finset W) (v : W) :=
  ∀ i ∈ B, ∀ j ∈ B, D.Adj i j → i=v

omit [Fintype V] [Fintype W] in
theorem putFan [DecidableRel G.Adj] (tree : IsOrientedTree D) (tour : G.IsTournament)
    {v : W} {B : Finset W} (hv : v ∈ B) (star : IsFan D B v)
    {U Y : Finset V} {r : V} (ys : Y ⊆ out G.Adj U r) (yc : Y.card=B.card-1) :
    Copy D G B v (insert r Y) r := by
  classical
  let e := equivOfCardEq (show (B.erase v).card=Y.card by rw [card_erase_of_mem hv,yc])
  let f (i : W) := if h : i ∈ B.erase v then (e ⟨i,h⟩).val else r
  have fv : f v=r := by simp [f]
  have mem (i : W) (hi : i ∈ B) (h : i ≠ v) : f i ∈ Y := by
    have z := mem_erase.mpr ⟨h,hi⟩
    rw [show f i=(e ⟨i,z⟩).val by simp only [f,dif_pos z]]
    exact (e ⟨i,z⟩).property
  have ne (i : W) (hi : i ∈ B) (h : i ≠ v) : f i ≠ r := by
    have a := (mem_filter.mp (ys (mem i hi h))).2
    intro g
    rw [g] at a
    exact tour.1 _ a
  refine ⟨f,fv,?_,?_,?_⟩
  · intro i hi
    by_cases h : i=v
    · rw [h,fv]; exact mem_insert_self _ _
    exact mem_insert_of_mem (mem i hi h)
  · intro i hi j hj eq
    by_cases a : i=v
    · rw [a,fv] at eq
      exact a.trans (of_not_not fun h => ne j hj h eq.symm).symm
    by_cases b : j=v
    · rw [b,fv] at eq; exact (ne i hi a eq).elim
    have x := mem_erase.mpr ⟨a,hi⟩
    have y := mem_erase.mpr ⟨b,hj⟩
    simp only [f,dif_pos x,dif_pos y] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  intro i hi j hj arc
  have a := star i hi j hj arc
  subst i
  obtain ⟨T,_,ori⟩ := tree
  rw [fv]
  exact (mem_filter.mp (ys (mem j hj (ori.1 _ _ arc).ne.symm))).2

theorem starFork [DecidableRel G.Adj] {n k : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament) {B C : Finset W} {v w : W}
    (hv : v ∈ B) (hw : w ∈ C) (cn : C.card < n) (star : IsFan D B v) {U : Finset V}
    (lo : 2 ≤ B.card) (oth : 2 ≤ C.card) (room : 2*B.card+k ≤ U.card+3) (many : 0<k)
    (few : U.card < k*B.card) (lim : U.card ≤ B.card+254)
    (budget : B.card+k+7+(2*C.card-2) ≤ U.card) :
    ∃ p ∈ U, ForkIn G.Adj (Copy D G B v) (Copy D G C w) B.card C.card U p :=
  wideStar G.Adj tour (subset_univ U) lo oth room many few lim budget
    (fun _ _ _ ys yc => putFan tree tour hv star ys yc)
    (fun _ _ h => fit ih tree tour hw cn (by omega))

#print axioms putFan
#print axioms starFork
end SumnerLowDegree.Sequence
