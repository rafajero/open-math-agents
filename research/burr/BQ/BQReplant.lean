import BQSupply
namespace BurrP1.Batch.LocalMove.Replant
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {k m : ℕ}
variable [Fintype V] (D : Digraph V) (T : Digraph (Fin k))
set_option maxHeartbeats 1000000

/-- Patch any nonempty part from fresh vertices. The boundary is
directed towards the blocked parent when b=true, away when b=false. -/
theorem replant (ht : IsOrientedTree T) {A F : Set V} {b : Bool}
    {B C R : Set (Fin k)} {f : Fin k → V}
    (state : State D T A b m B C f) {p w : Fin k} (hp : p ∈ C \ R)
    (inside : R ⊆ C) (hw : w∈R)
    (boundary : ∀ i ∈ R, ∀ j ∈ C \ R,
      (T.Adj i j → j=p ∧ b=true) ∧ (T.Adj j i → j=p ∧ b=false))
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (tour : Complete D F) (sub : F ⊆ A) (fresh : ∀ x ∈ F,x ∉ f '' C)
    (support : ∀ x ∈ F, arc D b x (f p))
    (size : max 1 (2*R.ncard-2)+(2*m-1) ≤ F.ncard) :
    ∃ l, State D T A b m B C l ∧ Set.EqOn l f (C \ R) ∧ f w ∉ l '' C := by
  have pos := (Set.ncard_pos (Set.toFinite R)).mpr ⟨w,hw⟩
  have h := supply D pos ori tour sub (state.2.1 hp.1) (fun a => fresh _ a ⟨p,hp.1,rfl⟩) support size
  obtain ⟨v,inj,good,edges⟩ := forest_part D T ht R rfl pos _ h
  let g (i : Fin k) := if u : i∈R then v ⟨i,u⟩ else f i
  have eq (i) (u : i∈R) : g i=v ⟨i,u⟩ := dif_pos u
  have ok (i) (u : i∈R) : g i ∈ F ∧ Ready D A b m (g i) := by rw [eq i u];exact good _
  have patch : State D T A b m (B ∩ R) R g := by
    refine ⟨?_,fun i hi => sub (ok i hi).1,?_,fun i hi => (ok i hi.2).2⟩
    · intro i hi j hj e
      rw [eq _ hi,eq _ hj] at e;exact congrArg Subtype.val (inj e)
    intro i hi j hj a
    rw [eq _ hi,eq _ hj];exact edges _ _ a
  apply splice D T state patch
  · rintro i hi ⟨j,hj,e⟩
    exact fresh _ (ok i hi).1 ⟨j,hj.1,e⟩
  · intro i hi j hj
    have a := support _ (ok i hi).1
    constructor
    · intro e
      obtain ⟨rfl,rfl⟩ := (boundary _ hi _ hj).1 e
      exact a
    intro e
    obtain ⟨rfl,rfl⟩ := (boundary _ hi _ hj).2 e
    exact a
  · rintro ⟨i,hi,e⟩
    exact hi.2 ((state.1 hi.1 (inside hw) e).symm ▸ hw)
  rintro ⟨i,hi,e⟩
  exact fresh _ (ok i hi).1 ⟨w,inside hw,e.symm⟩

/-- In a tournament saturation supplies the missing support automatically. -/
theorem replantBlocked (ht : IsOrientedTree T) {A F : Set V} {b : Bool}
    {B C R : Set (Fin k)} {f : Fin k → V}
    (state : State D T A b m B C f) {p w : Fin k} (hp : p ∈ C \ R)
    (inside : R ⊆ C) (hw : w∈R)
    (boundary : ∀ i ∈ R, ∀ j ∈ C \ R,
      (T.Adj i j → j=p ∧ b=true) ∧ (T.Adj j i → j=p ∧ b=false))
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (tour : Complete D A) (sub : F ⊆ A) (fresh : ∀ x ∈ F,x ∉ f '' C)
    (blocked : {y | y∈A ∧ arc D b (f p) y} ⊆ f '' C)
    (size : max 1 (2*R.ncard-2)+(2*m-1) ≤ F.ncard) :
    ∃ l, State D T A b m B C l ∧ Set.EqOn l f (C \ R) ∧ f w ∉ l '' C := by
  refine replant D T ht state hp inside hw boundary ori
    (fun _ h _ k => tour _ (sub h) _ (sub k)) sub fresh ?_ size
  intro x h
  have no : ¬arc D b (f p) x := fun e => fresh _ h (blocked ⟨sub h,e⟩)
  have a := tour x (sub h) (f p) (state.2.1 hp.1) (fun e => fresh _ h ⟨_,hp.1,e.symm⟩)
  cases b
  · exact a.resolve_left no
  exact a.resolve_right no
#print axioms replant
#print axioms replantBlocked
end BurrP1.Batch.LocalMove.Replant
