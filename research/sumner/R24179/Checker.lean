import Pack

open Finset Sumner68 Pack71
namespace Check79

/-- A node asks for the orientation of a pair.  A leaf gives a labelled embedding. -/
inductive Cert (n h : Nat) where
  | leaf (f : Fin n → Fin h)
  | split (a b : Fin h) (yes no : Cert n h)

/-- Each branch records only the oriented pairs it has actually queried. -/
def check {n h : Nat} (E : List (Fin n × Fin n))
    (known : List (Fin h × Fin h)) : Cert n h → Bool
  | .leaf f => decide (∀ i j, f i = f j → i = j) &&
      E.all (fun p => known.contains (f p.1, f p.2))
  | .split a b yes no => decide (a ≠ b) &&
      check E ((a,b)::known) yes && check E ((b,a)::known) no

theorem sound {n h : Nat} (E : List (Fin n × Fin n)) (D : Fin h → Fin h → Prop)
    (T : Tour D) (c : Cert n h) (known : List (Fin h × Fin h))
    (facts : ∀ a b, (a,b) ∈ known → D a b) (ok : check E known c = true) :
    ∃ f : Fin n → Fin h, Function.Injective f ∧ ∀ i j, (i,j) ∈ E → D (f i) (f j) := by
  classical
  induction c generalizing known with
  | leaf f =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    refine ⟨f, fun {_ _} he => ok.1 _ _ he, ?_⟩
    intro i j he
    exact facts _ _ (by simpa using ok.2 (i,j) he)
  | split a b yes no iy iN =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases e : D a b
    · apply iy ((a,b)::known) _ ok.1.2
      intro x y mem
      rcases List.mem_cons.mp mem with eq | rest
      · cases eq
        exact e
      · exact facts _ _ rest
    · have back : D b a := (T.2 b a ok.1.1.symm).mpr e
      apply iN ((b,a)::known) _ ok.2
      intro x y mem
      rcases List.mem_cons.mp mem with eq | rest
      · cases eq
        exact back
      · exact facts _ _ rest

theorem bound {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (T : Tour R) {n h : Nat} (E : List (Fin n × Fin n)) (c : Cert n h)
    (ok : check E [] c = true) : BoundN R n E h := by
  intro S cap
  obtain ⟨g,gi,gs,_⟩ := emptyEdges R S h cap
  let D (a b : Fin h) := R (g a) (g b)
  have td : Tour D := ⟨fun a => T.1 (g a), fun a b ne => T.2 _ _ (fun eq => ne (gi eq))⟩
  obtain ⟨f,fi,fe⟩ := sound E D td c [] (by simp) ok
  exact ⟨fun i => g (f i), gi.comp fi, fun i => gs _, fe⟩

#print axioms bound
end Check79
