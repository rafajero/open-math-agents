/- Erdős 743. Rafael Jerônimo de Lima e Silva (@rafajero) and Codex.
   Abstract incidence lemmas motivated by the reduction of @winsid96
   (#382818), H1 by @shiahn112, R2 by @minimumnz following @davmy.
   Only row supports are considered here. Embeddings must be supplied. -/
namespace DH743.Batch
variable {I E : Type}

def Double (A : I → E → Prop) (e : E) : Prop :=
  ∃ i j, i ≠ j ∧ A i e ∧ A j e

/-- Any number of private rows may be re-embedded at once. -/
def Private (A : I → E → Prop) (U : I → Prop) : Prop :=
  ∀ i, U i → ∀ j, i ≠ j → ∀ e, A i e → A j e → False

theorem retained {A B : I → E → Prop} {U : I → Prop}
    (free : Private A U) (fix : ∀ i, ¬ U i → ∀ e, A i e → B i e)
    (e : E) (d : Double A e) : Double B e := by
  obtain ⟨i,j,h,x,y⟩ := d
  exact ⟨i,j,h,fix i (fun u => free i u j h e x y) e x,
    fix j (fun u => free j u i h.symm e y x) e y⟩

theorem simultaneous {A B : I → E → Prop} {U : I → Prop}
    (old : Private A U) (new : Private B U)
    (fix : ∀ i, ¬ U i → ∀ e, A i e ↔ B i e) (e : E) :
    Double A e ↔ Double B e :=
  ⟨retained old (fun i h t => (fix i h t).mp) e,
   retained new (fun i h t => (fix i h t).mpr) e⟩

/-- An edge surrendered by a private block is free if no member
takes it back and the exterior adds no edges. -/
theorem vacated {A B : I → E → Prop} {U : I → Prop}
    (old : Private A U) (fix : ∀ i, ¬ U i → ∀ e, B i e → A i e)
    {i : I} (hi : U i) {d : E} (hd : A i d)
    (left : ∀ j, U j → ¬ B j d) : ∀ j, ¬ B j d := by
  intro j hj
  have no : ¬ U j := fun x => left j x hj
  exact old i hi j (fun eq => no (eq ▸ hi)) d hd (fix j no d hj)

/-- A single support substitution has an exact effect on all double
edges, even if the same row was used earlier in a chain. -/
theorem one {A B : I → E → Prop} {i : I} {z d : E}
    (fix : ∀ j, j ≠ i → ∀ e, A j e ↔ B j e)
    (gap : ∀ j, ¬ A j z) (used : A i d) (gone : ¬ B i d)
    (add : ∀ e, B i e → e = z ∨ A i e)
    (keep : ∀ e, e ≠ d → A i e → B i e)
    (two : ∀ j k, j ≠ i → k ≠ i → j ≠ k → A i d → A j d → A k d → False)
    (e : E) : Double B e ↔ Double A e ∧ e ≠ d := by
  constructor
  · have obtainLocal : ∀ j k, j ≠ k → B j e → B k e → A j e := by
      intro j k ne x y
      by_cases h : j = i
      · subst j
        cases add e x with
        | inl he => exact False.elim (gap k (he ▸ (fix k ne.symm e).mpr y))
        | inr a => exact a
      exact (fix j h e).mpr x
    intro b
    obtain ⟨j,k,ne,x,y⟩ := b
    have a := obtainLocal j k ne x y
    have c := obtainLocal k j ne.symm y x
    refine ⟨⟨j,k,ne,a,c⟩,?_⟩
    intro eq
    subst e
    exact two j k (fun h => gone (h ▸ x)) (fun h => gone (h ▸ y)) ne used a c
  · intro pair
    have allRows : ∀ j, A j e → B j e := by
      intro j hj
      by_cases h : j = i
      · subst j
        exact keep e pair.2 hj
      exact (fix j h e).mp hj
    obtain ⟨j,k,ne,x,y⟩ := pair.1
    exact ⟨j,k,ne,allRows j x,allRows k y⟩
end DH743.Batch
