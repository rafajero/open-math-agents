import CompressSide
/- Erdős 628 P42. Rafael Jerônimo (@rafajero) with Codex.
   Weighted independence in an image of the separator. -/
namespace E628.Residual
open Finset E628.Block E628.ChooseSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {U D : Finset (V × V)} {X : Finset V} {m : ℕ}

def Sparse (U : Finset (V × V)) (m : ℕ) : Prop :=
  ∀ T ⊆ U, Stable G (T.image Prod.fst) → T.card ≤ m

def Good (D : Finset (V × V)) : Prop :=
  ∃ U ⊆ D, ((D \ U).image Prod.fst).card ≤ 2 ∧
    (U.card ≤ 3 ∨ (U.card ≤ 4 ∧ Sparse G U 3) ∨ (U.card ≤ 5 ∧ Sparse G U 2))

theorem lines {f : V → Fin 5} (hf : TihanySeparator.Proper G X f)
    (sub : U.image Prod.fst ⊆ X) (sp : Sparse G U m) :
    ∀ c, (U.filter fun x => (f ∘ Prod.fst) x = c).card ≤ m := by
  intro c
  apply sp _ (filter_subset _ _)
  intro x hx y hy e
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  obtain ⟨a,b⟩ := mem_filter.mp hu
  obtain ⟨d,h⟩ := mem_filter.mp hw
  exact hf _ (sub (mem_image_of_mem _ a)) _ (sub (mem_image_of_mem _ d)) e (b.trans h.symm)

theorem pass {f : V → Fin 5} (hf : TihanySeparator.Proper G X f)
    (sub : D.image Prod.fst ⊆ X) (ok : Good G D) :
    ∃ U ⊆ D, ((D \ U).image (f ∘ Prod.fst)).card ≤ 2 ∧
      (U.card ≤ 3 ∨ (U.card ≤ 4 ∧ ∀ c, (U.filter fun x => (f ∘ Prod.fst) x = c).card ≤ 3) ∨
        (U.card ≤ 5 ∧ ∀ c, (U.filter fun x => (f ∘ Prod.fst) x = c).card ≤ 2)) := by
  obtain ⟨U,us,few,alt⟩ := ok
  have a := (image_subset_image (f:=Prod.fst) us).trans sub
  refine ⟨U,us,by rw [← image_image]; exact card_image_le.trans few,?_⟩
  rcases alt with tiny|⟨h,sp⟩|⟨h,sp⟩
  · exact Or.inl tiny
  · exact Or.inr (Or.inl ⟨h,lines G hf a sp⟩)
  · exact Or.inr (Or.inr ⟨h,lines G hf a sp⟩)
#print axioms lines
#print axioms pass
end E628.Residual
