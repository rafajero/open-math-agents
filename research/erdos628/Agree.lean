import Nine
/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex.
   Extension of @rautej1's palette alignment from injective to matching traces. -/
namespace E628.Agree
open Finset E628.Block E628.Align E628.Partners
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B U J : Finset V} {k m : ℕ}

theorem align (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {f g : V → Fin k} (hf : TihanySeparator.Proper G (W \ B) f)
    (hg : TihanySeparator.Proper G (W \ A) g)
    (same : ∀ x ∈ W \ (A ∪ B), ∀ y ∈ W \ (A ∪ B), f x = f y ↔ g x = g y) :
    rk G W ≤ k := by
  let C := W \ (A ∪ B)
  have pick : ∀ i : C.image f, ∃ x ∈ C, f x = i.val := fun i => mem_image.mp i.property
  choose t tc ht using pick
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : C.image f => i.val)
    (fun i => g (t i)) Subtype.val_injective (by
      intro i j eq
      exact Subtype.ext ((ht i).symm.trans
        (((same _ (tc i) _ (tc j)).mpr eq).trans (ht j))))
  apply TihanySeparator.glue G (f:=fun x => σ (f x)) (g:=g)
    (fun x hx y hy e => σ.injective.ne (hf x hx y hy e)) hg dis anti
  intro x hx
  let i : C.image f := ⟨f x,mem_image_of_mem _ hx⟩
  exact (hσ i).trans ((same _ (tc i) _ hx).mp (ht i))
#print axioms align
theorem matchGlue (mk : m < k) (dis : Disjoint A B)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {f g : V → Fin k} (hf : TihanySeparator.Proper G (W \ B) f)
    (hg : TihanySeparator.Proper G (W \ A) g)
    (ul : U ⊆ W \ B) (jr : J ⊆ W \ A)
    (uf : (U.image f).card ≤ m) (jg : (J.image g).card ≤ m)
    (same : ∀ x ∈ (W \ (A ∪ B)) \ (U ∪ J), ∀ y ∈ (W \ (A ∪ B)) \ (U ∪ J),
      f x = f y ↔ g x = g y) :
    rk G W ≤ k + m := by
  obtain ⟨P,_,up,lp,a,pa,ea⟩ := preserve G mk hf ul uf
  obtain ⟨Q,_,jq,lq,b,pb,eb⟩ := preserve G mk hg jr jg
  let H := W \ (P ∪ Q)
  have left : H \ B ⊆ (W \ B) \ P := by
    intro z hz
    simp only [H,mem_sdiff,mem_union] at hz ⊢
    tauto
  have right : H \ A ⊆ (W \ A) \ Q := by
    intro z hz
    simp only [H,mem_sdiff,mem_union] at hz ⊢
    tauto
  have inc : H \ (A ∪ B) ⊆ (W \ (A ∪ B)) \ (U ∪ J) := by
    intro z hz
    obtain ⟨zh,zab⟩ := mem_sdiff.mp hz
    obtain ⟨zw,no⟩ := mem_sdiff.mp zh
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zw,zab⟩,fun m => no (union_subset_union up jq m)⟩
  have la : H \ (A ∪ B) ⊆ (W \ B) \ P := by
    refine Subset.trans ?_ left
    intro z hz
    simp only [mem_sdiff,mem_union] at hz ⊢
    tauto
  have rb : H \ (A ∪ B) ⊆ (W \ A) \ Q := by
    refine Subset.trans ?_ right
    intro z hz
    simp only [mem_sdiff,mem_union] at hz ⊢
    tauto
  have low : rk G H ≤ k - m := align G dis anti
    (TihanySeparator.restrict G pa left) (TihanySeparator.restrict G pb right)
    (fun x hx y hy => (ea x (la hx) y (la hy)).trans
      ((same x (inc hx) y (inc hy)).trans (eb x (rb hx) y (rb hy)).symm))
  have cover : W ⊆ H ∪ (P ∪ Q) := by
    intro z hz
    simp only [H,mem_sdiff,mem_union]
    tauto
  have total := (rmono G cover).trans (runion G _ _)
  have removed := runion G P Q
  omega

#print axioms matchGlue
end E628.Agree
