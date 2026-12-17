import Bridge80
namespace E628.Cuts80
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {P E F S D : Finset V} {b d : V} {k m : ℕ}

theorem peelColour {f : V → Fin k} (p : TihanySeparator.Proper G S f)
    (t : b ∈ S) :
    ∃ A ⊆ S, rk G A < k ∧ Stable G (S \ A) ∧ b ∉ A := by
  let A := S.filter fun x => f x ≠ f b
  have sb : A ⊆ S := filter_subset _ _
  have im : A.image f ⊆ univ.erase (f b) := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨(mem_filter.mp hv).2,mem_univ _⟩
  have small := card_le_card im
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at small
  have bound : rk G A ≤ (A.image f).card :=
    TihanyCompression.lower G (TihanySeparator.restrict G p sb)
  have same : ∀ x ∈ S \ A, f x = f b := by
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    exact not_not.mp (fun n => v (mem_filter.mpr ⟨u,n⟩))
  have pos := (f b).isLt
  exact ⟨A,sb,by omega,fun x hx y hy j =>
    p _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1 j ((same x hx).trans (same y hy).symm),
    by simp [A,t]⟩

/-- Only one selected vertex on each side may remain outside its cheap piece. -/
theorem squeeze (diff : b ≠ d) (sep : Disjoint E F) (gap : ¬ G.Adj b d)
    {A B : Finset V} (l : rk G A < k) (r : rk G B < m)
    (x : Stable G ((P \ F) \ A)) (y : Stable G ((P \ E) \ B))
    (u : ∀ v ∈ P \ F, v ∈ E → v ∉ A → v = b)
    (v : ∀ w ∈ P \ E, w ∈ F → w ∉ B → w = d) :
    rk G P + 1 ≤ k + m := by
  let R := P \ (A ∪ B)
  have pick : ∀ w ∈ R, (w ∈ (P \ F) \ A ∨ w = d) ∧
      (w ∈ (P \ E) \ B ∨ w = b) := by
    intro w hw
    obtain ⟨p,n⟩ := mem_sdiff.mp hw
    have na : w ∉ A := fun h => n (mem_union_left _ h)
    have nb : w ∉ B := fun h => n (mem_union_right _ h)
    constructor
    · by_cases h : w ∈ F
      · exact .inr (v w (mem_sdiff.mpr ⟨p,disjoint_right.mp sep h⟩) h nb)
      · exact .inl (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨p,h⟩,na⟩)
    · by_cases h : w ∈ E
      · exact .inr (u w (mem_sdiff.mpr ⟨p,disjoint_left.mp sep h⟩) h na)
      · exact .inl (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨p,h⟩,nb⟩)
  have st : Stable G R := by
    intro i hi j hj e
    obtain ⟨i1,i2⟩ := pick i hi
    obtain ⟨j1,j2⟩ := pick j hj
    have ne := e.ne
    have o : ¬ (i = b ∧ j = d) := fun t => gap (t.1 ▸ t.2 ▸ e)
    have p : ¬ (i = d ∧ j = b) := fun t => gap (t.1 ▸ t.2 ▸ e.symm)
    have r1 : i ∈ (P \ F) \ A → j ∈ (P \ F) \ A → False := fun m n => x i m j n e
    have r2 : i ∈ (P \ E) \ B → j ∈ (P \ E) \ B → False := fun m n => y i m j n e
    grind
  have t := cost G (Subset.refl P) (stableLow G st)
  have z := (rmono G (show P ∩ (A ∪ B) ⊆ A ∪ B from inter_subset_right)).trans (runion G _ _)
  omega

theorem many (sep : Disjoint E F) (gap : ¬ G.Adj b d)
    (be : b ∈ E) (df : d ∈ F) (bp : b ∈ P) (dp : d ∈ P)
    (cl : G.IsClique (E : Set V)) (cr : G.IsClique (F : Set V))
    {f : V → Fin k} {g : V → Fin m}
    (p : TihanySeparator.Proper G (P \ F) f) (q : TihanySeparator.Proper G (P \ E) g) :
    rk G P + 1 ≤ k + m := by
  have b0 := mem_sdiff.mpr ⟨bp,disjoint_left.mp sep be⟩
  have d0 := mem_sdiff.mpr ⟨dp,disjoint_right.mp sep df⟩
  obtain ⟨A,_,l,x,s⟩ := peelColour G p b0
  obtain ⟨B,_,r,y,t⟩ := peelColour G q d0
  exact squeeze G (b:=b) (d:=d) (fun h => disjoint_left.mp sep be (h.symm ▸ df)) sep gap l r x y
    (fun _ h i n => by
      by_contra ne
      exact x _ (mem_sdiff.mpr ⟨h,n⟩) _ (mem_sdiff.mpr ⟨b0,s⟩) (cl i be ne))
    (fun _ h i n => by
      by_contra ne
      exact y _ (mem_sdiff.mpr ⟨h,n⟩) _ (mem_sdiff.mpr ⟨d0,t⟩) (cr i df ne))

#print axioms peelColour
#print axioms squeeze
#print axioms many
end E628.Cuts80
