import TurnReturn
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}

/-- Restore any subcollection of the three deleted colour classes. -/
def restore (W X : Finset V) (f : V → Fin 5) (L₀ : Finset (Fin 5)) :=
  (W \ X) ∪ X.filter (fun x => f x ∈ L₀)

omit [Fintype V] in
theorem onStrip (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    TihanySeparator.Proper G (strip W K u f S) f ∧
      (strip W K u f S).image f ⊆ S := by
  have sub : strip W K u f S ⊆ (W \ K).erase u := by
    intro x i
    obtain ⟨p,q⟩ := mem_sdiff.mp i
    exact mem_erase.mpr ⟨fun e => q (mem_filter.mpr ⟨p,Or.inl e⟩),p⟩
  refine ⟨fun _ i _ j => hf _ (sub i) _ (sub j),?_⟩
  intro c k
  obtain ⟨x,i,rfl⟩ := mem_image.mp k
  obtain ⟨p,q⟩ := mem_sdiff.mp i
  by_contra n
  exact q (mem_filter.mpr ⟨p,Or.inr n⟩)

theorem restoreRank (rank : rk G W = 8) (five : rk G (W \ X) = 5)
    (hf : TihanySeparator.Proper G X f) (im : X.image f ⊆ S) (n : S.card = 3)
    (l : L₀ ⊆ S) : rk G (restore W X f L₀) = 5 + L₀.card := by
  classical
  let A := X.filter fun x => f x ∈ L₀
  let J := restore W X f L₀
  have a : rk G A ≤ L₀.card := by
    have c := TihanyCompression.lower G (c:=f) (S:=A)
      (fun _ i _ j => hf _ (mem_filter.mp i).1 _ (mem_filter.mp j).1)
    refine c.trans (card_le_card ?_)
    intro i k
    obtain ⟨x,h,rfl⟩ := mem_image.mp k
    exact (mem_filter.mp h).2
  have sub : W \ J ⊆ X := by
    intro x i
    obtain ⟨w,p⟩ := mem_sdiff.mp i
    by_contra m
    exact p (mem_union_left _ (mem_sdiff.mpr ⟨w,m⟩))
  have b : rk G (W \ J) ≤ (S \ L₀).card := by
    have c := TihanyCompression.lower G (c:=f) (S:=W \ J)
      (fun _ i _ j => hf _ (sub i) _ (sub j))
    refine c.trans (card_le_card ?_)
    intro i k
    obtain ⟨x,h,rfl⟩ := mem_image.mp k
    exact mem_sdiff.mpr ⟨im (mem_image_of_mem _ (sub h)),fun t =>
      (mem_sdiff.mp h).2 (mem_union_right _ (mem_filter.mpr ⟨sub h,t⟩))⟩
  rw [card_sdiff_of_subset l,n] at b
  have size := card_le_card l
  have cov : W ⊆ J ∪ W \ J := by
    intro x i
    by_cases m : x ∈ J
    · exact mem_union_left _ m
    exact mem_union_right _ (mem_sdiff.mpr ⟨i,m⟩)
  have low := (rmono G cov).trans (runion G J (W \ J))
  have up : rk G J ≤ rk G (W \ X) + rk G A := runion G _ _
  change rk G J = _
  omega

#print axioms onStrip
#print axioms restoreRank
end E628.Turn
