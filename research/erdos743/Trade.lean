import PairReserve
import Mathlib.Data.Fintype.Sum

/-!
# Exact deficit test for two replacement lists
Erdős 743, @rafajero. Fix the other lists L. A and B are the two
replacement lists obtained after a legal rooted edge trade. Give every
list k fresh tokens in common. The deficit can be reduced from k+1 to
at most k iff the unchanged lists pass augmented Hall and the two
replacements can offer free representatives in different classes.
The test says nothing about existence of a legal trade.
-/

namespace E743.Reserve
open Finset Function
open scoped Classical
variable {I V : Type} [DecidableEq V]

def Bounded (L : I → Finset V) (k : ℕ) : Prop :=
  ∀ S : Finset I, S.card ≤ (S.biUnion L).card + k

def padded (L : I → Finset V) (D : Finset V) (i : I) := L i ∪ D

theorem bound_iff (L : I → Finset V) (D : Finset V)
    (fresh : ∀ i, Disjoint (L i) D) : Bounded L D.card ↔ Hall (padded L D) := by
  unfold Bounded Hall
  apply forall_congr'
  intro S
  rcases eq_empty_or_nonempty S with rfl|⟨j,hj⟩
  · simp
  have eq : S.biUnion (padded L D) = S.biUnion L ∪ D := by
    ext v
    simp only [mem_biUnion,padded,mem_union]
    constructor
    · rintro ⟨i,hi,h|h⟩
      · exact Or.inl ⟨i,hi,h⟩
      · exact Or.inr h
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,hi,Or.inl h⟩
      · exact ⟨j,hj,Or.inr h⟩
  have dj : Disjoint (S.biUnion L) D := by
    apply disjoint_left.mpr
    intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (fresh i) hi
  rw [eq,card_union_of_disjoint dj]

def addPair (L : I → Finset V) (A B : Finset V) : I ⊕ Bool → Finset V
  | .inl i => L i
  | .inr false => A
  | .inr true => B

theorem trade_iff [Finite I] (L : I → Finset V) (A B D : Finset V)
    (fresh : ∀ i, Disjoint (addPair L A B i) D) :
    Bounded (addPair L A B) D.card ↔
      Hall (padded L D) ∧ ∃ x ∈ A ∪ D, ∃ y ∈ B ∪ D,
        Free (padded L D) x ∧ Free (padded L D) y ∧ ¬ Together (padded L D) x y := by
  let := Fintype.ofFinite I
  rw [bound_iff _ _ fresh]
  unfold Hall
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨g,inj,ok⟩
    have h : Hall (padded L D) := by
      unfold Hall
      rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
      exact ⟨fun i => g (.inl i),fun _ _ e => Sum.inl.inj (inj e),fun i => ok (.inl i)⟩
    have ne : g (.inr false) ≠ g (.inr true) := fun e => by cases inj e
    refine ⟨h,_,ok (.inr false),_,ok (.inr true),(pair_iff _ h _ _ ne).mp ?_⟩
    refine ⟨fun i => g (.inl i),fun _ _ e => Sum.inl.inj (inj e),fun i => ⟨ok (.inl i),?_⟩⟩
    simp [inj.eq_iff]
  · rintro ⟨h,x,hx,y,hy,fx,fy,nt⟩
    have ne : x ≠ y := fun e => nt (.inl e)
    obtain ⟨f,hf,good⟩ := (pair_iff _ h x y ne).mpr ⟨fx,fy,nt⟩
    let g : I ⊕ Bool → V := Sum.elim f (fun b => if b then y else x)
    have no (i : I) : f i ≠ x ∧ f i ≠ y := by simpa using (good i).2
    refine ⟨g,?_,?_⟩
    · rintro (i|(_|_)) (j|(_|_)) e <;> simp [g,ne,ne.symm,hf.eq_iff,(no _).1,(no _).2] at e ⊢ <;> grind
    · rintro (i|(_|_))
      · exact (good i).1
      · exact hx
      · exact hy
end E743.Reserve
