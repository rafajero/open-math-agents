/- Erdős 628, XG158. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
19 December 2026. Exact obstruction to choosing sides after recolouring.
I and J are opposite sides. The reflexive transitive relation records
implications. adj indexes eligible contacts. This is a partial criterion. -/
import Mathlib.Data.Finset.Card
namespace E628.XG158
open Finset
variable {V C K : Type}

theorem blockedIff (M : Finset C) (U : V → Prop) (g : V → C) :
    (∀ j ∈ M, ∃ t, U t ∧ g t = j) ↔
    ∃ h : ↥M → V, Function.Injective h ∧ ∀ j, U (h j) ∧ g (h j) = j.val := by
  constructor
  · intro b
    choose h w using fun j : ↥M => b _ j.property
    exact ⟨h, fun i j e => Subtype.ext ((w i).2.symm.trans
      ((congrArg g e).trans (w j).2)), w⟩
  · rintro ⟨h,_,w⟩ j hj
    exact ⟨h ⟨j,hj⟩,w ⟨j,hj⟩⟩

theorem closedChoice (r : K → K → Prop) (self : ∀ i, r i i)
    (tr : ∀ i j k, r i j → r j k → r i k) (pos neg : K → Prop) :
    (∃ d : K → Prop, (∀ i, pos i → d i) ∧ (∀ i, neg i → ¬ d i) ∧
      ∀ i j, r i j → d i → d j) ↔
    ¬ ∃ i j, pos i ∧ neg j ∧ r i j := by
  constructor
  · rintro ⟨d,h,l,c⟩ ⟨i,j,u,v,w⟩
    exact l _ v (c i j w (h i u))
  · intro b
    refine ⟨fun j => ∃ i, pos i ∧ r i j, fun i h => ⟨i,h,self i⟩,?_,?_⟩
    · rintro j v ⟨i,u,w⟩
      exact b ⟨i,j,u,v,w⟩
    · rintro j k w ⟨i,u,v⟩
      exact ⟨i,u,tr i j k v w⟩

def SatAt (M : V → Finset C) (adj : V → V → Prop) (g : V → C) (v : V) :=
  ∀ j ∈ M v, ∃ t, adj v t ∧ g t = j

def CertAt (M : V → Finset C) (adj : V → V → Prop) (g : V → C) (v : V) :=
  ∃ h : ↥(M v) → V, Function.Injective h ∧ ∀ j, adj v (h j) ∧ g (h j) = j.val

theorem freeCover (r : K → K → Prop) (self : ∀ i, r i i)
    (tr : ∀ i j k, r i j → r j k → r i k) (I J : K → V → Prop) (p : K)
    (M : V → Finset C) (adj : V → V → Prop) (g : V → C) :
    (∃ d : K → Prop, d p ∧ (∀ i j, r i j → d i → d j) ∧
      (∀ i, d i → ∀ v, I i v → ¬ SatAt M adj g v) ∧
      (∀ i, ¬ d i → ∀ v, J i v → ¬ SatAt M adj g v)) ↔
    ¬ ∃ i j, (i = p ∨ ∃ v, J i v ∧ CertAt M adj g v) ∧
      (∃ v, I j v ∧ CertAt M adj g v) ∧ r i j := by
  classical
  have a (v) : SatAt M adj g v ↔ CertAt M adj g v := blockedIff _ _ _
  rw [← closedChoice r self tr (fun i => i = p ∨ ∃ v, J i v ∧ CertAt M adj g v)
    (fun j => ∃ v, I j v ∧ CertAt M adj g v)]
  constructor
  · rintro ⟨d,h,c,u,w⟩
    refine ⟨d,?_,?_,c⟩
    · rintro i (rfl|⟨v,j,b⟩)
      · exact h
      · exact Classical.byContradiction (fun n => w i n v j ((a v).mpr b))
    · rintro i ⟨v,j,b⟩ m
      exact u i m v j ((a v).mpr b)
  · rintro ⟨d,u,w,c⟩
    exact ⟨d,u p (.inl rfl),c,fun i m v j b => w i ⟨v,j,(a v).mp b⟩ m,
      fun i m v j b => m (u i (.inr ⟨v,j,(a v).mp b⟩))⟩
end E628.XG158
