import FanPlan
namespace BurrP1.Twin.Seven
open Finset SimpleGraph JointEdge Half
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open BurrP1.Twin.One
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)
variable {m r s t k : ℕ}

variable {i j : ℕ}

omit [DecidableEq V] in
theorem fanBound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ One.Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (hb : r ≤ 2*(univ.filter fun z => (d z).isRight).card+3)
    (ha : s ≤ 2*(univ.filter fun z => (d z).isLeft).card+3)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have sz : k = 2+(r+s)+t+(i+j) := by simpa [One.Tree,Shape,Base] using Fintype.card_congr e
  have room : r+s ≤ t := by simpa using Fintype.card_le_of_surjective d onto
  have pa : 0 < (univ.filter fun z => (d z).isLeft).card := by
    obtain ⟨z,h⟩ := onto (.inl ⟨0,hr⟩)
    exact card_pos.mpr ⟨z,by simp [h]⟩
  have pb : 0 < (univ.filter fun z => (d z).isRight).card := by
    obtain ⟨z,h⟩ := onto (.inr ⟨0,hs⟩)
    exact card_pos.mpr ⟨z,by simp [h]⟩
  let M := t+r+s+i+j
  obtain ⟨E,o,sub,eq⟩ := orientHost D
  have ch : ((2*M+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*M+2 = 2*k-2 by unfold M;omega];exact chi
  obtain ⟨Z,g⟩ := Seven.jointEdge E.Adj o hr hs (i:=i) (j:=j) (by unfold M;omega) ch
  have ok : Ready E.Adj M r s i j (univ.filter fun z => (d z).isLeft).card
      (univ.filter fun z => (d z).isRight).card := by
    rcases Seven.plans E.Adj o hr hs pb hb pa ha (by unfold M;omega) g with p|p
    · exact Seven.reserve E.Adj o hs pa ha (by unfold M;omega) p
    exact swapReady E.Adj (Seven.reserve (fun u v => E.Adj v u) (fun u v => o v u) hr pb hb (by unfold M;omega) p)
  obtain ⟨f,fi,fe⟩ := fillOne E.Adj o d onto rfl rfl ok
  exact ⟨f ∘ e,fi.comp e.injective,fun u v h => sub _ _ (fe _ _ (shape u v h))⟩


theorem counts (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d) :
    r ≤ (univ.filter fun z => (d z).isLeft).card ∧
    s ≤ (univ.filter fun z => (d z).isRight).card := by
  let g := Function.surjInv onto
  have h : Function.RightInverse g d := Function.rightInverse_surjInv onto
  have inj := h.injective
  constructor
  · let f : Fin r → Fin t := fun x => g (.inl x)
    have sub : univ.image f ⊆ univ.filter fun z => (d z).isLeft := by
      intro z hz;obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      simp [f,h (.inl x)]
    have := card_le_card sub
    rwa [card_image_of_injective _ (show Function.Injective f from fun _ _ e => Sum.inl.inj (inj e)),
      card_univ,Fintype.card_fin] at this
  let f : Fin s → Fin t := fun x => g (.inr x)
  have sub : univ.image f ⊆ univ.filter fun z => (d z).isRight := by
    intro z hz;obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    simp [f,h (.inr x)]
  have := card_le_card sub
  rwa [card_image_of_injective _ (show Function.Injective f from fun _ _ e => Sum.inr.inj (inj e)),
    card_univ,Fintype.card_fin] at this

omit [DecidableEq V] in
theorem frontier (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ One.Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (edge : r = 2*(univ.filter fun z => (d z).isRight).card+3 ∨
      s = 2*(univ.filter fun z => (d z).isLeft).card+3)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  obtain ⟨a,b⟩ := counts d onto
  exact fanBound D T d onto e shape hr hs (by omega) (by omega) chi
#print axioms fanBound
#print axioms counts
#print axioms frontier
end BurrP1.Twin.Seven
