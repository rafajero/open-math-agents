import BOAll

namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c t b d k : ℕ}

/-- A directed path with a loaded extra tip at each specified position.
Direct extra tips are also allowed. Index zero is the terminal vertex. -/
def Pattern (t n : ℕ) (T : Digraph (Fin k)) :=
  ∃ c d b : ℕ, ∃ e : Fin k ≃ Tree c t d b, ∃ a : Fin t → Fin c,
    ∃ u : Fin d → Fin c, ∃ w : Fin b → Fin t,
    0 < c ∧ Function.Injective a ∧ Function.Surjective w ∧
    (∀ z,1≤(a z).val ∧ (a z).val≤n) ∧
    (∀ z,1≤(u z).val ∧ (u z).val<2*(t+b)) ∧
    ∀ x y, T.Adj x y → Edge a u w (e y) (e x)

theorem many (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (ht : 0<t)
    (shape : Pattern t ((3*t)/2) T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,b,e,a,u,w,hc,ai,onto,pos,dir,arcs⟩ := shape
  have tb : t ≤ b := by simpa using Fintype.card_le_of_surjective w onto
  have win := distinctWindow a u hc ht tb ai
    (fun z => ⟨(pos z).1,by have := (pos z).2;unfold allowance;omega⟩) dir
  exact Ranged.dual D chi T ⟨c,t,d,b,e,a,u,w,hc,ht,win,onto,fun x y => arcs y x⟩

theorem pair (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Pattern 2 3 T) : ContainsSubdigraph D T :=
  many D chi T (t:=2) (by decide) shape

/-- Use x(0) itself as the extra tip indexed by zero on the shorter
spine x(c)...x(1). Further active positions are distinct from one
another but may coincide with the attachment of x(0). -/
theorem endWindow (a : Fin (t+1) → Fin c) (u : Fin d → Fin c)
    (tb : t+1≤b) (az : (a 0).val=0)
    (ai : Function.Injective fun z : Fin t => a z.succ)
    (pos : ∀ z,(a z).val < allowance (t+1))
    (dir : ∀ z,(u z).val<2*(t+1+b)) : Window b a u := by
  have gates : Gates a := by
    intro z
    let S := univ.filter fun w => (a z).val ≤ (a w).val
    by_cases zero : (a z).val=0
    · have cap : S.card ≤ t+1 := by simpa using card_le_univ S
      change S.card + _ ≤ _
      unfold allowance
      omega
    have inj : Set.InjOn (fun i => (a i).val) ↑S := by
      intro i hi j hj same
      have li : (a z).val ≤ (a i).val := (mem_filter.mp hi).2
      have lj : (a z).val ≤ (a j).val := (mem_filter.mp hj).2
      cases i using Fin.cases with
      | zero => omega
      | succ i =>
        cases j using Fin.cases with
        | zero => omega
        | succ j => exact congrArg Fin.succ (ai (Fin.ext same))
    have sub : S.image (fun i => (a i).val) ⊆ Ico (a z).val (allowance (t+1)) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_Ico.mpr ⟨(mem_filter.mp hj).2,pos j⟩
    have := card_le_card sub
    rw [card_image_of_injOn inj,Nat.card_Ico] at this
    have := pos z
    change S.card + _ ≤ _
    omega
  have hc := (a 0).isLt
  exact ⟨.inl gates,within a u (by omega) (by omega) tb (fun z => (pos z).le) dir⟩

#print axioms many
#print axioms pair
#print axioms endWindow
end BurrP1.Twin.Spine.Multi
