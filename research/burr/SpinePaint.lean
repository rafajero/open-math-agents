import SpineRank
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c t m : ℕ}

def load (F : Finset V) (x : V) := (inc A F x).card
def Mark (f : V → ℕ) := univ.filter fun v => 0 < f v

omit [DecidableEq V] [DecidableRel A] in

theorem apart {S : Finset V} {h : V → ℕ} {f : V → ℕ}
    (opt : Maximal A S h t f) {x y : V} (px : 0 < f x) (py : 0 < f y)
    (e : (fromRel A).Adj x y) : f x ≠ f y := by
  intro eq
  obtain ⟨d,a⟩ := (fromRel_adj _ _ _).mp e
  rcases a with b|b
  · obtain ⟨u,v,_⟩ := opt.1 y py
    have := promote A S h t opt b d px u (.inr eq.symm)
    omega
  obtain ⟨u,v,_⟩ := opt.1 x px
  have := promote A S h t opt b d.symm py u (.inr eq)
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem smallImage (p : V → Fin (2*m+1)) (U : Finset V) (n : ℕ)
    (low : ∀ v ∈ U, (p v).val < n) :
    (U.image p).card ≤ n := by
  have sub : (U.image p).image Fin.val ⊆ range n := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (low _ hx)
  have h := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective,card_range] at h
  exact h

set_option maxHeartbeats 1100000 in

theorem palettes (Z F : Finset V) (d : ℕ) (hc : 0 < c) (ht : 0 < t)
    (room : 2*(c-1)+dim (t+d+c-1) ≤ 2*m+1)
    (outer : ¬ SpinePath A (Z \ F) (load A F) t c)
    (inner : ¬ SpinePath A F (load A F) (t+d+c-1) c) :
    ∃ f : V → ℕ, ∃ p : V → Fin (2*m+1),
      Maximal A (Z \ F) (load A F) t f ∧ Proper A (Mark f ∪ F) p ∧
      ∀ x ∈ Mark f, (p x).val+1=f x := by
  obtain ⟨f,hf⟩ := best A _ _ _ hc outer
  obtain ⟨g,hg⟩ := best A _ _ _ hc inner
  have bf (x) := bounded A _ _ _ hc outer hf.1 x
  have bg (x) := bounded A _ _ _ hc inner hg.1 x
  let W := F.filter fun v => g v = 0
  have cheapW (v) (u : v ∈ W) : (inc A W v).card < t+d+c-1 := by
    obtain ⟨h,z⟩ := mem_filter.mp u
    exact lt_of_le_of_lt (card_le_card (filter_subset_filter _ (show W ⊆ F from filter_subset _ _)))
      (start A F _ _ hg h z)
  obtain ⟨w,pw⟩ := cheap A W cheapW
  unfold dim at room
  let p (x : V) : Fin (2*m+1) :=
    ⟨if 0 < f x then f x-1 else if 0 < g x then c-1+(g x-1)
      else 2*(c-1)+(w x).val,by
        have := bf x;have := bg x;have := (w x).isLt
        split_ifs <;> omega⟩
  refine ⟨f,p,hf,?_,?_⟩
  · intro x a y b e eq
    have member (z) (u : z ∈ Mark f ∪ F) (v : ¬0 < f z) (k : ¬0 < g z) : z ∈ W := by
      exact mem_filter.mpr ⟨(mem_union.mp u).resolve_left
        (fun t => v (mem_filter.mp t).2),by omega⟩
    have same := congrArg Fin.val eq
    have := bf x;have := bf y;have := bg x;have := bg y
    dsimp only [p] at same
    split_ifs at same
    all_goals first
      | omega
      | exact apart A hf (by assumption) (by assumption) e (by omega)
      | exact apart A hg (by assumption) (by assumption) e (by omega)
      | exact pw x (member x a (by assumption) (by assumption))
          y (member y b (by assumption) (by assumption)) e (Fin.ext (by omega))
  intro x u
  have v := (mem_filter.mp u).2
  dsimp only [p];rw [if_pos v];omega
#print axioms apart
#print axioms smallImage
#print axioms palettes
end BurrP1.Twin.Spine
