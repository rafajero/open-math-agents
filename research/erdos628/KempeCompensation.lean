import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/- Rafael Jerônimo de Lima e Silva with Codex. A local Kempe exchange and Hall's theorem.
   Among proper colourings of D with no zero next to S, minimise the number
   of zero neighbours of x. For each colour i, any set A of those neighbours
   whose (0,i)-components have no i-contact with S can be matched injectively
   to i-neighbours of x in the respective components. This only assumes a
   minimiser and says nothing about the existence of a feasible colouring. -/
namespace KempeCompensation
open Finset
variable {V : Type} (G : SimpleGraph V) {D S A : Finset V} {x y : V}
  {k : ℕ} {F : V → Fin k} {i j : Fin k} {r : V → Fin (k+1)}

def Proper (D : Finset V) (f : V → Fin k) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → f u ≠ f v

def Clean (D S : Finset V) (f : V → Fin (k+1)) : Prop :=
  Proper G D f ∧ ∀ t ∈ S, ∀ v ∈ D, G.Adj t v → f v ≠ 0

def Bi (D : Finset V) (F : V → Fin k) (i j : Fin k) (x y : V) :=
  x ∈ D ∧ y ∈ D ∧ G.Adj x y ∧ (F x = i ∨ F x = j) ∧ (F y = i ∨ F y = j)

def Closed (D : Finset V) (F : V → Fin k) (i j : Fin k) (U : V → Prop) :=
  ∀ x y, U x → Bi G D F i j x y → U y

noncomputable def switch (F : V → Fin k) (i j : Fin k) (U : V → Prop) := by
  classical
  exact fun x => if U x then Equiv.swap i j (F x) else F x


theorem properSwitch (pf : Proper G D F) {U : V → Prop}
    (cl : Closed G D F i j U) : Proper G D (switch F i j U) := by
  classical
  have diff (u v) (a : u ∈ D) (b : v ∈ D) (e : G.Adj u v) (l : U u) (r : ¬ U v)
      (eq : Equiv.swap i j (F u) = F v) : False := by
    apply r
    apply cl u v l
    by_cases h : F u = i
    · rw [h,Equiv.swap_apply_left] at eq
      exact ⟨a,b,e,.inl h,.inr eq.symm⟩
    by_cases t : F u = j
    · rw [t,Equiv.swap_apply_right] at eq
      exact ⟨a,b,e,.inr t,.inl eq.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne h t] at eq
    exact (pf u a v b e eq).elim
  intro u a v b e
  unfold switch
  split_ifs with l r r
  · exact (Equiv.swap i j).injective.ne (pf u a v b e)
  · exact diff u v a b e l r
  · exact fun h => diff v u b a e.symm r l h.symm
  exact pf u a v b e


noncomputable def relay (D : Finset V) (y : V) (r : V → Fin (k+1)) (i : Fin (k+1)) := by
  classical
  exact D.filter fun v => G.Adj y v ∧ r v = i


theorem memRelay {v : V} {i : Fin (k+1)} :
    v ∈ relay G D y r i ↔ v ∈ D ∧ G.Adj y v ∧ r v = i := by
  classical
  exact mem_filter

open scoped Classical in
theorem charge (cl : Clean G D S r) (i : Fin (k+1))
    (best : ∀ g : V → Fin (k+1), Clean G D S g → (relay G D x r 0).card ≤ (relay G D x g 0).card)
    (sub : A ⊆ relay G D x r 0)
    (na : ∀ u ∈ A, ∀ v ∈ D, r v = i →
      Relation.ReflTransGen (Bi G D r 0 i) u v → ∀ t ∈ S, ¬ G.Adj t v) :
    let U := fun v => ∃ u ∈ A, Relation.ReflTransGen (Bi G D r 0 i) u v
    A.card ≤ ((relay G D x r i).filter U).card := by
  classical
  intro U
  have closed : Closed G D r 0 i U := by
    rintro a b ⟨u,m,h⟩ e
    exact ⟨u,m,h.tail e⟩
  let g := switch r 0 i U
  have good : Clean G D S g := by
    refine ⟨properSwitch G cl.1 closed,?_⟩
    intro t m v d e h
    unfold g switch at h
    split at h
    next a =>
      obtain ⟨u,b,l⟩ := a
      exact na u b v d ((Equiv.swap 0 i).injective (h.trans
        (Equiv.swap_apply_right 0 i).symm)) l t m e
    next => exact cl.2 t m v d e h
  have b := best g good
  let F := fun f : V → Fin (k+1) => relay G D x f 0
  have eq : (F g).filter (fun y => ¬ U y) = (F r).filter (fun y => ¬ U y) := by
    ext y
    by_cases h : U y <;> simp [F,memRelay,g,switch,h]
  have eq' : (F g).filter U = (relay G D x r i).filter U := by
    ext y
    by_cases h : U y
    · simp only [mem_filter,memRelay,g,F,switch,if_pos h]
      rw [show Equiv.swap 0 i (r y) = 0 ↔ r y = i from
        ⟨fun e => (Equiv.swap 0 i).injective (e.trans (Equiv.swap_apply_right 0 i).symm),
        fun e => e.symm ▸ Equiv.swap_apply_right 0 i⟩]
    · simp [h]
  have k := card_filter_add_card_filter_not (s := F g) U
  rw [eq,eq'] at k
  have z := card_filter_add_card_filter_not (s := F r) U
  have a : A ⊆ (F r).filter U := fun u m => mem_filter.mpr ⟨sub m,u,m,.refl⟩
  change (F r).card ≤ (F g).card at b
  have := card_le_card a
  apply le_trans this
  apply Nat.le_of_add_le_add_right (b := ((F r).filter (fun y => ¬ U y)).card)
  exact le_trans z.le (le_trans b k.ge)

theorem compensation [DecidableEq V] (cl : Clean G D S r) (i : Fin (k+1))
    (best : ∀ g : V → Fin (k+1), Clean G D S g → (relay G D x r 0).card ≤ (relay G D x g 0).card)
    (sub : A ⊆ relay G D x r 0)
    (na : ∀ u ∈ A, ∀ v ∈ D, r v = i →
      Relation.ReflTransGen (Bi G D r 0 i) u v → ∀ t ∈ S, ¬ G.Adj t v) :
    ∃ f : A → V, Function.Injective f ∧ ∀ u,
      f u ∈ relay G D x r i ∧ Relation.ReflTransGen (Bi G D r 0 i) u.val (f u) := by
  classical
  let R := Relation.ReflTransGen (Bi G D r 0 i)
  let B := fun u : A => (relay G D x r i).filter (R u.val)
  have hall (I : Finset A) : I.card ≤ (I.biUnion B).card := by
    let T := I.image Subtype.val
    have b : T ⊆ A := by
      intro u m
      obtain ⟨v,_,rfl⟩ := mem_image.mp m
      exact v.property
    have k := charge G cl i best (b.trans sub) (fun u m => na u (b m))
    have count : T.card = I.card := card_image_of_injective _ Subtype.val_injective
    rw [← count]
    apply le_trans k
    apply card_le_card
    intro v m
    obtain ⟨a,u,d,l⟩ := mem_filter.mp m
    obtain ⟨w,c,rfl⟩ := mem_image.mp d
    exact mem_biUnion.mpr ⟨w,c,mem_filter.mpr ⟨a,l⟩⟩
  obtain ⟨f,j,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  exact ⟨f,j,fun u => mem_filter.mp (h u)⟩
end KempeCompensation
