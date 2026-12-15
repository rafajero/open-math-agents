import BORegular
import BOEPlus
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c b m : ℕ}

set_option maxHeartbeats 1600000 in
include ori in
theorem restore (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (u : Fin 0 → Fin (c+1))
    (f : Tree c 2 0 b → V) (fi : Function.Injective f)
    (fe : ∀ x y, Edge a Fin.elim0 w x y → A (f x) (f y))
    (o : Fin c) (zero : o.val=0)
    (high : c+2+b ≤ (inc A univ (f (.inl (.inl o)))).card) :
    ∃ f : Tree (c+1) 2 0 b → V, Function.Injective f ∧
      ∀ x y, Edge (fun z => (a z).succ) u w x y → A (f x) (f y) := by
  let p := fun i : Fin c => f (.inl (.inl i))
  let g := fun z : Fin 2 => f (.inl (.inr (.inl z)))
  let l := fun i : Fin b => f (.inr i)
  have pi : Function.Injective p := fun _ _ e => Sum.inl.inj (Sum.inl.inj (fi e))
  have gi : Function.Injective g := fun _ _ e => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (fi e)))
  have path (i j : Fin c) (e : i.val+1=j.val) : A (p i) (p j) :=
    fe (.inl (.inl i)) (.inl (.inl j)) e
  have att (z) : A (g z) (p (a z)) ∧ g z ∉ univ.image p := by
    refine ⟨fe (.inl (.inr (.inl z))) (.inl (.inl (a z))) rfl,?_⟩
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact Sum.inl_ne_inr (Sum.inl.inj (fi e))
  have ok : Seats A (univ.image p) g w l := by
    refine ⟨fun _ _ e => Sum.inr.inj (fi e),fun i => ⟨?_,
      fe (.inl (.inr (.inl (w i)))) (.inr i) rfl⟩⟩
    intro h
    rcases mem_union.mp h with h|h
    all_goals
      obtain ⟨j,_,e⟩ := mem_image.mp h
      exact Sum.inl_ne_inr (fi e)
  let B := univ.image f
  have sz : B.card ≤ c+2+b := card_image_le.trans (by simp [Tree,Branch])
  have inside (i) : f i ∈ B := mem_image_of_mem _ (mem_univ _)
  have one := card_erase_add_one (inside (.inl (.inl o)))
  change c+2+b ≤ (inc A univ (p o)).card at high
  obtain ⟨v,hv,avoid⟩ := exists_mem_notMem_of_card_lt_card
    (show (B.erase (p o)).card < (inc A univ (p o)).card by unfold p at high ⊢;omega)
  have edge := (mem_filter.mp hv).2
  have fresh : v ∉ B := by
    intro h
    apply avoid
    exact mem_erase.mpr ⟨by intro e;rw [e] at edge;exact ori _ _ edge edge,h⟩
  exact fromParts A p pi a w u path g l v gi att ok o zero edge
    (by intro h;obtain ⟨j,_,e⟩ := mem_image.mp h;exact fresh (e ▸ inside (.inl (.inl j))))
    (fun j e => fresh (e ▸ inside (.inl (.inr (.inl j)))))
    (fun i e => fresh (e ▸ inside (.inr i)))
#print axioms restore

include ori in
theorem regularPlus (S : Finset V) (ne : S.Nonempty)
    (deg : ∀ x ∈ S, b+c-1 ≤ (inc A S x).card ∧ b+c-1 ≤ (out A S x).card)
    (high : ∀ x ∈ S, m < (inc A univ x).card) (sz : m+2=c+2+b+1)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (u : Fin 0 → Fin (c+1))
    (ai : Function.Injective a) (pos : ∀ z,0<(a z).val)
    (onto : Function.Surjective w) :
    ∃ f : Tree (c+1) 2 0 b → V, Function.Injective f ∧
      ∀ x y, Edge (fun z => (a z).succ) u w x y → A (f x) (f y) := by
  let R := fun x y : ↥S => A x.val y.val
  have inside (x : ↥S) (_ : x ∈ univ) :
      b+c-1 ≤ (inc R univ x).card ∧ b+c-1 ≤ (out R univ x).card := by
    obtain ⟨a,b⟩ := deg x.val x.property
    have left : inc A S x.val ⊆ (inc R univ x).image Subtype.val := by
      intro v hv
      obtain ⟨m,e⟩ := mem_filter.mp hv
      exact mem_image.mpr ⟨⟨v,m⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
    have right : out A S x.val ⊆ (out R univ x).image Subtype.val := by
      intro v hv
      obtain ⟨m,e⟩ := mem_filter.mp hv
      exact mem_image.mpr ⟨⟨v,m⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
    exact ⟨a.trans ((card_le_card left).trans card_image_le),
      b.trans ((card_le_card right).trans card_image_le)⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨f,fi,fe⟩ := regularPair R (fun x y => ori x.val y.val) univ
    ⟨⟨x,hx⟩,mem_univ _⟩ inside a w Fin.elim0 ai pos onto
  let o : Fin c := ⟨0,by have := (a 0).isLt;omega⟩
  have h := high _ (f (.inl (.inl o))).property
  refine restore A ori a w u (Subtype.val ∘ f) (Subtype.val_injective.comp fi) fe o rfl ?_
  dsimp only [Function.comp_apply]
  omega

#print axioms regularPlus
end BurrP1.Twin.Spine.Multi
