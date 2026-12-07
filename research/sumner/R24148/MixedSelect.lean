import FiveMore
import SixMiddle
import SixBridge
open private fixed room survives from Families
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private highExists from SelectCore
open private tour from CopyHall
namespace Sumner.Repeated
variable {V P L : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
  [Fintype L] [DecidableEq L] {G : Digraph V} [DecidableRel G.Adj]
  {C : Digraph P} [DecidableRel C.Adj] {n : ℕ}
noncomputable section
theorem selectMixedSix (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=6) (t : G.IsTournament) (hs : semi G (n-5))
    (pin : P × Bool) (b : Bool) (x y : P) (xy : x≠y)
    (u : P) (c : Bool)
    (guard : (∃ q, (signed C c).Adj q u) ∨ (∀ v, n-4 ≤ (univ.filter ((signed G c).Adj v)).card))
    (forced : ∀ S, Obstruction key pin S →
      (S.card=4 ∧ (x,b)∈S.image key ∧ (y,b)∈S.image key) ∨
      (S.card≤3 ∧ (u,c)∈S.image key)) :
    ∃ f : Copy C G, score C G key f=0 := by
  classical
  let A := signed G b
  have ta : A.IsTournament := tour t b
  have sa : semi A (n-5) := by cases b <;> intro z <;> first | exact hs z | exact ⟨(hs z).2,(hs z).1⟩
  obtain ⟨v,hv⟩ := highExists (by omega) host t pin.2
  let link (i j : P) := (i=x ∧ j=y) ∨ (i=y ∧ j=x)
  obtain ⟨f,fi,root,safe⟩ := Sumner.Eight.rootedAvoidBudget 2 _ (Fintype.card_pos_iff.mpr ⟨x⟩)
    C rfl tree pin.1 G t.1 (n-5) (by omega) hs v link
    (by intro z h; rcases h with ⟨_,_⟩|⟨_,_⟩ <;> grind)
    (by intro i j; dsimp [link]; tauto)
    (by intro i j z a c; rcases a with ⟨_,_⟩|⟨_,_⟩ <;> rcases c with ⟨_,_⟩|⟨_,_⟩ <;> grind)
    (fun z => univ.filter (Block A z)) (fun z => (block_card ta z).trans (by decide))
    (by intro i j h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.elim Or.inr Or.inl⟩)
  refine ⟨⟨f,fi⟩,(zero_iff_hall _).mpr (fun S => ?_)⟩
  by_contra! bad
  obtain ⟨o,_⟩ := readObstruction G key _ fi order host (by omega) t hs pin (root ▸ hv) S bad
  rcases forced S o with large | ⟨small,memu⟩
  · obtain ⟨size,ix,iy⟩ := large
    apply safe y x (Or.inr ⟨rfl,rfl⟩)
    exact mem_filter.mpr ⟨mem_univ _,blockAtFour key ⟨f,fi⟩ (by omega) t hs b xy size bad ix iy⟩
  let A' := signed G c
  have ta' : A'.IsTournament := tour t c
  let K := used f
  let U := S.biUnion (choices G key f)
  have m : K.card+6=n := by change (univ.image f).card+6=n; rw [card_image_of_injective _ fi,card_univ]; omega
  have su : U.card≤2 := by change U.card<S.card at bad; omega
  obtain ⟨l,hl,el⟩ := mem_image.mp memu
  have ext (z) (hz : z∉K) (a : A'.Adj (f u) z) : z∈U :=
    mem_biUnion.mpr ⟨l,hl,by simpa [choices,free,el,K,A'] using And.intro hz a⟩
  have inside (w : P) : f w ∈ K := mem_image_of_mem _ (mem_univ _)
  have deg : n-5 ≤ (univ.filter (A'.Adj (f u))).card := by
    cases c <;> first | exact (hs _).1 | exact (hs _).2
  have eqn := sixNeighbors K U (f u) (inside u) (A'.Adj (f u)) (ta'.1 _) ext su (by omega)
  rcases guard with ⟨q,edge⟩ | hi
  · have back : A'.Adj (f q) (f u) := by cases c <;> exact f.map_adj' edge
    have ne : f q ≠ f u := by rintro eq; exact ta'.1 _ (eq ▸ back)
    have h : f q ∈ univ.filter (A'.Adj (f u)) :=
      eqn ▸ mem_union_left _ (mem_erase.mpr ⟨ne,inside q⟩)
    exact (ta'.2 _ _ ne).mp back (mem_filter.mp h).2
  · have lo := hi (f u)
    have ub := card_union_le (K.erase (f u)) U
    rw [card_erase_of_mem (inside u),←eqn] at ub
    change n-4 ≤ (univ.filter (A'.Adj (f u))).card at lo
    have pos := card_pos.mpr ⟨f u,inside u⟩
    omega
end
end Sumner.Repeated
