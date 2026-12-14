import MixedHall
namespace BurrP1.Twin.Thirteen
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {r s a b i j m : ℕ}

abbrev Base (r i s : ℕ) := Unit ⊕ ((Fin r ⊕ Fin i) ⊕ Fin s)
abbrev Tree (r s a b i j : ℕ) := Base r i s ⊕ (Fin b ⊕ (Fin a ⊕ Fin j))

/-- Incoming parents P have private out-leaves. Outgoing parents Q
    have private in-leaves. The last two parameters count direct leaves. -/
def Edge (p : Fin a → Fin r) (q : Fin b → Fin s) :
    Tree r s a b i j → Tree r s a b i j → Prop
  | .inl (.inr (.inl _)), .inl (.inl _) => True
  | .inl (.inl _), .inl (.inr (.inr _)) => True
  | .inr (.inl z), .inl (.inr (.inr l)) => q z = l
  | .inl (.inr (.inl (.inl l))), .inr (.inr (.inl z)) => p z = l
  | .inl (.inl _), .inr (.inr (.inr _)) => True
  | _, _ => False

def turn : Tree r s a b i j → Tree s r b a j i
  | .inl (.inl u) => .inl (.inl u)
  | .inl (.inr (.inl (.inl l))) => .inl (.inr (.inr l))
  | .inl (.inr (.inl (.inr l))) => .inr (.inr (.inr l))
  | .inl (.inr (.inr l)) => .inl (.inr (.inl (.inl l)))
  | .inr (.inl z) => .inr (.inr (.inl z))
  | .inr (.inr (.inl z)) => .inr (.inl z)
  | .inr (.inr (.inr z)) => .inl (.inr (.inl (.inr z)))

theorem twice (u : Tree r s a b i j) : turn (turn u) = u := by
  rcases u with (u|((l|l)|k))|(z|z|z) <;> rfl

theorem turned (p : Fin a → Fin r) (q : Fin b → Fin s) (u v : Tree r s a b i j)
    (h : Edge p q u v) : Edge q p (turn v) (turn u) := by
  rcases u with (u|((l|l)|k))|(z|z|z) <;> rcases v with (e|((t|t)|d))|(w|w|w) <;>
    simp only [Edge,turn] at * <;> trivial

omit [Fintype V] in
theorem joinInj {U W : Type} {f : U → V} {g : W → V}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (sep : ∀ u w, f u ≠ g w) : Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (hf h)
  · exact (sep x y h).elim
  · exact (sep y x h.symm).elim
  · exact congrArg Sum.inr (hg h)

variable [DecidableEq V] (A : V → V → Prop) [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u)
set_option maxHeartbeats 1600000 in
include ori in
theorem realize (p : Fin a → Fin r) (q : Fin b → Fin s) (hq : Function.Surjective q)
    (size : m+1 = r+i+s+j+a+b) (ok : Setup A (r+i) s b m) :
    ∃ f : Tree r s a b i j → V, Function.Injective f ∧
      ∀ u v, Edge p q u v → A (f u) (f v) := by
  obtain ⟨x,P,Q,ps,qs,xh,hi,lo,room⟩ := ok
  let u := Fintype.equivOfCardEq (show Fintype.card (Fin r ⊕ Fin i) = Fintype.card ↥P by simp [ps])
  let v := Fintype.equivOfCardEq (show Fintype.card (Fin s) = Fintype.card ↥Q by simp [qs])
  let U := fun l => (u l).val
  let W := fun l => (v l).val
  have ux (l) := hi _ (u l).property
  have xw (l) := lo _ (v l).property
  have onto (y) : y ∈ Q ↔ ∃ l, W l = y := by
    constructor
    · intro h
      obtain ⟨l,e⟩ := v.surjective ⟨y,h⟩
      exact ⟨l,congrArg Subtype.val e⟩
    rintro ⟨l,rfl⟩; exact (v l).property
  let C : Base r i s → V := Sum.elim (fun _ => x) (Sum.elim U W)
  have ci : Function.Injective C := by
    apply joinInj (fun _ _ _ => Subsingleton.elim _ _)
    · apply joinInj (fun _ _ h => u.injective (Subtype.ext h)) (fun _ _ h => v.injective (Subtype.ext h))
      intro l t e
      change U l = W t at e
      have a1 : A (U l) x := (ux l).1
      rw [e] at a1
      exact ori _ _ a1 (xw t)
    rintro _ (l|t) e
    · change x = U l at e
      have a1 : A (U l) x := (ux l).1
      rw [← e] at a1; exact ori _ _ a1 a1
    change x = W t at e
    have a1 : A x (W t) := xw t
    rw [← e] at a1; exact ori _ _ a1 a1
  let B₀ := insert x (P ∪ Q)
  have cm (z) : C z ∈ B₀ := by
    rcases z with e|l|t
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (u l).property)
    exact mem_insert_of_mem (mem_union_right _ (v t).property)
  obtain ⟨g,gi,gg⟩ := reserve A (x:=x) ps qs room W onto q hq
  let B := B₀ ∪ univ.image g
  have gm (z) : g z ∈ B := mem_union_right _ (mem_image_of_mem g (mem_univ z))
  have bound : B.card ≤ 1+(r+i)+s+b := by
    have t : B₀.card ≤ (P ∪ Q).card+1 := card_insert_le _ _
    have := card_union_le P Q
    have e : (univ.image g).card ≤ b := by simpa using (card_image_le (f:=g) (s:=univ))
    have : B.card ≤ B₀.card + (univ.image g).card := card_union_le _ _
    omega
  let w : Fin a ⊕ Fin j → V := Sum.elim (fun z => U (.inl (p z))) (fun _ => x)
  have inside (z) : w z ∈ B := by
    apply mem_union_left
    rcases z with z|z
    · exact mem_insert_of_mem (mem_union_left _ (u (.inl (p z))).property)
    exact mem_insert_self _ _
  have enough (z) : B.card + Fintype.card (Fin a ⊕ Fin j) ≤ (out A univ (w z)).card+1 := by
    have t : m < (out A univ (w z)).card := by
      rcases z with z|z
      · exact (ux (.inl (p z))).2
      exact xh
    simp only [Fintype.card_sum,Fintype.card_fin];omega
  obtain ⟨h,hj,hh⟩ := finish A ori B w inside enough
  refine ⟨Sum.elim C (Sum.elim g h),?_,?_⟩
  · apply joinInj ci (joinInj gi hj (fun z t e => (hh t).1 (e ▸ gm z)))
    rintro u (z|z) e
    · change C u = g z at e; exact (gg z).1 (e ▸ cm u)
    change C u = h z at e; exact (hh z).1 (e ▸ (show C u ∈ B from mem_union_left _ (cm u)))
  rintro ((c|((l|l)|k))|(z|z|z)) ((d|((t|t)|e))|(y|y|y)) edge <;>
    simp only [Edge] at edge
  all_goals first
    | exact (ux _).1
    | exact xw _
    | exact (hh (.inr _)).2
    | subst e; exact (gg _).2
    | subst l; exact (hh (.inl _)).2
#print axioms twice
#print axioms turned
#print axioms joinInj
#print axioms realize

omit [DecidableEq V] in
theorem radiusTwo (k : ℕ) (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (e : Fin k ≃ Tree r s a b i j)
    (p : Fin a → Fin r) (q : Fin b → Fin s)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (shape : ∀ u v, T.Adj u v → Edge p q (e u) (e v))
    (pr : 0 < r+i) (ps : 0 < s+j) :
    ContainsSubdigraph D T := by
  classical
  have sz : k = 1+(r+i+s)+(b+(a+j)) := by simpa [Tree,Base] using Fintype.card_congr e
  have ra : r ≤ a := by simpa using Fintype.card_le_of_surjective p hp
  have sb : s ≤ b := by simpa using Fintype.card_le_of_surjective q hq
  obtain ⟨E,ori',sub,eq⟩ := Density.pruneHost D
  have ch : ((2*(k-2)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(k-2)+2 = 2*k-2 by omega]
    exact chi
  rcases findSetup E.Adj ori' (a:=a) (b:=b) (r:=r) (s:=s) (m:=k-2) pr ps
      (by omega) (by omega) (by omega) (by omega) ch with h|h
  · obtain ⟨f,fi,fe⟩ := realize E.Adj ori' (j:=j) p q hq (by omega) h
    exact ⟨f ∘ e,fi.comp e.injective,fun u v arc => sub _ _ (fe _ _ (shape u v arc))⟩
  obtain ⟨f,fi,fe⟩ := realize (flip E.Adj) (fun x y => ori' y x) (j:=i) q p hp (by omega) h
  have ti : Function.Injective (turn (r:=r) (s:=s) (a:=a) (b:=b) (i:=i) (j:=j)) :=
    Function.LeftInverse.injective twice
  exact ⟨f ∘ turn ∘ e,fi.comp (ti.comp e.injective),fun u v arc =>
    sub _ _ (fe _ _ (turned p q _ _ (shape u v arc)))⟩
#print axioms radiusTwo
end BurrP1.Twin.Thirteen
