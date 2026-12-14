import DriftSection
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t j s : ℕ}

omit [Fintype V] in
theorem select (S : Finset V) (size : t ≤ S.card) :
    ∃ u : Fin t → V, Function.Injective u ∧ ∀ i, u i ∈ S := by
  obtain ⟨Z,Zsub,Zcard⟩ := exists_subset_card_eq size
  let bZ : Fin t ≃ Z := (Fintype.equivFinOfCardEq ((Fintype.card_coe Z).trans Zcard)).symm
  exact ⟨fun i => (bZ i).val,fun _ _ a => bZ.injective (Subtype.ext a),fun i => Zsub (bZ i).property⟩
#print axioms select

set_option maxHeartbeats 1500000 in
theorem finish (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (p : Fin c → V) (w : V) (pi : Function.Injective p)
    (sep : ∀ i, p i ≠ w) (path : ∀ i k, i.val+1=k.val → A (p k) (p i))
    (edge : A (p r) w) (U : Finset V) (good : U ⊆ inc A univ w \ univ.image p)
    (sz : t ≤ U.card) (room : l ≤ (inc A univ (p r) \ (U ∪ univ.image p)).card) :
    ContainsSubdigraph D (Relay.target r l t) := by
  obtain ⟨z,zi,mem⟩ := select _ room
  obtain ⟨u,ui,chosen⟩ := select _ sz
  have mx (i) := mem_sdiff.mp (mem i)
  have mu (v) := mem_sdiff.mp (good (chosen v))
  let F : Wide.Base c → V := Sum.elim p (fun _ => w)
  let G := Sum.elim z u
  have fi : Function.Injective F :=
    Thirteen.joinInj pi (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => sep _)
  have ii : Function.Injective G :=
    Thirteen.joinInj zi ui (fun i v eq => (mx i).2 (mem_union_left _ (eq.symm ▸ chosen v)))
  have dis (x v) : F x ≠ G v := by
    rcases x with i|i <;> rcases v with z'|v
    · exact fun eq => (mx z').2 (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,eq⟩))
    · exact fun eq => (mu v).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
    · intro eq
      have b : A (z z') (p r) := (mem_filter.mp (mx z').1).2
      change w=z z' at eq
      rw [← eq] at b;exact ori _ _ edge b
    intro eq
    have b : A (u v) w := (mem_filter.mp (mu v).1).2
    change w=u v at eq
    rw [← eq] at b;exact ori _ _ b b
  refine ⟨Sum.elim F G,Thirteen.joinInj fi ii dis,?_⟩
  rintro ((i|i)|(i|i)) ((k|k)|(k|k)) e <;> simp only [Relay.target,Wide.Link] at e
  · exact sub _ _ (path _ _ e)
  · subst i;exact sub _ _ edge
  · subst k;exact sub _ _ (mem_filter.mp (mx i).1).2
  exact sub _ _ (mem_filter.mp (mu i).1).2
#print axioms finish

theorem ready (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (p : Fin c → V) (w : V) (pi : Function.Injective p)
    (sep : ∀ i, p i ≠ w) (path : ∀ i k, i.val+1=k.val → A (p k) (p i))
    (edge : A (p r) w) (sz : t ≤ (inc A univ w \ univ.image p).card)
    (room : l+t ≤ (inc A univ (p r) \ univ.image p).card) :
    ContainsSubdigraph D (Relay.target r l t) := by
  obtain ⟨U,good,g⟩ := exists_subset_card_eq sz
  apply finish D A ori sub r p w pi sep path edge U good g.ge
  let I := inc A univ (p r)
  let B := univ.image p
  have s : I \ B ⊆ U ∪ (I \ (U ∪ B)) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    by_cases h : x ∈ U
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨a,fun e => (mem_union.mp e).elim h b⟩)
  have := (card_le_card s).trans (card_union_le _ _)
  change l+t ≤ (I \ B).card at room
  change l ≤ (I \ (U ∪ B)).card
  omega
#print axioms ready

set_option maxHeartbeats 1600000 in
theorem changeFork (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (K : Fin n) (len : c=r.val+1+a) (arm : 0<a)
    (idx : K.val=r.val+j) (fit : l+s ≤ a) (room : K.val+1+a+(l+s-1) ≤ n)
    (g : Fin n → V) (gi : Function.Injective g)
    (path : ∀ v w, v.val+1=w.val → A (g w) (g v))
    (stock : a+l ≤ (inc A univ (g K) \ Arm.prefixSet K g).card+s)
    (w : V) (sep : ∀ i, g i ≠ w) (edge : A (g K) w)
    (U : Finset V) (big : t ≤ U.card) (ok : U ⊆ inc A univ w)
    (early : ∀ x ∈ U, ∃ i, i.val < j ∧ g i=x) :
    ContainsSubdigraph D (Relay.target r l t) := by
  obtain ⟨h,hi,hr,b,_,pe,count⟩ := sectionOf A r K len arm idx fit room g gi path stock
  refine finish D A ori sub r (g ∘ h) w (gi.comp hi) (fun _ => sep _) pe
    (by simp only [Function.comp_apply,hr];exact edge) U ?_ big ?_
  · intro x hx
    obtain ⟨i,lt,rfl⟩ := early _ hx
    refine mem_sdiff.mpr ⟨ok hx,?_⟩
    intro bad
    obtain ⟨v,_,e⟩ := mem_image.mp bad
    have : (h v).val=i.val := congrArg Fin.val (gi e)
    have := b v;omega
  have ss : U ⊆ Arm.prefixSet K g := by
    intro x hx
    obtain ⟨i,lt,rfl⟩ := early _ hx
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩
  rw [Function.comp_apply,hr]
  exact count.trans (card_le_card (sdiff_subset_sdiff Subset.rfl (union_subset_union ss Subset.rfl)))
#print axioms changeFork
end BurrP1.Twin.Spine.Drift
