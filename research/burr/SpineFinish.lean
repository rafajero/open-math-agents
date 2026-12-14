import SpineMatch
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c t d b k : ℕ}

abbrev Tree (c t d b : ℕ) := (Fin c ⊕ Branch t d) ⊕ Fin b

/-- Directed spine. Each active parent points to its attachment on the
    spine and to each of its own private leaves. Direct leaves point inward. -/
def Edge (a : Fin t → Fin c) (u : Fin d → Fin c) (w : Fin b → Fin t) :
    Tree c t d b → Tree c t d b → Prop
  | .inl (.inl i), .inl (.inl j) => i.val+1=j.val
  | .inl (.inr z), .inl (.inl i) => Sum.elim a u z = i
  | .inl (.inr (.inl v)), .inr y => w y = v
  | _,_ => False

theorem privateLeaves {F B : Finset V}
    (exp : Expand (Thirteen.flip A) (b+d+c-1) t F)
    (size : B.card ≤ c+t+d)
    (p : Fin t → V) (pi : Function.Injective p) (pf : ∀ v, p v ∈ F)
    (pb : ∀ v, p v ∈ B) (w : Fin b → Fin t) (onto : Function.Surjective w) :
    ∃ g : Fin b → V, Function.Injective g ∧ ∀ y, g y ∉ B ∧ A (p (w y)) (g y) := by
  let v := p ∘ w
  let L := fun y => out A univ (v y) \ B
  have cover : univ.image v = univ.image p := by
    ext z
    constructor
    · intro a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact mem_image_of_mem _ (mem_univ (w i))
    intro a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨y,rfl⟩ := onto i
    exact mem_image_of_mem v (mem_univ y)
  have hall (J : Finset (Fin b)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · let U := J.image v
      have sub : U ⊆ univ.image p := (image_mono v (subset_univ J)).trans cover.subset
      have ub : U ⊆ B := sub.trans (image_subset_iff.mpr (fun i _ => pb i))
      have uf : U ⊆ F := sub.trans (image_subset_iff.mpr (fun i _ => pf i))
      have sz : (univ.image p).card = t := by
        rw [card_image_of_injective _ pi,card_univ,Fintype.card_fin]
      obtain ⟨x,hx,big⟩ := exp U uf (ne.image v) ((card_le_card sub).trans sz.le)
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      change b+d+c-1 < (out A univ (v z) \ U).card at big
      have ext : out A univ (v z) \ U ⊆ (B \ U) ∪ J.biUnion L := by
        intro x h
        obtain ⟨y,n⟩ := mem_sdiff.mp h
        by_cases bl : x ∈ B
        · exact mem_union_left _ (mem_sdiff.mpr ⟨bl,n⟩)
        exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_sdiff.mpr ⟨y,bl⟩⟩)
      have e := (card_le_card ext).trans (card_union_le _ _)
      have a := card_sdiff_add_card_eq_card ub
      have count := Half.loadCount v J univ (subset_univ _)
      rw [cover,sz,card_univ,Fintype.card_fin] at count
      change J.card + t ≤ b + U.card at count
      omega
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  exact ⟨g,gi,fun y => ⟨(mem_sdiff.mp (gl y)).2,(mem_filter.mp (mem_sdiff.mp (gl y)).1).2⟩⟩

theorem build (F : Finset V) (a : Fin t → Fin c) (u : Fin d → Fin c)
    (w : Fin b → Fin t) (onto : Function.Surjective w)
    (exp : Expand (Thirteen.flip A) (b+d+c-1) t F) (ok : Chosen A F a u) :
    ∃ f : Tree c t d b → V, Function.Injective f ∧
      ∀ x y, Edge a u w x y → A (f x) (f y) := by
  obtain ⟨p,g,pi,gi,dis,path,att,active⟩ := ok
  let root := Sum.elim p g
  let B := univ.image root
  have inside (z) : root z ∈ B := mem_image_of_mem _ (mem_univ _)
  have sz : B.card ≤ c+t+d :=
    card_image_le.trans (by simp [Branch,Nat.add_assoc])
  let v := fun i => g (Sum.inl i)
  have vi : Function.Injective v := fun _ _ h => Sum.inl.inj (gi h)
  obtain ⟨z,zi,ze⟩ := privateLeaves A exp sz v vi active
    (fun i => inside (.inr (.inl i))) w onto
  refine ⟨Sum.elim root z,joinInj (joinInj pi gi dis) zi ?_,?_⟩
  · intro i j e; exact (ze j).1 (e ▸ inside i)
  rintro ((i|(i|i))|i) ((j|(j|j))|j) h <;> simp only [Edge] at h
  all_goals first
    | exact path _ _ h
    | subst j; exact att _
    | subst i; exact (ze _).2

include ori in
theorem oriented (a : Fin t → Fin c) (u : Fin d → Fin c) (w : Fin b → Fin t)
    (hc : 0 < c) (ht : 0 < t) (front : Front a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+d+b)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ f : Tree c t d b → V, Function.Injective f ∧
      ∀ x y, Edge a u w x y → A (f x) (f y) := by
  have tb : t ≤ b := by simpa using Fintype.card_le_of_surjective w onto
  have v := front ⟨c-1,by omega⟩
  simp only at v
  let m := c+t+d+b-2
  have sz : m+2=c+t+(b+d) := by unfold m;omega
  have ch : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rw [show 2*m+2=2*(c+t+d+b)-2 by omega];exact chi
  obtain ⟨Z,F,route,high,exp⟩ := plan A ori d hc ht (l:=b+d) (by omega) sz ch
  exact build A F a u w onto exp (matchRoute A ori F Z a u front (by omega) high route)

#print axioms privateLeaves
#print axioms build
#print axioms oriented
end BurrP1.Twin.Spine
