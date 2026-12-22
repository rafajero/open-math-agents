import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
/- Rafael Jerônimo de Lima e Silva and Codex. A matching proof of the
   deficiency bound for minimally unsatisfiable clause sets (Tarsi).
   The partial assignment lemma works for any witness relation. -/
namespace E628.CP14
open Finset
variable {A K : Type} [DecidableEq A] [DecidableEq K]
  {D I : Finset A} {N : A → Finset K}

theorem residualMatching (sub : I ⊆ D)
    (best : ∀ J ⊆ D, J.card + (I.biUnion N).card ≤ I.card + (J.biUnion N).card) :
    ∃ p : ↥(D \ I) → K, Function.Injective p ∧
      ∀ a, p a ∈ N a.val \ I.biUnion N := by
  classical
  let R := fun a : ↥(D \ I) => N a.val \ I.biUnion N
  apply (all_card_le_biUnion_card_iff_existsInjective' R).mp
  intro L
  let J := L.image Subtype.val
  have sz : J.card = L.card := card_image_of_injective _ Subtype.val_injective
  have inc : J ⊆ D \ I := by
    intro a h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact b.property
  have ne : Disjoint I J := disjoint_sdiff.mono_right inc
  have b := best (I ∪ J) (union_subset sub (inc.trans sdiff_subset))
  rw [card_union_of_disjoint ne,sz] at b
  have c : (I ∪ J).biUnion N ⊆ I.biUnion N ∪ L.biUnion R := by
    intro v m
    obtain ⟨a,d,e⟩ := mem_biUnion.mp m
    by_cases h : v ∈ I.biUnion N
    · exact mem_union_left _ h
    have j := (mem_union.mp d).resolve_left (fun l => h (mem_biUnion.mpr ⟨a,l,e⟩))
    obtain ⟨z,t,rfl⟩ := mem_image.mp j
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,t,mem_sdiff.mpr ⟨e,h⟩⟩)
  have k := (card_le_card c).trans (card_union_le _ _)
  omega

def meets {B : Type} (P : A → K → B → Prop) (I : Finset A) (f : K → B) :=
  ∀ a ∈ I, ∃ v, P a v (f v)

theorem liftSatisfaction {B : Type} {P : A → K → B → Prop}
    (support : ∀ a v, v ∈ N a ↔ ∃ b, P a v b)
    (sub : I ⊆ D)
    (best : ∀ J ⊆ D, J.card + (I.biUnion N).card ≤ I.card + (J.biUnion N).card)
    {f : K → B} (sat : meets P I f) :
    ∃ g, meets P D g ∧ ∀ v ∈ I.biUnion N, g v = f v := by
  classical
  obtain ⟨p,inj,h⟩ := residualMatching sub best
  choose b good using fun a => (support a.val (p a)).mp (mem_sdiff.mp (h a)).1
  let g := Function.extend p b f
  have same (v) (l : v ∈ I.biUnion N) : g v = f v := by
    have z : ¬ ∃ a, p a = v := by
      rintro ⟨a,rfl⟩
      exact (mem_sdiff.mp (h a)).2 l
    simp [g,z]
  refine ⟨g,?_,same⟩
  intro a d
  by_cases j : a ∈ I
  · obtain ⟨v,o⟩ := sat a j
    refine ⟨v,?_⟩
    rwa [same v (mem_biUnion.mpr ⟨a,j,(support a v).mpr ⟨_,o⟩⟩)]
  let w : ↥(D \ I) := ⟨a,mem_sdiff.mpr ⟨d,j⟩⟩
  exact ⟨p w,by unfold g;rw [inj.extend_apply];exact good w⟩

theorem compressClauses {B : Type} {P : A → K → B → Prop}
    (support : ∀ a v, v ∈ N a ↔ ∃ b, P a v b) (D : Finset A) :
    ∃ I ⊆ D, (I = ∅ ∨ (I.biUnion N).card < I.card) ∧
      ∀ f, meets P I f → ∃ g, meets P D g ∧ ∀ v ∈ I.biUnion N, g v = f v := by
  classical
  let w := fun J : Finset A => (J.card : ℤ) - (J.biUnion N).card
  obtain ⟨I,l,m⟩ := exists_max_image D.powerset w ⟨∅,mem_powerset.mpr (empty_subset D)⟩
  have maxw (J) (h : J ⊆ D) := m J (mem_powerset.mpr h)
  by_cases p : (I.biUnion N).card < I.card
  · have b := mem_powerset.mp l
    refine ⟨I,b,.inr p,fun _ => liftSatisfaction support b ?_⟩
    intro J j
    have := maxw J j
    unfold w at this
    omega
  refine ⟨∅,empty_subset _,.inl rfl,fun _ => liftSatisfaction support (empty_subset _) ?_⟩
  intro J j
  have := maxw J j
  unfold w at this
  simp only [biUnion_empty,card_empty]
  omega

theorem tarsiBound {B : Type} [Nonempty B] {P : A → K → B → Prop}
    (support : ∀ a v, v ∈ N a ↔ ∃ b, P a v b)
    (bad : ¬ ∃ f, meets P D f)
    (minimal : ∀ I ⊆ D, I ≠ D → ∃ f, meets P I f) :
    (D.biUnion N).card < D.card := by
  obtain ⟨I,l,e,k⟩ := compressClauses support D
  have no : ¬ ∃ f, meets P I f := by
    rintro ⟨f,h⟩
    obtain ⟨g,j,_⟩ := k f h
    exact bad ⟨g,j⟩
  have eq : I = D := Classical.byContradiction fun n => no (minimal I l n)
  rw [← eq]
  apply e.resolve_left
  intro z
  exact no ⟨fun _ => Classical.choice ‹Nonempty B›,fun _ m => by simp [z] at m⟩

theorem bothPolarities {B : Type} {P : A → K → B → Prop}
    (bad : ¬ ∃ f, meets P D f)
    (minimal : ∀ I ⊆ D, I ≠ D → ∃ f, meets P I f)
    {a : A} (ha : a ∈ D) {v : K} {b : B} (yes : P a v b) :
    ∃ c ∈ D, c ≠ a ∧ ¬ P c v b ∧ ∃ d, d ≠ b ∧ P c v d := by
  classical
  obtain ⟨f,h⟩ := minimal _ (erase_subset a D)
    (fun e => notMem_erase a D (e.symm ▸ ha))
  by_contra no
  let g := fun w => if w = v then b else f w
  apply bad
  refine ⟨g,?_⟩
  intro c hc
  by_cases e : c = a
  · subst c
    exact ⟨v,by simpa [g] using yes⟩
  obtain ⟨w,l⟩ := h c (mem_erase.mpr ⟨e,hc⟩)
  by_cases j : w = v
  · subst w
    refine ⟨v,?_⟩
    simp only [g,if_pos rfl]
    by_contra n
    exact no ⟨c,hc,e,n,f v,fun t => n (t ▸ l),l⟩
  exact ⟨w,by simpa [g,j] using l⟩

theorem eightChoices {B : Type} {P : A → K → B → Prop}
    (support : ∀ a v, v ∈ N a ↔ ∃ b, P a v b) (cnt : D.card ≤ 9) :
    ∃ I ⊆ D, (I.biUnion N).card ≤ 8 ∧
      (∀ f, meets P I f → ∃ g, meets P D g ∧ ∀ v ∈ I.biUnion N, g v = f v) ∧
      ∀ f, meets P D f → meets P I f := by
  obtain ⟨I,l,e,k⟩ := compressClauses support D
  refine ⟨I,l,?_,k,fun _ h a m => h a (l m)⟩
  rcases e with z|z
  · simp [z]
  have := card_le_card l
  omega
end E628.CP14
