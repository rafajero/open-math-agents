import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tree packing via coherent cut repairs and Hall deficiency

Rafael Jerônimo de Lima e Silva (@rafajero) with OpenAI Codex.
Motivation: the residual H2 of @kumagi (open-math-agents #371723),
with complementary H1 by @Furanmai (#372263). We use Mathlib's finite Hall theorem.

Auxiliary results only. The statement of prefixPacking needs a coherent family
of local realizers and Hall. It does not provide such data for arbitrary trees.
The path identities alone do not assert the embedding of the remaining core.
The exchange and expansion tests apply to actual lists. A union of options is
legitimate in pooled because each independently prepared block makes only one
request. Choosing compatible physical preparations is a separate problem.
-/

/- Reconstruction after cuts. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
   Local models include the assignment of components to branches. -/
namespace CutReconstruction
open Finset
variable {I X : Type} {B M : I → Type} [DecidableEq X] [Finite (Σ i, B i)]

def Hall {D : Type} (L : D → Finset X) : Prop :=
  ∀ S : Finset D, S.card ≤ (S.biUnion L).card

def boxes (A : ∀ i, M i → B i → Finset X) (m : ∀ i, M i) (u : Σ i, B i) :=
  A u.1 (m u.1) u.2

/-- Each whole row must be described by one model. No projection to marginal lists. -/
theorem coherent_iff (A : ∀ i, M i → B i → Finset X)
    (legal : ∀ i, (B i → X) → Prop)
    (exactRows : ∀ i (r : B i → X), Function.Injective r →
      (legal i r ↔ ∃ m : M i, ∀ j, r j ∈ A i m j)) :
    (∃ m : ∀ i, M i, Hall (boxes A m)) ↔
    ∃ f : (Σ i, B i) → X, Function.Injective f ∧ ∀ i, legal i (fun j => f ⟨i,j⟩) := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hm
    refine ⟨f,hf,fun i => (exactRows i _ ?_).mpr ⟨m i,fun j => hmem ⟨i,j⟩⟩⟩
    intro a b h
    exact eq_of_heq (Sigma.mk.inj (hf h)).2
  · rintro ⟨f,hf,h⟩
    have ex (i : I) : ∃ m : M i, ∀ j, f ⟨i,j⟩ ∈ A i m j := by
      apply (exactRows i (fun j => f ⟨i,j⟩) ?_).mp (h i)
      intro a b hab
      exact eq_of_heq (Sigma.mk.inj (hf hab)).2
    choose m hm using ex
    exact ⟨m,(all_card_le_biUnion_card_iff_existsInjective' _).mpr
      ⟨f,hf,fun ⟨i,j⟩ => hm i j⟩⟩

theorem exhaust {D : Type} [Fintype D] (U : Finset X) (f : D → X)
    (hf : Function.Injective f) (ok : ∀ d, f d ∈ U) (size : Fintype.card D = U.card) :
    univ.image f = U := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨d,_,rfl⟩ := mem_image.mp hx
    exact ok d
  · rw [card_image_of_injective _ hf, card_univ, size]

omit [DecidableEq X] in
/-- Gluing rooted injections. A branch may have a single vertex. -/
theorem glue {J : Type} {V : J → Type} (c : X) (g : ∀ j, V j → X)
    (inj : ∀ j, Function.Injective (g j)) (away : ∀ j u, g j u ≠ c)
    (apart : ∀ i j, i ≠ j → ∀ u v, g i u ≠ g j v) :
    Function.Injective (fun a : Option (Σ j, V j) =>
      Option.elim a c (fun b => g b.1 b.2)) := by
  rintro (_|⟨i,u⟩) (_|⟨j,v⟩) h
  · rfl
  · exact ((away j v) h.symm).elim
  · exact ((away i u) h).elim
  · by_cases hij : i = j
    · subst j
      have eq : u = v := inj i h
      subst v
      rfl
    · exact (apart i j hij u v h).elim

def paid (R : Set (Sym2 X)) (c : X) {J : Type} (r : J → X) : Set (Sym2 X) :=
  {e | e ∈ R ∨ ∃ j, e = s(c, r j)}

omit [DecidableEq X] [Finite (Σ i, B i)] in
theorem separate (R : I → Set (Sym2 X)) (c : X)
    (old : ∀ i x, s(c,x) ∉ R i) (f : (Σ i, B i) → X) (inj : Function.Injective f)
    {i k : I} (ne : i ≠ k) (dis : Disjoint (R i) (R k)) :
    Disjoint (paid (R i) c fun j => f ⟨i,j⟩) (paid (R k) c fun j => f ⟨k,j⟩) := by
  rw [Set.disjoint_left]
  intro e ha hb
  rcases ha with ha|⟨j,rfl⟩
  · rcases hb with hb|⟨l,rfl⟩
    · exact Set.disjoint_left.mp dis ha hb
    · exact old _ _ ha
  · rcases hb with hb|⟨l,h⟩
    · exact old _ _ hb
    · exact ne (congrArg Sigma.fst (inj (Sym2.congr_right.mp h)))

/-- The conclusion of the residual H2, conditional on local realizers and Hall.
    The local condition involves only one row at a time. It includes rows with no requests. -/
theorem prefixPacking {n : ℕ} (T : (k : ℕ) → SimpleGraph (Fin k))
    (c : Fin (n + 1)) (J : Set.Icc 2 n → Type) [Finite (Σ i, J i)]
    (R : Set.Icc 2 n → Set (Sym2 (Fin (n + 1))))
    (L : (Σ i, J i) → Finset (Fin (n+1)))
    (old : ∀ i x, s(c,x) ∉ R i)
    (pair : ∀ i k : Set.Icc 2 n, i.val < k.val → Disjoint (R i) (R k))
    (keep : ∀ i, Disjoint (R i) (T (n+1)).edgeSet)
    (free : ∀ j x, x ∈ L j → s(c,x) ∉ (T (n+1)).edgeSet)
    (realize : ∀ i (r : J i → Fin (n+1)), Function.Injective r → (∀ j, r j ∈ L ⟨i,j⟩) →
      ∃ g : Fin i.val → Fin (n+1), Function.Injective g ∧
        ((T i.val).map g).edgeSet ⊆ paid (R i) c r)
    (h : Hall L) :
    ∃ f : (k : Set.Icc 2 n) → Fin k → Fin (n+1),
      (∀ k, Function.Injective (f k)) ∧
      (∀ k l : Set.Icc 2 n, k.val < l.val →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      ∀ k : Set.Icc 2 n, Disjoint ((T k).map (f k)).edgeSet (T (n+1)).edgeSet := by
  obtain ⟨a,ha,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp h
  have hi (i : Set.Icc 2 n) : Function.Injective (fun j : J i => a ⟨i,j⟩) :=
    fun _ _ hxy => eq_of_heq (Sigma.mk.inj (ha hxy)).2
  choose g hg cover using (fun i => realize i _ (hi i) (fun j => hm ⟨i,j⟩))
  refine ⟨g,hg,?_,?_⟩
  · intro i k hik
    exact (separate R c old a ha (fun he => (ne_of_lt hik) (congrArg Subtype.val he))
      (pair i k hik)).mono (cover i) (cover k)
  · intro i
    rw [Set.disjoint_left]
    intro e h1 h2
    rcases cover i h1 with h3|⟨j,rfl⟩
    · exact Set.disjoint_left.mp (keep i) h3 h2
    · exact free _ _ (hm ⟨i,j⟩) h2
end CutReconstruction

/- Bare pendant paths and lifting across a spanning star.
   Rafael Jerônimo de Lima e Silva with OpenAI Codex. -/
namespace CutPaths
variable {X : Type}

def links : List X → Set (Sym2 X)
  | [] => ∅
  | [_] => ∅
  | x :: y :: l => insert s(x,y) (links (y :: l))

theorem snoc (l : List X) (x y : X) :
    links (l ++ [x,y]) = insert s(x,y) (links (l ++ [x])) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp only [List.cons_append, List.nil_append, links, Set.insert_comm s(a,x) s(x,y)]
    | cons b l =>
      simp only [List.cons_append] at *
      rw [links, ih, links, Set.insert_comm]

theorem turn (l : List X) : links l.reverse = links l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        snoc, Sym2.eq_swap (a := b) (b := a), ← List.reverse_cons, ih, links]

/-- The two paths in the exchange share exactly the prescribed middle segment
    when vertices are distinct. The outside core is untouched. -/
theorem switch (a b t z c : X) (l : List X) (core : Set (Sym2 X)) :
    let p := b :: (l ++ [t])
    let R := core ∪ links p
    core ∪ links (a :: (p ++ [z])) = insert s(a,b) (insert s(t,z) R) ∧
    core ∪ links (a :: c :: p.reverse) = insert s(a,c) (insert s(c,t) R) ∧
    core ∪ links (a :: c :: p) = insert s(a,c) (insert s(c,b) R) ∧
    (a :: (p ++ [z])).length = (a :: c :: p.reverse).length := by
  dsimp only
  have h : links ((b :: (l ++ [t])) ++ [z]) = insert s(t,z) (links (b :: (l ++ [t]))) := by
    simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using snoc (b :: l) t z
  have h' : links (c :: (b :: (l ++ [t])).reverse) =
      insert s(c,t) (links (b :: (l ++ [t]))) := by
    conv => rhs; rw [← turn (b :: (l ++ [t]))]
    simp only [List.reverse_cons, List.reverse_append, List.reverse_nil,
      List.nil_append, List.cons_append, links]
  constructor
  · change core ∪ insert s(a,b) (links ((b :: (l ++ [t])) ++ [z])) = _
    rw [h, Set.union_insert, Set.union_insert]
  refine ⟨?_,?_,?_⟩
  · rw [links, h', Set.union_insert, Set.union_insert]
  · rw [links, links, Set.union_insert, Set.union_insert]
  · simp

/-- Track the occupied edges when a vertex is added as a leaf next to y.
    The penultimate star at w takes all new edges except wy. -/
def spokes (w : X) (S : Set X) : Set (Sym2 X) := (fun x => s(w,x)) '' S

theorem lift (w y : X) (S : Set X) (hy : y ∈ S) :
    insert s(w,y) (spokes w (S \ {y})) = spokes w S ∧
    s(w,y) ∉ spokes w (S \ {y}) := by
  constructor
  · ext e
    constructor
    · rintro (rfl|⟨x,hx,rfl⟩)
      · exact ⟨y,hy,rfl⟩
      · exact ⟨x,hx.1,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      by_cases h : x = y
      · subst x; exact Or.inl rfl
      · exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
  · rintro ⟨x,hx,h⟩
    exact hx.2 (Sym2.congr_right.mp h)

theorem lift_cut (w y c : X) (S : Set X) (hc : c ∉ S) :
    spokes w (insert c (S \ {y})) =
    insert s(w,c) (spokes w S \ {s(w,y)}) ∧ s(w,c) ∉ spokes w S := by
  constructor
  · ext e
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases hx with rfl|hx
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨x,hx.1,rfl⟩,fun h => hx.2 (Sym2.congr_right.mp h)⟩
    · rintro (rfl|⟨⟨x,hx,rfl⟩,h⟩)
      · exact ⟨c,Or.inl rfl,rfl⟩
      · exact ⟨x,Or.inr ⟨hx,fun he => h (Sym2.congr_right.mpr he)⟩,rfl⟩
  · rintro ⟨x,hx,h⟩
    exact hc ((Sym2.congr_right.mp h) ▸ hx)
end CutPaths

/- Rafael Jerônimo de Lima e Silva with OpenAI Codex.
   A row change must have been realized with the original edge partition. -/
namespace CutDefect
open Finset
variable {X I : Type} [DecidableEq X]

def hit (A P : Finset X) : ℤ := if A ⊆ P then 1 else 0

def load (t : Finset I) (L : I → Finset X) (P : Finset X) : ℤ :=
  (∑ i ∈ t, hit (L i) P) - P.card

def super (h : Finset X → ℤ) : Prop :=
  ∀ S T, h S + h T ≤ h (S ∩ T) + h (S ∪ T)

theorem hit_super (A : Finset X) : super (hit A) := by
  intro S T
  have hu : A ⊆ S → A ⊆ S ∪ T := fun h => h.trans subset_union_left
  have hv : A ⊆ T → A ⊆ S ∪ T := fun h => h.trans subset_union_right
  have hi : A ⊆ S → A ⊆ T → A ⊆ S ∩ T := fun h k => subset_inter h k
  unfold hit
  split_ifs <;> first | omega | grind

theorem load_super (t : Finset I) (L : I → Finset X) : super (load t L) := by
  intro S T
  have hs := Finset.sum_le_sum (s := t) (fun i _ => hit_super (L i) S T)
  rw [sum_add_distrib, sum_add_distrib] at hs
  have hc := card_union_add_card_inter S T
  unfold load
  omega

theorem hall_bound (t : Finset I) (L : I → Finset X) (d : ℕ) :
    (∀ P, load t L P ≤ d) ↔ ∀ s ⊆ t, s.card ≤ (s.biUnion L).card + d := by
  classical
  have count (P : Finset X) :
      (∑ i ∈ t, hit (L i) P) = ((t.filter (fun i => L i ⊆ P)).card : ℤ) := by
    have aux (v : Finset I) :
        (∑ i ∈ v, hit (L i) P) = ((v.filter (fun i => L i ⊆ P)).card : ℤ) := by
      induction v using Finset.induction_on with
      | empty => simp
      | @insert i v h ih =>
        rw [sum_insert h, ih, Finset.filter_insert]
        by_cases hp : L i ⊆ P
        · have no : i ∉ v.filter (fun j => L j ⊆ P) := fun he => h (mem_filter.mp he).1
          rw [if_pos hp, card_insert_of_notMem no, hit, if_pos hp]
          omega
        · rw [if_neg hp, hit, if_neg hp, zero_add]
    exact aux t
  constructor
  · intro h s hs
    specialize h (s.biUnion L)
    unfold load at h
    rw [count] at h
    have hin : s ⊆ t.filter (fun i => L i ⊆ s.biUnion L) := by
      intro i hi
      exact mem_filter.mpr ⟨hs hi, fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩⟩
    have := card_le_card hin
    omega
  · intro h P
    specialize h _ (filter_subset (fun i => L i ⊆ P) t)
    have hin : (t.filter (fun i => L i ⊆ P)).biUnion L ⊆ P := by
      intro x hx
      obtain ⟨i,hi,hix⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).2 hix
    have := card_le_card hin
    unfold load
    rw [count]
    omega

theorem exchange (h : Finset X → ℤ) (A B : Finset X) (d : ℤ)
    (hs : super h) (hu : ∀ P, h P ≤ d) (hm : ∃ M, h M = d) :
    (∀ P, h P - hit A P + hit B P < d) ↔
      ∀ P, h P = d → A ⊆ P ∧ ¬ B ⊆ P := by
  constructor
  · intro good P hp
    specialize good P
    unfold hit at good
    split_ifs at good <;> first | omega | exact ⟨by assumption, by assumption⟩
  · intro test P
    have hb := hu P
    by_cases hd : h P = d
    · obtain ⟨ha,hb'⟩ := test P hd
      simp [hit, ha, hb', hd]
    have hd' : h P < d := by omega
    by_cases ha : A ⊆ P
    · unfold hit
      rw [if_pos ha]
      split <;> omega
    by_cases hbp : B ⊆ P
    · obtain ⟨M,hM⟩ := hm
      have hn : h (P ∩ M) ≠ d := fun he =>
        ha ((test _ he).1.trans inter_subset_left)
      have hk : h (P ∪ M) ≠ d := fun he =>
        (test _ he).2 (hbp.trans subset_union_left)
      have hi := hu (P ∩ M)
      have hj := hu (P ∪ M)
      have ht := hs P M
      rw [hit, hit, if_neg ha, if_pos hbp]
      omega
    · simpa [hit,ha,hbp] using hd'

/-- Each physical block contributes only one demand. Its witness is a whole
    preparation of the block, including all non-cut edges. -/
theorem pooled [Finite I] {W : I → Type} (L : ∀ i, W i → Finset X)
    (R : I → Finset X) (hr : ∀ i x, x ∈ R i ↔ ∃ p : W i, x ∈ L i p) :
    (∀ s : Finset I, s.card ≤ (s.biUnion R).card) ↔
    ∃ p : ∀ i, W i, ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ L i (p i) := by
  rw [all_card_le_biUnion_card_iff_existsInjective' R]
  constructor
  · rintro ⟨f,hf,hm⟩
    have g (i : I) := (hr i (f i)).mp (hm i)
    choose p hp using g
    exact ⟨p,f,hf,hp⟩
  · rintro ⟨p,f,hf,hp⟩
    exact ⟨f,hf,fun i => (hr i (f i)).mpr ⟨p i,hp i⟩⟩

/-- A simultaneous expansion must break every old maximizing set.
    Different sets may be broken by different blocks. -/
theorem many (t : Finset I) (L R : I → Finset X) (d : ℤ)
    (inc : ∀ i ∈ t, L i ⊆ R i) (hu : ∀ P, load t L P ≤ d) :
    (∀ P, load t R P < d) ↔
    ∀ P, load t L P = d → ∃ i ∈ t, L i ⊆ P ∧ ¬ R i ⊆ P := by
  classical
  have mono (P : Finset X) (i : I) (hi : i ∈ t) : hit (R i) P ≤ hit (L i) P := by
    have z : R i ⊆ P → L i ⊆ P := fun h => (inc i hi).trans h
    unfold hit
    split_ifs <;> first | omega | grind
  constructor
  · intro good P he
    by_contra! bad
    have eq : load t R P = load t L P := by
      unfold load
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have z : R i ⊆ P ↔ L i ⊆ P := ⟨fun h => (inc i hi).trans h, bad i hi⟩
      simp only [hit,z]
    exact (ne_of_lt (good P)) (eq.trans he)
  · intro test P
    have hb := hu P
    by_cases hd : load t L P = d
    · obtain ⟨i,hi,hl,hr⟩ := test P hd
      have hs : hit (R i) P < hit (L i) P := by simp [hit,hr,hl]
      have hh := Finset.sum_le_sum (s := t.erase i)
        (fun j hj => mono P j (mem_of_mem_erase hj))
      unfold load at hd ⊢
      rw [← Finset.add_sum_erase _ _ hi] at hd ⊢
      omega
    · have hh := Finset.sum_le_sum (mono P)
      unfold load at *
      omega
end CutDefect
