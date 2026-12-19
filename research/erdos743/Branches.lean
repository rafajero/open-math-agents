import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.List.Chain

/-!
# Rooted exchanges in edge partitions
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Theorems on physical pieces, valid also for rooted subtrees of arbitrary depth.
No claim that suitable pieces always exist.
-/
namespace E743.Branches

variable {V A B E I : Type}

def imageEdges (f : A → V) (G : A → A → Prop) : Set (Sym2 V) :=
  {e | ∃ u v, G u v ∧ s(f u, f v) = e}

def piece (x : V) (g : B → V) (H : B → B → Prop) (roots : B → Prop) :
    Set (Sym2 V) := imageEdges g H ∪ {e | ∃ b, roots b ∧ s(x,g b) = e}

/-- The core includes the attachment site. The second summand excludes it. -/
def graft (G : A → A → Prop) (r : A) (H : B → B → Prop) (roots : B → Prop) :
    A ⊕ B → A ⊕ B → Prop
  | .inl u, .inl v => G u v
  | .inr u, .inr v => H u v
  | .inl u, .inr v => u = r ∧ roots v
  | .inr u, .inl v => v = r ∧ roots u

theorem graftImage (f : A ↪ V) (g : B ↪ V) (G : A → A → Prop)
    (r : A) (H : B → B → Prop) (roots : B → Prop)
    (sep : ∀ a b, f a ≠ g b) :
    ∃ h : A ⊕ B ↪ V, (∀ a, h (.inl a) = f a) ∧ (∀ b, h (.inr b) = g b) ∧ imageEdges h (graft G r H roots) =
      imageEdges f G ∪ piece (f r) g H roots := by
  have inj : Function.Injective (Sum.elim (⇑f) (⇑g)) := by
    intro u v e
    cases u <;> cases v <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg _ (f.injective e)
    · exact (sep _ _ e).elim
    · exact (sep _ _ e.symm).elim
    · exact congrArg _ (g.injective e)
  refine ⟨⟨_,inj⟩,fun _ => rfl,fun _ => rfl, ?_⟩
  ext e
  constructor
  · rintro ⟨a,b,h,rfl⟩
    cases a with
    | inl u =>
      cases b with
      | inl v => exact Or.inl ⟨u,v,h,rfl⟩
      | inr v =>
        change u = r ∧ roots v at h
        exact Or.inr (Or.inr ⟨v,h.2,by rw [← h.1]; rfl⟩)
    | inr u =>
      cases b with
      | inr v => exact Or.inr (Or.inl ⟨u,v,h,rfl⟩)
      | inl v =>
        change v = r ∧ roots u at h
        exact Or.inr (Or.inr ⟨u,h.2,by rw [← h.1]; exact Sym2.eq_swap⟩)
  · rintro (⟨u,v,h,rfl⟩ | ⟨u,v,h,rfl⟩ | ⟨v,h,rfl⟩)
    · exact ⟨.inl u,.inl v,h,rfl⟩
    · exact ⟨.inr u,.inr v,h,rfl⟩
    · exact ⟨.inl r,.inr v,⟨rfl,h⟩,rfl⟩

theorem oneLeaf (f : A ↪ V) (G : A → A → Prop) (r : A) (z : V)
    (fresh : ∀ a, f a ≠ z) :
    ∃ h : A ⊕ Unit ↪ V, (∀ a, h (.inl a) = f a) ∧ h (.inr ()) = z ∧ imageEdges h (graft G r (fun _ _ => False)
      (fun _ => True)) = insert s(f r,z) (imageEdges f G) := by
  let g : Unit ↪ V := ⟨fun _ => z,fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨h,l,rgt,t⟩ := graftImage f g G r (fun _ _ => False) (fun _ => True) (fun a _ => fresh a)
  refine ⟨h,l,rgt (),t.trans ?_⟩
  ext e
  have eq : ∀ b, g b = z := fun _ => rfl
  simp [piece,imageEdges,eq,eq_comm]

/-- Partition into two distinguished rows, with all other edges fixed. -/
def partition (U X Y D : Set E) : Prop :=
  U = X ∪ Y ∪ D ∧ Disjoint X Y ∧ Disjoint (X ∪ Y) D

theorem repartition {U X Y P Q D : Set E} (h : partition U X Y D)
    (union : X ∪ Y = P ∪ Q) (dis : Disjoint P Q) : partition U P Q D :=
  ⟨by rw [← union,h.1],dis,by rw [← union]; exact h.2.2⟩

theorem swapPieces {U X Y P Q D : Set E} (h : partition U (X ∪ P) (Y ∪ Q) D)
    (x : Disjoint X P) (y : Disjoint Y Q) : partition U (X ∪ Q) (Y ∪ P) D := by
  apply repartition h
  · ext
    simp only [Set.mem_union]
    tauto
  · have a := h.2.1
    simp only [Set.disjoint_left,Set.mem_union] at a x y ⊢
    grind

theorem transfer {U X Y D : Set E} {e : E} (h : partition U X (insert e Y) D)
    (gone : e ∉ Y) : partition U (insert e X) Y D := by
  apply repartition h
  · ext
    simp only [Set.mem_insert_iff,Set.mem_union]
    tauto
  · have a := h.2.1
    simp only [Set.disjoint_left,Set.mem_insert_iff] at a ⊢
    grind

/-- An assignment of pieces to slots preserves unique coverage.
Compatibility within a receiving row is a separate obligation. -/
theorem cyclePieces (P : I → Set E) (σ : Equiv.Perm I) (e : E) :
    (∃! i, e ∈ P (σ i)) ↔ ∃! i, e ∈ P i := by
  constructor
  · rintro ⟨i,h,u⟩
    refine ⟨σ i,h,fun j g => ?_⟩
    simpa using congrArg σ (u (σ.symm j) (by simpa))
  · rintro ⟨j,h,u⟩
    exact ⟨σ.symm j,by simpa,fun i g => σ.eq_symm_apply.mpr (u _ g)⟩

/-- A cycle is cut at e, and e is used to extend the deficient row. -/
theorem cutClose {U X C D : Set E} {e : E} (hc : e ∈ C) (hx : e ∉ X) :
    partition U X C D ↔ partition U (insert e X) (C \ {e}) D := by
  have t : X ∪ C = insert e X ∪ (C \ {e}) := by
    ext
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
    grind
  have s : Disjoint X C ↔ Disjoint (insert e X) (C \ {e}) := by
    simp only [Set.disjoint_left,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
    grind
  exact ⟨fun h => repartition h t (s.mp h.2.1),fun h => repartition h t.symm (s.mpr h.2.1)⟩

theorem minimumStep {F : ℕ → ℕ → Prop} {i d j : ℕ}
    (minD : ∀ a k, F a k → 2 ≤ a)
    (minI : ∀ k, F 2 k → i ≤ k)
    (step : F d j) (bound : d ≤ 2) : d = 2 ∧ i ≤ j := by
  have e := le_antisymm bound (minD _ _ step)
  exact ⟨e,minI j (e ▸ step)⟩

def withLeaf (G : A → A → Prop) (r : A) :=
  graft G r (fun (_ _ : Unit) => False) (fun _ => True)

/-- With a specified edge of a cycle, the two decompositions correspond
with the same core and the same remaining rows. -/
theorem markedPath (G : A → A → Prop) (r : A) (U C D : Set (Sym2 V))
    (y b : V) (edge : s(y,b) ∈ C) :
    (∃ f : A ↪ V, f r = y ∧ (∀ a, f a ≠ b) ∧ partition U (imageEdges f G) C D) ↔
    (∃ h : A ⊕ Unit ↪ V, h (.inl r) = y ∧ h (.inr ()) = b ∧
      partition U (imageEdges h (withLeaf G r)) (C \ {s(y,b)}) D) := by
  have miss (f : A ↪ V) (fresh : ∀ a, f a ≠ b) : s(y,b) ∉ imageEdges f G := by
    rintro ⟨u,v,_,e⟩
    have m : b ∈ s(f u,f v) := e.symm ▸ (by simp : b ∈ s(y,b))
    simp [Sym2.mem_iff, ne_comm.mp (fresh u), ne_comm.mp (fresh v)] at m
  constructor
  · rintro ⟨f,a,t,h⟩
    obtain ⟨g,l,w,e⟩ := oneLeaf f G r b t
    refine ⟨g,(l r).trans a,w,?_⟩
    rw [withLeaf,e,a]
    exact (cutClose edge (miss f t)).mp h
  · rintro ⟨h,a,w,e⟩
    let f : A ↪ V := ⟨fun i => h (.inl i), fun _ _ t => Sum.inl.inj (h.injective t)⟩
    have t : ∀ i, f i ≠ b := by
      intro i hi
      have q := h.injective (show h (.inl i) = h (.inr ()) from hi.trans w.symm)
      cases q
    obtain ⟨g,l,v,s⟩ := oneLeaf f G r b t
    have q : g = h := by
      ext z
      cases z with
      | inl i => exact l i
      | inr i => exact v.trans w.symm
    change f r = y at a
    rw [q,a] at s
    refine ⟨f,a,t,(cutClose edge (miss f t)).mpr ?_⟩
    rw [← s]
    exact e

/-- The two original templates are recovered even when the new mark
is placed on a different row. -/
theorem reassign (f : A ↪ V) (g : B ↪ V) (G : A → A → Prop)
    (H : B → B → Prop) (r : A) (t : B) (z w : V)
    (U D : Set (Sym2 V)) (fz : ∀ a, f a ≠ z) (gw : ∀ b, g b ≠ w)
    (same : s(f r,z) = s(g t,w))
    (h : partition U (imageEdges f G) (insert s(g t,w) (imageEdges g H)) D) :
    ∃ k : A ⊕ Unit ↪ V, k (.inr ()) = z ∧
      partition U (imageEdges k (withLeaf G r)) (imageEdges g H) D := by
  obtain ⟨k,_,u,e⟩ := oneLeaf f G r z fz
  refine ⟨k,u,?_⟩
  rw [withLeaf,e,same]
  apply transfer h
  rintro ⟨i,j,_,q⟩
  have m : w ∈ s(g i,g j) := q.symm ▸ (by simp : w ∈ s(g t,w))
  simp [Sym2.mem_iff,ne_comm.mp (gw i),ne_comm.mp (gw j)] at m

/-- Two independent hubs. For h cross edges with t distinct neighbours,
u edges between neighbours, and k active hubs, the forest bound and
the internal degree requirement give the following capacity. -/
theorem hubCaps (j h k t u : ℕ) (rangeH : 1 ≤ k ∧ k ≤ 2)
    (atLeastTwo : 2 * k ≤ h) (forest : h + u + 1 ≤ t + k)
    (degree : 2 * t ≤ j - 1 + u) (size : 2 ≤ j) :
    2 * h + 3 ≤ j + 2 * k ∧ 5 ≤ j ∧ (j = 6 → h ≤ 2) ∧
    (j ≤ 8 → h ≤ 4) ∧ (j ≤ 8 → h = 4 → k = 2) := by
  omega

def Hub (j a b : ℕ) : Prop :=
  a ≠ 1 ∧ b ≠ 1 ∧ (a+b = 0 ∨
    2 * (a+b) + 3 ≤ j + 2 * ((if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)))

theorem nineImpossible (a b d e f g : ℕ) (h : Hub 6 a b) (i : Hub 7 d e)
    (j : Hub 8 f g) (x : a + d + f = 5) (y : b + e + g = 5) : False := by
  unfold Hub at *
  split_ifs at h i j <;> omega

/-- Pick a fresh ordered pair from two distinct positions translated
by the same parameter. Both projections must be permutations. -/
theorem freshPair [Fintype I] [DecidableEq I] (a b : Equiv.Perm I)
    (diff : ∀ i, a i ≠ b i) (used : Finset I)
    (room : 2 * used.card < Fintype.card I) :
    ∃ i, a i ∉ used ∧ b i ∉ used ∧ a i ≠ b i := by
  let bad := used.map a.symm.toEmbedding ∪ used.map b.symm.toEmbedding
  have h : bad.card < Fintype.card I := by
    apply lt_of_le_of_lt (Finset.card_union_le _ _)
    simp only [Finset.card_map]
    omega
  obtain ⟨i,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show bad.card < (Finset.univ : Finset I).card by simpa using h)
  refine ⟨i,?_,?_,diff i⟩
  · intro t
    exact hi.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨a i,t,a.symm_apply_apply i⟩)))
  · intro t
    exact hi.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨b i,t,b.symm_apply_apply i⟩)))

/-- The earlier hub label in the zigzag order is too far from zero
to collide with a vertex immediately after infinity in the donor. -/
theorem zigzagGap (m q r j : ℕ) (least : 3*q ≤ 2*m)
    (pos : r+q+1 = 2*m) (bound : j+2 ≤ m) : j+1 < r ∧ r < 2*m := by
  omega

end E743.Branches
