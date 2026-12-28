import FormalConjectures.ErdosProblems.«743»

/-!
# Common-leaf restoration and disjoint choices for tree packing

Rafael Jerônimo de Lima e Silva with OpenAI Codex, December 2026.

These are auxiliary theorems. The Walecki placements and the exhaustive
integer certificates for the three prescribed tripods are separate.

The first part concerns an edge partition after deleting a common leaf.
The endpoint capacity criterion uses Hall's theorem in Mathlib. It was
motivated by Claude's forbidden-vertex orientation criterion for Kotzig.
The selection lemma uses pairwise disjoint supports for lists with many
choices, after a joint choice on the remaining lists. A physical option
uses two distinct cycle labels and one complementary length-pair label,
in a disjoint union of the two types. This gives the bound seven for
three lists. The last theorem links realized placements to IsPacking.
-/

namespace E743.ER01

variable {I V : Type*}

def Partition (A : I → V → V → Prop) : Prop :=
  ∀ x y, x ≠ y → ∃! i, A i x y

def restore (A : I → V → V → Prop) (m : I → V) (i : I) :
    Option V → Option V → Prop
  | none, none => False
  | some x, none => m i = x
  | none, some y => m i = y
  | some x, some y => A i x y

theorem uniqueMarks (m : I → V) :
    (∀ x, ∃! i, m i = x) ↔ Function.Bijective m := by
  constructor
  · intro h
    constructor
    · intro i j hEq
      obtain ⟨k, _, hk⟩ := h (m j)
      exact (hk i hEq).trans (hk j rfl).symm
    · intro x
      exact (h x).exists
  · rintro ⟨hi, hs⟩ x
    obtain ⟨i, hx⟩ := hs x
    exact ⟨i, hx, fun j hj => hi (hj.trans hx.symm)⟩

theorem restore_iff (A : I → V → V → Prop) (m : I → V) :
    Partition (restore A m) ↔ Partition A ∧ Function.Bijective m := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      exact h (some x) (some y) (fun he => hxy (Option.some.inj he))
    · apply (uniqueMarks m).mp
      intro x
      exact h none (some x) (by simp)
  · rintro ⟨h, hm⟩ x y hxy
    have hu := (uniqueMarks m).mpr hm
    cases x with
    | none =>
      cases y with
      | none => exact (hxy rfl).elim
      | some v => exact hu v
    | some u =>
      cases y with
      | none => exact hu u
      | some v => exact h u v (fun he => hxy (congrArg some he))

theorem addLeaf_injective {W : Type*} (f : W → V) (hf : Function.Injective f) :
    Function.Injective (Option.map f) := by
  intro a b h
  cases a with
  | none => cases b <;> simp_all
  | some x =>
    cases b with
    | none => simp at h
    | some y =>
      have he : f x = f y := Option.some.inj h
      exact congrArg some (hf he)

open Finset

section Ends
variable [Fintype I] [DecidableEq V]

def Picks (ends : I → Finset V) (F : Finset V) : Prop :=
  ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ ends i ∧ f i ∉ F

-- Capacities for all induced sets. Parallel edges remain distinct indices.
theorem picks_iff (ends : I → Finset V) (F : Finset V) :
    Picks ends F ↔ ∀ S : Finset V,
      (univ.filter (fun i : I => ends i ⊆ S)).card ≤ (S \ F).card := by
  classical
  constructor
  · rintro ⟨f, hf, hm⟩ S
    rw [← Finset.card_image_of_injective _ hf]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp hi).2 (hm i).1, (hm i).2⟩
  · intro h
    let t := fun i => ends i \ F
    have hall : ∀ s : Finset I, s.card ≤ (s.biUnion t).card := by
      intro s
      let U := s.biUnion ends
      have sub : s ⊆ univ.filter (fun i : I => ends i ⊆ U) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
      have sub' : U \ F ⊆ s.biUnion t := by
        intro x hx
        obtain ⟨hU, hn⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hU
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr ⟨hix, hn⟩⟩
      exact (Finset.card_le_card sub).trans ((h U).trans (Finset.card_le_card sub'))
    obtain ⟨f, hf, hm⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
    exact ⟨f, hf, fun i => Finset.mem_sdiff.mp (hm i)⟩

theorem saturated [Fintype V] (f : I → V) (F : Finset V)
    (hi : Function.Injective f) (ho : ∀ i, f i ∉ F)
    (hc : Fintype.card I = ((univ : Finset V) \ F).card) :
    univ.image f = (univ : Finset V) \ F := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ho i⟩
  · rw [Finset.card_image_of_injective _ hi, Finset.card_univ]
    exact hc.ge

end Ends


-- An edge indexed by a pair (cycle, side) can use its outside end.
-- Handles two different arcs with the same two endpoints as well.
theorem cutPairs {C : Type*} [DecidableEq V] (F : Finset V)
    (ends : C × Bool → Finset V) (outer : C × Bool → V)
    (hinj : Function.Injective outer)
    (mem : ∀ i, outer i ∈ ends i) (fresh : ∀ i, outer i ∉ F) :
    Picks ends F :=
  ⟨outer, hinj, fun i => ⟨mem i, fresh i⟩⟩

theorem componentEquality (v e f : ℕ)
    (hconn : v ≤ e + 1) (hsat : e + f = v) :
    (e + 1 = v ∧ f = 1) ∨ (e = v ∧ f = 0) := by
  omega

theorem incidence (n missing centers leaves deg interior tips : ℕ)
    (hdeg : deg + 7 + centers = n + 2 * missing + leaves)
    (hcount : 2 * interior + tips = deg) (hcap : interior + tips + 4 ≤ n) :
    2 * (interior + tips) = deg + tips ∧
    deg % 2 = tips % 2 ∧ deg + tips + 8 ≤ 2 * n ∧
    2 * interior + tips + 7 + centers = n + 2 * missing + leaves := by
  omega

theorem evenApex (n s used rem mark : ℕ)
    (hcomp : used + rem + 1 = n) (hprof : used + mark = 2 * s)
    (hmark : mark ≤ 1) :
    rem + (1 - mark) = n - 2 * s := by
  omega

theorem oddCycle (n s used rem : ℕ)
    (hcomp : used + rem + 1 = n) (hprof : used = 2 * s) :
    rem = n - 1 - 2 * s := by
  omega

theorem cutLengths (n j : ℕ) (hj : j < n) :
    j + (n - 1 - j) = n - 1 ∧ j + (n - j) = n := by
  omega

theorem switchRoom (N b s delta : ℕ)
    (hN : 32 ≤ N) (hb : 100 * b ≤ N)
    (hs : s ≤ 2 * b + 1) (hd : delta ≤ 2 * s + 2 * b) :
    4 * delta + 3 * b + 8 < N - 1 := by
  omega

theorem bufferCount (t ell : ℕ) (h : 3 * ell ≤ t) :
    2 * ell + 2 * ell + 2 * ell + 2 * (t - 3 * ell) = 2 * t := by
  omega

theorem privateCount (d : ℕ) (hd : 0 < d) :
    3 * d + (d - 1) + 1 = 2 * (2 * d) := by
  omega

end E743.ER01

namespace E743.ER02

open Finset
variable {I R : Type*} [DecidableEq R]

def Valid (L : I → Set (Finset R)) (S : Finset I) (p : I → Finset R) : Prop :=
  (∀ i ∈ S, p i ∈ L i) ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (p i) (p j)

def Many (k : ℕ) (L : Set (Finset R)) : Prop :=
  ∃ u : Fin k → Finset R, (∀ j, u j ∈ L) ∧
    ∀ j l, j ≠ l → Disjoint (u j) (u l)

theorem avoid {k : ℕ} {L : Set (Finset R)} (h : Many k L)
    (B : Finset R) (hB : B.card < k) : ∃ v ∈ L, Disjoint v B := by
  obtain ⟨u, hu, hd⟩ := h
  by_contra hfail
  have hit : ∀ j, ∃ b : ↥B, b.val ∈ u j := by
    intro j
    by_contra hc
    apply hfail
    refine ⟨u j, hu j, Finset.disjoint_left.mpr ?_⟩
    intro r hr hBr
    exact hc ⟨⟨r, hBr⟩, hr⟩
  choose f hf using hit
  have hi : Function.Injective f := by
    intro j l he
    by_contra hn
    have hj := hf j
    rw [he] at hj
    exact Finset.disjoint_left.mp (hd j l hn) hj (hf l)
  have hle := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  exact (Nat.not_le_of_lt hB) hle

theorem cost (p : I → Finset R) (S : Finset I) (d : ℕ)
    (h : ∀ j ∈ S, (p j).card ≤ d) : (S.biUnion p).card ≤ S.card * d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    apply (Finset.card_union_le _ _).trans
    rw [Nat.add_comm (s.card * d)]
    exact Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem insertChoice {L : I → Set (Finset R)} {S : Finset I} {p : I → Finset R}
    {i : I} [DecidableEq I] (hp : Valid L S p) (hi : i ∉ S)
    {v : Finset R} (hv : v ∈ L i) (hd : Disjoint v (S.biUnion p)) :
    Valid L (insert i S) (Function.update p i v) := by
  have fresh : ∀ j ∈ S, Disjoint v (p j) := by
    intro j hj
    apply Finset.disjoint_left.mpr
    exact fun _ hr hs => (Finset.disjoint_left.mp hd) hr
      (Finset.mem_biUnion.mpr ⟨j, hj, hs⟩)
  have keep : ∀ j ∈ S, Function.update p i v j = p j := by
    intro j hj
    have hn : j ≠ i := by rintro rfl; exact hi hj
    exact Function.update_of_ne hn v p
  constructor
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · simpa using hv
    · rw [keep j h]; exact hp.1 j h
  · intro j hj l hl hn
    rcases Finset.mem_insert.mp hj with rfl | hj <;>
      rcases Finset.mem_insert.mp hl with he | hl
    · exact (hn he.symm).elim
    · rw [Function.update_self, keep l hl]; exact fresh l hl
    · subst l; rw [Function.update_self, keep j hj]; exact (fresh j hj).symm
    · rw [keep j hj, keep l hl]; exact hp.2 j hj l hl hn

theorem complete {L : I → Set (Finset R)} {W : Finset I} {p : I → Finset R}
    (hp : Valid L W p) (T : Finset I) (d k : ℕ)
    (hs : ∀ i ∈ T, ∀ v ∈ L i, v.card ≤ d)
    (hr : ∀ i ∈ T, i ∉ W → Many k (L i))
    (hsu : W ⊆ T) (hk : (T.card - 1) * d < k) :
    ∃ f, Valid L T f ∧ ∀ i ∈ W, f i = p i := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T ⊆ W
    · have eq := Finset.Subset.antisymm he hsu
      subst T
      exact ⟨p,hp,fun _ _ => rfl⟩
    obtain ⟨i, hi, hnot⟩ := Finset.not_subset.mp he
    have sub : W ⊆ T.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hnot hj, hsu hj⟩
    have le := Finset.card_le_card (Finset.erase_subset i T)
    obtain ⟨g,hg,heq⟩ := ih (T.erase i) (Finset.erase_ssubset hi)
      (fun j hj => hs j (Finset.mem_of_mem_erase hj))
      (fun j hj => hr j (Finset.mem_of_mem_erase hj)) sub
      (lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.sub_le_sub_right le 1)) hk)
    have bound := cost g (T.erase i) d fun j hj =>
      hs j (Finset.mem_of_mem_erase hj) _ (hg.1 j hj)
    rw [Finset.card_erase_of_mem hi] at bound
    obtain ⟨v,hv,hd⟩ := avoid (hr i hi hnot) _ (lt_of_le_of_lt bound hk)
    have h := insertChoice hg (Finset.notMem_erase i T) hv hd
    rw [Finset.insert_erase hi] at h
    refine ⟨_,h,?_⟩
    intro j hj
    have hn : j ≠ i := by rintro rfl; exact hnot hj
    rw [Function.update_of_ne hn]
    exact heq j hj

theorem seven {L : I → Set (Finset R)} {W : Finset I} {p : I → Finset R}
    (hp : Valid L W p) (T : Finset I) (ht : T.card ≤ 3)
    (hs : ∀ i ∈ T, ∀ v ∈ L i, v.card ≤ 3)
    (hr : ∀ i ∈ T, i ∉ W → Many 7 (L i))
    (hsu : W ⊆ T) : ∃ f, Valid L T f ∧ ∀ i ∈ W, f i = p i :=
  complete hp T 3 7 hs hr hsu (by omega)

theorem pieces (n i a b c : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (ht : a + b + c + 2*i = n) :
    a - 1 + b + c = n - 1 - 2*i ∧ a - 1 + b < n - 1 - 2*i ∧
    (a - 1) + 1 = a ∧ n - 1 - 2*i + 2*i = n - 1 := by omega

theorem payments (n d q : ℕ) (hd : d < q) (hq : q + 1 < n) :
    d + ((q-d) + (n-1-q)) = n-1 ∧ q + (n-1-q) = n-1 ∧
    0 < n-1-q ∧ q-d > 0 := by omega
/-- The two endpoint sums belonging to the same Walecki cycle,
    including wraparound, determine its index modulo m. -/
theorem cycleIndex (m r w c : ℕ) (hr : r < m)
    (h : w+c = 2*r ∨ w+c+1 = 2*r ∨
      w+c = 2*r+2*m ∨ w+c+1 = 2*r+2*m) :
    ((w+c+1)/2) % m = r := by
  have hcase : (w+c+1)/2 = r ∨ (w+c+1)/2 = r + m := by omega
  rcases hcase with e | e <;> rw [e]
  · exact Nat.mod_eq_of_lt hr
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- A strict affine inequality on the nonnegative orthant.
    Requiring a strict constant and nonnegative slopes suffices. -/
theorem affineBound (u v a b c d e f : ℤ) (h : u < v)
    (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) (x y z : ℕ) :
    u + a*x + b*y + c*z < v + d*x + e*y + f*z := by
  exact add_lt_add_of_lt_of_le
    (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le h
      (mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg _)))
      (mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg _)))
    (mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg _))
end E743.ER02

namespace E743.ER02
open SimpleGraph E743.ER01
variable {V : Type*} {N : ℕ} {S : Set ℕ}

/-- A single host relabeling transports both the pruned partition and the star.
    The hypothesis on adjacent images identifies what must be checked for
    each restored tree. The common leaf is the image of none. -/
theorem packingOfRestoration
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (e : Option V ≃ Fin N) (g : (k : S) → Fin k → Option V)
    (hg : ∀ k, Function.Injective (g k))
    (A : S → V → V → Prop) (m : S → V)
    (hp : E743.ER01.Partition A) (hm : Function.Bijective m)
    (hreal : ∀ k : S, ∀ x y, ((T k).map (g k)).Adj x y ↔ restore A m k x y) :
    Erdos743.IsPacking N S T ∧
    (∀ k : S, ∃! v : Fin N, ((T k).map (e ∘ g k)).Adj (e none) v) ∧
    (∀ x y : Fin N, x ≠ y → ∃! k : S, ((T k).map (e ∘ g k)).Adj x y) := by
  let f : (k : S) → Fin k → Fin N := fun k => e ∘ g k
  have inj : ∀ k, Function.Injective (f k) := fun k => e.injective.comp (hg k)
  have transport (k : S) (x y : Option V) :
      ((T k).map (f k)).Adj (e x) (e y) ↔ restore A m k x y := by
    rw [← hreal]
    change ((T k).map (⟨f k, inj k⟩ : Fin k ↪ Fin N)).Adj (e x) (e y) ↔
      ((T k).map (⟨g k, hg k⟩ : Fin k ↪ Option V)).Adj x y
    rw [SimpleGraph.map_adj, SimpleGraph.map_adj]
    simp only [Function.Embedding.coeFn_mk, f, Function.comp_apply, e.injective.eq_iff]
  have full : ∀ x y : Fin N, x ≠ y → ∃! k : S, ((T k).map (f k)).Adj x y := by
    intro x y hxy
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    have hne : u ≠ v := fun h => hxy (congrArg e h)
    obtain ⟨k,hk,hu⟩ := ((restore_iff A m).mpr ⟨hp,hm⟩) u v hne
    exact ⟨k,(transport k u v).mpr hk,fun l hl => hu l ((transport l u v).mp hl)⟩
  refine ⟨⟨f, inj, ?_⟩, ?_, full⟩
  · intro k l hlt
    rw [Set.disjoint_left]
    intro edge hk hl
    induction edge using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at hk hl
      have heq := (full x y hk.ne).unique hk hl
      exact (Nat.ne_of_lt hlt) (congrArg Subtype.val heq)
  · intro k
    refine ⟨e (some (m k)), (transport k none _).mpr rfl, ?_⟩
    intro v hv
    obtain ⟨w,rfl⟩ := e.surjective v
    have hw := (transport k none w).mp hv
    cases w with
    | none => exact False.elim hw
    | some z =>
      have he : m k = z := hw
      exact congrArg e (congrArg some he.symm)

end E743.ER02
