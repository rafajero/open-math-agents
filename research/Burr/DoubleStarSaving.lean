import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# A one-colour saving for oriented double stars

Rafael Jerônimo de Lima e Silva (@rafajero), with Codex.
Related problem https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs

In a finite set S with an asymmetric relation, colours refer to the underlying graph.
For F inside an oriented tree, assume one arc x → y of F meets every edge of F.
Exclude a pure out-star and a pure in-star by requiring a second tail and a
second head. Then χ(S) ≥ 2|F| − 3 suffices for a copy of F (hubEmbed).
Thus any proper double star qualifies, in any orientation. For any role h in F,
the set of vertices that cannot play h costs at most 2|F| − 4 colours (hubPrice).
The theorem provides no prescribed image for h.

Write m = |F| − 2. In a minimal obstruction the total degree is at least 2m.
With leaves entering the tail and leaving the head, use the two degree classes.
With just one of these extensions, take a maximal thin set in the high-indegree
part and share the last colour across the cut (oneSide, or its reverse).
For the antidirected case a closed-set count forces equal degrees. Two
successors of a vertex yield a strict enlargement in Hall's last test (opposed).
The assignment uses the same four leaf classes throughout.

Credits. Adapted from Falcury's TwoCentres, in particular the Hall and leaf
classification arguments (open-math-agents #304984, cd7857adc480bfc09ddf6f28ad8d70940c28aee8).
The preliminary colouring lemmas there build on @zxcipo753. See also @Air-crypto
and the statement by @LAPRAI. The thin-set proof is from our BurrMX01
(91256789a7e3e49674ad9d7fb886ec7223093770). This file uses Mathlib only.
-/

namespace DoubleStarSaving
open SimpleGraph Finset
open scoped Classical

def IsOrientedTree {W : Type} (T : Digraph W) : Prop :=
  (∀ a b, T.Adj a b → ¬ T.Adj b a) ∧ (SimpleGraph.fromRel T.Adj).IsTree

namespace TwoCentres
lemma coloring_on_of_degen {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (A : Finset V)
    (h : ∀ S : Finset V, S ⊆ A → S.Nonempty →
      ∃ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ d) :
    ∃ c : V → Fin (d + 1), ∀ u ∈ A, ∀ w ∈ A, G.Adj u w → c u ≠ c w := by
  have key : ∀ S : Finset V, S ⊆ A →
      ∃ c : V → Fin (d + 1), ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSA
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => ⟨0, Nat.succ_pos d⟩, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := h S hSA hne
      have hsub : S.erase v ⊆ A := (Finset.erase_subset v S).trans hSA
      obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hv) hsub
      have hex : ∃ k : Fin (d + 1), k ∉ (S.filter (fun w => G.Adj v w)).image c := by
        by_contra hk
        push Not at hk
        have h1 : (Finset.univ : Finset (Fin (d + 1))) ⊆ (S.filter (fun w => G.Adj v w)).image c :=
          fun k _ => hk k
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_image_le (s := S.filter (fun w => G.Adj v w)) (f := c)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        omega
      obtain ⟨k, hk⟩ := hex
      refine ⟨Function.update c v k, ?_⟩
      intro u hu w hw huw
      by_cases huv : u = v
      · subst huv
        have hwv : w ≠ u := (G.ne_of_adj huw).symm
        rw [Function.update_self, Function.update_of_ne hwv]
        intro hkc
        exact hk (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, hkc.symm⟩)
      · by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self, Function.update_of_ne huv]
          intro hkc
          exact hk (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huw.symm⟩, hkc⟩)
        · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw
  exact key A Finset.Subset.rfl

lemma coloring_on_of_outdeg_le {V : Type} [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (d : ℕ) (A : Finset V)
    (hout : ∀ v ∈ A, (A.filter (fun w => v ≠ w ∧ R v w)).card ≤ d) :
    ∃ c : V → Fin (2 * d + 1),
      ∀ u ∈ A, ∀ w ∈ A, (SimpleGraph.fromRel R).Adj u w → c u ≠ c w := by
  classical
  apply coloring_on_of_degen (SimpleGraph.fromRel R) (2 * d) A
  intro S hSA hS
  by_contra hall
  push Not at hall
  have hsplit : ∀ v, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      (S.filter (fun w => v ≠ w ∧ R v w)).card + (S.filter (fun w => w ≠ v ∧ R w v)).card := by
    intro v
    calc _ ≤ ((S.filter (fun w => v ≠ w ∧ R v w)) ∪ (S.filter (fun w => w ≠ v ∧ R w v))).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_filter, SimpleGraph.fromRel_adj] at hw
          simp only [Finset.mem_union, Finset.mem_filter]
          rcases hw with ⟨hwS, hne, hr | hr⟩
          · exact Or.inl ⟨hwS, hne, hr⟩
          · exact Or.inr ⟨hwS, Ne.symm hne, hr⟩
      _ ≤ _ := Finset.card_union_le _ _
  have hin : ∑ v ∈ S, (S.filter (fun w => w ≠ v ∧ R w v)).card =
      ∑ w ∈ S, (S.filter (fun v => w ≠ v ∧ R w v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_out : ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card ≤ S.card * d := by
    have hle : ∀ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card ≤ d := by
      intro v hv
      calc (S.filter (fun w => v ≠ w ∧ R v w)).card
          ≤ (A.filter (fun w => v ≠ w ∧ R v w)).card :=
            Finset.card_le_card (fun w hw =>
              Finset.mem_filter.mpr ⟨hSA (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
        _ ≤ d := hout v (hSA hv)
    simpa [smul_eq_mul] using
      Finset.sum_le_card_nsmul S (fun v => (S.filter (fun w => v ≠ w ∧ R v w)).card) d hle
  have hsum_le : ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      2 * (S.card * d) := by
    calc _ ≤ ∑ v ∈ S, ((S.filter (fun w => v ≠ w ∧ R v w)).card +
            (S.filter (fun w => w ≠ v ∧ R w v)).card) := Finset.sum_le_sum (fun v _ => hsplit v)
      _ = _ := Finset.sum_add_distrib
      _ ≤ S.card * d + S.card * d := by rw [hin]; exact add_le_add hsum_out hsum_out
      _ = 2 * (S.card * d) := by ring
  have hsum_ge : S.card * (2 * d + 1) ≤
      ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card := by
    simpa [smul_eq_mul] using
      Finset.card_nsmul_le_sum S
        (fun v => (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card)
        (2 * d + 1) (fun v hv => hall v hv)
  have hpos := hS.card_pos
  nlinarith

lemma tier {L V : Type} [DecidableEq V] (F : L → Finset V)
    (O A S : Finset L) (_ao : A ⊆ O) (so : S ⊆ O) (ne : S.Nonempty)
    (first : ∀ i ∈ A, A.card ≤ (F i).card)
    (second : ∀ i ∈ O, i ∉ A → O.card ≤ (F i).card) :
    S.card ≤ (S.biUnion F).card := by
  classical
  have sub (i : L) (hi : i ∈ S) : (F i).card ≤ (S.biUnion F).card :=
    card_le_card (fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩)
  by_cases sa : S ⊆ A
  · obtain ⟨i,hi⟩ := ne
    exact (card_le_card sa).trans ((first i (sa hi)).trans (sub i hi))
  obtain ⟨i,hi,na⟩ := not_subset.mp sa
  exact (card_le_card so).trans ((second i (so hi) na).trans (sub i hi))

lemma large {L V : Type} [Fintype L] [DecidableEq V] (F : L → Finset V)
    {S : Finset L} {i : L} (hi : i ∈ S) (h : Fintype.card L ≤ (F i).card) :
    S.card ≤ (S.biUnion F).card :=
  (card_le_univ _).trans (h.trans (card_le_card fun _ h' => mem_biUnion.mpr ⟨i,hi,h'⟩))

end TwoCentres

section Colours
variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
def Paint (A : V → V → Prop) (B : Finset V) (p : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ B, f x < p) ∧ ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y

theorem splitColors {a b : ℕ} (h : Paint A C a) (j : Paint A (S \ C) b) :
    Paint A S (a+b) := by
  obtain ⟨f,u,p⟩ := h
  obtain ⟨g,v,q⟩ := j
  refine ⟨fun x => if x ∈ C then f x else a+g x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    next h => exact (u x h).trans_le (Nat.le_add_right _ _)
    next h => exact Nat.add_lt_add_left (v x (mem_sdiff.mpr ⟨hx,h⟩)) _
  intro x hx y hy e
  dsimp only
  split_ifs with i l l
  · exact p _ i _ l e
  · have := u _ i
    omega
  · have := u _ l
    omega
  · exact fun z => q _ (mem_sdiff.mpr ⟨hx,i⟩) _ (mem_sdiff.mpr ⟨hy,l⟩) e
      (Nat.add_left_cancel z)

theorem addColor {v : V} {f : V → ℕ} {a t : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x)
    (small : ∀ x ∈ C, f x < t)
    (good : ∀ x ∈ C, ∀ y ∈ C, A x y → f x ≠ f y)
    (ha : a < t)
    (miss : ∀ y ∈ C, A v y ∨ A y v → f y ≠ a) :
    Paint A (insert v C) t := by
  refine ⟨fun x => if x = v then a else f x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    · exact ha
    next ne => exact small _ ((mem_insert.mp hx).resolve_left ne)
  intro x hx y hy e
  dsimp only
  split_ifs with i j j
  · subst x y
    exact (ori _ _ e e).elim
  · subst x
    exact (miss _ ((mem_insert.mp hy).resolve_left j) (.inl e)).symm
  · subst y
    exact miss _ ((mem_insert.mp hx).resolve_left i) (.inr e)
  exact good _ ((mem_insert.mp hx).resolve_left i) _ ((mem_insert.mp hy).resolve_left j) e

theorem palette {v : V} {P : V → Prop} [DecidablePred P] {n : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (col : Paint A C n)
    (blocked : ¬ Paint A (insert v C) n)
    (cover : ∀ y ∈ C, A v y ∨ A y v → P y) :
    n ≤ (C.filter P).card := by
  obtain ⟨f,b,d⟩ := col
  have h : range n ⊆ (C.filter P).image f := by
    intro a ha
    by_contra h
    exact blocked (addColor ori b d (mem_range.mp ha) fun y hy e eq =>
      h (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,cover y hy e⟩,eq⟩))
  simpa only [card_range] using (card_le_card h).trans card_image_le

def Asym (A : V → V → Prop) := ∀ x y, A x y → ¬ A y x

theorem Asym.ne (o : Asym A) {x y : V} (e : A x y) : x ≠ y := by
  rintro rfl
  exact o _ _ e e

theorem Paint.mono {a b : ℕ} (h : Paint A S a) (sub : C ⊆ S) (le : a ≤ b) :
    Paint A C b := by
  obtain ⟨f,d,c⟩ := h
  exact ⟨f,fun x hx => (d x (sub hx)).trans_le le,fun x hx y hy => c x (sub hx) y (sub hy)⟩

theorem Paint.rev {a : ℕ} (h : Paint A S a) : Paint (flip A) S a := by
  obtain ⟨f,d,c⟩ := h
  exact ⟨f,d,fun x hx y hy e => (c y hy x hx e).symm⟩

theorem clear {n : ℕ} : Paint A ∅ n := by
  exact ⟨fun _ => 0, by simp, by simp⟩

def Thin (A : V → V → Prop) (t : ℕ) (B : Finset V) :=
  ∀ U ⊆ B, U.Nonempty → ∃ x ∈ U, (U.filter (A x)).card < t

/-- Strict out-degeneracy alone would not suffice. We also bound the total outdegree. -/
theorem thinColors {t : ℕ} (o : Asym A) (thin : Thin A t K)
    (low : ∀ x ∈ K, (K.filter (A x)).card ≤ t) : Paint A K (2*t) := by
  by_cases ne : K.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp ne]; exact clear
  obtain ⟨_,_,dd⟩ := thin K Subset.rfl ne
  have pos : 0 < t := Nat.zero_lt_of_lt dd
  obtain ⟨c,hc⟩ := TwoCentres.coloring_on_of_degen (fromRel A) (2*t-1) K (by
    intro U sub non
    have out : (∑ x ∈ U, (U.filter (A x)).card) < ∑ _ ∈ U, t :=
      sum_lt_sum (fun x hx =>
        (card_le_card (filter_subset_filter _ sub)).trans (low x (sub hx))) (thin U sub non)
    have eq : (∑ x ∈ U, (U.filter fun y => A y x).card) = ∑ x ∈ U, (U.filter (A x)).card := by
      simp only [card_filter]
      exact sum_comm
    by_contra fail
    push Not at fail
    have cnt : (∑ _ ∈ U, 2*t) ≤
        ∑ x ∈ U, ((U.filter (A x)).card + (U.filter fun y => A y x).card) := by
      apply sum_le_sum
      intro x hx
      have e : U.filter ((fromRel A).Adj x) ⊆ U.filter (A x) ∪ U.filter fun y => A y x := by
        intro y hy
        obtain ⟨m,h⟩ := mem_filter.mp hy
        rcases ((fromRel_adj _ _ _).mp h).2 with a|a
        · exact mem_union_left _ (mem_filter.mpr ⟨m,a⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨m,a⟩)
      have f : 2*t-1 < (U.filter ((fromRel A).Adj x)).card := fail x hx
      exact le_trans (by omega) ((card_le_card e).trans (card_union_le _ _))
    rw [sum_add_distrib,eq] at cnt
    simp only [sum_const, smul_eq_mul] at cnt out
    rw [← Nat.mul_assoc, Nat.mul_comm U.card 2, Nat.mul_assoc] at cnt
    omega)
  refine ⟨fun x => c x, fun x _ => ?_, fun x hx y hy e he =>
    hc x hx y hy ((fromRel_adj _ _ _).mpr ⟨o.ne e,.inl e⟩) (Fin.ext he)⟩
  have := (c x).isLt
  dsimp
  omega

/-- A maximal thin subset blocks all low-outdegree vertices still sending an arc
to the complement. Every surviving low vertex sends exactly t arcs to the deleted set. -/
theorem screen (o : Asym A) (S : Finset V) (t : ℕ) :
    ∃ C ⊆ S, Paint A C (2*t) ∧ ∀ x ∈ S \ C,
      (S.filter (A x)).card ≤ t →
      S.filter (A x) ⊆ C ∧ (C.filter (A x)).card = t := by
  let L := S.filter fun x => (S.filter (A x)).card ≤ t
  let B := L.powerset.filter (Thin A t)
  have hb : ∅ ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
    intro U h ne
    obtain ⟨x,hx⟩ := ne
    exact (notMem_empty x (h hx)).elim⟩
  obtain ⟨C,hC,best⟩ := exists_max_image B Finset.card ⟨_,hb⟩
  obtain ⟨sub,thin⟩ := mem_filter.mp hC
  have cl := mem_powerset.mp sub
  have cs := cl.trans (filter_subset _ _ : L ⊆ S)
  refine ⟨C,cs,thinColors o thin (fun x hx =>
    (card_le_card (filter_subset_filter _ cs)).trans (mem_filter.mp (cl hx)).2),?_⟩
  intro x hx lo
  obtain ⟨xs,xc⟩ := mem_sdiff.mp hx
  have bad : ¬ Thin A t (insert x C) := by
    intro good
    have a := best (insert x C) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (mem_filter.mpr ⟨xs,lo⟩ : x ∈ L) cl),good⟩)
    rw [card_insert_of_notMem xc] at a
    omega
  unfold Thin at bad
  push Not at bad
  obtain ⟨U,u,un,deg⟩ := bad
  have xu : x ∈ U := by
    by_contra no
    obtain ⟨z,hz,dz⟩ := thin U (fun y hy => (mem_insert.mp (u hy)).resolve_left
      (fun e => no (e ▸ hy))) un
    exact (deg z hz).not_gt dz
  have su : U.filter (A x) ⊆ C.filter (A x) := by
    intro y hy
    obtain ⟨yu,a⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_insert.mp (u yu)).resolve_left (o.ne a).symm,a⟩
  have d := (deg x xu).trans (card_le_card su)
  have sub' := filter_subset_filter (A x) cs
  have eq := eq_of_subset_of_card_le sub' (lo.trans d)
  exact ⟨eq ▸ (filter_subset (A x) C),le_antisymm ((card_le_card sub').trans lo) d⟩

theorem below (o : Asym A) (S : Finset V) (s : ℕ) :
    Paint A (S.filter fun x => (S.filter (A x)).card < s) (2*s-1) := by
  cases s with
  | zero => simp only [Nat.not_lt_zero, filter_false]; exact clear
  | succ s =>
    let L := S.filter fun x => (S.filter (A x)).card < s+1
    obtain ⟨f,h⟩ := TwoCentres.coloring_on_of_outdeg_le A s L (by
      intro x hx
      refine le_trans (card_le_card ?_) (Nat.le_of_lt_succ (mem_filter.mp hx).2)
      intro y hy
      obtain ⟨a,_,e⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_filter.mp a).1,e⟩)
    refine ⟨fun x => f x, fun x _ => ?_,fun x hx y hy e he =>
      h x hx y hy ((fromRel_adj _ _ _).mpr ⟨o.ne e,.inl e⟩) (Fin.ext he)⟩
    dsimp
    have := (f x).isLt
    omega

end Colours

variable {V : Type} {k : ℕ} {A : V → V → Prop} {T : Digraph (Fin k)}
  {S K W U X Y Z : Finset V} {I J L C M : Finset (Fin k)}
  {p h q j : Fin k} {g w : Fin k → V} {x y : V}
variable {m n : ℕ} {P B D : Finset V} {f : Fin k → V}
variable {a b c d : ℕ}

variable {Q R F : Finset (Fin k)} {i r : Fin k} {z : V}

def Fits (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (S : Finset V) (f : Fin k → V) : Prop :=
  Set.MapsTo f J S ∧ Set.InjOn f J ∧
    ∀ i ∈ J, ∀ j ∈ J, T.Adj i j → A (f i) (f j)

noncomputable def centers (A : V → V → Prop) (T : Digraph (Fin k)) (S : Finset V)
    (I : Finset (Fin k)) (v : Fin k) :=
  S.filter fun y => ∃ f, Fits A T I S f ∧ f v = y

theorem stripStock (b : Fits A T I (S \ K) g) : Fits A T I S g :=
  ⟨fun _ m => (mem_sdiff.mp (b.1 m)).1,b.2⟩

-- Local palettes, with one class shared across the degree cut.
noncomputable def deg (A : V → V → Prop) (W : Finset V) (x : V) :=
  (W.filter (A x)).card

def Close (A : V → V → Prop) (W : Finset V) (n : ℕ) :=
  ¬ Paint A W n ∧ ∀ x ∈ W, n ≤ deg A W x + deg (flip A) W x

theorem kernelAt (o : Asym A) (big : ¬ Paint A S n) :
    ∃ W ⊆ S, Close A W n := by
  obtain ⟨U,hu,mini⟩ := exists_min_image (S.powerset.filter fun Z => ¬Paint A Z (n))
    Finset.card ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,big⟩⟩
  obtain ⟨s,hard⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp s
  let out := fun x => (U.filter (A x)).card
  let inn := fun x => (U.filter (flip A x)).card
  have deg (x) (hx : x ∈ U) : n ≤ out x + inn x := by
    have p : Paint A (U.erase x) (n) := by
      by_contra bad
      have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩)
      exact (not_lt.mpr this) (card_lt_card (erase_ssubset hx))
    have t : ¬Paint A (insert x (U.erase x)) (n) := by rwa [insert_erase hx]
    have q := palette (P := fun y => A x y ∨ A y x) o p t (fun _ _ => id)
    apply q.trans
    apply le_trans _ (card_union_le (U.filter (A x)) (U.filter (flip A x)))
    apply card_le_card
    intro y hy
    obtain ⟨m,a|a⟩ := mem_filter.mp hy
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_erase.mp m).2,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_erase.mp m).2,a⟩)
  exact ⟨U,sub,hard,deg⟩

theorem Close.dual (h : Close A W n) : Close (flip A) W n :=
  ⟨fun p => h.1 p.rev,fun x hx => (h.2 x hx).trans_eq (Nat.add_comm _ _)⟩

theorem oneSide (o : Asym A) (h : Close A W (2*m)) (s : a+b=m) (lt : d < b) :
    ∃ x ∈ W, ∃ y ∈ W, A x y ∧
    ((m ≤ deg (flip A) W x ∧ m ≤ deg (flip A) W y ∧ a+1 ≤ deg A W x) ∨
      (m+1 ≤ deg A W x ∧ b ≤ deg (flip A) W x ∧ d+1 ≤ deg (flip A) W y)) := by
  by_contra no
  let B := W.filter fun x => deg (flip A) W x < b
  let L := W.filter fun x => m ≤ deg (flip A) W x
  have bc : Paint A B (2*b-1) := (below (A := flip A) (fun x y => o y x) W b).rev
  have ls : L ⊆ W := filter_subset _ _
  obtain ⟨D,ds,dc,lock⟩ := screen o L a
  have cap (x) (xl : x ∈ L) (free : x ∉ D) (pos : 0 < a) :
      W.filter (A x) ⊆ D := by
    have e : (L.filter (A x)).card ≤ a := by
      by_contra! bad
      obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_lt_of_lt bad)
      obtain ⟨yl,xy⟩ := mem_filter.mp hy
      exact no ⟨x,ls xl,y,ls yl,xy,.inl ⟨(mem_filter.mp xl).2,(mem_filter.mp yl).2,
        bad.trans_le (card_le_card (filter_subset_filter _ ls))⟩⟩
    obtain ⟨_,eq⟩ := lock x (mem_sdiff.mpr ⟨xl,free⟩) e
    have le : (W.filter (A x)).card ≤ a := by
      by_contra! bad
      obtain ⟨y,hy⟩ := card_pos.mp (eq.symm ▸ pos : 0 < (D.filter (A x)).card)
      obtain ⟨yd,xy⟩ := mem_filter.mp hy
      exact no ⟨x,ls xl,y,ls (ds yd),xy,.inl ⟨(mem_filter.mp xl).2,
        (mem_filter.mp (ds yd)).2,bad⟩⟩
    have same := eq_of_subset_of_card_le (filter_subset_filter (A x) (ds.trans ls))
      (le.trans eq.ge)
    rw [← same]
    exact filter_subset _ _
  have rest : Paint A ((W \ B) \ D) 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro x hx y hy xy
    simp only [mem_sdiff, B, mem_filter, not_and, not_lt] at hx hy
    obtain ⟨⟨xw,lx⟩,xd⟩ := hx
    obtain ⟨⟨yw,ly⟩,yd⟩ := hy
    have xb := lx xw
    have yb := ly yw
    have md := h.2 x xw
    by_cases xl : m ≤ deg (flip A) W x
    · by_cases pos : 0 < a
      · exact (yd (cap x (mem_filter.mpr ⟨xw,xl⟩) xd pos (mem_filter.mpr ⟨yw,xy⟩))).elim
      have one : 0 < deg A W x := card_pos.mpr ⟨y,mem_filter.mpr ⟨yw,xy⟩⟩
      exact (no ⟨x,xw,y,yw,xy,.inl ⟨xl,by omega,by omega⟩⟩).elim
    exact (no ⟨x,xw,y,yw,xy,.inr ⟨by omega,xb,by omega⟩⟩).elim
  exact h.1 ((splitColors bc (splitColors dc rest)).mono Subset.rfl (by omega))

-- q counts outward leaves, b inward leaves. a of the former use the
-- tail, d of the latter use the head. The last disjunct is a Hall witness.
def Rich (A : V → V → Prop) (W : Finset V) (x y : V) (m q b a d : ℕ) :=
  m ≤ deg A W x ∧ (a < q → m ≤ deg A W y) ∧
  d+1 ≤ deg (flip A) W y ∧ (d < b → b ≤ deg (flip A) W x) ∧
  (m+1 ≤ deg A W x ∨ a < q ∨
    (0 < d ∧ m ≤ deg (flip A) W y ∧ ∃ t ∈ W, A x t ∧ t ≠ y ∧ ¬A t y))

theorem balance (A : V → V → Prop) (W : Finset V) :
    ∑ x ∈ W, deg (flip A) W x = ∑ x ∈ W, deg A W x := by
  simp only [deg,flip,card_filter]
  exact sum_comm

theorem opposed (o : Asym A) (h : Close A W (2*m)) (s : a+d=m)
    (ap : 0 < a) (dp : 0 < d) :
    ∃ x ∈ W, ∃ y ∈ W, A x y ∧ Rich A W x y m a d a d := by
  by_contra no
  let H := W.filter fun x => m+1 ≤ deg A W x
  have low (x) (hx : x ∈ H) (y) (hy : y ∈ W) (e : A x y) :
      deg (flip A) W y ≤ d := by
    obtain ⟨xw,t⟩ := mem_filter.mp hx
    by_contra! z
    exact no ⟨x,xw,y,hy,e,by omega,by simp,z,by simp,.inl t⟩
  have sub : H ⊆ W := filter_subset _ _
  have cap (x) (hx : x ∈ W) : deg A W x ≤ m := by
    by_contra! big
    have hn : H.Nonempty := ⟨x,mem_filter.mpr ⟨hx,big⟩⟩
    have bad : ∑ y ∈ H, deg (flip A) H y < ∑ y ∈ H, deg A H y := by
      apply sum_lt_sum_of_nonempty hn
      intro y hy
      have out : W.filter (A y) ⊆ H.filter (A y) := by
        intro z hz
        obtain ⟨zw,e⟩ := mem_filter.mp hz
        have := h.2 z zw
        have := low y hy z zw e
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨zw,by omega⟩,e⟩
      have t : m+1 ≤ deg A H y := (mem_filter.mp hy).2.trans (card_le_card out)
      by_cases inc : 0 < deg (flip A) H y
      · obtain ⟨z,hz⟩ := card_pos.mp inc
        obtain ⟨zh,e⟩ := mem_filter.mp hz
        have bound : deg (flip A) H y ≤ d := (card_le_card
          (filter_subset_filter _ sub)).trans (low z zh y (sub hy) e)
        omega
      omega
    exact (balance A H).not_lt bad
  have large (x) (hx : x ∈ W) : m ≤ deg (flip A) W x := by
    have := h.2 x hx
    have := cap x hx
    omega
  obtain ⟨x,hx,ox⟩ : ∃ x ∈ W, m ≤ deg A W x := by
    by_contra! small
    have ne : W.Nonempty := by
      by_contra e
      exact h.1 (not_nonempty_iff_eq_empty.mp e ▸ clear)
    exact (balance A W).symm.not_lt (sum_lt_sum_of_nonempty ne
      (fun i hi => (small i hi).trans_le (large i hi)))
  obtain ⟨y,hy,t,ht,ne⟩ := one_lt_card.mp (show 1 < (W.filter (A x)).card from
    lt_of_lt_of_le (by omega) ox)
  obtain ⟨yw,xy⟩ := mem_filter.mp hy
  obtain ⟨tw,xt⟩ := mem_filter.mp ht
  have take (v) (vw : v ∈ W) (xv : A x v) (u) (uw : u ∈ W) (xu : A x u)
      (neq : u ≠ v) : A u v := by
    have i := large v vw
    by_contra n
    exact no ⟨x,hx,v,vw,xv,ox,by simp,by omega,by simp,
      .inr (.inr ⟨dp,i,u,uw,xu,neq,n⟩)⟩
  exact o _ _ (take y yw xy t tw xt ne.symm) (take t tw xt y yw xy ne)

theorem selectArc (o : Asym A) (h : Close A W (2*m)) (s : c+b=m)
    (ac : a ≤ c) (db : d ≤ b) (nonstar : (0 < a ∧ 0 < d) ∨ d < b ∨ a < c) :
    ∃ x ∈ W, ∃ y ∈ W, A x y ∧ (Rich A W x y m c b a d ∨
      Rich (flip A) W y x m b c d a) := by
  by_cases eq : a = c
  · subst c
    by_cases lt : d < b
    · obtain ⟨x,xw,y,yw,e,cap⟩ := oneSide o h s lt
      refine ⟨x,xw,y,yw,e,?_⟩
      rcases cap with ⟨i,j,t⟩|⟨i,j,t⟩
      · exact .inr ⟨j,fun _ => i,t,by simp,.inr (.inl lt)⟩
      exact .inl ⟨by omega,by simp,t,fun _ => j,.inl i⟩
    have eq : d = b := by omega
    subst b
    obtain ⟨x,xw,y,yw,e,t⟩ := opposed o h s (by omega) (by omega)
    exact ⟨x,xw,y,yw,e,.inl t⟩
  have ax : a < c := by omega
  by_cases eq' : d = b
  · subst b
    obtain ⟨y,yw,x,xw,e,cap⟩ := oneSide (fun u v => o v u) h.dual
      (show d+c=m by omega) ax
    refine ⟨x,xw,y,yw,e,?_⟩
    rcases cap with ⟨i,j,t⟩|⟨i,j,t⟩
    · exact .inl ⟨j,fun _ => i,t,by simp,.inr (.inl ax)⟩
    exact .inr ⟨Nat.le_of_succ_le i,by simp,t,fun _ => j,.inl i⟩
  have dy : d < b := by omega
  by_contra no
  let P := W.filter fun x => deg A W x < c
  let Q := W.filter fun x => deg (flip A) W x < b
  have pc : Paint A P (2*c-1) := below o W c
  have qc : Paint A Q (2*b-1) := (below (A:=flip A) (fun x y => o y x) W b).rev
  have rest : Paint A ((W \ P) \ Q) 2 := by
    refine ⟨fun x => if m ≤ deg A W x then 0 else 1, fun _ _ => by dsimp only; split <;> decide,?_⟩
    intro x hx y hy e same
    simp only [mem_sdiff, P, Q, mem_filter, not_and, not_lt] at hx hy
    obtain ⟨⟨xw,xo⟩,xi⟩ := hx
    obtain ⟨⟨yw,yo⟩,yi⟩ := hy
    have u := h.2 x xw
    have v := h.2 y yw
    have w := xo xw
    have t := yi yw
    apply no
    refine ⟨x,xw,y,yw,e,?_⟩
    dsimp only at same
    split_ifs at same with tx ty ty
    · exact .inl ⟨tx,fun _ => ty,by omega,fun _ => xi xw,.inr (.inl ax)⟩
    exact .inr ⟨by omega,fun _ => by omega,(show a+1 ≤ deg A W x from by omega),fun _ => yo yw,.inr (.inl dy)⟩
  exact h.1 ((splitColors pc (splitColors qc rest)).mono Subset.rfl (by omega))

section Assignment
variable {ι : Type} [Fintype ι] [DecidableEq ι] {O N E G : Finset ι}

def Loads (A : V → V → Prop) (W : Finset V) (x y : V)
    (O N E G : Finset ι) : Prop :=
  ∃ f : ι → V, Function.Injective f ∧ ∀ i, f i ∈ W ∧ f i ≠ x ∧ f i ≠ y ∧
    (i ∈ E → A x (f i)) ∧ (i ∈ O → i ∉ E → A y (f i)) ∧
    (i ∈ G → A (f i) y) ∧ (i ∈ N → i ∉ G → A (f i) x)

set_option maxHeartbeats 850000 in
theorem placeRich (o : Asym A) (xw : x ∈ W) (yw : y ∈ W) (xy : A x y)
    (eo : E ⊆ O) (gn : G ⊆ N) (part : ∀ i, i ∈ N ↔ i ∉ O)
    (cap : Rich A W x y (Fintype.card ι) O.card N.card E.card G.card) :
    Loads A W x y O N E G := by
  let X := (W.filter (A x)).erase y
  let Y := W.filter (A y)
  let U := W.filter (flip A x)
  let Z := (W.filter (flip A y)).erase x
  let F (i : ι) := if i ∈ O then (if i ∈ E then X else Y) else (if i ∈ G then Z else U)
  obtain ⟨cx,cy,cz,cu,extra⟩ := cap
  have xe : X.card + 1 = deg A W x := card_erase_add_one (mem_filter.mpr ⟨yw,xy⟩)
  have ze : Z.card + 1 = deg (flip A) W y := card_erase_add_one (mem_filter.mpr ⟨xw,xy⟩)
  have hall : ∀ S : Finset ι, S.card ≤ (S.biUnion F).card := by
    intro S
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]
    by_cases si : S ⊆ N
    · apply TwoCentres.tier F N G S gn si ne
      · intro i hi
        simp only [F,if_neg ((part i).mp (gn hi)),if_pos hi]
        omega
      intro i hi ng
      have lt := card_lt_card (show G ⊂ N from ⟨gn,fun t => ng (t hi)⟩)
      simp only [F,if_neg ((part i).mp hi),if_neg ng]
      exact cu lt
    obtain ⟨i,hi,ni⟩ := not_subset.mp si
    have oi : i ∈ O := of_not_not (fun z => ni ((part i).mpr z))
    by_cases ei : i ∈ E
    case neg =>
      have lt := card_lt_card (show E ⊂ O from ⟨eo,fun t => ei (t oi)⟩)
      apply TwoCentres.large F hi
      simp only [F,if_pos oi,if_neg ei]
      exact cy lt
    have sub : X ⊆ S.biUnion F := by
      intro v hv
      exact mem_biUnion.mpr ⟨i,hi,by simpa [F,oi,ei] using hv⟩
    have le := card_le_card sub
    have un := card_le_univ S
    by_cases small : S.card ≤ X.card
    · exact small.trans le
    have full : S = univ := eq_univ_of_card S (by omega)
    rcases extra with t|lt|⟨pos,ww,v,vw,xv,vy,ny⟩
    · omega
    · obtain ⟨j,jo,je⟩ := not_subset.mp
        (show ¬O ⊆ E from fun z => lt.not_ge (card_le_card z))
      apply TwoCentres.large F (show j ∈ S by simp [full])
      simp only [F,if_pos jo,if_neg je]
      exact cy lt
    obtain ⟨j,jg⟩ := card_pos.mp pos
    have sub' : Z ⊆ S.biUnion F := by
      intro w hw
      exact mem_biUnion.mpr ⟨j,by simp [full],by simpa [F,(part j).mp (gn jg),jg] using hw⟩
    have inc : v ∈ S.biUnion F := sub (mem_erase.mpr ⟨vy,mem_filter.mpr ⟨vw,xv⟩⟩)
    have more := card_lt_card (show Z ⊂ S.biUnion F from
      ⟨sub',fun z => ny (mem_filter.mp (mem_erase.mp (z inc)).2).2⟩)
    omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  refine ⟨f,inj,?_⟩
  intro i
  have m := hf i
  have io : i ∈ E → i ∈ O := fun p => eo p
  have iz : i ∈ G → i ∈ N := fun p => gn p
  have ip := part i
  have nx : ∀ {v}, A x v → v ≠ x := fun t => (o.ne t).symm
  have ny : ∀ {v}, A y v → v ≠ y := fun t => (o.ne t).symm
  have ux : ∀ {v}, A v x → v ≠ x := fun t => o.ne t
  have uy : ∀ {v}, A v y → v ≠ y := fun t => o.ne t
  have yx : ∀ {v}, A y v → v ≠ x := by rintro _ e rfl;exact o _ _ xy e
  have xy' : ∀ {v}, A v x → v ≠ y := by rintro _ e rfl;exact o _ _ xy e
  unfold F at m
  split_ifs at m <;> simp only [X,Y,U,Z,mem_erase,mem_filter,flip] at m
  · exact ⟨m.2.1,nx m.2.2,m.1,by tauto⟩
  · exact ⟨m.1,yx m.2,ny m.2,by tauto⟩
  · exact ⟨m.2.1,m.1,uy m.2.2,by tauto⟩
  exact ⟨m.1,ux m.2,xy' m.2,by tauto⟩

theorem assign (o : Asym A) (h : Close A W (2*Fintype.card ι))
    (eo : E ⊆ O) (gn : G ⊆ N) (part : ∀ i, i ∈ N ↔ i ∉ O)
    (nonstar : (0 < E.card ∧ 0 < G.card) ∨ G.card < N.card ∨ E.card < O.card) :
    ∃ x ∈ W, ∃ y ∈ W, A x y ∧ Loads A W x y O N E G := by
  have s : O.card + N.card = Fintype.card ι := by
    have e : N = Oᶜ := by ext i; simp [part]
    rw [e,add_comm,card_compl_add_card]
  obtain ⟨x,xw,y,yw,xy,p⟩ := selectArc o h s (card_le_card eo) (card_le_card gn) nonstar
  refine ⟨x,xw,y,yw,xy,?_⟩
  rcases p with t|t
  · exact placeRich o xw yw xy eo gn part t
  obtain ⟨f,hf,z⟩ := placeRich (A:=flip A) (fun i j => o j i) yw xw xy gn eo
    (fun i => by simp [part]) t
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨u,v,w,d,b,a,c⟩ := z i
  exact ⟨u,w,v,a,c,d,b⟩
end Assignment

-- A covering arc. The last two conditions rule out precisely a pure
-- out-star and a pure in-star, including the single edge.
def TwoHub (T : Digraph (Fin k)) (F : Finset (Fin k)) : Prop :=
  ∃ x ∈ F, ∃ y ∈ F, T.Adj x y ∧
    (∀ a ∈ F, ∀ b ∈ F, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y) ∧
    (∃ a ∈ F, ∃ b ∈ F, T.Adj a b ∧ a ≠ x) ∧
    (∃ a ∈ F, ∃ b ∈ F, T.Adj a b ∧ b ≠ y)

set_option maxHeartbeats 1500000 in
theorem hubEmbed {R : V → V → Prop} (ori : Asym R) (tree : IsOrientedTree T)
    (shape : TwoHub T F) (big : ¬ Paint R S (2*F.card-4)) : ∃ g, Fits R T F S g := by
  obtain ⟨x,xf,y,yf,xy,cov,⟨l,lf,p,pf,lp,lx⟩,⟨j,jf,z,zf,jz,zy⟩⟩ := shape
  have ne : x ≠ y := by rintro rfl; exact tree.1 x x xy xy
  let L := (F.erase x).erase y
  have size : Fintype.card ↥L + 2 = F.card := by
    have e := card_erase_add_one (show y ∈ F.erase x by simp [ne.symm,yf])
    have e' := card_erase_add_one xf
    rw [Fintype.card_coe]
    unfold L
    omega
  have inside (i : ↥L) : i.val ∈ F := (mem_erase.mp (mem_erase.mp i.property).2).2
  have inL (z : Fin k) (zf : z ∈ F) (h : z ≠ x) (t : z ≠ y) : z ∈ L :=
    by simp [L,h,t,zf]
  have leaf : ∀ i : ↥L, i.val ≠ x ∧ i.val ≠ y := by
    intro i
    exact ⟨(mem_erase.mp (mem_erase.mp i.property).2).1,(mem_erase.mp i.property).1⟩
  have exclusive (i : ↥L) : ¬((T.Adj x i ∨ T.Adj i x) ∧ (T.Adj y i ∨ T.Adj i y)) := by
    rintro ⟨p,q⟩
    exact tree.2.isAcyclic.cliqueFree (show 3 ≤ 3 by decide) {x,y,i.val}
      (is3Clique_triple_iff.mpr ⟨⟨ne,Or.inl xy⟩,⟨(leaf i).1.symm,p⟩,⟨(leaf i).2.symm,q⟩⟩)
  let O := univ.filter (fun i : ↥L => T.Adj x i ∨ T.Adj y i)
  let I := Oᶜ
  let A := univ.filter (fun i : ↥L => T.Adj x i)
  let D := univ.filter (fun i : ↥L => T.Adj i y)
  have ao : A ⊆ O := by intro i h; simp [A] at h; simp [O,h]
  have di : D ⊆ I := by
    intro i h
    simp [D] at h
    have ex := exclusive i
    have rev := tree.1 _ _ h
    simp [I,O]
    tauto

  have bonus : (0 < A.card ∧ 0 < D.card) ∨ D.card < I.card ∨ A.card < O.card := by
    by_cases wx : ∃ w ∈ F, T.Adj w x
    · obtain ⟨w,wf,wx⟩ := wx
      have wy : w ≠ y := by rintro rfl; exact tree.1 _ _ xy wx
      have ww : w ≠ x := by rintro rfl; exact tree.1 _ _ wx wx
      let i : ↥L := ⟨w,inL w wf ww wy⟩
      have ex := exclusive i
      change ¬ ((T.Adj x w ∨ T.Adj w x) ∧ (T.Adj y w ∨ T.Adj w y)) at ex
      have rev := tree.1 _ _ wx
      have ii : i ∈ I := by simp [I,O,i]; tauto
      have nd : i ∉ D := by simp [D,i]; tauto
      exact .inr (.inl (card_lt_card ⟨di,fun h => nd (h ii)⟩))
    by_cases yz : ∃ w ∈ F, T.Adj y w
    · obtain ⟨w,wf,yw⟩ := yz
      have wy : w ≠ y := by rintro rfl; exact tree.1 _ _ yw yw
      have ww : w ≠ x := by rintro rfl; exact tree.1 _ _ xy yw
      let i : ↥L := ⟨w,inL w wf ww wy⟩
      have ex := exclusive i
      change ¬ ((T.Adj x w ∨ T.Adj w x) ∧ (T.Adj y w ∨ T.Adj w y)) at ex
      have io : i ∈ O := by simp [O,i,yw]
      have na : i ∉ A := by simp [A,i]; tauto
      exact .inr (.inr (card_lt_card ⟨ao,fun h => na (h io)⟩))
    have py : p = y := by
      have v := cov _ lf _ pf lp
      have ly : l ≠ y := fun e => yz ⟨p,pf,e ▸ lp⟩
      have px : p ≠ x := fun e => wx ⟨l,lf,e ▸ lp⟩
      tauto
    have jx : j = x := by
      have v := cov _ jf _ zf jz
      have jy : j ≠ y := fun e => yz ⟨z,zf,e ▸ jz⟩
      have zx : z ≠ x := fun e => wx ⟨j,jf,e ▸ jz⟩
      tauto
    subst p
    subst j
    have ly : l ≠ y := fun e => Asym.ne tree.1 lp e
    have zx : z ≠ x := (Asym.ne tree.1 jz).symm
    exact .inl ⟨card_pos.mpr ⟨⟨z,inL z zf zx zy⟩,mem_filter.mpr ⟨mem_univ _,jz⟩⟩,
      card_pos.mpr ⟨⟨l,inL l lf lx ly⟩,mem_filter.mpr ⟨mem_univ _,lp⟩⟩⟩
  rw [show 2*F.card-4 = 2*Fintype.card ↥L by omega] at big
  obtain ⟨W,ws,kern⟩ := kernelAt ori big
  obtain ⟨u,uw,v,vw,e,f,inj,spec⟩ := assign ori kern ao di (by simp [I]) bonus
  have uv := ori.ne e
  have along (i : ↥L) : f i ≠ u ∧ f i ≠ v ∧ (T.Adj x i → R u (f i)) ∧
      (T.Adj y i → R v (f i)) ∧ (T.Adj i y → R (f i) v) ∧ (T.Adj i x → R (f i) u) := by
    have s := (spec i).2
    simp only [I,O,A,D,mem_compl,mem_filter,mem_univ,true_and] at s
    have ex := exclusive i
    have rev := tree.1 i x
    tauto

  let g (z : Fin k) := if h : z = x then u else if t : z = y then v else
    if j : z ∈ F then f ⟨z,inL z j h t⟩ else u
  have gx : g x = u := by simp [g]
  have gy : g y = v := by simp [g,ne.symm]
  have gl (i : ↥L) : g i = f i := by simp [g,(leaf i).1,(leaf i).2,inside i]
  have cases' (z : Fin k) (zf : z ∈ F) : z = x ∨ z = y ∨ ∃ i : ↥L, z = i.val := by
    by_cases h : z = x
    · exact Or.inl h
    by_cases t : z = y
    · exact Or.inr (Or.inl t)
    exact Or.inr (Or.inr ⟨⟨z,inL z zf h t⟩,rfl⟩)
  refine ⟨g,?_,?_,?_⟩
  · intro a af
    rcases cases' a af with rfl|rfl|⟨i,rfl⟩ <;> simp only [gx,gy,gl]
    · exact ws uw
    · exact ws vw
    exact ws (spec i).1
  · intro a af b bf eq
    rcases cases' a af with rfl|rfl|⟨i,rfl⟩ <;> rcases cases' b bf with rfl|rfl|⟨j,rfl⟩ <;>
      simp only [gx,gy,gl] at eq
    · rfl
    · exact (uv eq).elim
    · exact ((along j).1 eq.symm).elim
    · exact (uv eq.symm).elim
    · rfl
    · exact ((along j).2.1 eq.symm).elim
    · exact ((along i).1 eq).elim
    · exact ((along i).2.1 eq).elim
    exact congrArg Subtype.val (inj eq)
  intro a af b bf arrow
  rcases cases' a af with rfl|rfl|⟨i,rfl⟩ <;> rcases cases' b bf with rfl|rfl|⟨j,rfl⟩ <;>
    simp only [gx,gy,gl]
  · exact (tree.1 _ _ arrow arrow).elim
  · exact e
  · exact (along j).2.2.1 arrow
  · exact (tree.1 _ _ xy arrow).elim
  · exact (tree.1 _ _ arrow arrow).elim
  · exact (along j).2.2.2.1 arrow
  · exact (along i).2.2.2.2.2 arrow
  · exact (along i).2.2.2.2.1 arrow
  have := cov _ af _ bf arrow
  have hi := leaf i
  have hj := leaf j
  tauto

theorem hubPrice (o : Asym A) (tree : IsOrientedTree T) (shape : TwoHub T F)
    (hf : h ∈ F) : Paint A (W \ centers A T W F h) (2*F.card-4) := by
  by_contra big
  obtain ⟨g,t⟩ := hubEmbed o tree shape big
  obtain ⟨m,n⟩ := mem_sdiff.mp (t.1 hf)
  exact n (mem_filter.mpr ⟨m,g,stripStock t,rfl⟩)

end DoubleStarSaving
