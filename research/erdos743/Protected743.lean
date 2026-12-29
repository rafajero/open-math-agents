import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Protected leaf routing on a received host
Rafael Jerônimo de Lima e Silva and Codex, following the initial placement
question in @minimumnz's reduction inspired by @davmy. A row of requests
is ordered parent first. Site and donor must both be fresh, and the
available pairs depend on the actual placement of the parent.
-/
namespace Protected743
open Finset
variable {V D : Type}

/-- At a fixed parent, each donor supplies at most one candidate and
each candidate has a unique owner. -/
theorem fresh (A : Finset (V × D)) (X : Finset V) (Y : Finset D)
    (left : Set.InjOn Prod.fst (↑A : Set (V × D)))
    (right : Set.InjOn Prod.snd (↑A : Set (V × D)))
    (room : X.card + Y.card < A.card) :
    ∃ z ∈ A, z.1 ∉ X ∧ z.2 ∉ Y := by
  classical
  by_contra h
  let B := A.filter (fun z => z.1 ∈ X)
  have small : B.card ≤ X.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ hz => (mem_filter.mp hz).2
    · exact left.mono (fun _ hz => (mem_filter.mp hz).1)
  have rest : (A \ B).card ≤ Y.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
      by_contra hn
      exact h ⟨z,ha,fun hx => hb (mem_filter.mpr ⟨ha,hx⟩),hn⟩
    · exact right.mono (fun _ hz => (mem_sdiff.mp hz).1)
  rw [card_sdiff_of_subset (filter_subset _ _)] at rest
  unfold B at small
  omega

/-- All selected sites and all charged donors are distinct in one row.
Index zero denotes a sentinel. For roots use a private dummy donor for
each possible site, disjoint from all real donors. -/
theorem route (n : ℕ) (root : V × D) (par : ℕ → ℕ)
    (P : ℕ → V × D → Prop) (A : ℕ → V × D → Finset (V × D))
    (zero : P 0 root)
    (earlier : ∀ i, i < n → par (i+1) ≤ i)
    (avail : ∀ i, i < n → ∀ z, P (par (i+1)) z →
      let U := A (i+1) z
      Set.InjOn Prod.fst (↑U : Set (V × D)) ∧
      Set.InjOn Prod.snd (↑U : Set (V × D)) ∧
      2*i < U.card ∧ (∀ a ∈ U, P (i+1) a)) :
    ∃ f : ℕ → V × D, f 0 = root ∧ (∀ i, i ≤ n → P i (f i)) ∧
      (∀ i, i < n → f (i+1) ∈ A (i+1) (f (par (i+1)))) ∧
      ∀ i j, i < j → j < n →
        (f (i+1)).1 ≠ (f (j+1)).1 ∧ (f (i+1)).2 ≠ (f (j+1)).2 := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => root, rfl, ?_, ?_, ?_⟩
    · intro i hi
      rw [show i = 0 by omega]
      exact zero
    · intro i hi
      omega
    · intro i j hi hj
      omega
  | succ n ih =>
    obtain ⟨f,h0,hP,hA,hf⟩ := ih
      (fun i hi => earlier i (by omega)) (fun i hi => avail i (by omega))
    obtain ⟨hl,hr,hs,good⟩ := avail n (by omega) _ (hP _ (earlier n (by omega)))
    let X := (range n).image (fun i => (f (i+1)).1)
    let Y := (range n).image (fun i => (f (i+1)).2)
    have hx : X.card ≤ n := card_image_le.trans (card_range n).le
    have hy : Y.card ≤ n := card_image_le.trans (card_range n).le
    obtain ⟨z,hz,fx,fy⟩ := fresh _ X Y hl hr (by omega)
    let g := Function.update f (n+1) z
    have old (i : ℕ) (hi : i ≤ n) : g i = f i :=
      Function.update_of_ne (by omega) _ _
    have last : g (n+1) = z := Function.update_self _ _ _
    refine ⟨g,(old 0 (by omega)).trans h0,?_,?_,?_⟩
    · intro i hi
      by_cases e : i = n+1
      · rw [e,last]
        exact good _ hz
      rw [old i (by omega)]
      exact hP _ (by omega)
    · intro i hi
      have := earlier i hi
      rw [old (par (i+1)) (by omega)]
      by_cases e : i = n
      · subst i
        rw [last]
        exact hz
      rw [old (i+1) (by omega)]
      exact hA _ (by omega)
    · intro i j hij hj
      rw [old (i+1) (by omega)]
      by_cases e : j = n
      · subst j
        rw [last]
        exact ⟨fun he => fx (mem_image.mpr ⟨i,mem_range.mpr hij,he⟩),
          fun he => fy (mem_image.mpr ⟨i,mem_range.mpr hij,he⟩)⟩
      rw [old (j+1) (by omega)]
      exact hf _ _ hij (by omega)

/-- Slice of a pruning argument. An eliminated class of size a has at
most r-1 outgoing arcs per vertex. missing counts unordered nonedges. -/
theorem layer (a r missing : ℕ) (positive : 0 < r)
    (budget : a * (a-1) ≤ 2 * ((r-1) * a + missing)) :
    (a - 2*r) * (a - 2*r) ≤ 2*missing := by
  by_cases h : a ≤ 2*r
  · simp [Nat.sub_eq_zero_of_le h]
  have h1 : 2*r ≤ a := by omega
  have h2 : 1 ≤ a := by omega
  rw [Nat.mul_sub, Nat.mul_one, Nat.sub_mul, Nat.one_mul, Nat.mul_add,
    Nat.mul_sub] at budget
  apply le_trans (Nat.mul_le_mul_left _ (Nat.sub_le a (2*r)))
  rw [Nat.sub_mul, Nat.mul_assoc 2 r a]
  have := Nat.mul_le_mul_right a positive
  simp only [Nat.one_mul] at this
  omega

/-- With odd host order, a fixed anchor per vertex and paths covering the
complete graph, every vertex has exactly one other endpoint incidence.
The unit path contributes one anchor and one terminal. -/
theorem endpoint (s : Finset V) (ends inside : V → ℕ) (q : ℕ)
    (degree : ∀ v ∈ s, 1 + ends v + 2 * inside v = 2*q)
    (total : ∑ v ∈ s, ends v = s.card) :
    ∀ v ∈ s, ends v = 1 := by
  classical
  have pos (v) (hv : v ∈ s) : 1 ≤ ends v := by
    have := degree v hv
    omega
  intro v hv
  have rest : (s.erase v).card ≤ ∑ u ∈ s.erase v, ends u := by
    calc
      _ = ∑ _u ∈ s.erase v, 1 := by simp
      _ ≤ _ := sum_le_sum (fun u hu => pos u (mem_of_mem_erase hu))
  have recov := add_sum_erase s ends hv
  have := card_erase_add_one hv
  have := pos v hv
  omega

/-- A transitive chain cannot start through a paid target when every
unanchored endpoint has unit capacity. -/
theorem locked (parent : V) (port child : V) (mobile : V → V → Prop)
    (one : ∀ u v, mobile parent u → mobile parent v → u = v)
    (target : mobile parent port) (disjoint : child ≠ port) :
    ¬ mobile parent child := fun h => disjoint (one _ _ h target)

/-- The auxiliary row changes the tip b to the missing hub t.
The subdivided arm interchanges the middle and last sites. Edges
are represented as sets of their endpoints. -/
theorem pivot [DecidableEq V] (b t w h : V) (hb : h ≠ b) (hw : h ≠ w) :
    ({({h,t} : Finset V),{b,h},{h,w}} : Finset (Finset V)) =
    insert {h,t} (({({b,w} : Finset V),{h,b},{w,h}} : Finset (Finset V)).erase {b,w}) := by
  have absent : ({b,w} : Finset V) ∉ ({({h,b} : Finset V), {w,h}} : Finset (Finset V)) := by
    have hn : h ∉ ({b,w} : Finset V) := by simp [hb,hw]
    intro he
    rcases mem_insert.mp he with e | e
    · rw [e] at hn
      simp at hn
    · rw [mem_singleton.mp e] at hn
      simp at hn
  rw [erase_insert absent, pair_comm b h, pair_comm h w]

/-- Selected vertices need not be leaves. If their neighborhoods are
known and they are independent, all incident spokes are transported,
with the embedding injective and both marked endpoints stationary. -/
theorem spokes (old new : V → D) (S : Finset V) [DecidableEq V]
    (adj : V → V → Prop) (a b : V) (ha : a ∉ S) (hb : b ∉ S)
    (indep : ∀ x ∈ S, ∀ y, adj x y → y ∉ S)
    (inj : Function.Injective old) (distinct : Set.InjOn new (↑S : Set V))
    (outside : ∀ x ∈ S, ∀ y ∉ S, new x ≠ old y) :
    ∃ g : V → D, Function.Injective g ∧ g a = old a ∧ g b = old b ∧
      (∀ x ∉ S, g x = old x) ∧
      (∀ x ∈ S, ∀ y, adj x y → (g x,g y) = (new x,old y)) := by
  let g := fun x => if x ∈ S then new x else old x
  have fix (x) (h : x ∉ S) : g x = old x := if_neg h
  refine ⟨g,?_,fix a ha,fix b hb,fix,?_⟩
  · intro x y e
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [g,hx,hy,if_true,if_false] at e
    · exact distinct hx hy e
    · exact (outside x hx y hy e).elim
    · exact (outside y hy x hx e.symm).elim
    · exact inj e
  · intro x hx y h
    simp [g,hx,indep x hx y h]

/-- The two progressions used on cuts of a Walecki cycle. A site and
the anchor of its terminal donor have complementary indices mod 12.
The second progression bypasses precisely the residues blocking the first. -/
theorem avoid (t x : ℕ) (useB : Prop)
    (select : useB ↔ t % 12 = 0 ∨ t % 12 = 3 ∨ t % 12 = 1 ∨ t % 12 = 10)
    (sitesA : ¬useB → x % 12 = 3 ∨ x % 12 = 0)
    (sitesB : useB → x % 12 = 6 ∨ x % 12 = 9) :
    x % 12 ≠ 1 ∧ x % 12 ≠ t % 12 ∧ (x + t) % 12 ≠ 1 := by
  by_cases h : useB
  · have := sitesB h
    have := select.mp h
    omega
  · have := sitesA h
    have notA := mt select.mpr h
    omega

theorem predecessor (r : ℤ) :
    (-3*r-1) % 3 = 2 ∧ -(3*(-3*r-1))/3 - 1 = 3*r ∧
    (-2-8*(-3*r-1)) % 12 = 6 ∧ (1-8*(-3*r-1)) % 12 = 9 := by
  omega

end Protected743

