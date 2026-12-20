/- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 20 Dec 2026.
   Conditional tools for Erdos 580, using SuccessorK. The word-count
   input is inspired by LKS.Both.rooted and the Erdos548 permutation
   method of GPT-6 Astra, FrontierMath Erdos. No full H2 claim. -/
import SuccessorK
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset SimpleGraph
namespace E580.ReserveL

/-- Split exceptional and conflicting cuts by actual head. The allowed
tags can encode the mark, positions and the rest of the permutation. -/
theorem selectHead {I V A : Type} [DecidableEq V]
    (S : Finset I) (X F : Finset V) (head : I → V) (tag : I → A)
    (bad loss : V → Finset A) (ok : I → Prop)
    (mass : ℕ) (lower : mass ≤ S.card)
    (budget : (∑ b ∈ X, (if b ∈ F then bad b else loss b).card) < mass)
    (cover : ∀ i ∈ S, head i ∈ X ∧
      (head i ∈ F → tag i ∈ bad (head i)) ∧ (¬ok i → tag i ∈ loss (head i)))
    (code : ∀ i ∈ S, ∀ j ∈ S, head i = head j → tag i = tag j → i = j) :
    ∃ i ∈ S, head i ∉ F ∧ ok i := by
  classical
  by_contra! fail
  let U := X.sigma (fun b => if b ∈ F then bad b else loss b)
  have small : S.card ≤ U.card := by
    apply card_le_card_of_injOn (fun i => (⟨head i, tag i⟩ : Σ _ : V, A))
    · intro i hi
      obtain ⟨hx,hb,hl⟩ := cover i hi
      refine mem_sigma.mpr ⟨hx,?_⟩
      by_cases h : head i ∈ F
      · simpa [h] using hb h
      simpa [h] using hl (fail i hi h)
    · intro i hi j hj eq
      exact code i hi j hj (congrArg Sigma.fst eq)
        (congrArg (fun p : Σ _ : V, A => p.2) eq)
  unfold U at small
  rw [card_sigma] at small
  omega

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
/-- If a path takes one step outside the closed neighbourhood after
its first edge, the initial vertex keeps a spare neighbour. -/
theorem spare (k : ℕ) (p : ℕ → V) (W : Finset V)
    (degree : k ≤ W.card) (self : p 0 ∉ W)
    (escape : ∃ j, 0 < j ∧ j ≤ k ∧ p j ∉ W) :
    ∃ z ∈ W, ∀ i ≤ k, p i ≠ z := by
  obtain ⟨j,hj,hk,out⟩ := escape
  let R := ((range (k+1)).erase 0).erase j
  have card : (R.image p).card < W.card := by
    have a := card_image_le (s := R) (f := p)
    unfold R at a ⊢
    rw [card_erase_of_mem (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩),
      card_erase_of_mem (mem_range.mpr (by omega)),card_range] at a
    omega
  obtain ⟨z,hz,fresh⟩ := exists_mem_notMem_of_card_lt_card card
  refine ⟨z,hz,?_⟩
  intro i hi e
  have h : p i ∈ W := e.symm ▸ hz
  exact fresh (mem_image.mpr ⟨i,mem_erase.mpr ⟨fun a => out (a ▸ h),
    mem_erase.mpr ⟨fun a => self (a ▸ h),mem_range.mpr (by omega)⟩⟩,e⟩)

/-- Real loss on moving to a high child after scanning low neighbours.
A is the already exposed part and B the next region. -/
theorem lowCharge (H A B : Finset V) (x : V) (r D : ℕ)
    (deg : r ≤ G.degree x) (upper : (G.neighborFinset x ∩ H).card ≤ D)
    (sep : ∀ y ∈ B, y ∉ H → ¬G.Adj x y) :
    r + (B \ H).card ≤ D + (A \ H).card +
      (((G.neighborFinset x \ H) ∪ (B \ H)) \ A).card := by
  let S := G.neighborFinset x \ H
  have d : Disjoint S (B \ H) := by
    apply Finset.disjoint_left.mpr
    intro y hy hb
    exact sep y (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2
      ((G.mem_neighborFinset x y).mp (mem_sdiff.mp hy).1)
  have eq := card_sdiff_add_card_inter (S ∪ (B \ H)) A
  rw [card_union_of_disjoint d] at eq
  have sub : (S ∪ (B \ H)) ∩ A ⊆ A \ H := by
    intro y hy
    obtain ⟨u,a⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨a,(mem_union.mp u).elim
      (fun h => (mem_sdiff.mp h).2) (fun h => (mem_sdiff.mp h).2)⟩
  have := card_le_card sub
  have e := card_sdiff_add_card_inter (G.neighborFinset x) H
  rw [card_neighborFinset_eq_degree] at e
  unfold S at *
  omega

set_option maxHeartbeats 900000 in
/-- The same long path handles two possible locations for the centre.
z 0 is the long-arm end of the prepared prefix. z (n+1) is the last
position tested by DFS. An additional high contact is reserved at z (n-s). -/
theorem moveCentre (H : Finset V) (n s : ℕ) (hn : s < n-2)
    (T : SimpleGraph (Fin (n+7))) (P : ℕ → ℕ)
    (shape : ∀ i j, T.Adj i j → (0 < j.val ∧ i.val = P j.val) ∨
      (0 < i.val ∧ j.val = P i.val))
    (line : ∀ i, 0 < i → i ≤ n → P i = i-1)
    (tr : P (n+1) = s) (tip : P (n+2) = n)
    (tail : ∀ i, n+3 ≤ i → i < n+7 → P i = 0 ∨ P i = n-1 ∨ P i = n+1)
    (deg : ∀ x ∈ H, n+7 ≤ G.degree x)
    (ind : ∀ u v, G.Adj u v → u ∉ H → v ∈ H)
    (z : ℕ → V) (one : ∀ i ≤ n+1, ∀ j ≤ n+1, z i = z j → i = j)
    (path : ∀ i ≤ n, G.Adj (z i) (z (i+1)))
    (early : ∀ i ≤ 2, z i ∈ H)
    (f : V) (hf : f ∈ H) (ef : G.Adj (z (n-s)) f)
    (fresh : ∀ i ≤ n, z i ≠ f)
    (room : z (n+1) ∈ H →
      ∃ y ∈ H, G.Adj (z (n+1-s)) y ∧ ∀ i ≤ n+1, 0 < i → z i ≠ y) :
    T.IsContained G := by
  have usePath : ∀ j, n ≤ j → j ≤ n+1 → z j ∈ H →
      ∀ y ∈ H, G.Adj (z (j-s)) y → (∀ i ≤ n, z (j-i) ≠ y) → T.IsContained G := by
    intro j lo hi start y hy edge away
    refine SuccessorK.branch G H n s hn T P shape line tr tip tail deg (fun i => z (j-i)) ?_ ?_ ?_ ?_ y hy edge away ?_
    · intro i a k b e
      have := one (j-i) (by omega) (j-k) (by omega) e
      omega
    · intro i a
      have h := path (j-(i+1)) (by omega)
      rw [show j-(i+1)+1=j-i by omega] at h
      exact h.symm
    · exact start
    · exact early _ (by omega)
    · exact fun h => False.elim (h (early _ (by omega)))
  by_cases h : z (n+1) ∈ H
  · obtain ⟨y,hy,e,a⟩ := room h
    exact usePath (n+1) (by omega) le_rfl h y hy e (fun i hi => a _ (by omega) (by omega))
  exact usePath n le_rfl (by omega) (ind _ _ (path n le_rfl).symm h) f hf ef
    (fun i _ => fresh _ (by omega))

/-- Graph-level region obtained by visiting the low neighbours of x
before any high child. It is the least closed set seeded by these
neighbours, even if the residual graph is disconnected. -/
theorem scanLow (S H : Finset V) (x : V) :
    ∃ B : Finset V, B ⊆ S ∧
      (∀ y ∈ S, y ∉ H → G.Adj x y → y ∈ B) ∧
      (∀ y ∈ B, ∀ z ∈ S \ B, ¬ G.Adj y z) ∧
      (∀ C : Finset V, C ⊆ B → C.Nonempty →
        (∀ y ∈ C, ∀ z ∈ B \ C, ¬ G.Adj y z) →
        ∃ y ∈ C, y ∉ H ∧ G.Adj x y) := by
  classical
  let good := fun A : Finset V =>
    (∀ y ∈ S, y ∉ H → G.Adj x y → y ∈ A) ∧
    (∀ y ∈ A, ∀ z ∈ S, G.Adj y z → z ∈ A)
  let B := S.filter fun y => ∀ A, good A → y ∈ A
  have sub : B ⊆ S := filter_subset _ _
  have root : ∀ y ∈ S, y ∉ H → G.Adj x y → y ∈ B := by
    intro y hy low adj
    exact mem_filter.mpr ⟨hy,fun A ha => ha.1 y hy low adj⟩
  have closed : ∀ y ∈ B, ∀ z ∈ S, G.Adj y z → z ∈ B := by
    intro y hy z hz e
    exact mem_filter.mpr ⟨hz,fun A ha => ha.2 y ((mem_filter.mp hy).2 A ha) z hz e⟩
  refine ⟨B,sub,root,?_,?_⟩
  · intro y hy z hz e
    exact (mem_sdiff.mp hz).2 (closed y hy z (mem_sdiff.mp hz).1 e)
  intro C hc ne sep
  by_contra! miss
  have small : good (B \ C) := by
    constructor
    · intro y hy low e
      exact mem_sdiff.mpr ⟨root y hy low e,fun h => miss y h low e⟩
    intro y hy z hz e
    exact mem_sdiff.mpr ⟨closed y (mem_sdiff.mp hy).1 z hz e,fun h => sep z h y hy e.symm⟩
  obtain ⟨y,hy⟩ := ne
  exact (mem_sdiff.mp ((mem_filter.mp (hc hy)).2 _ small)).2 hy

/-- Direct graph-to-profile inequality. The remainder after the
low scan is disjoint from the low neighbours of the current root. -/
theorem profileStep (S H : Finset V) (x : V) (r D : ℕ)
    (deg : r ≤ (G.neighborFinset x ∩ S).card)
    (cap : (G.neighborFinset x ∩ H).card ≤ D) :
    ∃ B : Finset V, B ⊆ S ∧ (∀ y ∈ B, ∀ z ∈ S \ B, ¬ G.Adj y z) ∧
      (∀ C : Finset V, C ⊆ B → C.Nonempty →
        (∀ y ∈ C, ∀ z ∈ B \ C, ¬ G.Adj y z) →
        ∃ y ∈ C, y ∉ H ∧ G.Adj x y) ∧
      r ≤ min D (S ∩ H).card + (B \ H).card ∧
      (S \ H).card = (B \ H).card + ((S \ B) \ H).card := by
  obtain ⟨B,sub,seed,sep,hit⟩ := scanLow G S H x
  refine ⟨B,sub,sep,hit,?_,?_⟩
  · let A := G.neighborFinset x ∩ S
    have p : A \ H ⊆ B \ H := by
      intro y hy
      obtain ⟨m,o⟩ := mem_sdiff.mp hy
      obtain ⟨a,b⟩ := mem_inter.mp m
      exact mem_sdiff.mpr ⟨seed y b o ((G.mem_neighborFinset x y).mp a),o⟩
    have q : A ∩ H ⊆ G.neighborFinset x ∩ H := inter_subset_inter (inter_subset_left) (Subset.refl _)
    have w : A ∩ H ⊆ S ∩ H := inter_subset_inter (inter_subset_right) (Subset.refl _)
    have e := card_sdiff_add_card_inter A H
    have u := card_le_card p
    have v := card_le_card q
    have z := card_le_card w
    change r ≤ A.card at deg
    omega
  have e : (S \ H) \ (B \ H) = (S \ B) \ H := by
    ext y
    simp only [mem_sdiff]
    tauto
  rw [← e,Nat.add_comm,card_sdiff_add_card_eq_card (sdiff_subset_sdiff sub (Subset.refl _))]

end E580.ReserveL
