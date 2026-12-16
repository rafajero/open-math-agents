import RowBound
/- Erdős 628 P56. Rafael Jerônimo (@rafajero) with Codex.
   Counting colour partitions, independently of colour names. -/
namespace E628.GridCount
open Finset E628.Block E628.Partners E628.Second E628.Escape E628.SwapGrid
open E628.GridAttack E628.SameRow E628.RowBound
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W T : Finset V} {F : V → V → V → ℕ} {S : V → V → Finset V}
variable {L : Finset (V × V)} {h : V → ℕ}

omit [Fintype V] [DecidableEq V] in
theorem line (pair : ∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.1 → p.2 = q.2) :
    (∀ p ∈ L, ∀ q ∈ L, p.1 = q.1) ∨ (∀ p ∈ L, ∀ q ∈ L, p.2 = q.2) := by
  by_cases k : ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1
  · exact Or.inl k
  push Not at k
  obtain ⟨p,hp,q,hq,ne⟩ := k
  have a : ∀ r ∈ L, r.2 = p.2 := by
    intro r hr
    by_cases e : r.1 = p.1
    · exact (pair r hr q hq (fun j => ne (e.symm.trans j))).trans (pair p hp q hq ne).symm
    exact pair r hr p hp e
  exact Or.inr (fun r hr s hs => (a r hr).trans (a s hs).symm)

theorem bound (rank : rk G W = 8) (blocked : Blocked G W T)
    (tw : T ⊆ W) (cl : G.IsClique (T : Set V)) (three : T.card = 3)
    (st : Stable G (common G W T)) (five : rk G (rest G W T) = 5)
    (cells : ∀ z ∈ T, ∀ b ∈ common G W T, Cell G W T z b (F z b) (S z b))
    (sub : L ⊆ T ×ˢ common G W T)
    (eq : ∀ p ∈ L, ∀ q ∈ L, trace (rest G W T) (F p.1 p.2) =
      trace (rest G W T) (F q.1 q.2)) : L.card ≤ 3 := by
  classical
  have m := fun p (hp : p ∈ L) => mem_product.mp (sub hp)
  have k := fun p (hp : p ∈ L) => cells _ (m p hp).1 _ (m p hp).2
  have pair : ∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.1 → p.2 = q.2 := by
    intro p hp q hq n
    by_contra ne
    have j := k q hq
    obtain ⟨u,hu,v,hv,a,b⟩ := clash G tw (m q hq).1 (m p hp).2 (m q hq).2 ne n.symm
      (k p hp) j.2.2.2.1 j.2.2.2.2.1.le
    exact a (transport (eq q hq p hp) ((k p hp).1 hu) ((k p hp).1 hv) b)
  rcases line pair with row|col
  · by_cases nul : L.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp nul]
    obtain ⟨p,hp⟩ := nul
    have inj : Set.InjOn Prod.snd (L : Set (V × V)) :=
      fun i hi j hj e => Prod.ext (row i hi j hj) e
    rw [← card_image_iff.mpr inj]
    have inc : L.image Prod.snd ⊆ common G W T := by
      intro i hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
      exact (m q hq).2
    have pr := (k p hp).2.2.2.1
    have d := keep G (z:=p.1) (m p hp).2
    have low := (card_le_card (image_subset_image (f:=F p.1 p.2) d)).trans
      (k p hp).2.2.2.2.1.le
    apply capacity G rank blocked tw cl three st five (m p hp).1 inc
      (fun _ i _ j => pr _ (d i) _ (d j)) low
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    have correct := eq q hq p hp
    have cell := k q hq
    refine ⟨F q.1 q.2,?_,?_,correct⟩
    · rw [row p hp q hq]; exact cell.2.2.2.1
    · rw [row p hp q hq]; exact cell.2.2.2.2.1.le
  · have inj : Set.InjOn Prod.fst (L : Set (V × V)) :=
      fun i hi j hj e => Prod.ext e (col i hi j hj)
    have inc : L.image Prod.fst ⊆ T := by
      intro i hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
      exact (m q hq).1
    rw [← card_image_iff.mpr inj]
    exact (card_le_card inc).trans three.le

/-- It suffices to cover traces of the cells, which can be fewer than
all the five-colour partitions of the residual graph. -/
def Covers (W T : Finset V) (P : Finset (Set (V × V))) : Prop :=
  ∀ z ∈ T, ∀ b ∈ common G W T, ∀ (f : V → ℕ) (U : Finset V),
    Cell G W T z b f U → trace (rest G W T) f ∈ P

theorem count (rank : rk G W = 8) (low : rk G (W \ T) < 6)
    (blocked : Blocked G W T) (tw : T ⊆ W) (cl : G.IsClique (T : Set V))
    (three : T.card = 3) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    {P : Finset (Set (V × V))} (cov : Covers G W T P) :
    5 ≤ (common G W T).card ∧ (common G W T).card ≤ P.card := by
  classical
  obtain ⟨ge,five,F,S,cells⟩ := grid G rank low blocked tw cl three cap
  let J := T ×ˢ common G W T
  let t := fun p : V × V => trace (rest G W T) (F p.1 p.2)
  have sub : J.image t ⊆ P := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨j,k⟩ := mem_product.mp hp
    exact cov _ j _ k _ _ (cells _ j _ k)
  have u := card_le_mul_card_image (f:=t) J 3 (fun i _ =>
    bound G rank blocked tw cl three (Ink.stable G tw cl three cap) five cells
      (filter_subset _ J) (fun _ x _ y => (show t _ = i from (mem_filter.mp x).2).trans
        (show t _ = i from (mem_filter.mp y).2).symm))
  have v := card_le_card sub
  rw [show J.card = 3 * (common G W T).card by simp only [J,card_product,three]] at u
  exact ⟨ge,by omega⟩
#print axioms line
#print axioms bound
#print axioms count
end E628.GridCount
