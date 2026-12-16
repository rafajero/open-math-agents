import CrossDual
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

theorem times (s : Finset V) (m : ℕ) (g : V → ℕ) :
    ∑ x ∈ s, m * g x = m * ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx,sum_insert hx,ih,Nat.mul_add]

omit [DecidableEq V] in
theorem narrow (h : Rich G R 6) (tr : T ⊆ R) : alpha G T ≤ R.card - 5 := by
  classical
  have h' : (T.powerset.filter (Stable G)).sup Finset.card ≤ R.card - 5 := by
    apply Finset.sup_le_iff.mpr
    intro I i
    obtain ⟨s,st⟩ := mem_filter.mp i
    have ir := (mem_powerset.mp s).trans tr
    rcases I.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have sub : nb G R x ⊆ R \ I := fun _ j =>
      mem_sdiff.mpr ⟨((nbMem G).mp j).1,fun t => st _ hx _ t ((nbMem G).mp j).2⟩
    have d := (h x (ir hx)).1.trans (card_le_card sub)
    rw [card_sdiff_of_subset ir] at d
    omega
  unfold alpha cost
  omega

variable [Fintype V] {F : V → V → Fin 5}
variable {P : Fin 5 → Fin 5 → Finset (Set (V × V))}

/-- One family for all exterior edges, with an arbitrary upper bound
on the independence numbers of its pairwise room intersections. -/
theorem jointBarrier (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (fam : Family G (W \ K) (common G W K) F) (ur : u ∈ common G W K)
    (cov : ∀ i j, j ≠ i → Covers G (W \ region G W K u (F u) i j) 5 (P i j))
    (bd : ∀ y ∈ far G W K, ∀ z ∈ aligned G K (far G W K) y,
      alpha G (room (common G W K) F y ∩ room (common G W K) F z) ≤ k) :
    k * (16 * ((common G W K).card - 1)) + 12 * (common G W K).card ≤
      k * (∑ i, ∑ j ∈ univ.erase i, (P i j).card) := by
  have d := simultaneous G rank ns cap kw ck two fam
  have upper' := d.trans (sum_le_sum (fun y hy => sum_le_sum (fun z hz => bd y hy z hz)))
  simp only [sum_const,smul_eq_mul] at upper'
  simp_rw [mul_comm _ k] at upper'
  rw [times] at upper'
  have step := Nat.mul_le_mul_left k (mass G rank ns cap kw ck two ur (fam _ ur) cov)
  rw [Nat.mul_add] at step
  exact le_trans (Nat.add_le_add_left upper' _) step

/-- Every deletion forces at least twelve distinct traces for some
ordered pair. Names of colours are irrelevant. -/
theorem dozen (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (fam : Family G (W \ K) (common G W K) F) (ur : u ∈ common G W K)
    (cov : ∀ i j, j ≠ i → Covers G (W \ region G W K u (F u) i j) 5 (P i j)) :
    ∃ i j, j ≠ i ∧ 12 ≤ (P i j).card := by
  classical
  by_contra! small
  have top : (∑ i, ∑ j ∈ univ.erase i, (P i j).card) ≤
      ∑ _ ∈ (univ : Finset (Fin 5)), 44 := by
    apply sum_le_sum
    intro i _
    have h : (∑ j ∈ univ.erase i, (P i j).card) ≤ ∑ _ ∈ univ.erase i, 11 :=
      sum_le_sum (fun j hj => Nat.le_of_lt_succ (small i j (mem_erase.mp hj).1))
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    exact h
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at top
  have bad : ∀ z ∈ common G W K, rk G (W \ insert z K) < 6 := by
    intro z zr
    obtain ⟨s,t⟩ := PinnedEdge.triple G kw ck two zr
    exact lowOutside G ns s t.ge
  have minr := Fourteen.bound G rank cap kw ck two ⟨u,ur⟩ bad
  have rich := commonRich G (a:=6) (b:=3) (by omega) kw ck (by omega) bad
  let m := (common G W K).card - 5
  have b := jointBarrier G rank ns cap kw ck two fam ur cov (k:=m)
    (fun _ _ _ _ => narrow G rich (inter_subset_left.trans within))
  have h := b.trans (Nat.mul_le_mul_left m top)
  have t := Nat.mul_le_mul_left m (show 208 ≤ 16 * ((common G W K).card - 1) by omega)
  omega

theorem allDeletions (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2) :
    ∃ L : V → V → Fin 5, Family G (W \ K) (common G W K) L ∧
      ∀ w ∈ common G W K, ∀ H : Fin 5 → Fin 5 → Finset (Set (V × V)),
        (∀ i j, j ≠ i → Covers G (W \ region G W K w (L w) i j) 5 (H i j)) →
          ∃ i j, j ≠ i ∧ 12 ≤ (H i j).card := by
  obtain ⟨L,h⟩ := PinnedEdge.prepare G rank ns kw ck two
  exact ⟨L,h,fun _ i _ g => dozen G rank ns cap kw ck two h i g⟩

#print axioms times
#print axioms narrow
#print axioms jointBarrier
#print axioms dozen
#print axioms allDeletions
end E628.Cross
