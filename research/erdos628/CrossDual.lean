import CrossCover
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

/-- alpha in terms of the stable-complement vertex-cover formula. -/
noncomputable def alpha (T : Finset V) := T.card - cost G T

omit [DecidableEq V] in
theorem upper (sub : I ⊆ T) (st : Stable G I) : I.card ≤ alpha G T :=
  Nat.le_sub_of_add_le' (price G sub st)

omit [DecidableEq V] in
theorem exchange (K A B : Finset V) :
    ∑ x ∈ A, (aligned G K B x).card = ∑ y ∈ B, (aligned G K A y).card := by
  classical
  let e (x y : V) := G.Adj x y ∧ ∃ a ∈ K, G.Adj x a ∧ G.Adj y a
  have per (x : V) (T : Finset V) : (aligned G K T x).card =
      ∑ y ∈ T, if e x y then 1 else 0 := by
    have eq : T.filter (e x) = aligned G K T x := by ext y;rw [mem_filter,entry]
    rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one]
  simp_rw [per]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  have both (p q : V) : e p q → e q p := by
    rintro ⟨i,a,h,l,r⟩
    exact ⟨i.symm,a,h,r,l⟩
  simp only [show e x y ↔ e y x from ⟨both _ _,both _ _⟩]

variable [Fintype V]

theorem shared (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W)
    (hy : y ∈ far G W K) (hz : z ∈ aligned G K (far G W K) y) :
    Stable G (nb G (common G W K) y ∩ nb G (common G W K) z) := by
  obtain ⟨zy,yz,a,ak,ya,za⟩ := (entry G).mp hz
  apply independent G cap (kw ak) (mem_sdiff.mp (mem_sdiff.mp hy).1).1
    (mem_sdiff.mp (mem_sdiff.mp zy).1).1 ya.symm za.symm yz
  intro t h
  obtain ⟨i,j⟩ := (commonMem G).mp h
  exact (nbMem G).mpr ⟨(mem_sdiff.mp i).1,(j a ak).symm⟩

/-- Common supports of the two endpoints, counted over directed
same-side edges, must carry twelve incidences per internal vertex. -/
theorem demand (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2) :
    12 * (common G W K).card ≤
      ∑ y ∈ far G W K, ∑ z ∈ aligned G K (far G W K) y,
        (nb G (common G W K) y ∩ nb G (common G W K) z).card := by
  have l := sum_le_sum (s:=common G W K) (fun _ i => twelve G rank ns cap kw ck two i)
  rw [sum_const,smul_eq_mul,mul_comm,exchange] at l
  exact l.trans (sum_le_sum (fun _ h => dual G rank ns cap kw ck two h))

theorem simultaneous (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (fam : Family G (W \ K) (common G W K) F) :
    12 * (common G W K).card ≤
      ∑ y ∈ far G W K, ∑ z ∈ aligned G K (far G W K) y,
        alpha G (room (common G W K) F y ∩ room (common G W K) F z) := by
  have sub : common G W K ⊆ W \ K := fun _ i => ((commonMem G).mp i).1
  apply (demand G rank ns cap kw ck two).trans
  apply sum_le_sum
  intro y hy
  apply sum_le_sum
  intro z hz
  exact upper G (inter_subset_inter (supports G fam sub hy)
    (supports G fam sub ((entry G).mp hz).1)) (shared G cap kw hy hz)

#print axioms upper
#print axioms exchange
#print axioms shared
#print axioms demand
#print axioms simultaneous
end E628.Cross
