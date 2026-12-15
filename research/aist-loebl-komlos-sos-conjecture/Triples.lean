import Twin

/-!
# LKS-08. Packing disjoint paths across a cut

@rafajero with Codex. This formalizes the path selection in §3 of
the LKS-07 written argument for a variable internal deficit.
-/

open SimpleGraph Finset LKS_H2

namespace LKS.Triples

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The three vertices of an ordered path. -/
def vertices (t : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {t.1, t.2.1, t.2.2}

/-- The endpoints are in the first set, and the middle vertex is in the second. -/
def IsCrossTriple (G : SimpleGraph (Fin n)) (H L : Finset (Fin n))
    (t : Fin n × Fin n × Fin n) : Prop :=
  t.1 ∈ H ∧ t.2.1 ∈ L ∧ t.2.2 ∈ H ∧ t.1 ≠ t.2.2 ∧
    G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2

/-- If there are more cross incidences than middle vertices, a middle
vertex has two distinct neighbors on the endpoint side. -/
theorem two_neighbors (H L : Finset (Fin n))
    (many : L.card < ∑ x ∈ H, degIn G L x) :
    ∃ t, IsCrossTriple G H L t := by
  have some : ∃ y ∈ L, 1 < degIn G H y := by
    by_contra! few
    have bound := Finset.sum_le_sum (s := L) (f := fun y => degIn G H y)
      (g := fun _ => 1) few
    rw [sum_degIn_comm G H L] at many
    exact many.not_ge (by simpa using bound)
  obtain ⟨y,hy,more⟩ := some
  rw [degIn_eq_filter] at more
  have pair : ∃ a ∈ H.filter (G.Adj y), ∃ b ∈ H.filter (G.Adj y), a ≠ b := by
    by_contra! no
    exact more.not_ge (card_le_one.mpr no)
  obtain ⟨a,ha,b,hb,ne⟩ := pair
  exact ⟨(a,y,b),(mem_filter.mp ha).1,hy,(mem_filter.mp hb).1,ne,
    (mem_filter.mp ha).2.symm,(mem_filter.mp hb).2⟩

/-- At each step the two endpoint vertices cost six in the lower bound
for incidences, and the middle vertex saves one in the upper bound. -/
theorem select_of_room (s : ℕ) (H L : Finset (Fin n)) (dis : Disjoint H L)
    (degree : ∀ x ∈ H, s + 2 ≤ degIn G L x)
    (room : ∀ j < s, L.card + 5*j < 3*H.card) :
    ∃ t : Fin s → Fin n × Fin n × Fin n,
      (∀ i, IsCrossTriple G H L (t i)) ∧
      Pairwise (fun i j => Disjoint (vertices (t i)) (vertices (t j))) := by
  induction s generalizing H L with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ s ih =>
    have lower : 3*H.card ≤ ∑ x ∈ H, degIn G L x := by
      have bound := Finset.sum_le_sum (s := H) (f := fun _ => 3)
        (g := fun x => degIn G L x) (fun x hx => by have := degree x hx; omega)
      simpa [Nat.mul_comm] using bound
    have many : L.card < ∑ x ∈ H, degIn G L x := by
      have := room 0 (Nat.succ_pos s)
      omega
    obtain ⟨⟨a,y,b⟩,ha,hy,hb,ab,ay,yb⟩ := two_neighbors H L many
    let U := H \ {a,b}
    let V := L.erase y
    have uH : U ⊆ H := sdiff_subset
    have vL : V ⊆ L := erase_subset _ _
    have endpoints : ({a,b} : Finset (Fin n)) ⊆ H :=
      insert_subset ha (singleton_subset_iff.mpr hb)
    have uCard : U.card + 2 = H.card := by
      have h := card_sdiff_add_card_eq_card endpoints
      simpa [U,ab] using h
    have vCard : V.card + 1 = L.card := card_erase_add_one hy
    have degreeV (x : Fin n) (hx : x ∈ U) : s+2 ≤ degIn G V x := by
      have orig := degree x (uH hx)
      have split := degIn_sdiff_add G (singleton_subset_iff.mpr hy) x
      have remove : L \ {y} = V := sdiff_singleton_eq_erase _ _
      rw [remove] at split
      change degIn G V x + degIn G {y} x = degIn G L x at split
      have one : degIn G {y} x ≤ 1 :=
        (card_le_card inter_subset_right).trans (by simp)
      omega
    have roomUV (j : ℕ) (hj : j < s) : V.card + 5*j < 3*U.card := by
      have h := room (j+1) (by omega)
      omega
    obtain ⟨f,steps,separate⟩ := ih U V (Disjoint.mono uH vL dis) degreeV roomUV
    have fresh (i : Fin s) : Disjoint (vertices (a,y,b)) (vertices (f i)) := by
      obtain ⟨first,middle,last,_,_,_⟩ := steps i
      rw [Finset.disjoint_left]
      intro x hx hused
      have endpoints' (z : Fin n) (hz : z ∈ U) : z ≠ a ∧ z ≠ y ∧ z ≠ b := by
        obtain ⟨zh,exclude⟩ := mem_sdiff.mp hz
        exact ⟨fun e => exclude (by simp [e]), fun e => (Finset.disjoint_left.mp dis zh) (e.symm ▸ hy),
          fun e => exclude (by simp [e])⟩
      have middle' (z : Fin n) (hz : z ∈ V) : z ≠ a ∧ z ≠ y ∧ z ≠ b :=
        ⟨fun e => (Finset.disjoint_left.mp dis ha) (e ▸ vL hz), (mem_erase.mp hz).1,
          fun e => (Finset.disjoint_left.mp dis hb) (e ▸ vL hz)⟩
      have excluded : x ≠ a ∧ x ≠ y ∧ x ≠ b := by
        simp only [vertices, mem_insert, mem_singleton] at hused
        rcases hused with rfl | rfl | rfl
        · exact endpoints' _ first
        · exact middle' _ middle
        · exact endpoints' _ last
      simp [vertices,excluded.1,excluded.2.1,excluded.2.2] at hx
    refine ⟨Fin.cons (a,y,b) f,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using
          (show IsCrossTriple G H L (a,y,b) from ⟨ha,hy,hb,ab,ay,yb⟩)
      · simp only [Fin.cons_succ]
        obtain ⟨first,middle,last,rest⟩ := steps j
        exact ⟨uH first,vL middle,uH last,rest⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · exact fun ne => (ne rfl).elim
        · simpa only [Fin.cons_zero,Fin.cons_succ] using fun _ => fresh j'
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simpa only [Fin.cons_zero,Fin.cons_succ] using fun _ => (fresh i').symm
        · simp only [Fin.cons_succ]
          exact fun ne => separate (fun eq => ne (congrArg Fin.succ eq))

/-- Select `s` disjoint high–low–high paths when the low side is no
larger than the high side and each high has at least `s+2` low neighbors. -/
theorem select (s : ℕ) (H L : Finset (Fin n)) (dis : Disjoint H L) (balance : L.card ≤ H.card)
    (degree : ∀ x ∈ H, s+2 ≤ degIn G L x) (large : 5*s < 2*H.card+5) :
    ∃ t : Fin s → Fin n × Fin n × Fin n,
      (∀ i, IsCrossTriple G H L (t i)) ∧
      Pairwise (fun i j => Disjoint (vertices (t i)) (vertices (t j))) :=
  select_of_room s H L dis degree (fun j hj => by omega)

/-- When the two sets contain every neighbor of each high vertex,
the total degree supplies the cross-degree hypothesis. -/
theorem select_of_high_degree (s k leaves : ℕ) (H L : Finset (Fin n))
    (dis : Disjoint H L) (balance : L.card ≤ H.card)
    (cover : ∀ x ∈ H, G.neighborFinset x ⊆ H ∪ L)
    (high : ∀ x ∈ H, k ≤ G.degree x) (order : H.card+s+leaves = k+1)
    (enoughLeaves : 2 ≤ leaves) (large : 5*s < 2*H.card+5) :
    ∃ t : Fin s → Fin n × Fin n × Fin n,
      (∀ i, IsCrossTriple G H L (t i)) ∧
      Pairwise (fun i j => Disjoint (vertices (t i)) (vertices (t j))) := by
  refine select s H L dis balance (fun x hx => ?_) large
  have sub : G.neighborFinset x ∩ H ⊆ H.erase x := by
    intro z hz
    obtain ⟨adj,zh⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp adj).ne.symm,zh⟩
  have inside : degIn G H x ≤ (H.erase x).card := card_le_card sub
  have erased := card_erase_add_one hx
  have total : degIn G (H ∪ L) x = G.degree x := by
    unfold degIn
    rw [inter_eq_left.mpr (cover x hx),card_neighborFinset_eq_degree]
  rw [degIn_union_of_disjoint G dis] at total
  have := high x hx
  omega

/-- The total-degree version for complementary high and low sets. -/
theorem select_of_complement (s k leaves : ℕ) (H : Finset (Fin n))
    (balance : Hᶜ.card ≤ H.card) (high : ∀ x ∈ H, k ≤ G.degree x)
    (order : H.card+s+leaves = k+1) (enoughLeaves : 2 ≤ leaves)
    (large : 5*s < 2*H.card+5) :
    ∃ t : Fin s → Fin n × Fin n × Fin n,
      (∀ i, IsCrossTriple G H Hᶜ (t i)) ∧
      Pairwise (fun i j => Disjoint (vertices (t i)) (vertices (t j))) :=
  select_of_high_degree s k leaves H Hᶜ disjoint_compl_right balance
    (fun x _ => by rw [union_compl]; exact subset_univ _) high order enoughLeaves large

end LKS.Triples
