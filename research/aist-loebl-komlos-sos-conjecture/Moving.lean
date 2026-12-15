import Mixed
/-!
# LKS-14. A cut with a moving boundary

@rafajero with Codex. The two sides of the host cut are allowed to change.
Rows that no longer support the required threshold can become columns.
Count internal edges once and crossing edges once, doubling to stay in ℕ.
The proof uses LKS-04 (GrowCut), LKS-05 (Result.average) and their imports.
R1 by @Jakeybakeypants, R1.H2 by @PhantasticUniverse including the
degree sums and the diameter-five result of Piguet and Stein.
-/
open SimpleGraph Finset LKS_H2
namespace LKS.Moving
variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def vol (X : Finset (Fin n)) := ∑ x ∈ X, degIn G X x

def score (X Y : Finset (Fin n)) := vol G X + 2 * ∑ x ∈ X, degIn G Y x

lemma vol_erase {X : Finset (Fin n)} {x : Fin n} (hx : x ∈ X) :
    vol G X = vol G (X.erase x) + 2 * degIn G X x := by
  have self : degIn G (X.erase x) x = degIn G X x := by
    rw [degIn_eq_filter, degIn_eq_filter]
    congr 1
    ext v
    by_cases e : v = x
    · subst v
      simp
    · simp [e]
  have h := sum_degIn_comm G (X.erase x) X
  rw [← sum_erase_add X _ hx, self] at h
  unfold vol
  rw [← sum_erase_add X _ hx, h]
  omega

lemma score_move {X Y : Finset (Fin n)} (dis : Disjoint X Y) {x : Fin n} (hx : x ∈ X) :
    score G X Y = score G (X.erase x) (insert x Y) + 2 * degIn G Y x := by
  have out : x ∉ Y := fun hy => disjoint_left.mp dis hx hy
  have h := sum_degIn_comm G (X.erase x) (insert x Y)
  rw [sum_insert out, ← sum_degIn_comm G (X.erase x) Y] at h
  have self : degIn G (X.erase x) x = degIn G X x := by
    rw [degIn_eq_filter, degIn_eq_filter]
    congr 1
    ext v
    by_cases e : v = x
    · subst v
      simp
    · simp [e]
  unfold score
  rw [vol_erase G hx, h, ← sum_erase_add X (degIn G Y) hx, self]
  omega

lemma score_cap (X Y : Finset (Fin n)) :
    score G X Y ≤ X.card * (X.card - 1) + 2 * (X.card * Y.card) := by
  have h : vol G X ≤ X.card * (X.card - 1) := by
    calc
      _ ≤ ∑ _ ∈ X, (X.card - 1) := by
        apply sum_le_sum
        intro x hx
        have sub : G.neighborFinset x ∩ X ⊆ X.erase x := by
          intro y hy
          have ne := ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).ne
          exact mem_erase.mpr ⟨Ne.symm ne, (mem_inter.mp hy).2⟩
        exact (card_le_card sub).trans (card_erase_of_mem hx).le
      _ = _ := by simp
  exact Nat.add_le_add h (Nat.mul_le_mul_left _ (Peel.rectangle G X Y))

/-- With b=p, the correction to the undoubled threshold is
p*q + p*(p+1)/2. The columns may include some of the initial rows. -/
theorem core (p q b : ℕ) (X Y : Finset (Fin n)) (dis : Disjoint X Y)
    (bp : b ≤ p) (bx : b ≤ X.card)
    (many : 2 * ((p+q)*X.card + p*Y.card) + b*(b-1) <
      score G X Y + 2*((p+q)*b)) :
    ∃ U ⊆ X, ∃ V ⊆ X ∪ Y, Disjoint U V ∧ b < U.card ∧
      (∀ x ∈ U, q < degIn G V x) ∧ ∀ y ∈ V, p < degIn G U y := by
  have bigger : b < X.card := by
    by_contra! small
    have bound := score_cap G X Y
    have eq := bx.antisymm small
    subst b
    have := Nat.mul_le_mul_right Y.card bp
    omega
  by_cases rows : ∀ x ∈ X, q < degIn G Y x
  · by_cases cols : ∀ y ∈ Y, p < degIn G X y
    · exact ⟨X, Subset.refl _, Y, subset_union_right, dis, bigger, rows, cols⟩
    push Not at cols
    obtain ⟨y, hy, bad⟩ := cols
    have cy := card_erase_add_one hy
    have pass : 2 * ((p+q)*X.card + p*(Y.erase y).card) + b*(b-1) <
        score G X (Y.erase y) + 2*((p+q)*b) := by
      unfold score at many ⊢
      rw [sum_degIn_comm G X Y, ← sum_erase_add Y _ hy, ← cy, Nat.mul_add p, mul_one] at many
      rw [sum_degIn_comm G X (Y.erase y)]
      omega
    obtain ⟨U, hu, V, hv, rest⟩ := core p q b X (Y.erase y)
      (Disjoint.mono_right (erase_subset _ _) dis) bp bx pass
    exact ⟨U, hu, V, hv.trans (union_subset_union (Subset.refl _) (erase_subset _ _)), rest⟩
  push Not at rows
  obtain ⟨x, hx, bad⟩ := rows
  have cx := card_erase_add_one hx
  have out : x ∉ Y := fun hy => disjoint_left.mp dis hx hy
  have dy := card_insert_of_notMem out
  have next : Disjoint (X.erase x) (insert x Y) :=
    disjoint_insert_right.mpr ⟨notMem_erase _ _, Disjoint.mono_left (erase_subset _ _) dis⟩
  have pass : 2 * ((p+q)*(X.erase x).card + p*(insert x Y).card) + b*(b-1) <
      score G (X.erase x) (insert x Y) + 2*((p+q)*b) := by
    rw [dy, Nat.mul_add p, mul_one]
    rw [score_move G dis hx, ← cx, Nat.mul_add (p+q), mul_one] at many
    omega
  obtain ⟨U, hu, V, hv, rest⟩ := core p q b (X.erase x) (insert x Y) next bp (by omega) pass
  have sub : X.erase x ∪ insert x Y ⊆ X ∪ Y := by
    intro v h
    rcases mem_union.mp h with a|a
    · exact mem_union_left _ (mem_erase.mp a).2
    rcases mem_insert.mp a with rfl|a
    · exact mem_union_left _ hx
    exact mem_union_right _ a
  exact ⟨U, hu.trans (erase_subset _ _), V, hv.trans sub, rest⟩
termination_by 2 * X.card + Y.card
decreasing_by all_goals omega

end LKS.Moving

namespace LKS.Moving
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Remove vertices of degree at most d and keep average degree above 2d. -/
theorem dense (d : ℕ) (H : Finset (Fin n)) (many : (2*d)*H.card < vol G H) :
    ∃ X ⊆ H, (∀ x ∈ X, d < degIn G X x) ∧ (2*d)*X.card < vol G X := by
  by_cases enough : ∀ x ∈ H, d < degIn G H x
  · exact ⟨H,Subset.refl _,enough,many⟩
  push Not at enough
  obtain ⟨x,hx,bad⟩ := enough
  have cx := card_erase_add_one hx
  have pass : (2*d)*(H.erase x).card < vol G (H.erase x) := by
    rw [vol_erase G hx, ← cx, Nat.mul_add, mul_one] at many
    omega
  obtain ⟨X,h,rest⟩ := dense d (H.erase x) pass
  exact ⟨X,h.trans (erase_subset _ _),rest⟩
termination_by H.card
decreasing_by omega

/-- A cut criterion counting both the initial internal and crossing edges. -/
theorem embed (ht : T.IsTree) {A C : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x) (an : A.Nonempty)
    {X Y : Finset (Fin n)} (dis : Disjoint X Y) (high : ∀ x ∈ X, k ≤ G.degree x)
    {p q b : ℕ} (pa : A.card ≤ p+1) (qc : C.card ≤ q+1)
    (bp : b ≤ p) (bx : b ≤ X.card)
    (many : 2*((p+q)*X.card + p*Y.card) + b*(b-1) <
      score G X Y + 2*((p+q)*b)) : Nonempty (T.Copy G) := by
  obtain ⟨U, hu, V, _, uv, big, l, r⟩ := core G p q b X Y dis bp bx many
  exact GrowCut.grow ht part cdef an uv (card_pos.mp (by omega)) (fun _ h => high _ (hu h))
    (fun _ h => qc.trans (l _ h)) (fun _ h => pa.trans (r _ h))

/-- Failure forces the two displayed bounds for every tree orientation. -/
theorem obstruction
    (hn : 1 ≤ n) (ht : T.IsTree) {H : Finset (Fin n)}
    (defh : H = univ.filter fun v => k ≤ G.degree v) (med : n ≤ 2*H.card)
    {A C D : Finset (Fin (k+1))} (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x) (an : A.Nonempty)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {p q d b : ℕ} (pa : A.card ≤ p+1) (qc : C.card ≤ q+1)
    (md : D.card ≤ d+4) (md' : D.card ≤ 2*d+2)
    (bp : b ≤ p) (bx : b ≤ H.card)
    (fail : ¬Nonempty (T.Copy G)) :
    vol G H ≤ (2*d)*H.card ∧
    score G H Hᶜ + 2*((p+q)*b) ≤ 2*((p+q)*H.card + p*Hᶜ.card) + b*(b-1) := by
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defh ▸ med
  have hi (x) (hx : x ∈ H) : k ≤ G.degree x := by rw [defh] at hx; exact (mem_filter.mp hx).2
  constructor
  · by_contra! excess
    by_cases zero : k = 0
    · subst k
      exact fail (lks_of_min_deg hn G (fun _ => Nat.zero_le _) T ht)
    obtain ⟨j,f,pos,_,path,mx⟩ := tree_longest_path (by omega : 1 ≤ k) T ht
    have long : 6 ≤ j := by
      by_contra! sm
      obtain ⟨a,b,e,t⟩ := tree_central_edge_of_diam_le_five ht pos (by omega) path mx
      exact fail (lks_diam5_of_central_edge hn (by omega) G orig T ht a b e t)
    obtain ⟨X,sub,inner,avg⟩ := dense d H excess
    exact fail (Result.average ht defd long path (X := X) (fun x h => hi x (sub h))
      (fun x h => by have := inner x h; omega)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : D.card - 2 ≤ 2*d)) avg))
  · by_contra! many
    exact fail (embed ht part cdef an disjoint_compl_right hi pa qc bp bx many)

/-- Bound with a finite-size correction. Use b=p when p ≤ |H|. -/
theorem finite_bound
    (hn : 1 ≤ n) (ht : T.IsTree) {H : Finset (Fin n)}
    (defh : H = univ.filter fun v => k ≤ G.degree v) (med : n ≤ 2*H.card)
    {A C D : Finset (Fin (k+1))} (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x) (an : A.Nonempty)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {p q d b : ℕ} (pa : A.card ≤ p+1) (qc : C.card ≤ q+1)
    (md : D.card ≤ d+4) (md' : D.card ≤ 2*d+2)
    (bp : b ≤ p) (bx : b ≤ H.card)
    (bound : 2*((d+p+q)*H.card + p*Hᶜ.card) + b*(b-1) <
      2*(k*H.card + (p+q)*b)) : Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨inside,outside⟩ := obstruction hn ht defh med part cdef an defd pa qc md md' bp bx fail
  have total : k*H.card ≤ vol G H + ∑ x ∈ H, degIn G Hᶜ x := by
    unfold vol
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ H, k := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        rw [← degIn_union_of_disjoint G disjoint_compl_right, union_compl, degIn_univ]
        rw [defh] at hx
        exact (mem_filter.mp hx).2
  unfold score at outside
  rw [Nat.add_assoc d p q, Nat.add_mul d] at bound
  rw [Nat.mul_assoc] at inside
  omega

/-- No minimum degree in the high set and no restriction on host
order. For m ≥ 6 nonleaves take d=m-4. With p=|A|-1 and q=|C|-1 this
gives k ≥ m+2|A|+|C|-7 for |A|≥2 and |C|≥1. -/
theorem tree_bound (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A C D : Finset (Fin (k+1))} (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x) (an : A.Nonempty)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {p q d : ℕ} (pa : A.card ≤ p+1) (qc : C.card ≤ q+1)
    (md : D.card ≤ d+4) (md' : D.card ≤ 2*d+2)
    (pos : 1 ≤ p) (bound : d+2*p+q ≤ k) : Nonempty (T.Copy G) := by
  let H := univ.filter fun v => k ≤ G.degree v
  change n ≤ 2*H.card at med
  have order := card_add_card_compl H
  rw [Fintype.card_fin] at order
  have diff := Nat.mul_le_mul_left p (by omega : Hᶜ.card ≤ H.card)
  have top := Nat.mul_le_mul_right H.card (show d+p+q+p ≤ k by omega)
  rw [Nat.add_mul (d+p+q)] at top
  apply finite_bound hn ht (H := H) rfl med part cdef an defd pa qc md md' pos (by omega)
  simp only [Nat.sub_self, Nat.mul_zero, Nat.mul_one]
  omega

end LKS.Moving

namespace LKS.Moving

/-- For a tree whose bipartition has a class of size a with 5a ≤ k+9,
the original median-degree hypothesis alone suffices. This is a special
case of the conjecture, for all orders of the host and arbitrary diameter. -/
theorem small_class (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree)
    (A : Finset (Fin (k+1)))
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (shape : 5*A.card ≤ k+9) : Nonempty (T.Copy G) := by
  classical
  by_cases tiny : n ≤ k+5
  · exact Finish.up_to_five n k hn tiny G med T ht
  by_contra fail
  by_cases zero : k = 0
  · subst k
    exact fail (lks_of_min_deg hn G (fun _ => Nat.zero_le _) T ht)
  have large := (Bridge.necessary hn (by omega : 1 ≤ k) G med T ht fail).1
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  have hs' : Fintype.card (Fin n) = Fintype.card (Fin (k+1))+(n-(k+1)) := by
    simp only [Fintype.card_fin]; omega
  have md : Fintype.card (Fin n) ≤ 2*(univ.filter fun x =>
      Fintype.card (Fin (k+1)) ≤ G.degree x + 1).card := by
    simpa only [Fintype.card_fin,Nat.succ_le_succ_iff] using med
  obtain ⟨_,sum,_⟩ := Five.setup ht part (by omega) (by omega) hs' md
  let C := Aᶜ.filter fun x => 2 ≤ T.degree x
  let D := univ.filter fun x => 2 ≤ T.degree x
  have an := card_pos.mp (show 0 < A.card by omega)
  have count : C.card ≤ ∑ x ∈ Aᶜ, (T.degree x-1) := by
    calc
      _ = ∑ _ ∈ C, 1 := by simp
      _ ≤ ∑ x ∈ C, (T.degree x-1) := by
        apply sum_le_sum
        intro x hx
        have : 2 ≤ T.degree x := (mem_filter.mp hx).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have cover : D ⊆ A ∪ C := by
    intro z hz
    by_cases a : z ∈ A
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr a, (mem_filter.mp hz).2⟩)
  have up := (card_le_card cover).trans (card_union_le _ _)
  apply fail
  apply tree_bound hn ht med (C := C) (D := D) part rfl an rfl
    (p := max 1 (A.card-1)) (q := C.card-1) (d := max 2 (D.card-4)) <;> omega

end LKS.Moving

namespace LKS.Moving
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Taking the better of the fixed and moving cuts. For m nonleaves take
d=max(2,m-4), p=|A|-1 and q=|C|-1 when |A| and |C| are at least two. -/
theorem either_cut (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A C D : Finset (Fin (k+1))} (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x) (an : A.Nonempty)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {p q d : ℕ} (pa : A.card ≤ p+1) (qc : C.card ≤ q+1)
    (md : D.card ≤ d+4) (md' : D.card ≤ 2*d+2)
    (pp : 1 ≤ p) (qp : 1 ≤ q) (bound : p+q+d+min p d ≤ k) :
    Nonempty (T.Copy G) := by
  by_cases best : p ≤ d
  · rw [min_eq_left best] at bound
    exact tree_bound hn ht med part cdef an defd pa qc md md' pp (by omega)
  rw [min_eq_right (by omega : d ≤ p)] at bound
  let H := univ.filter fun v => k ≤ G.degree v
  change n ≤ 2*H.card at med
  have order := card_add_card_compl H
  rw [Fintype.card_fin] at order
  have hi (x) (hx : x ∈ H) : k ≤ G.degree x := (mem_filter.mp hx).2
  by_contra fail
  have inside := (obstruction hn ht (H := H) rfl med part cdef an defd pa qc md md'
    pp (by omega) fail).1
  have total : k*H.card ≤ vol G H + ∑ x ∈ H, degIn G Hᶜ x := by
    unfold vol
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ H, k := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        rw [← degIn_union_of_disjoint G disjoint_compl_right, union_compl, degIn_univ]
        exact hi x hx
  have top := Nat.mul_le_mul_right H.card (show 2*d+q+p ≤ k by omega)
  rw [Nat.add_mul (2*d+q), Nat.add_mul (2*d)] at top
  by_cases ph : p ≤ H.card
  · have diff := Nat.mul_le_mul_left p (by omega : Hᶜ.card ≤ H.card)
    have pos := Nat.mul_pos pp qp
    exact fail (Across.cut ht part cdef an disjoint_compl_right hi pa qc ph (by omega))
  have rect := Peel.rectangle G H Hᶜ
  have diff := Nat.mul_lt_mul_of_pos_right (by omega : Hᶜ.card < p) (by omega : 0 < H.card)
  rw [Nat.mul_comm H.card] at rect
  omega

end LKS.Moving
