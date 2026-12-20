import StarProposals
/-! Inverse-area weighting for adaptive accepted tree tapes.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarSurvival
open Finset StarWalk StarHost StarRun StarStop StarLocal StarPrefix
open scoped Classical
noncomputable section
variable {S H I : Type} [Fintype S] {W : S → Finset H} {s : S}

def risk (m : Move W s) :=
  2*m.w.bill m.o m.B + max ((m.L : ℝ)^2*m.w.r^2/(1-StarEdge.pairs m.L*m.w.r))
    ((m.L*(1/size (W s)))^2)

def overhead (m : Move W s) :=
  risk m * (size (W s) / (size (W s)-m.L))^2

def area (W : S → Finset H) (x y : H) (t : S) :=
  if x ∈ W t ∧ y ∈ W t then 1/(size (W t))^2 else 0

theorem count (m : Move W s) (t : S) (h : 0 < m.step.p t) :
    size (W t) = size (W s) - m.L := by
  obtain ⟨a,ha,rfl⟩ := preimage m.q m.next t h
  have inj := (m.w.support m.o m.v m.ρ m.cap m.small a ha).1
  rw [m.free a ha]
  simp only [size,Fintype.card_coe]
  rw [StarHost.erase,card_image_of_injective _ Subtype.val_injective]
  simpa only [size,Fintype.card_coe] using (StarLocal.deletion m.v univ a inj).1

theorem oneMove (m : Move W s) (x y : H) (ne : x ≠ y) :
    mean m.step (area W x y) ≤ area W x y s * (1+overhead m) := by
  let q := size (W s) - m.L
  have hq : 0 < q := sub_pos.mpr m.spare
  have hm := m.w.pos
  have eq : mean m.step (area W x y) =
      StarEdge.mass m.step.p (fun t => x ∈ W t ∧ y ∈ W t) * (1/q^2) := by
    unfold mean StarEdge.mass
    rw [sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rcases (m.step.pos t).eq_or_lt with h|h
    · simp [← h]
    by_cases e : x ∈ W t ∧ y ∈ W t <;> simp [area,e,count m t h,q]
  by_cases a : x ∈ W s ∧ y ∈ W s
  · let u : W s := ⟨x,a.1⟩
    let v : W s := ⟨y,a.2⟩
    have e : StarEdge.mass m.step.p (fun t => x ∈ W t ∧ y ∈ W t) -
        (q/size (W s))^2 ≤ risk m :=
      (abs_le.mp (StarBridge.stays m u v (fun h => ne (congrArg Subtype.val h)))).2
    rw [eq,area,if_pos a]
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp e)
      (by positivity : 0 ≤ 1/q^2)) ?_
    change _ ≤ 1 / size (W s)^2 * (1+risk m*(size (W s)/q)^2)
    apply le_of_eq
    field_simp
    ring
  · rw [area,if_neg a,zero_mul]
    apply le_of_eq
    apply sum_eq_zero
    intro t _
    rcases (m.step.pos t).eq_or_lt with h|h
    · rw [← h,zero_mul]
    have no : ¬(x ∈ W t ∧ y ∈ W t) := fun z =>
      a ⟨StarBridge.shrinks m t h z.1,StarBridge.shrinks m t h z.2⟩
    simp [area,no]

def credit (W : S → Finset H) (x y : H) (B : S → ℝ) (s : S) :=
  area W x y s / Real.exp (B s)

theorem pay (m : Move W s) (x y : H) (ne : x ≠ y) (B : S → ℝ)
    (budget : ∀ t, 0 < m.step.p t → overhead m ≤ B t - B s) :
    mean m.step (credit W x y B) ≤ credit W x y B s := by
  have a : 0 ≤ area W x y s := by unfold area; split <;> positivity
  have b : mean m.step (area W x y) ≤ area W x y s * Real.exp (overhead m) :=
    (oneMove m x y ne).trans (mul_le_mul_of_nonneg_left
      (by rw [add_comm]; exact Real.add_one_le_exp _) a)
  calc
    _ ≤ mean m.step (area W x y) / Real.exp (B s + overhead m) := by
      simp only [mean,div_eq_mul_inv,sum_mul]
      apply sum_le_sum
      intro t _
      rcases (m.step.pos t).eq_or_lt with h|h
      · simp [← h]
      rw [mul_assoc,credit,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ h.le
      have z : 0 ≤ area W x y t := by unfold area; split <;> positivity
      apply mul_le_mul_of_nonneg_left _ z
      simp only [← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith [budget t h]))
    _ ≤ _ := by
      rw [credit, Real.exp_add,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right b (Real.exp_pos (B s)).le]

variable (W : S → Finset H) (M : ℕ → (s : S) → Option (Move W s))
  (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S)

theorem survival (x y : H) (ne : x ≠ y) (B : S → ℝ)
    (n : ℕ) (budget : ∀ j < n, ∀ s, ¬bad Y R s →
      ∀ m, M j s = some m → ∀ t, 0 < m.step.p t → overhead m ≤ B t - B s) :
    mean (stopped (process W M) put Y R s₀ n) (credit W x y B) ≤ credit W x y B s₀ := by
  induction n with
  | zero => simp [stopped,run,mean_pure]
  | succ n ih =>
    rw [stopped,evolve]
    refine le_trans (StarBatch.upper _ _ (credit W x y B) ?_)
      (ih fun j hj => budget j (Nat.lt_succ_of_lt hj))
    intro s
    by_cases h : bad Y R s
    · simp only [stop,h,if_true,mean_const,le_refl]
    simp only [stop,h,if_false,put]
    cases e : M n s with
    | none => simp [process,e,mean_pure]
    | some m =>
      simp only [process,e]
      exact pay m x y ne B (budget n (Nat.lt_succ_self n) s h m e)
end
end StarSurvival
/-! Edge use in the actual union of internal blocks along a random sequence.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarSurvival
open Finset StarWalk StarRun StarLocal StarPrefix StarBatch
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H]

abbrev Hist (S H : Type) := S × (H → Finset H)
structure Turn (W : S → Finset H) (s : S) where
  m : Move W s
  hl : 0 < m.L
  hd : 0 < m.w.D

variable {W : S → Finset H} {s : S}
namespace Turn
variable (t : Turn W s)
def piece := pieceOf t.m t.hl t.hd
def toll := t.piece.ceiling * size (W s)^2
def draw : Law (Hist S H) :=
  push t.m.q (fun a => (t.m.next a,t.piece.graph a))

theorem forecast (x y : H) (ne : x ≠ y) :
    mean t.draw (fun z => if y ∈ z.2 x then 1 else 0) ≤
      area W x y s * t.toll := by
  have h := t.piece.marginal x y ne
  rw [mass_mean,Piece.proposal,pushmean] at h
  rw [draw,pushmean]
  have eq : mean t.m.q (fun a => if y ∈ t.piece.graph a x then 1 else 0) =
      mean t.piece.law (fun a => @ite ℝ (y ∈ t.piece.graph a x)
        (Classical.propDecidable _) 1 0) := by
    refine sum_congr rfl fun a _ => ?_
    by_cases hy : y ∈ t.piece.graph a x <;> simp [hy]; rfl
  refine le_trans eq.le (le_trans h ?_)
  change (if x ∈ W s ∧ y ∈ W s then t.piece.ceiling else 0) ≤ _
  rw [area,toll]
  split
  · have hpos := t.m.w.pos
    apply le_of_eq
    field_simp
  · simp
end Turn

def joinDraw (a b : Hist S H) : Hist S H := (b.1,fun x => a.2 x ∪ b.2 x)

def value (W : S → Finset H) (x y : H) (B Q : S → ℝ) (a : Hist S H) :=
  (if y ∈ a.2 x then (1:ℝ) else 0) + credit W x y B a.1 * Q a.1

structure Pays (t : Turn W s) (B Q : S → ℝ) : Prop where
  inc : ∀ u, 0 < t.m.step.p u → overhead t.m ≤ B u - B s
  debit : ∀ u, 0 < t.m.step.p u → Q u ≤ Q s - Real.exp (B s)*t.toll

omit [Fintype S] [Fintype H] in
theorem credit_nonneg (W : S → Finset H) (x y : H) (B : S → ℝ) (u : S) :
    0 ≤ credit W x y B u := by
  unfold credit area
  split <;> positivity

theorem localStep (t : Turn W s) (x y : H) (ne : x ≠ y) (B Q : S → ℝ)
    (pos : ∀ u, 0 ≤ Q u) (ok : Pays t B Q) (G : H → Finset H) :
    mean t.draw (fun z => value W x y B Q (joinDraw (s,G) z)) ≤
      value W x y B Q (s,G) := by
  let d := Q s - Real.exp (B s)*t.toll
  have h : mean t.m.step (fun u => credit W x y B u * Q u) ≤ credit W x y B s * d := by
    have hd : 0 ≤ d := by
      obtain ⟨u,h⟩ := StarStop.positive_term t.m.step.p (by rw [t.m.step.total]; norm_num)
      exact (pos u).trans (ok.debit u h)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pay t.m x y ne B ok.inc) hd)
    unfold mean
    rw [sum_mul]
    refine sum_le_sum fun u _ => ?_
    rcases (t.m.step.pos u).eq_or_lt with h|h
    · simp [← h]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ok.debit u h) (credit_nonneg W x y B u)) h.le
  have k : mean t.draw (fun z => credit W x y B z.1 * Q z.1) ≤ credit W x y B s * d := by
    rw [Turn.draw,pushmean]
    rw [Move.step,pushmean] at h
    exact h
  let i : ℝ := if y ∈ G x then 1 else 0
  calc
    _ ≤ mean t.draw (fun z => i + (if y ∈ z.2 x then 1 else 0) +
        credit W x y B z.1 * Q z.1) := by
      apply upper
      intro z
      by_cases a : y ∈ G x <;> by_cases b : y ∈ z.2 x <;>
        simp [value,joinDraw,a,b,i]
    _ = i + mean t.draw (fun z => if y ∈ z.2 x then 1 else 0) +
        mean t.draw (fun z => credit W x y B z.1 * Q z.1) := by
      have a := mean_const t.draw i
      simp only [mean,mul_add,sum_add_distrib] at a ⊢
      rw [a]
    _ ≤ i + area W x y s * t.toll + credit W x y B s * d :=
      add_le_add (add_le_add le_rfl (t.forecast x y ne)) k
    _ = _ := by
      change _ = i + credit W x y B s * Q s
      unfold credit d
      field_simp
      ring

/-- A disabled step preserves all data. Such a step can implement freezing at
the first failure by making the disabling predicate persistent. -/
structure Plan (S H : Type) [Fintype S] where
  W : S → Finset H
  start : S
  turn : ℕ → (s : S) → Option (Turn W s)
  B : S → ℝ
  Q : S → ℝ
  pos : ∀ s, 0 ≤ Q s
  ok : ∀ j s t, turn j s = some t → Pays t B Q

namespace Plan
variable (p : Plan S H)

def K (j : ℕ) (a : Hist S H) : Law (Hist S H) :=
  match p.turn j a.1 with
  | none => pureLaw (a.1,fun _ => ∅)
  | some t => t.draw

def paths (n : ℕ) :=
  run (pureLaw (p.start,fun _ => ∅)) p.K (fun _ => joinDraw) n

theorem bound (x y : H) (ne : x ≠ y) (n : ℕ) :
    mean (p.paths n) (value p.W x y p.B p.Q) ≤
      credit p.W x y p.B p.start * p.Q p.start := by
  induction n with
  | zero => simp [paths,run,mean_pure,value]
  | succ n ih =>
    rw [paths,evolve]
    refine le_trans (upper _ _ _ ?_) ih
    rintro ⟨s,G⟩
    change mean (p.K n (s,G)) (fun z => value p.W x y p.B p.Q (joinDraw (s,G) z)) ≤ _
    cases h : p.turn n s with
    | none => simp [K,h,mean_pure,joinDraw,value]
    | some t =>
      simp only [K,h]
      exact localStep t x y ne p.B p.Q p.pos (p.ok n s t h) G

def price := (1 / size (p.W p.start)^2 / Real.exp (p.B p.start)) * p.Q p.start

theorem edge (x y : H) (ne : x ≠ y) (n : ℕ) :
    StarEdge.mass (p.paths n).p (fun z => y ∈ z.2 x) ≤
      if x ∈ p.W p.start ∧ y ∈ p.W p.start then p.price else 0 := by
  rw [mass_mean]
  refine le_trans (upper _ _ (value p.W x y p.B p.Q) ?_) ((p.bound x y ne n).trans ?_)
  · intro a
    have u := mul_nonneg (credit_nonneg p.W x y p.B a.1) (p.pos a.1)
    by_cases h : y ∈ a.2 x <;> simp [value,h,u]
  · unfold credit area price
    split <;> simp
end Plan

omit [Fintype H] in
/-- The remaining vertex count supplies one concrete decreasing budget.
Each move consumes exactly L vertices even for an adaptive choice of L. -/
theorem volumePays (t : Turn W s) (B : S → ℝ) (C : ℝ)
    (inc : ∀ u, 0 < t.m.step.p u → overhead t.m ≤ B u - B s)
    (cost : Real.exp (B s)*t.toll ≤ C*t.m.L) :
    Pays t B (fun u => C*size (W u)) := by
  refine ⟨inc,?_⟩
  intro u hu
  rw [count t.m u hu,mul_sub]
  exact sub_le_sub_left cost _

omit [Fintype S] [Fintype H] in
theorem tollFormula (t : Turn W s) :
    t.toll = max 0 (2*((t.m.L-1 : ℕ) : ℝ)/t.m.w.D +
      fee t.m.w t.m.o * size (W s)^2) := by
  have hp := t.m.w.pos
  change max 0 (2*((t.m.L-1 : ℕ) : ℝ)/(t.m.w.D*size (W s)^2) +
    fee t.m.w t.m.o) * size (W s)^2 = _
  rw [max_mul_of_nonneg _ _ (sq_nonneg _),zero_mul,add_mul,
      div_mul_eq_mul_div]
  congr 2
  rw [mul_div_mul_right _ _ (pow_ne_zero _ hp.ne')]

end
end StarSurvival
/-! Common shuffle, sequential internal proposals and cumulative vertex repairs.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarSurvival
open StarWalk StarRun StarBatch StarLocal StarPrefix Finset
open scoped Classical
noncomputable section
variable {S H T : Type} [Fintype S] [Fintype H] [Fintype T] [Fintype (Equiv.Perm H)]

abbrev Family (S H T : Type) [Fintype S] := T → Equiv.Perm H → Plan S H
abbrev Sample (S H T : Type) := T → Hist S H
abbrev Z (S H T : Type) := Equiv.Perm H × Sample S H T

def kernel (p : Family S H T) (N : T → ℕ) (σ : Equiv.Perm H) :=
  independent fun t => (p t σ).paths (N t)

def unionAt (f : Sample S H T) (x : H) := StarPrefix.removed (fun t => (f t).2) x

structure Masked (p : Family S H T) (A : T → Finset H) (c : T → ℝ) : Prop where
  inside : ∀ t σ u, u ∈ (p t σ).W (p t σ).start → σ u ∈ A t
  cap : ∀ t σ, (p t σ).price ≤ c t

theorem rows (p : Family S H T) (N : T → ℕ) (A : T → Finset H) (c : T → ℝ)
    (ok : Masked p A c) (I : Finset H) (x : H) (hx : x ∉ I) :
    mean (StarMasks.permLaw H) (fun σ => mean (kernel p N σ)
      (fun f => charge I (unionAt f x))) ≤
      I.card * (∑ t, weight (A t) (A t) * c t) := by
  have u := batch univ A A I x hx (kernel p N) (fun _ f => unionAt f x)
    (fun t _ f => (f t).2 x) c (fun _ _ _ => 0)
    (by intro σ f y _ hy; obtain ⟨t,h⟩ := (covered (fun t => (f t).2) x y).mp hy; exact ⟨t,mem_univ _,h⟩)
  have h : ∀ t ∈ (univ : Finset T), ∀ σ y, y ∈ I →
      StarEdge.mass (kernel p N σ).p (fun f => y ∈ (f t).2 x) ≤
        (if σ x ∈ A t ∧ σ y ∈ A t then c t else 0) + (0:ℝ) := by
    intro t _ σ y hy
    have ne : x ≠ y := by rintro rfl; contradiction
    rw [add_zero,mass_mean,kernel]
    refine le_trans (project (fun t => (p t σ).paths (N t)) t
      (fun G => @ite ℝ (y ∈ G.2 x) (Classical.propDecidable _) 1 0)).le ?_
    rw [← mass_mean]
    refine ((p t σ).edge x y ne (N t)).trans ?_
    split
    · next a => rw [if_pos ⟨ok.inside t σ x a.1,ok.inside t σ y a.2⟩]; exact ok.cap t σ
    · split
      · have r : 0 ≤ (p t σ).price :=
          mul_nonneg (by unfold size; positivity) ((p t σ).pos _)
        exact r.trans (ok.cap t σ)
      · exact le_rfl
  simpa [mean] using u h

def loadPair (J : H → Finset H) (n : ℝ) (i : H × H) (z : Z S H T) :=
  (charge (J i.1 ∩ J i.2) (unionAt z.2 i.1) + charge (J i.1 ∩ J i.2) (unionAt z.2 i.2))/n

def centered (p : Family S H T) (N : T → ℕ) (J : H → Finset H)
    (n : ℝ) (i : H × H) (z : Z S H T) :=
  loadPair J n i z - mean (joint (kernel p N)) (loadPair J n i)

theorem pairedPaths (p : Family S H T) (N : T → ℕ) (A : T → Finset H)
    (c : T → ℝ) (ok : Masked p A c) (J : H → Finset H) (a d : H)
    (irr : ∀ x, x ∉ J x) (n : ℝ) (hn : 0 < n) :
    let I := J a ∩ J d
    let r := ∑ t, weight (A t) (A t) * c t
    mean (joint (kernel p N)) (centered p N J n (a,d)) = 0 ∧
    ∀ z : Z S H T, (I.card : ℝ)/n -
      (((J a \ unionAt z.2 a) ∩ (J d \ unionAt z.2 d)).card : ℝ)/n ≤
      2*r*((I.card : ℝ)/n) + centered p N J n (a,d) z := by
  have l := rows p N A c ok (J a ∩ J d) a (fun h => irr a (mem_inter.mp h).1)
  have r := rows p N A c ok (J a ∩ J d) d (fun h => irr d (mem_inter.mp h).2)
  have h := StarBatch.step (kernel p N) (J a) (J d)
    (fun _ f => unionAt f a) (fun _ f => unionAt f d) n
    (∑ t, weight (A t) (A t) * c t) 0 0 hn (by simpa using l) (by simpa using r)
  simp only [add_zero,zero_div] at h
  exact h

def extra (J : ℕ → H → Finset H) (z : ℕ → Z S H T) (u : H) (i : ℕ) : ℝ :=
  ((J i u \ unionAt (z i).2 u) \ J (i+1) u).card

theorem vertexFloor (m : ℕ) (n γ R : ℝ) (hn : 0 < n)
    (J : ℕ → H → Finset H) (p : ℕ → Family S H T) (N : ℕ → T → ℕ)
    (A : ℕ → T → Finset H) (c : ℕ → T → ℝ)
    (z : ℕ → Z S H T) (x r : ℕ → ℝ) (M : H × H → ℕ → ℝ)
    (irr : ∀ j < m, ∀ a, a ∉ J j a)
    (ok : ∀ j < m, Masked (p j) (A j) (c j))
    (rateEq : ∀ j < m, x j = ∑ t, weight (A j t) (A j t) * c j t)
    (rate : ∀ j < m, 0 ≤ x j ∧ 2*x j ≤ 1)
    (one : r 0 = 1) (upd : ∀ j < m, r (j+1) = r j*(1-x j))
    (total : ∀ a, ∑ i ∈ range m, extra J z a i ≤ R)
    (track : ∀ i j, j < m → M i (j+1) - M i j = centered (p j) (N j) (J j) n i (z j))
    (noise : ∀ i j, j ≤ m → |M i j| ≤ γ)
    (start : ∀ a d, 4/5 ≤ ((J 0 a ∩ J 0 d).card : ℝ)/n) :
    ∀ a d j, j ≤ m → 4/5*(r j)^2 - ∑ i ∈ range j, (x i)^2 - 2*R/n - 2*γ ≤
      ((J j a ∩ J j d).card : ℝ)/n := by
  intro a d j hj
  let e := fun i => (extra J z a i + extra J z d i)/n
  let C := fun k => ((J k a ∩ J k d).card : ℝ)/n
  have pos (u : H) (i : ℕ) : 0 ≤ extra J z u i := Nat.cast_nonneg _
  have ep (i) : 0 ≤ e i := div_nonneg (add_nonneg (pos _ _) (pos _ _)) hn.le
  have eb : ∑ i ∈ range j, e i ≤ 2*R/n := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ => ep i)) ?_
    simp only [e,div_eq_mul_inv,← sum_mul,sum_add_distrib]
    rw [two_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add (total a) (total d)) (by positivity)
  have loss (k : ℕ) (hk : k < m) :
      C k - C (k+1) ≤ 2*x k*C k + e k + (M (a,d) (k+1) - M (a,d) k) := by
    let P := fun u => J k u \ unionAt (z k).2 u
    have h : C k - ((P a ∩ P d).card : ℝ)/n ≤
        2*x k*C k + (M (a,d) (k+1) - M (a,d) k) := by
      rw [track _ k hk,rateEq k hk]
      exact (pairedPaths (p k) (N k) (A k) (c k) (ok k hk) (J k) a d (irr k hk) n hn).2 (z k)
    have h' : ((P a ∩ P d).card : ℝ)/n - C (k+1) ≤ e k := by
      unfold C e
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hn.le
      have l : ((P a ∩ P d).card : ℝ) ≤ ((J (k+1) a ∩ J (k+1) d).card : ℝ)
          + extra J z a k + extra J z d k := repair (P a) (P d) _ _
      linarith
    linarith
  have h := StarFive.compensated m C x r e (M (a,d)) γ (start a d) one rate upd
    (fun i _ => ep i) (noise (a,d)) loss j hj
  rw [sum_add_distrib] at h
  change _ ≤ C j
  linarith
end
end StarSurvival
/-! Predictable marks on accepted tapes, including both ends of future
connectors. Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarSurvival
open Finset StarWalk StarRun StarBatch StarLocal StarPrefix Real
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] {W : S → Finset H} {s : S}

def marks (m : Move W s) (L : Finset (Fin m.L)) (a : Tape m.L (W s)) (x : H) :=
  ∃ i ∈ L, (a i).val = x

def hazard (m : Move W s) (L : Finset (Fin m.L)) :=
  (L.card : ℝ) * (m.w.r / (1-StarEdge.pairs m.L*m.w.r))

omit [Fintype S] in
theorem slot (m : Move W s) (i : Fin m.L) (x : W s) :
    StarEdge.mass m.q.p (fun a => a i = x) ≤ m.w.r/(1-StarEdge.pairs m.L*m.w.r) := by
  let p := m.w.raw m.o m.v m.ρ
  have cap := m.w.limit m.o m.v m.ρ m.cap
  have hr := (one_div_pos.mpr (mul_pos m.w.db m.w.pos)).le
  have h := (abs_le.mp (StarEdge.one_after_rejection p.pos p.total hr cap m.small
    i i.isLt x)).2
  have e := cap i i.isLt (fun _ => True) (fun _ => x)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have a : StarEdge.mass p.p (fun a => read m.v i a = x) ≤ m.w.r := by
    have b : StarEdge.mass p.p (fun _ => True) = 1 := by simp [StarEdge.mass,p.total]
    change StarEdge.mass p.p (fun a => True ∧ read m.v i a = x) ≤
      StarEdge.mass p.p (fun _ => True) * m.w.r at e
    simpa only [true_and,b,one_mul] using e
  rw [Move.q,Window.sample,accepted_law]
  have eq : (fun a : Tape m.L (W s) => a i = x) =
      (fun a => read m.v i a = x) := by funext a; simp [StarWalk.read]
  rw [eq]
  have b : m.w.r/(1-StarEdge.pairs m.L*m.w.r) =
      m.w.r + m.w.r*(StarEdge.pairs m.L*m.w.r)/(1-StarEdge.pairs m.L*m.w.r) := by
    have d := sub_pos.mpr m.small
    rw [div_eq_iff d.ne',add_mul,div_mul_cancel₀ _ d.ne']
    ring
  rw [b]
  exact le_trans (sub_le_iff_le_add.mp h) (by rw [add_comm]; exact add_le_add a le_rfl)

omit [Fintype S] in
theorem marked (m : Move W s) (L : Finset (Fin m.L)) (x : H) :
    StarEdge.mass m.q.p (fun a => marks m L a x) ≤ hazard m L := by
  have d := sub_pos.mpr m.small
  have hr : 0 < m.w.r := one_div_pos.mpr (mul_pos m.w.db m.w.pos)
  by_cases hx : x ∈ W s
  · let u : W s := ⟨x,hx⟩
    refine le_trans (StarEdge.cover m.q.pos L _ (fun i a => a i = u) ?_) ?_
    · rintro a ⟨i,hi,h⟩
      exact ⟨i,hi,Subtype.ext h⟩
    · rw [hazard,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i _ => slot m i u
  · have no (a : Tape m.L (W s)) : ¬ marks m L a x := by
      rintro ⟨i,_,rfl⟩
      exact hx (a i).property
    simp only [StarEdge.mass,no,if_false,sum_const_zero,hazard]
    positivity

def slope := Real.exp 1 - 1
theorem slope_pos : 0 < slope := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)

omit [Fintype S] in
theorem bernoulli {V : Type} [Fintype V] (p : Law V) (E : V → Prop) (a h : ℝ)
    (cap : StarEdge.mass p.p E ≤ h) :
    mean p (fun v => exp (a + (if E v then 1 else 0) - slope*h)) ≤ exp a := by
  have k : mean p (fun v => exp (if E v then 1 else 0)) = 1 + StarEdge.mass p.p E * slope := by
    have eq (v : V) : exp (if E v then 1 else 0) = 1 + (if E v then 1 else 0)*slope := by
      by_cases e : E v <;> simp [slope,e]
    rw [mass_mean]
    simp only [mean,eq,mul_add,mul_one,← mul_assoc,sum_add_distrib,← sum_mul,p.total]
  have r : 1 + StarEdge.mass p.p E * slope ≤ exp (slope*h) := by
    linarith [mul_le_mul_of_nonneg_right cap slope_pos.le,Real.add_one_le_exp (slope*h)]
  calc
    _ = mean p (fun v => exp (if E v then 1 else 0)) * (exp a/exp (slope*h)) := by
      unfold mean
      rw [sum_mul]
      apply sum_congr rfl
      intro v _
      dsimp only
      rw [exp_sub,exp_add]
      ring
    _ ≤ _ := by
      rw [k]
      refine le_trans (mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ exp a/exp (slope*h))) ?_
      rw [mul_div_cancel₀ _ (Real.exp_ne_zero _)]

/-- Charge a parent when it is placed, even if its outgoing connector is
processed later. All positions to charge must be known before the tape. -/
structure Recorder (p : Plan S H) where
  L : ℕ → (s : S) → (t : Turn p.W s) → Finset (Fin t.m.L)
  hits : H → S → ℝ
  spent : S → ℝ
  zero : ∀ x, hits x p.start - slope * spent p.start = 0
  step : ∀ j s t, p.turn j s = some t → ∀ a, 0 < t.m.q.p a → ∀ x,
    hits x (t.m.next a) - slope * spent (t.m.next a) ≤
      hits x s - slope * spent s +
      (if marks t.m (L j s t) a x then 1 else 0) - slope * hazard t.m (L j s t)

variable [Fintype H] (p : Plan S H) (r : Recorder p)

def score (x : H) (a : Hist S H) := exp (r.hits x a.1 - slope*r.spent a.1)

theorem exponential (x : H) (n : ℕ) :
    mean (p.paths n) (score p r x) ≤ 1 := by
  induction n with
  | zero => simp [Plan.paths,run,mean_pure,score,r.zero]
  | succ n ih =>
    rw [Plan.paths,evolve]
    refine le_trans (upper _ _ _ ?_) ih
    rintro ⟨s,G⟩
    change mean (p.K n (s,G)) (fun z => score p r x (joinDraw (s,G) z)) ≤ _
    cases h : p.turn n s with
    | none => simp [Plan.K,h,mean_pure,joinDraw,score]
    | some t =>
      simp only [Plan.K,h,Turn.draw,pushmean]
      refine le_trans ?_ (bernoulli t.m.q (fun a => marks t.m (r.L n s t) a x)
        (r.hits x s - slope*r.spent s) _ (marked t.m _ x))
      apply sum_le_sum
      intro a _
      rcases (t.m.q.pos a).eq_or_lt with z|z
      · simp [← z]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (r.step n s t h a z x)) z.le

theorem allVertices (n : ℕ) (u : ℝ) :
    StarEdge.mass (p.paths n).p
      (fun a => ∃ x, u + slope*r.spent a.1 ≤ r.hits x a.1) ≤
      Fintype.card H * exp (-u) := by
  refine (StarEdge.cover (p.paths n).pos univ _
    (fun x a => u + slope*r.spent a.1 ≤ r.hits x a.1)
    (fun _ ⟨x,h⟩ => ⟨x,mem_univ _,h⟩)).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  have b := mul_le_mul_of_nonneg_left (exponential p r x n) (exp_pos (-u)).le
  rw [mul_one] at b
  refine le_trans ?_ b
  unfold StarEdge.mass mean
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  have ha := (p.paths n).pos a
  dsimp only
  rw [mul_left_comm,score,← exp_add]
  split
  · next h => exact le_mul_of_one_le_right ha (Real.one_le_exp_iff.mpr (by linarith))
  · exact mul_nonneg ha (exp_pos _).le
end
end StarSurvival
/-! Sequential trees after one shared shuffle. Later windows may exclude
all previously used edges. Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarSurvival
open StarWalk StarRun StarBatch StarLocal StarPrefix Finset
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H] {b : ℕ}

theorem stepWitness {U V : Type} [Fintype U] [Fintype V] (p : Law U) (K : U → Law V)
    (F : U → V → U) (z : U) (hz : 0 < (advance p K F).p z) :
    ∃ s v, 0 < p.p s ∧ 0 < (K s).p v ∧ F s v = z := by
  unfold advance at hz
  obtain ⟨s,hs⟩ := StarStop.positive_term _ hz
  rcases (p.pos s).eq_or_lt with e|u
  · simp [← e] at hs
  obtain ⟨v,hv⟩ := StarStop.positive_term _ (pos_of_mul_pos_right hs u.le)
  by_cases h : F s v = z
  · exact ⟨s,v,u,by simpa [h] using hv,h⟩
  simp [h] at hv

def Avoid (p : Plan S H) (x y : H) :=
  ∀ j s t, p.turn j s = some t → ∀ hx : x ∈ p.W s, ∀ hy : y ∈ p.W s,
    (⟨y,hy⟩ : p.W s) ∉ t.m.w.N ⟨x,hx⟩

theorem exclude (p : Plan S H) (x y : H) (h : Avoid p x y) (n : ℕ)
    (z : Hist S H) (hz : 0 < (p.paths n).p z) : y ∉ z.2 x := by
  induction n generalizing z with
  | zero =>
    simp [Plan.paths,run,pureLaw] at hz
    split at hz <;> [skip; simp at hz]
    subst z
    simp
  | succ n ih =>
    rw [Plan.paths,run] at hz
    obtain ⟨a,d,ha,hd,rfl⟩ := stepWitness _ _ _ _ hz
    have no := ih a ha
    change y ∉ a.2 x ∪ d.2 x
    rw [mem_union,not_or]
    refine ⟨no,?_⟩
    cases e : p.turn n a.1 with
    | none =>
      simp [Plan.K,e,pureLaw] at hd
      split at hd <;> [skip; simp at hd]
      subst d
      simp
    | some t =>
      simp only [Plan.K,e,Turn.draw] at hd
      obtain ⟨v,_,rfl⟩ := preimage _ _ _ hd
      intro hit
      obtain ⟨hx,hy,u,_⟩ := (mem_filter.mp hit).2
      exact h n a.1 t e hx hy u

structure Serial (S H : Type) [Fintype S] (b : ℕ) where
  init : Hist S H
  tree : Equiv.Perm H → Fin b → Tape b (Hist S H) → Plan S H
  steps : Fin b → ℕ
  A : Fin b → Finset H
  c : Fin b → ℝ
  inside : ∀ σ i f x, x ∈ (tree σ i f).W (tree σ i f).start → σ x ∈ A i
  price : ∀ σ i f, (tree σ i f).price ≤ c i

namespace Serial
variable (q : Serial S H b)
def next (σ : Equiv.Perm H) (j : ℕ) (f : Tape b (Hist S H)) :=
  if h : j < b then (q.tree σ ⟨j,h⟩ f).paths (q.steps ⟨j,h⟩) else pureLaw q.init

def law (σ : Equiv.Perm H) := StarWalk.paths q.init (q.next σ) b

theorem expose (σ : Equiv.Perm H) (i : Fin b) (E : Hist S H → Prop) :
    StarEdge.mass (q.law σ).p (fun f => E (f i)) =
      mean (StarWalk.paths q.init (q.next σ) i) (fun f =>
        StarEdge.mass ((q.tree σ i f).paths (q.steps i)).p E) := by
  have vis : StarEdge.Past (read q.init) (i.val+1) (fun f : Tape b (Hist S H) => E (f i)) := by
    intro f g h
    have a := h i (Nat.lt_succ_self _)
    simp [StarWalk.read] at a
    exact congrArg E a
  rw [law,event_stable _ _ _ _ _ vis i.isLt,mass_mean,StarWalk.paths,evolve]
  apply sum_congr rfl
  intro f _
  dsimp only
  rw [mass_mean]
  simp [next,i.isLt,StarWalk.write]

theorem rowBound (σ : Equiv.Perm H) (i : Fin b) (x y : H) (ne : x ≠ y) :
    StarEdge.mass (q.law σ).p (fun f => y ∈ (f i).2 x) ≤
        if σ x ∈ q.A i ∧ σ y ∈ q.A i then q.c i else 0 := by
  rw [expose q σ i (fun z => y ∈ z.2 x)]
  refine le_trans (upper _ _ (fun _ => if σ x ∈ q.A i ∧ σ y ∈ q.A i then q.c i else 0) ?_)
    (mean_const _ _).le
  intro f
  refine ((q.tree σ i f).edge x y ne (q.steps i)).trans ?_
  split
  · next a => rw [if_pos ⟨q.inside σ i f x a.1,q.inside σ i f y a.2⟩]; exact q.price σ i f
  · split
    · have r : 0 ≤ (q.tree σ i f).price :=
        mul_nonneg (by unfold size; positivity) ((q.tree σ i f).pos _)
      exact r.trans (q.price σ i f)
    · exact le_rfl

theorem history (σ : Equiv.Perm H) (n : ℕ) (f : Tape b (Hist S H))
    (hf : 0 < (StarWalk.paths q.init (q.next σ) n).p f) (i : Fin b) (hi : i.val < n) :
    ∃ g, (∀ k : Fin b, k.val < i.val → f k = g k) ∧
      0 < ((q.tree σ i g).paths (q.steps i)).p (f i) := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [StarWalk.paths,run] at hf
    obtain ⟨a,v,ha,hv,rfl⟩ := stepWitness _ _ _ _ hf
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
    · obtain ⟨g,hg,hp⟩ := ih a ha h
      exact ⟨g,fun k hk => by simp [StarWalk.write,(hk.trans h).ne,hg k hk],
        by simpa [StarWalk.write,h.ne] using hp⟩
    · subst n
      exact ⟨a,fun k hk => by simp [StarWalk.write,hk.ne],
        by simpa [StarWalk.write,next] using hv⟩

theorem disjoint (σ : Equiv.Perm H)
    (avoid : ∀ (i : Fin b) f (j : Fin b), j.val < i.val →
      ∀ x y, y ∈ (f j).2 x → Avoid (q.tree σ i f) x y)
    (f : Tape b (Hist S H)) (hf : 0 < (q.law σ).p f)
    (j i : Fin b) (lt : j.val < i.val) (x : H) :
    Disjoint ((f j).2 x) ((f i).2 x) := by
  obtain ⟨g,hg,hp⟩ := q.history σ b f hf i i.isLt
  apply disjoint_left.mpr
  intro y hy
  rw [hg j lt] at hy
  exact exclude _ x y (avoid i g j lt x y hy) _ _ hp

variable [Fintype (Equiv.Perm H)]
def rate := ∑ i, weight (q.A i) (q.A i) * q.c i

theorem row (I : Finset H) (x : H) (hx : x ∉ I) :
    mean (StarMasks.permLaw H) (fun σ => mean (q.law σ)
      (fun f => charge I (unionAt f x))) ≤ I.card * q.rate := by
  have u := batch univ q.A q.A I x hx q.law (fun _ f => unionAt f x)
    (fun t _ f => (f t).2 x) q.c (fun _ _ _ => 0)
    (by intro σ f y _ hy; obtain ⟨t,h⟩ := (covered (fun t => (f t).2) x y).mp hy; exact ⟨t,mem_univ _,h⟩)
    (by intro t _ σ y hy; rw [add_zero]; exact q.rowBound σ t x y (by rintro rfl; contradiction))
  simpa [mean,rate] using u
end Serial
end
end StarSurvival
/-! Residual windows along sequential batches, with cumulative repair costs.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarSurvival.Serial
open StarWalk StarBatch StarPrefix StarLocal StarHost StarStop Finset
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H] [Fintype (Equiv.Perm H)] {b : ℕ}

def diff (q : Serial S H b) (J : H → Finset H) (n : ℝ) (i : H × H)
    (z : Z S H (Fin b)) := loadPair J n i z - mean (joint q.law) (loadPair J n i)

theorem centeredStep (q : Serial S H b) (J : H → Finset H) (a d : H)
    (irr : ∀ x, x ∉ J x) (n : ℝ) (hn : 0 < n) :
    let I := J a ∩ J d
    mean (joint q.law) (q.diff J n (a,d)) = 0 ∧
    ∀ z : Z S H (Fin b), (I.card : ℝ)/n -
      (((J a \ unionAt z.2 a) ∩ (J d \ unionAt z.2 d)).card : ℝ)/n ≤
      2*q.rate*((I.card : ℝ)/n) + q.diff J n (a,d) z := by
  have l := q.row (J a ∩ J d) a (fun h => irr a (mem_inter.mp h).1)
  have r := q.row (J a ∩ J d) d (fun h => irr d (mem_inter.mp h).2)
  have h := StarBatch.step q.law (J a) (J d)
    (fun _ f => unionAt f a) (fun _ f => unionAt f d) n
    q.rate 0 0 hn (by simpa using l) (by simpa using r)
  simp only [add_zero,zero_div] at h
  exact h

theorem serialFloor (m : ℕ) (n γ R : ℝ) (hn : 0 < n)
    (J : ℕ → H → Finset H) (p : ℕ → Serial S H b)
    (z : ℕ → Z S H (Fin b)) (x r : ℕ → ℝ) (M : H × H → ℕ → ℝ)
    (irr : ∀ j < m, ∀ a, a ∉ J j a)
    (rateEq : ∀ j < m, x j = (p j).rate)
    (rate : ∀ j < m, 0 ≤ x j ∧ 2*x j ≤ 1)
    (one : r 0 = 1) (upd : ∀ j < m, r (j+1) = r j*(1-x j))
    (total : ∀ a, ∑ i ∈ range m, extra J z a i ≤ R)
    (track : ∀ i j, j < m → M i (j+1) - M i j = (p j).diff (J j) n i (z j))
    (noise : ∀ i j, j ≤ m → |M i j| ≤ γ)
    (start : ∀ a d, 4/5 ≤ ((J 0 a ∩ J 0 d).card : ℝ)/n) :
    ∀ a d j, j ≤ m → 4/5*(r j)^2 - ∑ i ∈ range j, (x i)^2 - 2*R/n - 2*γ ≤
      ((J j a ∩ J j d).card : ℝ)/n := by
  intro a d j hj
  let e := fun i => (extra J z a i + extra J z d i)/n
  let C := fun k => ((J k a ∩ J k d).card : ℝ)/n
  have pos (u : H) (i : ℕ) : 0 ≤ extra J z u i := Nat.cast_nonneg _
  have ep (i) : 0 ≤ e i := div_nonneg (add_nonneg (pos _ _) (pos _ _)) hn.le
  have eb : ∑ i ∈ range j, e i ≤ 2*R/n := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ => ep i)) ?_
    simp only [e,div_eq_mul_inv,← sum_mul,sum_add_distrib]
    rw [two_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add (total a) (total d)) (by positivity)
  have loss (k : ℕ) (hk : k < m) :
      C k - C (k+1) ≤ 2*x k*C k + e k + (M (a,d) (k+1) - M (a,d) k) := by
    let P := fun u => J k u \ unionAt (z k).2 u
    have h : C k - ((P a ∩ P d).card : ℝ)/n ≤
        2*x k*C k + (M (a,d) (k+1) - M (a,d) k) := by
      rw [track _ k hk,rateEq k hk]
      exact ((p k).centeredStep (J k) a d (irr k hk) n hn).2 (z k)
    have h' : ((P a ∩ P d).card : ℝ)/n - C (k+1) ≤ e k := by
      unfold C e
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hn.le
      have l : ((P a ∩ P d).card : ℝ) ≤ ((J (k+1) a ∩ J (k+1) d).card : ℝ)
          + extra J z a k + extra J z d k := repair (P a) (P d) _ _
      linarith
    linarith
  have h := StarFive.compensated m C x r e (M (a,d)) γ (start a d) one rate upd
    (fun i _ => ep i) (noise (a,d)) loss j hj
  rw [sum_add_distrib] at h
  change _ ≤ C j
  linarith

theorem window (m : ℕ) (n γ R : ℝ) (hn : 0 < n)
    (J : ℕ → H → Finset H) (p : ℕ → Serial S H b)
    (z : ℕ → Z S H (Fin b)) (x r : ℕ → ℝ) (M : H × H → ℕ → ℝ)
    (irr : ∀ j < m, ∀ a, a ∉ J j a)
    (rateEq : ∀ j < m, x j = (p j).rate)
    (rate : ∀ j < m, 0 ≤ x j ∧ 2*x j ≤ 1)
    (one : r 0 = 1) (upd : ∀ j < m, r (j+1) = r j*(1-x j))
    (total : ∀ a, ∑ i ∈ range m, extra J z a i ≤ R)
    (track : ∀ i j, j < m → M i (j+1) - M i j = (p j).diff (J j) n i (z j))
    (noise : ∀ i j, j ≤ m → |M i j| ≤ γ)
    (start : ∀ a d, 4/5 ≤ ((J 0 a ∩ J 0 d).card : ℝ)/n)

    (W : Finset H) (sym : ∀ a y, y ∈ J m a ↔ a ∈ J m y)
    (D β u B : ℝ) (k : ℕ)
    (pos : 0 < (W.card : ℝ)) (db : 0 < β) (low : β ≤ D-(u+B))
    (base : H → ℝ) (degree : ∀ a, |base a - D| ≤ u)
    (budget : (k : ℝ) ≤ (4/5*(r m)^2 - ∑ i ∈ range m, (x i)^2 - 2*R/n - 2*γ - B)*W.card)
    (single : ∀ a, |frac W (J m a) - base a| ≤ B)
    (pair : ∀ a d, |frac W (J m a ∩ J m d) - ((J m a ∩ J m d).card : ℝ)/n| ≤ B) :
    (∃ w : Window W, w.N = nearGraph W (J m) ∧ w.D = D ∧ w.θ = u+B ∧
      w.β = β ∧ w.k = k) ∧
    ∀ a : H, β * size W ≤ ((part W (J m a)).card : ℝ) := by
  let ref : H ⊕ (H × H) → ℝ := Sum.elim base fun i => ((J m i.1 ∩ J m i.2).card : ℝ)/n
  refine tests W (J m) sym ref D β u B k pos db low degree ?_ ?_
  · intro a d
    have h := serialFloor m n γ R hn J p z x r M irr rateEq rate one upd total track noise start a d m le_rfl
    exact budget.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right h B) pos.le)
  rintro (a|⟨a,d⟩)
  · exact single a
  exact pair a d
end
end StarSurvival.Serial
/-! One stopped trajectory for bounded changes and predictable connector marks.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarSurvival.Serial
open StarWalk StarBatch StarPrefix StarLocal StarStop Finset Real
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H] {b : ℕ}

/-- The state retains the cost of the marked positions on the realized tree. -/
structure Charges (q : Serial S H b) where
  val : Equiv.Perm H → ℕ → H → Hist S H → ℝ
  recd : ∀ σ i f, Recorder (q.tree σ i f)
  agree : ∀ σ i f x z,
    val σ i.val x z = (recd σ i f).hits x z.1 - slope*(recd σ i f).spent z.1

variable {q : Serial S H b} (a : Charges q)
def costTo (σ : Equiv.Perm H) (x : H) (n : ℕ) (f : Tape b (Hist S H)) :=
  ∑ j ∈ range n, a.val σ j x (read q.init j f)

theorem tapeExp (σ : Equiv.Perm H) (x : H) (n : ℕ) (hn : n ≤ b) :
    mean (StarWalk.paths q.init (q.next σ) n) (fun f => exp (costTo a σ x n f)) ≤ 1 := by
  induction n with
  | zero => simp [StarWalk.paths,run,mean_pure,costTo]
  | succ n ih =>
    unfold StarWalk.paths
    rw [evolve]
    refine le_trans (upper _ _ (fun f => exp (costTo a σ x n f)) ?_) (ih (by omega))
    intro f
    let i : Fin b := ⟨n,hn⟩
    have eq (z : Hist S H) : exp (costTo a σ x (n+1) (write n f z)) =
        exp (costTo a σ x n f) * score (q.tree σ i f) (a.recd σ i f) x z := by
      have u : costTo a σ x n (write n f z) = costTo a σ x n f := by
        apply sum_congr rfl
        intro j hj
        rw [before q.init n j (mem_range.mp hj)]
      rw [costTo,sum_range_succ,same q.init n hn]
      change exp (costTo a σ x n (write n f z) + a.val σ i.val x z) = _
      rw [u,a.agree σ i f x z,exp_add]
      rfl
    simp only [eq,next,dif_pos (show n < b from hn)]
    unfold mean
    simp only [mul_left_comm (a := _) (b := exp (costTo a σ x n f)),← mul_sum]
    exact mul_le_of_le_one_right (exp_pos _).le
      (exponential (q.tree σ i f) (a.recd σ i f) x (q.steps i))

variable [Fintype (Equiv.Perm H)]

theorem jointExp (x : H) : mean (joint q.law)
    (fun z => exp (costTo a z.1 x b z.2)) ≤ 1 := by
  rw [disintegrate]
  exact le_trans (upper _ _ (fun _ => 1) (fun σ => tapeExp a σ x b le_rfl))
    (mean_const _ _).le

variable {U I : Type} [Fintype U] [Fintype I]
    (P : ℕ → U → Serial S H b) (A : ∀ j s, Charges (P j s))
    (F : ℕ → U → Z S H (Fin b) → U) (Y : I → U → ℝ) (R : U → ℝ)
    (s₀ : U) (V : H → U → ℝ)

def outer (j : ℕ) (s : U) := joint (P j s).law

def Tracks (A : ∀ j s, Charges (P j s)) (n : ℕ) :=
  ∀ j < n, ∀ s, ¬bad Y R s → ∀ x z, 0 < (outer P j s).p z →
    V x (F j s z) - V x s ≤ costTo (A j s) z.1 x b z.2

omit [Fintype I] in
theorem chainExp (n : ℕ) (start : ∀ x, V x s₀ = 0)
    (track : Tracks P F Y R V A n) (x : H) :
    mean (stopped (outer P) F Y R s₀ n) (fun s => exp (V x s)) ≤ 1 := by
  induction n with
  | zero => simp [stopped,run,mean_pure,start]
  | succ n ih =>
    rw [stopped,evolve]
    refine le_trans (upper _ _ (fun s => exp (V x s)) ?_)
      (ih (fun j hj => track j (Nat.lt_succ_of_lt hj)))
    intro s
    by_cases h : bad Y R s
    · simp [stop,h,mean_const]
    simp only [stop,h,if_false]
    refine le_trans ?_ (mul_le_of_le_one_left (exp_pos (V x s)).le (jointExp (A n s) x))
    unfold mean
    rw [sum_mul]
    apply sum_le_sum
    intro z _
    rcases ((outer P n s).pos z).eq_or_lt with hz|hz
    · change _ ≤ ((outer P n s).p z * _) * _
      simp [← hz]
    dsimp only
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (sub_le_iff_le_add.mp (track n (Nat.lt_succ_self n) s h x z hz))) hz.le

theorem safeBoth (n : ℕ) (c u t w : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (ctl : Control (outer P) F Y R c n) (init : ∀ i, |Y i s₀| + u ≤ R s₀)
    (start : ∀ x, V x s₀ = 0) (track : Tracks P F Y R V A n)
    (small : Fintype.card I * (2 * exp (-t*u + n*((t*c)^2/2))) +
        Fintype.card H * exp (-w) < 1) :
    ∃ s, safeTrace (outer P) F Y R s₀ n s ∧ ∀ x, V x s < w := by
  let p := stopped (outer P) F Y R s₀ n
  have h : StarEdge.mass p.p (fun s => ∃ x, w ≤ V x s) ≤ Fintype.card H * exp (-w) := by
    refine (StarEdge.cover p.pos univ _ (fun x s => w ≤ V x s)
      (fun _ ⟨x,h⟩ => ⟨x,mem_univ _,h⟩)).trans ?_
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    have a := mul_le_mul_of_nonneg_left (chainExp P A F Y R s₀ V n start track x) (exp_pos (-w)).le
    rw [mul_one] at a
    refine le_trans ?_ a
    unfold StarEdge.mass mean
    rw [mul_sum]
    apply sum_le_sum
    intro s _
    dsimp only
    rw [mul_left_comm,← exp_add]
    split
    · exact le_mul_of_one_le_right (p.pos s) (one_le_exp_iff.mpr (by linarith))
    · exact mul_nonneg (p.pos _) (exp_pos _).le
  have lt := lt_of_le_of_lt (add_le_add
    (azuma (outer P) F Y R s₀ c u t n hc ht ctl init) h) small
  by_contra! no
  apply not_le.mpr lt
  rw [← p.total]
  unfold StarEdge.mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  change p.p s ≤ (if bad Y R s then p.p s else 0) +
    (@ite ℝ (∃ x, w ≤ V x s) (Classical.propDecidable _) (p.p s) 0)
  rcases (p.pos s).eq_or_lt with hz|hz
  · simp [← hz]
  by_cases hs : bad Y R s
  · rw [if_pos hs]
    split <;> linarith
  have hh := no s (recover (outer P) F Y R s₀ n s hs hz)
  rw [if_pos hh]
  split <;> linarith

omit [Fintype U] in
theorem controlPairs (J : U → H → Finset H) (M : H × H → U → ℝ)
    (m : ℕ) (n d γ : ℝ) (hn : 0 < n)
    (upd : ∀ j < m, ∀ s, ¬bad M (fun _ => γ) s → ∀ i z,
      M i (F j s z) - M i s = (P j s).diff (J s) n i z)
    (deg : ∀ j < m, ∀ s, ¬bad M (fun _ => γ) s → ∀ z, 0 < (outer P j s).p z →
      ∀ x, ((unionAt z.2 x).card : ℝ) ≤ d) :
    Control (outer P) F M (fun _ => γ) (2*d/n) m := by
  have zero (j) (hj : j < m) (s) (hs : ¬bad M (fun _ => γ) s) (i) :
      mean (outer P j s) (change F (M i) j s) = 0 := by
    let p := outer P j s
    let g := loadPair (S := S) (T := Fin b) (J s) n i
    have h := mean_const p (mean p g)
    change mean p (change F (M i) j s) = 0
    have eq : change F (M i) j s = fun z => g z - mean p g := funext (upd j hj s hs i)
    rw [eq]
    unfold mean at h ⊢
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr h.symm
  constructor
  · intro j hj s hs i z _
    rw [zero j hj s hs i, abs_zero,sub_self]
  · intro j hj s hs i z hz
    rw [zero j hj s hs i, sub_zero,change,upd j hj s hs i z,diff]
    apply centerBound (outer P j s) _ _ _ z hz
    intro v hv
    exact jump (J s) n d hn i (v.1,fun t => (v.2 t).2) (deg j hj s hs v hv)
end
end StarSurvival.Serial
/-! Deterministic attribution of connector incidences to marked positions.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarSurvival
open StarWalk StarRun StarBatch StarPrefix StarLocal StarState Finset
open scoped Classical
noncomputable section
variable {H U : Type} {n L : ℕ}

def flagged (D : Finset U) (g : U → H) (x : H) : ℝ :=
  if ∃ i ∈ D, g i = x then 1 else 0

theorem newMarks (s : State n H) (b : Fin L ↪ Fin n) (a : Tape L (pool s))
    (D : Finset (Fin n)) (fresh : Disjoint D (univ.image b))
    (F : Finset (Fin L)) (x : H) :
    flagged (D ∪ F.image b) (place s b a) x ≤
      flagged D s.2.2 x + if ∃ i ∈ F, (a i).val = x then 1 else 0 := by
  unfold flagged
  split
  · next h =>
    obtain ⟨i,hi,e⟩ := h
    rcases mem_union.mp hi with h|h
    · rw [oldLabel s b a i (disjoint_left.mp fresh h)] at e
      rw [if_pos (show ∃ u ∈ D, s.2.2 u = x from ⟨i,h,e⟩)]
      split <;> norm_num
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      rw [newLabel] at e
      rw [if_pos (show ∃ i ∈ F, (a i).val = x from ⟨k,hk,e⟩)]
      split <;> norm_num
  · split <;> split <;> norm_num

def links (D : Finset U) (g : U → H) (E : U → Finset U) (x : H) :=
  (D.filter fun i => g i = x).biUnion fun i => (E i).image g

theorem linksBound (D : Finset U) (g : U → H) (E : U → Finset U) (x : H)
    (d : ℕ) (inj : Set.InjOn g ↑D) (deg : ∀ i ∈ D, (E i).card ≤ d) :
    ((links D g E x).card : ℝ) ≤ d * flagged D g x := by
  unfold flagged
  split
  · next h =>
    obtain ⟨i,hi,hx⟩ := h
    have sub : links D g E x ⊆ (E i).image g := by
      intro y hy
      obtain ⟨k,hk,hm⟩ := mem_biUnion.mp hy
      obtain ⟨u,v⟩ := mem_filter.mp hk
      have e := inj u hi (v.trans hx.symm)
      exact e ▸ hm
    rw [mul_one]
    exact_mod_cast (card_le_card sub).trans (card_image_le.trans (deg i hi))
  · next h =>
    have e : links D g E x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨k,hk,_⟩ := mem_biUnion.mp hy
      exact h ⟨k,(mem_filter.mp hk).1,(mem_filter.mp hk).2⟩
    simp [e]

variable {S T : Type} [Fintype T]

/-- Corrections outside the connector lists are allowed, but separately paid.
The endpoint schedules may be different for every tree and every batch. -/
theorem connectorTotal (m d : ℕ) (J : ℕ → H → Finset H) (z : ℕ → Z S H T)
    (D : ℕ → T → Finset U) (g : ℕ → T → U → H) (E : ℕ → T → U → Finset U)
    (res : ℕ → H → Finset H) (x : H) (B C : ℝ)
    (inj : ∀ j < m, ∀ t, Set.InjOn (g j t) ↑(D j t))
    (deg : ∀ j < m, ∀ t i, i ∈ D j t → (E j t i).card ≤ d)
    (cover : ∀ j < m, ((J j x \ unionAt (z j).2 x) \ J (j+1) x) ⊆
      (res j x ∪ univ.biUnion fun t => links (D j t) (g j t) (E j t) x))
    (hits : ∑ j ∈ range m, ∑ t, flagged (D j t) (g j t) x ≤ B)
    (other : ∑ j ∈ range m, ((res j x).card : ℝ) ≤ C) :
    ∑ j ∈ range m, extra J z x j ≤ C + d*B := by
  refine le_trans ?_ (add_le_add other (mul_le_mul_of_nonneg_left hits (Nat.cast_nonneg _)))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have lt := mem_range.mp hj
  let G := fun t => links (D j t) (g j t) (E j t) x
  have c : extra J z x j ≤ ((res j x).card : ℝ) + ∑ t, ((G t).card : ℝ) := by
    unfold extra
    exact_mod_cast (card_le_card (cover j lt)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [mul_sum]
  exact c.trans (add_le_add le_rfl (sum_le_sum fun t _ =>
    linksBound _ _ _ x d (inj j lt t) (deg j lt t)))
end
end StarSurvival
/-! Numerical schedule for a nonstationary sequence of windows.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarSurvival
open StarWalk StarRun StarBatch StarPrefix StarLocal StarTree Finset Real
open scoped Classical
noncomputable section
variable {S H : Type} {W : S → Finset H} {s : S}

theorem overheadBound (m : Move W s) (half : 2*(m.L : ℝ) ≤ size (W s))
    (d : ℝ) (hr : risk m ≤ d) (hd : 0 ≤ d) :
    overhead m ≤ 4*d := by
  have hp := sub_pos.mpr m.spare
  have a : size (W s) / (size (W s)-m.L) ≤ 2 := by
    rw [div_le_iff₀ hp]
    linarith
  have b : 0 ≤ size (W s) / (size (W s)-m.L) := div_nonneg m.w.pos.le hp.le
  rw [mul_comm 4]
  exact mul_le_mul hr (by nlinarith : (size (W s) / (size (W s)-m.L))^2 ≤ 4)
    (sq_nonneg _) hd

theorem normalizedFee (t : Turn W s) :
    fee t.m.w t.m.o * size (W s)^2 =
    2 * (∑ i ∈ indices t.m.L,
      ((StarEdge.pairs t.m.L*t.m.w.r/(1-StarEdge.pairs t.m.L*t.m.w.r))/t.m.w.β^2 +
      (t.m.w.rel t.m.o (1/t.m.w.β^2) (t.m.o.par i) + t.m.w.θ/t.m.w.D) *
        (size (W s)^2/vol t.m.w.N))) := by
  rw [fee,mul_assoc,sum_mul]
  apply congrArg (fun z : ℝ => 2 * z)
  refine sum_congr rfl fun i _ => ?_
  rw [cost,add_mul]
  congr 1
  · have r : t.m.w.r^2 * size (W s)^2 = 1 / t.m.w.β^2 := by
      rw [← mul_pow, Window.r]
      have hp := t.m.w.pos
      have hb := t.m.w.db
      field_simp
    generalize StarEdge.pairs t.m.L*t.m.w.r = z
    calc
      _ = (t.m.w.r^2 * size (W s)^2) * (z / (1-z)) := by ring
      _ = _ := by rw [r]; ring
  · ring

variable [Fintype S]
structure Schedule (S H : Type) [Fintype S] where
  W : S → Finset H
  start : S
  turn : ℕ → (s : S) → Option (Turn W s)
  clock : S → ℕ
  len : ℕ
  r : ℕ → ℝ
  c : ℕ → ℝ
  rp : ∀ i, 0 ≤ r i
  cp : ∀ i, 0 ≤ c i
  zero : clock start = 0
  endAt : ∀ u, clock u ≤ len
  progress : ∀ j s t, turn j s = some t → ∀ u, 0 < t.m.step.p u →
      clock u = clock s + 1
  riskCap : ∀ j s t, turn j s = some t → overhead t.m ≤ r (clock s)
  costCap : ∀ j s t, turn j s = some t → t.toll ≤ c (clock s)

namespace Schedule
variable (a : Schedule S H)
def burn (u : S) := ∑ i ∈ range (a.clock u), a.r i
def factor := exp (∑ i ∈ range a.len, a.r i)
def left (u : S) :=
  a.factor * ((∑ i ∈ range a.len, a.c i) - ∑ i ∈ range (a.clock u), a.c i)

def plan : Plan S H where
  W := a.W
  start := a.start
  turn := a.turn
  B := a.burn
  Q := a.left
  pos u := mul_nonneg (exp_pos _).le (sub_nonneg.mpr
    (sum_le_sum_of_subset_of_nonneg (range_mono (a.endAt u)) (fun i _ _ => a.cp i)))
  ok j s t eq := by
    constructor
    · intro u hu
      rw [burn,burn,a.progress j s t eq u hu,sum_range_succ,add_sub_cancel_left]
      exact a.riskCap j s t eq
    · intro u hu
      have h : exp (a.burn s) ≤ a.factor :=
        exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (range_mono (a.endAt s))
          (fun i _ _ => a.rp i))
      have le := mul_le_mul_of_nonneg_left (a.costCap j s t eq) (exp_pos (a.burn s)).le
      have v := le.trans (mul_le_mul_of_nonneg_right h (a.cp (a.clock s)))
      rw [left,left,a.progress j s t eq u hu,sum_range_succ]
      linarith

theorem exactPrice : a.plan.price =
    a.factor * (∑ i ∈ range a.len, a.c i) / size (a.W a.start)^2 := by
  simp only [Plan.price,plan,burn,left,a.zero,range_zero,sum_empty,exp_zero,div_one,sub_zero]
  rw [mul_comm,one_div,← div_eq_mul_inv]
  rfl

theorem shared [Fintype H] (A : Finset H)
    (eq : size (a.W a.start) = (A.card : ℝ)) (ha : 1 < (A.card : ℝ)) :
    weight A A * a.plan.price =
      (1-1/(A.card : ℝ)) * (a.factor * (∑ i ∈ range a.len, a.c i) /
        ((Fintype.card H : ℝ)*(Fintype.card H-1 : ℝ))) := by
  rw [exactPrice,eq]
  have h := cancelMask A 1 (a.factor * (∑ i ∈ range a.len, a.c i)/2) ha
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),one_mul,one_mul] at h
end Schedule
end
end StarSurvival
