import StarEqualized
/-! Erdos 743 GL, H1 of #299397 by @science-prince via @hackoria.
Rafael Jerônimo de Lima e Silva with Codex. Uniform drift on the actual calendar. -/
namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {l d K R : ℕ}
def mass (o : Window.Order l) (ρ : ℝ) :=
  ∑ i ∈ range l, ρ^(o.depth i/2)

theorem depth (o : Window.Order l) (ρ : ℝ) (hp : 0 ≤ ρ) (hu : ρ ≤ 1)
    (s : ((range l).filter fun i => o.depth i < 2*R).card ≤ (d+1)^(2*R)) :
    mass o ρ ≤ (d+1:ℝ)^(2*R) + l*ρ^R := by
  calc
    _ ≤ ∑ i ∈ range l, ((if o.depth i < 2*R then (1:ℝ) else 0) + ρ^R) := by
      apply sum_le_sum
      intro i _
      split
      · exact (pow_le_one₀ hp hu).trans (le_add_of_nonneg_right (pow_nonneg hp _))
      · rw [zero_add];exact pow_le_pow_of_le_one hp hu (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
        card_range,mul_one]
      exact add_le_add (by exact_mod_cast s) le_rfl

theorem pairs (h : ℝ) (b : (l:ℝ) ≤ h) :
    2*StarEdge.pairs l ≤ h^2 := by
  rw [StarEdge.pairs_eq]
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

theorem splitCharge (o : Window.Order l) (A γ M B : ℝ)
    (m : 0 < M) (z : (l:ℝ) < M) :
    M*charge o A γ M B/(M-l) =
      l*A^2*(2*StarEdge.pairs l)/(M*(M-l)) + B*mass o (1-γ/4)/(M-l) := by
  unfold charge mass
  simp only [← sum_mul]
  have t := sub_pos.mpr z
  field_simp

theorem single (o : Window.Order l) (A γ M X h : ℝ)
    (ha : 0 ≤ A) (hg : 0 < γ) (gu : γ ≤ 1) (xp : 0 < X)
    (b : (l:ℝ) ≤ h) (room : X ≤ M-l)
    (s : ((range l).filter fun i => o.depth i < 2*R).card ≤ (d+1)^(2*R))
    (P : Prop) [Decidable P] :
    M*charge o A γ M (if P then 0 else A)/(M-l) ≤
      (l:ℝ)*(A^2*h^2/X^2 + A*(1-γ/4)^R/X) +
      (if P then 0 else A*(d+1:ℝ)^(2*R)/X) := by
  have nn : 0 ≤ (l:ℝ) := by positivity
  have m : X ≤ M := by linarith
  have hρ : 0 ≤ 1-γ/4 := by linarith
  rw [splitCharge _ _ _ _ _ (xp.trans_le m) (by linarith),mul_add,add_assoc]
  apply add_le_add
  · rw [← mul_div_assoc,← mul_assoc (l:ℝ) (A^2) (h^2)]
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pairs h b) (by positivity))
      (by positivity) ?_
    rw [sq]
    exact mul_le_mul m room xp.le (xp.trans_le m).le
  split
  · rw [zero_mul,zero_div]; positivity
  have u := depth o _ hρ (by linarith) s
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left u ha) xp room).trans_eq ?_
  ring
end
end StarSum
namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}

def width (d K : ℕ) : ℝ := 1+(d:ℝ)*K
structure Fit (c : Book H k) (d K : ℕ) (α : ℝ) : Prop where
  pos : 0 < c.len
  free : α*size H ≤ c.left c.len
  high : ∀ j < c.len, (c.L j:ℝ) ≤ width d K
  low : (c.len-1)*K ≤ Fintype.card H
  first : c.parent 0 = none
  shallow : ∀ j < c.len, ∀ r : ℕ,
    ((range (c.L j)).filter fun i => (c.ord j).depth i < r).card ≤ (d+1)^r

theorem realFit (G : SimpleGraph (Fin k)) (B : Finset (Fin k))
    (u : Listing G B l f p) (deg : G.maxDegree ≤ d) (a : Calendar p d K (range l) (q+1))
    (J : H → Finset H) (W : Finset H) (v : H) (fit : l ≤ k) (room : l < W.card)
    (α : ℝ) (space : α*size H ≤ (W.card:ℝ)-l) (few : q*K < l) :
    Fit (realBook a u.inj J W v fit room) d K α := by
  refine ⟨Nat.succ_pos _,?_,?_,?_,?_,?_⟩
  · change α*size H ≤ (W.card:ℝ)-((a.past (q+1)).image f).card
    rwa [a.finish,card_image_of_injOn u.inj,card_range]
  · intro j _
    change ((block a j).card:ℝ) ≤ _
    unfold width block
    exact_mod_cast a.high _ (Nat.lt_succ_of_le (min_le_right j q))
  · exact few.le.trans (room.le.trans (card_le_univ _))
  · simp only [realBook,(a.first 0 (Nat.succ_pos _)).mpr rfl,if_true]
  · intro j _ r
    exact (piece a j).shallow (StarConvert.sub a j) (u.degree deg) r

variable {c : Book H k} {α : ℝ}
theorem Fit.room (b : Fit c d K α) (j) (hj : j < c.len) :
    α*size H ≤ c.left j - c.L j := by
  have h : ((c.past j).card:ℝ)+c.L j ≤ (c.past c.len).card := by
    exact_mod_cast (show (c.past j).card+c.L j ≤ (c.past c.len).card from
      (c.add j hj).symm.trans_le (c.monotone _ _ hj le_rfl))
  have f := b.free
  unfold Book.left at *
  linarith

omit [Fintype H] in
theorem sumL (c : Book H k) (j) (hj : j ≤ c.len) :
    ∑ i ∈ range j, (c.L i:ℝ) = (c.past j).card := by
  induction j with
  | zero => simp [c.empty]
  | succ j ih => rw [sum_range_succ,ih (by omega),c.add j hj,Nat.cast_add]

theorem Fit.length (_b : Fit c d K α) : c.len ≤ Fintype.card H := by
  have z : c.len ≤ (c.past c.len).card := by
    have t := sum_le_sum (s := range c.len) fun j hj => (show 1 ≤ c.L j from c.active j (mem_range.mp hj))
    have e : ∑ i ∈ range c.len, c.L i = (c.past c.len).card := by
      exact_mod_cast sumL c c.len le_rfl
    simpa [e] using t
  exact z.trans (c.room.le.trans (card_le_univ _))

omit [Fintype H] in
theorem exceptions (c : Book H k) (e : c.parent 0 = none) (z : ℝ) (hz : 0 ≤ z)
    (j) (hj : j ≤ c.len) :
    (∑ i ∈ range j, if c.parent i = none then 0 else z) ≤ ((c.len-1:ℕ):ℝ)*z := by
  cases j with
  | zero => simp;positivity
  | succ j =>
    rw [sum_range_succ',if_pos e,add_zero]
    calc
      _ ≤ ∑ _i ∈ range j, z := sum_le_sum fun _ _ => by split <;> first | exact hz | exact le_rfl
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_range]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ c.len-1 by omega)) hz

def upper (d K R : ℕ) (A γ α n : ℝ) :=
  A^2*width d K^2/(α^2*n) + A/α*((1-γ/4)^R + (d+1:ℝ)^(2*R)/K)

theorem prefixBound (b : Fit c d K α) (ap : 0 < α) (kp : 0 < K)
    (β γ : ℝ) (bp : 0 < β) (gp : 0 < γ) (gu : γ ≤ 1) (R j : ℕ) (hj : j ≤ c.len) :
    ∑ i ∈ range j, drift c i β γ ≤ upper d K R (scale β) γ α (size H) := by
  let A := scale β
  let n := size H
  have np : 0 < n := by unfold n size;exact_mod_cast b.pos.trans_le b.length
  have ha : 0 < A := by unfold A scale;positivity
  have k' : 0 < (K:ℝ) := by positivity
  have hr : 0 ≤ 1-γ/4 := by linarith
  let D := A^2*width d K^2/(α*n)^2 + A*(1-γ/4)^R/(α*n)
  let E := A*(d+1:ℝ)^(2*R)/(α*n)
  have dp : 0 ≤ D := by unfold D;positivity
  have ep : 0 ≤ E := by unfold E;positivity
  have z : ((c.len-1:ℕ):ℝ) ≤ n/K := (le_div_iff₀ k').mpr (by unfold n size;exact_mod_cast b.low)
  calc
    _ ≤ ∑ i ∈ range j, ((c.L i:ℝ)*D + if c.parent i = none then 0 else E) := by
      apply sum_le_sum
      intro i hi
      have h := (mem_range.mp hi).trans_le hj
      exact single (c.ord i) A γ _ _ _ ha.le gp gu (mul_pos ap np)
        (b.high i h) (b.room i h) (b.shallow i h (2*R)) _
    _ ≤ n*D + n/K*E := by
      rw [sum_add_distrib,← sum_mul,sumL c j hj]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ dp)
        ((exceptions c b.first E ep j hj).trans (mul_le_mul_of_nonneg_right z ep))
      unfold n size;exact_mod_cast (c.monotone _ _ hj le_rfl).trans (c.room.le.trans (card_le_univ _))
    _ = upper d K R A γ α n := by unfold D E upper;field_simp;ring
end
end StarSum

namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}

def exponent (g α h : ℝ) := g^2*α^2/(2*h^2)
theorem tail (g α h n m C I : ℝ)
    (gp : 0 < g) (ap : 0 < α) (hp : 0 < h) (np : 0 < n) (mp : 0 < m)
    (mn : m ≤ n) (ip : I ≤ C*n^2) (large : 12*C < exponent g α h ^ 3*n) :
    I*(2*Real.exp (-(g^2)/(2*m*(h/(α*n))^2))) < 1 := by
  let x := exponent g α h
  let y := g^2/(2*m*(h/(α*n))^2)
  have xp : 0 < x := by unfold x exponent;positivity
  have u : x*n ≤ y := by
    calc
      _ = g^2/(2*n*(h/(α*n))^2) := by unfold x exponent;field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have a := Real.pow_div_factorial_le_exp (x*n) (by positivity) 3
  norm_num [Nat.factorial] at a
  have v := a.trans (Real.exp_le_exp.mpr u)
  rw [neg_div,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),one_mul]
  change I*2 < Real.exp y
  change 12*C < x^3*n at large
  linarith [mul_lt_mul_of_pos_right large (pow_pos np 2)]

structure Numeric (d K R : ℕ) (β γ α g C n : ℝ) : Prop where
  kp : 0 < K
  size : 4 ≤ α*n
  rounding : 2 ≤ γ*(α*n)
  small : width d K^2*scale β ≤ α*n
  drift : upper d K R (scale β) γ α n ≤ 3*g
  tail : 12*C < exponent g α (width d K)^3*n

theorem large (d : ℕ) (β γ α g C : ℝ) (bp : 0 < β) (gp : 0 < γ) (_gu : γ ≤ 1)
    (ap : 0 < α) (p : 0 < g) :
    ∃ K R N : ℕ, ∀ n : ℕ, N ≤ n → Numeric d K R β γ α g C n := by
  let A := scale β
  have a : 0 < A := by unfold A scale;positivity
  obtain ⟨R,r⟩ := exists_pow_lt_of_lt_one (show 0 < g/(A/α) by positivity)
    (show 1-γ/4 < 1 by linarith)
  let P := (d+1:ℝ)^(2*R)
  obtain ⟨K,k⟩ := exists_nat_gt ((A/α)*P/g)
  have kp : 0 < (K:ℝ) := lt_trans (by unfold P;positivity) k
  let h := width d K
  have hp : 0 < h := by unfold h width;positivity
  have e : 0 < exponent g α h := by unfold exponent;positivity
  obtain ⟨N,z⟩ := exists_nat_gt (max (max (max (4/α) (2/(γ*α))) (h^2*A/α))
    (max ((A^2*h^2/g)/α^2) (12*C/exponent g α h^3)))
  refine ⟨K,R,N,fun n hn => ?_⟩
  obtain ⟨u,v⟩ := max_lt_iff.mp (z.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
  obtain ⟨x,y⟩ := max_lt_iff.mp u
  obtain ⟨x,rr⟩ := max_lt_iff.mp x
  obtain ⟨i,j⟩ := max_lt_iff.mp v
  have np := lt_trans (by positivity : 0 < 4/α) x
  refine ⟨by exact_mod_cast kp,by rw [mul_comm];exact ((div_lt_iff₀ ap).mp x).le,
    by rw [← mul_assoc,mul_comm _ (n:ℝ)];exact ((div_lt_iff₀ (mul_pos gp ap)).mp rr).le,
    by rw [mul_comm α];exact ((div_lt_iff₀ ap).mp y).le,?_,
    by rw [mul_comm _ (n:ℝ)];exact (div_lt_iff₀ (pow_pos e _)).mp j⟩
  have u₁ : A^2*h^2/(α^2*n) < g := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [((div_lt_iff₀ p).mp ((div_lt_iff₀ (pow_pos ap 2)).mp i))]
  have u₂ : A/α*(1-γ/4)^R < g := by rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp r
  have u₃ : A/α*(P/K) < g := by
    rw [← mul_div_assoc,div_lt_iff₀ kp,mul_comm g]
    exact (div_lt_iff₀ p).mp k
  change A^2*h^2/(α^2*n) + A/α*((1-γ/4)^R + P/K) ≤ 3*g
  linarith only [u₁,u₂,u₃]
end
end StarSum

namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}

open StarHost
theorem mask (W T : Finset H) (wp : 0 < W.card) :
    |frac W T - frac univ T| ≤ (size H-W.card)/size H := by
  have w : 0 < (W.card:ℝ) := by exact_mod_cast wp
  have m : (W.card:ℝ) ≤ size H := by exact_mod_cast card_le_univ W
  have n := w.trans_le m
  have a : ((W ∩ T).card:ℝ) ≤ W.card := by exact_mod_cast card_le_card inter_subset_left
  have b : ((W ∩ T).card:ℝ) ≤ T.card := by exact_mod_cast card_le_card inter_subset_right
  have c : (W.card:ℝ)+T.card ≤ size H + (W ∩ T).card := by
    exact_mod_cast (show W.card+T.card ≤ Fintype.card H+(W ∩ T).card by
      rw [← card_union_add_card_inter];exact Nat.add_le_add_right (card_le_univ _) _)
  unfold frac
  rw [univ_inter,card_univ]
  change |((W ∩ T).card:ℝ)/W.card-T.card/size H| ≤ _
  rw [show ((W ∩ T).card:ℝ)/W.card-T.card/size H =
    (((W ∩ T).card:ℝ)*size H-T.card*W.card)/(W.card*size H) by field_simp,
    abs_div,abs_of_pos (mul_pos w n),div_le_div_iff₀ (mul_pos w n) n]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ n.le
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right c w.le,
      mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) (W ∩ T).card)]
  linarith [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr m),mul_le_mul_of_nonneg_right b w.le]

structure Regime (β γ α g u D : ℝ) : Prop where
  bp : 0 < β
  gp : 0 < γ
  gu : γ ≤ 1
  ap : 0 < α
  gap : 0 < g
  low : β ≤ D-(u+5*g)
  flat : 4*(2*(u+5*g)/β) ≤ γ/2

variable [Fintype I] {β γ α g u D : ℝ}
theorem budget (c : Book H k) (T : I → Finset H) (b : Fit c d K α)
    (a : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 (size H))
    (sym : ∀ x y, y ∈ c.J x ↔ x ∈ c.J y)
    (deg : ∀ x, |frac univ (c.J x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (c.J x ∩ c.J y))
    (exc : size H-(pool c.start).card ≤ g*size H)
    (lists : Fintype.card I ≤ Fintype.card H ^ 2) :
    ∃ z : Budget c T, z.ref = (fun i => frac univ (sets c T i)) ∧
      z.R c.len ≤ 5*g ∧ (Fintype.card (Tests H I):ℝ)*
        (2*Real.exp (-(z.gap^2)/(2*c.len*z.c^2))) < 1 := by
  have n : 0 < size H := by exact_mod_cast b.pos.trans_le b.length
  have h : 0 < width d K := by unfold width;positivity
  have ap := a.ap
  have gp := a.gp
  have m (j) (hj : j < c.len) : α*size H ≤ c.left j :=
    (b.room j hj).trans (sub_le_self _ (Nat.cast_nonneg _))
  have z (j) (hj : j < c.len) : 0 < c.left j := (mul_pos ap n).trans_le (m j hj)
  have wp : 0 < (pool c.start).card := Nat.zero_lt_of_lt c.room
  let r := fun i => frac univ (sets c T i)
  let cost := fun j => 2*g + ∑ i ∈ range j, drift c i β γ
  let B : Budget c T := {
    ref := r
    D := D
    β := β
    γ := γ
    u := u
    B := 5*g
    K := fun j => ⌊3/2*γ*c.left j⌋₊
    R := cost
    c := width d K/(α*size H)
    gap := g
    sym := sym
    bp := a.bp
    gp := gp
    cp := by positivity
    margin := a.gap
    low := a.low
    flat := a.flat
    degree := deg
    code := by
      intro j hj
      have p := z j hj
      have t := num.rounding.trans (mul_le_mul_of_nonneg_left (m j hj) gp.le)
      refine ⟨by linarith [Nat.lt_floor_add_one (3/2*γ*c.left j)],fun x y => ?_⟩
      change _ ≤ (frac univ (c.J x ∩ c.J y)-5*g)*c.left j
      exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right
        (by linarith [co x y]) p.le)
    small := by
      intro j hj
      have bp := a.bp
      have s : 0 ≤ scale β := by unfold scale;positivity
      rw [← mul_div_assoc,div_le_iff₀ (z j hj)]
      linarith only [mul_le_mul_of_nonneg_right (pairs _ (b.high j hj)) s,
        num.small.trans (m j hj)]
    noise := fun j hj => div_le_div₀ h.le (b.high j hj) (mul_pos ap n) (b.room j hj)
    grow := by intro j _;unfold cost;rw [sum_range_succ];linarith
    bound := by
      intro j hj
      unfold cost
      linarith only [(prefixBound b ap num.kp β γ a.bp gp a.gu R j hj).trans num.drift]
    start := by
      intro i
      have w := (mask (pool c.start) (sets c T i) wp).trans ((div_le_iff₀ n).mpr exc)
      simp only [cost,range_zero,sum_empty,add_zero,r]
      linarith }
  refine ⟨B,rfl,B.bound _ le_rfl,?_⟩
  have j : (Fintype.card (Tests H I):ℝ) ≤ 3*size H^2 := by
    simp only [Tests,Fintype.card_sum,Fintype.card_prod]
    have y : Fintype.card H + Fintype.card H * Fintype.card H + Fintype.card I ≤
        3*Fintype.card H^2 := by nlinarith
    exact_mod_cast y
  exact tail g α _ (size H) _ 3 _ a.gap ap h n (by exact_mod_cast b.pos)
    (by exact_mod_cast b.length) j num.tail
end
end StarSum

namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}

open StarHost
variable [Fintype I]
theorem embed (G : SimpleGraph (Fin k)) (B : Finset (Fin k))
    (tree : G.IsTree) (linked : Linked G B) (ne : B.Nonempty) (deg : G.maxDegree ≤ d)
    (J : H → Finset H) (W : Finset H) (T : I → Finset H)
    {β γ α g u D : ℝ} (a : Regime β γ α g u D)
    (num : Numeric d K R β γ α g 3 (size H))
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (high : ∀ x, |frac univ (J x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J x ∩ J y))
    (exc : size H-W.card ≤ g*size H) (space : α*size H ≤ (W.card:ℝ)-B.card)
    (lists : Fintype.card I ≤ Fintype.card H ^ 2) :
    ∃ s : State k H, Set.InjOn s.2.2 ↑B ∧ (∀ x ∈ B, s.2.2 x ∈ W) ∧
      (pool s).card + B.card = W.card ∧
      (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → s.2.2 y ∈ J (s.2.2 x)) ∧
      ∀ i, |frac (pool s) (Sum.elim (test J) T i) - frac univ (Sum.elim (test J) T i)| < 5*g := by
  obtain ⟨f,p,q,z,full,⟨a'⟩,few⟩ := program tree linked ne deg K
  have fit : B.card ≤ k := by simpa using card_le_univ B
  have room : B.card < W.card := by
    exact_mod_cast (show (B.card:ℝ) < W.card by linarith [num.size])
  obtain ⟨v,_⟩ := card_pos.mp (Nat.zero_lt_of_lt room)
  have b := realFit G B z deg a' J W v fit room α space few
  obtain ⟨w,eq,bd,t⟩ := budget _ T b a num sym high co exc lists
  obtain ⟨s,_,tests,inj,img,sz,adj⟩ := StarFair.tree a' z.inj J W v fit room G B z full T w t
  refine ⟨s,inj,img,sz,adj,fun i => ?_⟩
  have h := tests i
  rw [eq] at h
  exact h.trans_le bd

theorem universal (d : ℕ) (α : ℝ) (ap : 0 < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, ∀ G : SimpleGraph (Fin k),
    ∀ B : Finset (Fin k), G.IsTree → Linked G B → B.Nonempty → G.maxDegree ≤ d →
    ∀ (J : Fin n → Finset (Fin n)) (W : Finset (Fin n)) (t : ℕ),
    (∀ x y, y ∈ J x ↔ x ∈ J y) → (∀ x, (J x).card = t) → 9*n ≤ 10*t →
    (∀ x y, 4/5 ≤ ((J x ∩ J y).card:ℝ)/n) →
    (n:ℝ)-W.card ≤ (n:ℝ)/500 → α*n ≤ (W.card:ℝ)-B.card →
    ∀ (T : I → Finset (Fin n)), Fintype.card I ≤ n^2 →
    ∃ s : State k (Fin n), Set.InjOn s.2.2 ↑B ∧ (∀ x ∈ B, s.2.2 x ∈ W) ∧
      (pool s).card + B.card = W.card ∧
      (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → s.2.2 y ∈ J (s.2.2 x)) ∧
      ∀ i, |frac (pool s) (Sum.elim (test J) T i) - frac univ (Sum.elim (test J) T i)| < 1/100 := by
  obtain ⟨K,R,N,h⟩ := large d (4/5) (1/2) α (1/500) 3 (by norm_num) (by norm_num)
    (by norm_num) ap (by norm_num)
  refine ⟨N,fun n hn k G B tr lk ne deg J W t sym reg high co exc space T lists => ?_⟩
  have num := h n hn
  have sz : size (Fin n) = (n:ℝ) := by simp [size]
  have np : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith [num.size] : 0 < α*n) ap.le
  have hi : 9/10 ≤ (t:ℝ)/n := by
    rw [le_div_iff₀ np];linarith [show 9*(n:ℝ) ≤ 10*t by exact_mod_cast high]
  have a : Regime (4/5) (1/2) α (1/500) 0 (t/n) :=
    ⟨by norm_num,by norm_num,by norm_num,ap,by norm_num,by linarith,by norm_num⟩
  rw [show (1:ℝ)/100 = 5*(1/500) by norm_num]
  exact embed G B tr lk ne deg J W T a (K := K) (R := R) (by rw [sz]; exact num)
    sym (by intro x;simp [frac,reg]) (by
      intro x y
      simp only [frac,univ_inter,card_univ,Fintype.card_fin]
      exact (show (3:ℝ)/2*(1/2)+5*(1/500) ≤ 4/5 by norm_num).trans (by
        have v := co x y
        rw [Subsingleton.elim (instDecidableEqFin n) (fun a b : Fin n => Classical.propDecidable (a = b))] at v
        exact v)) (by rw [sz];linarith) (by rw [sz];exact space) (by simpa)
end
end StarSum

/-! Transfer of the sequential estimates to the balanced law.
Adapted from StarProposals, StarFive, StarAdaptive and StarFrontier.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarFlow
open Finset StarTree StarLocal StarWalk StarHost StarRun StarStop StarPrefix
open scoped Classical
noncomputable section
variable {H S : Type} [Fintype H]
structure Piece (H : Type) where
  W : Finset H
  L : ℕ
  hl : 0 < L
  w : Window W
  hd : 0 < w.D
  o : Window.Order L
  v : W
  ρ : Law W
  bal : StarKernel.Plan w
  B : ℝ
  near : ∀ x, |ρ.p x - (StarKernel.U w).p x| ≤ B*(StarKernel.U w).p x
  cap : ∀ x, ρ.p x ≤ bal.r
  small : StarEdge.pairs L*bal.r < 1

namespace Piece
variable (b : Piece H)
def law := b.bal.sample b.o b.v b.ρ b.cap b.small
def ceiling := max 0 (rate (L := b.L) b.w + b.bal.fee b.o b.B)

def graph (a : Tape b.L b.W) (x : H) : Finset H :=
  univ.filter fun y => ∃ hx : x ∈ b.W, ∃ hy : y ∈ b.W,
    (⟨y,hy⟩ : b.W) ∈ b.w.N ⟨x,hx⟩ ∧
      ∃ i ∈ indices b.L, present b.o b.v ⟨x,hx⟩ ⟨y,hy⟩ i a

def proposal := push b.law b.graph

theorem marginal (x y : H) (ne : x ≠ y) :
    StarEdge.mass b.proposal.p (fun G => y ∈ G x) ≤
      if x ∈ b.W ∧ y ∈ b.W then b.ceiling else 0 := by
  rw [mass_mean,proposal,pushmean,← mass_mean]
  by_cases h : x ∈ b.W ∧ y ∈ b.W
  · rw [if_pos h]
    let u : b.W := ⟨x,h.1⟩
    let z : b.W := ⟨y,h.2⟩
    by_cases e : z ∈ b.w.N u
    · have r := (abs_le.mp (b.bal.anchored b.o b.v b.ρ b.cap b.small b.B b.near b.hd b.hl u z
        (fun eq => ne (congrArg Subtype.val eq)) e)).2
      refine le_trans (StarEdge.mono b.law.pos ?_) (le_trans
        (sub_le_iff_le_add.mp r) ?_)
      · intro a ha
        obtain ⟨_,_,_,t⟩ := (mem_filter.mp ha).2
        exact t
      · rw [add_comm]; exact le_max_right _ _
    · have no (a : Tape b.L b.W) : y ∉ b.graph a x := by
        intro ha
        obtain ⟨_,_,t,_⟩ := (mem_filter.mp ha).2
        exact e t
      simp [StarEdge.mass,no,ceiling]
  · have no (a : Tape b.L b.W) : y ∉ b.graph a x := by
      intro ha
      obtain ⟨hx,hy,_⟩ := (mem_filter.mp ha).2
      exact h ⟨hx,hy⟩
    simp [StarEdge.mass,no,h]
end Piece
def pieceOf {W : S → Finset H} {s : S} (m : StarFair.Move W s)
    (hl : 0 < m.L) (hd : 0 < m.w.D) : Piece H :=
  ⟨W s,m.L,hl,m.w,hd,m.o,m.v,m.ρ,m.bal,m.B,m.start,m.cap,m.small⟩

end
end StarFlow
namespace StarFlow
open StarRun StarLocal StarHost StarWalk StarStop StarPairs Finset
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] {W : S → Finset H} {s : S} (m : StarFair.Move W s)

theorem shrinks (t : S) (h : 0 < m.step.p t) : W t ⊆ W s := by
  obtain ⟨a,ha,rfl⟩ := preimage m.q m.next t h
  rw [m.free a ha,erase_eq]
  exact sdiff_subset

omit [Fintype S] in
theorem avoids (x : W s) (a : Tape m.L (W s)) (ha : 0 < m.q.p a) :
    x.val ∈ W (m.next a) ↔ x ∉ used a := by
  rw [m.free a ha,erase_eq,mem_sdiff,and_iff_right x.property]
  apply not_congr
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    have id : u = x := Subtype.ext e
    exact id ▸ hu
  intro h
  exact mem_image.mpr ⟨x,h,rfl⟩

theorem stays (x y : W s) (ne : x ≠ y) :
    |StarEdge.mass m.step.p (fun t => x.val ∈ W t ∧ y.val ∈ W t) -
      ((size (W s)-m.L)/size (W s))^2| ≤
      2*m.bal.bill m.o m.B + max ((m.L : ℝ)^2*m.bal.r^2/(1-StarEdge.pairs m.L*m.bal.r))
      ((m.L*(1/size (W s)))^2) := by
  have eq : StarEdge.mass m.step.p (fun t => x.val ∈ W t ∧ y.val ∈ W t) =
      StarEdge.mass m.q.p (fun a => x ∉ used a ∧ y ∉ used a) := by
    rw [mass_mean,mass_mean,StarFair.Move.step,pushmean]
    apply sum_congr rfl
    intro a _
    rcases (m.q.pos a).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    simp only [avoids m x a h,avoids m y a h]
    by_cases z : x ∉ used a ∧ y ∉ used a <;> simp [z]
  rw [eq]
  exact m.bal.retention m.o m.v m.ρ m.cap m.small m.B m.start x y ne

end
end StarFlow
namespace StarFlow
open Finset StarWalk StarHost StarRun StarStop StarLocal StarPrefix
open scoped Classical
noncomputable section
variable {S H I : Type} [Fintype S] {W : S → Finset H} {s : S}

def risk (m : StarFair.Move W s) :=
  2*m.bal.bill m.o m.B + max ((m.L : ℝ)^2*m.bal.r^2/(1-StarEdge.pairs m.L*m.bal.r))
    ((m.L*(1/size (W s)))^2)

def overhead (m : StarFair.Move W s) :=
  risk m * (size (W s) / (size (W s)-m.L))^2

def area (W : S → Finset H) (x y : H) (t : S) :=
  if x ∈ W t ∧ y ∈ W t then 1/(size (W t))^2 else 0

theorem count (m : StarFair.Move W s) (t : S) (h : 0 < m.step.p t) :
    size (W t) = size (W s) - m.L := by
  obtain ⟨a,ha,rfl⟩ := preimage m.q m.next t h
  have inj := (m.bal.support m.o m.v m.ρ m.cap m.small a ha).1
  rw [m.free a ha]
  simp only [size,Fintype.card_coe]
  rw [StarHost.erase,card_image_of_injective _ Subtype.val_injective]
  simpa only [size,Fintype.card_coe] using (StarLocal.deletion m.v univ a inj).1

theorem oneMove (m : StarFair.Move W s) (x y : H) (ne : x ≠ y) :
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
      (abs_le.mp (stays m u v (fun h => ne (congrArg Subtype.val h)))).2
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
      a ⟨shrinks m t h z.1,shrinks m t h z.2⟩
    simp [area,no]

def credit (W : S → Finset H) (x y : H) (B : S → ℝ) (s : S) :=
  area W x y s / Real.exp (B s)

theorem pay (m : StarFair.Move W s) (x y : H) (ne : x ≠ y) (B : S → ℝ)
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

variable (W : S → Finset H) (M : ℕ → (s : S) → Option (StarFair.Move W s))
  (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S)

theorem survival (x y : H) (ne : x ≠ y) (B : S → ℝ)
    (n : ℕ) (budget : ∀ j < n, ∀ s, ¬bad Y R s →
      ∀ m, M j s = some m → ∀ t, 0 < m.step.p t → overhead m ≤ B t - B s) :
    mean (stopped (StarFair.process W M) put Y R s₀ n) (credit W x y B) ≤ credit W x y B s₀ := by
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
    | none => simp [StarFair.process,e,mean_pure]
    | some m =>
      simp only [StarFair.process,e]
      exact pay m x y ne B (budget n (Nat.lt_succ_self n) s h m e)
end
end StarFlow
/-! Edge use in the actual union of internal blocks along a random sequence.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarFlow
open Finset StarWalk StarRun StarLocal StarPrefix StarBatch
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H]

abbrev Hist (S H : Type) := S × (H → Finset H)
structure Turn (W : S → Finset H) (s : S) where
  m : StarFair.Move W s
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
    rw [StarFair.Move.step,pushmean] at h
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
      t.m.bal.fee t.m.o t.m.B * size (W s)^2) := by
  have hp := t.m.w.pos
  change max 0 (2*((t.m.L-1 : ℕ) : ℝ)/(t.m.w.D*size (W s)^2) +
    t.m.bal.fee t.m.o t.m.B) * size (W s)^2 = _
  rw [max_mul_of_nonneg _ _ (sq_nonneg _),zero_mul,add_mul,
      div_mul_eq_mul_div]
  congr 2
  rw [mul_div_mul_right _ _ (pow_ne_zero _ hp.ne')]

end
end StarFlow
/-! Common shuffle, sequential internal proposals and cumulative vertex repairs.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarFlow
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
end StarFlow
/-! Predictable marks on accepted tapes, including both ends of future
connectors. Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarFlow
open Finset StarWalk StarRun StarBatch StarLocal StarPrefix Real
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] {W : S → Finset H} {s : S}

def marks (m : StarFair.Move W s) (L : Finset (Fin m.L)) (a : Tape m.L (W s)) (x : H) :=
  ∃ i ∈ L, (a i).val = x

def hazard (m : StarFair.Move W s) (L : Finset (Fin m.L)) :=
  (L.card : ℝ) * (m.bal.r / (1-StarEdge.pairs m.L*m.bal.r))

omit [Fintype S] in
theorem slot (m : StarFair.Move W s) (i : Fin m.L) (x : W s) :
    StarEdge.mass m.q.p (fun a => a i = x) ≤ m.bal.r/(1-StarEdge.pairs m.L*m.bal.r) := by
  let p := m.bal.raw m.o m.v m.ρ
  have cap := m.bal.limit m.o m.v m.ρ m.cap
  have hr := m.bal.rp.le
  have h := (abs_le.mp (StarEdge.one_after_rejection p.pos p.total hr cap m.small
    i i.isLt x)).2
  have e := cap i i.isLt (fun _ => True) (fun _ => x)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have a : StarEdge.mass p.p (fun a => read m.v i a = x) ≤ m.bal.r := by
    have b : StarEdge.mass p.p (fun _ => True) = 1 := by simp [StarEdge.mass,p.total]
    change StarEdge.mass p.p (fun a => True ∧ read m.v i a = x) ≤
      StarEdge.mass p.p (fun _ => True) * m.bal.r at e
    simpa only [true_and,b,one_mul] using e
  rw [StarFair.Move.q,StarKernel.Plan.sample,accepted_law]
  have eq : (fun a : Tape m.L (W s) => a i = x) =
      (fun a => read m.v i a = x) := by funext a; simp [StarWalk.read]
  rw [eq]
  have b : m.bal.r/(1-StarEdge.pairs m.L*m.bal.r) =
      m.bal.r + m.bal.r*(StarEdge.pairs m.L*m.bal.r)/(1-StarEdge.pairs m.L*m.bal.r) := by
    have d := sub_pos.mpr m.small
    rw [div_eq_iff d.ne',add_mul,div_mul_cancel₀ _ d.ne']
    ring
  rw [b]
  exact le_trans (sub_le_iff_le_add.mp h) (by rw [add_comm]; exact add_le_add a le_rfl)

omit [Fintype S] in
theorem marked (m : StarFair.Move W s) (L : Finset (Fin m.L)) (x : H) :
    StarEdge.mass m.q.p (fun a => marks m L a x) ≤ hazard m L := by
  have d := sub_pos.mpr m.small
  have hr : 0 < m.bal.r := m.bal.rp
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
StarFair.processed later. All positions to charge must be known before the tape. -/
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
end StarFlow
/-! Sequential trees after one shared shuffle. Later windows may exclude
all previously used edges. Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarFlow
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
end StarFlow
/-! Residual windows along sequential batches, with cumulative repair costs.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarFlow.Serial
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
end StarFlow.Serial
/-! One stopped trajectory for bounded changes and predictable connector marks.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarFlow.Serial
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
end StarFlow.Serial
namespace StarFlow
open StarWalk StarRun StarBatch StarPrefix StarLocal StarTree Finset Real
open scoped Classical
noncomputable section
variable {S H : Type} {W : S → Finset H} {s : S}

theorem overheadBound (m : StarFair.Move W s) (half : 2*(m.L : ℝ) ≤ size (W s))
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
end StarFlow

namespace StarFlow
open StarRates StarLocal Finset StarWalk Real StarStop
open scoped Classical
noncomputable section
variable {S H : Type} {W : S → Finset H} {s : S}
theorem localRisk (z : StarFair.Move W s) (A b : ℝ)
    (half : 2*(z.L : ℝ) ≤ size (W s))
    (atom : z.bal.r ≤ A / size (W s))
    (small : StarEdge.pairs z.L * z.bal.r ≤ 1/2)
    (bill : z.bal.bill z.o z.B ≤ b) (bp : 0 ≤ b) :
    overhead z ≤ riskRate A z.L (size (W s)) b := by
  let m := size (W s)
  let l := (z.L : ℝ)
  have rp : 0 < z.bal.r := z.bal.rp
  have sq : l^2*z.bal.r^2 ≤ A^2*(l/m)^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le atom 2) (sq_nonneg l)).trans ?_
    exact le_of_eq (by unfold m; ring)
  have qr : l^2*z.bal.r^2/(1-StarEdge.pairs z.L*z.bal.r) ≤ 2*A^2*(l/m)^2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-StarEdge.pairs z.L*z.bal.r)).mpr
    nlinarith [mul_le_mul_of_nonneg_left small (show 0 ≤ A^2*(l/m)^2 by positivity)]
  let d := 2*b + (2*A^2+1)*(l/m)^2
  have dd : 0 ≤ d := by unfold d; positivity
  have hd : risk z ≤ d := by
    unfold risk d
    apply add_le_add (by linarith)
    apply max_le
    · change l^2*z.bal.r^2/(1-StarEdge.pairs z.L*z.bal.r) ≤ _
      linarith [sq_nonneg (l/m)]
    · change (l*(1/m))^2 ≤ _
      rw [show l*(1/m) = l/m by ring]
      nlinarith [show 0 ≤ A^2*(l/m)^2 by positivity,show l*(1/m) = l/m by ring]
  refine (overheadBound z half d hd dd).trans ?_
  exact le_of_eq (by unfold d riskRate m l; ring)

theorem localCost (z : Turn W s) (D F : ℝ) (dp : 0 < D) (low : D ≤ z.m.w.D)
    (feeCap : z.m.bal.fee z.m.o z.m.B * size (W s)^2 ≤ F) (fp : 0 ≤ F) :
    z.toll ≤ costRate D z.m.L F := by
  rw [tollFormula]
  unfold costRate
  exact max_le (by positivity) (add_le_add (div_le_div_of_nonneg_left (by positivity) dp low) feeCap)

variable {U S H : Type} [Fintype U] [Fintype S] [Fintype H] [Nonempty H]
    [Fintype (Equiv.Perm H)] {b : ℕ}
    (P : ℕ → U → Serial S H b) (A : ∀ j s, Serial.Charges (P j s))
    (F : ℕ → U → Z S H (Fin b) → U) (s₀ : U) (V : H → U → ℝ)

theorem simultaneous (J : U → H → Finset H) (M : H × H → U → ℝ)
    (T : ℕ) (d γ : ℝ) (tp : 0 < T) (dp : 0 < d)
    (zero : ∀ i, M i s₀ = 0) (start : ∀ x, V x s₀ = 0)
    (upd : ∀ j < T, ∀ s, ¬bad M (fun _ => γ) s → ∀ i z,
      M i (F j s z) - M i s = (P j s).diff (J s) (Fintype.card H) i z)
    (deg : ∀ j < T, ∀ s, ¬bad M (fun _ => γ) s → ∀ z, 0 < (Serial.outer P j s).p z →
      ∀ x, ((unionAt z.2 x).card : ℝ) ≤ d)
    (track : Serial.Tracks P F M (fun _ => γ) V A T)
    (margin : (2*d/Fintype.card H)*√(2*T*log (8*(Fintype.card (H × H) : ℝ))) ≤ γ) :
    ∃ s, safeTrace (Serial.outer P) F M (fun _ => γ) s₀ T s ∧
      ∀ x, V x s < log (4*Fintype.card H) := by
  let n := (Fintype.card H : ℝ)
  have np : 0 < n := by unfold n; exact_mod_cast (Fintype.card_pos (α := H))
  let c := 2*d/n
  have cp : 0 < c := by unfold c; positivity
  have gp : 0 ≤ γ := le_trans (mul_nonneg cp.le (sqrt_nonneg _)) margin
  have ip : (1:ℝ) ≤ Fintype.card (H × H) := by
    exact_mod_cast (show 1 ≤ Fintype.card (H × H) from Fintype.card_pos)
  exact Serial.safeBoth P A F M (fun _ => γ) s₀ V T c γ (γ/(T*c^2)) (log (4*n)) cp
    (by positivity) (Serial.controlPairs P F J M T n d γ np upd deg)
    (fun i => by simp [zero]) start track
    ((StarMargin.numeric T _ n c γ tp ip np cp margin).trans_lt (by norm_num))

end
end StarFlow

namespace StarRunE
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)

def go (j : ℕ) (s : State k H) : Option (Turn pool s) :=
  if h : b.Good j s then
    some ⟨turn h.1 h.2.1 (b.cell h).choose,p.active _ h.1,(b.cell h).choose.dp⟩ else none

omit [Fintype H] in
theorem forget (j : ℕ) (s : State k H) :
    (go b j s).map Turn.m = b.chooseMove j s := by
  unfold go Budget.chooseMove
  split <;> rfl

def cap (j : ℕ) (F : ∀ s : State k H, Turn pool s → ℝ) : ℝ :=
  max 0 (univ.sup' (show (univ : Finset (State k H)).Nonempty from ⟨p.start,mem_univ _⟩)
    fun s => ((go b j s).map (F s)).getD 0)

theorem atCap (j : ℕ) (s : State k H) (t : Turn pool s) (e : go b j s = some t)
    (F : ∀ s : State k H, Turn pool s → ℝ) : F s t ≤ cap b j F := by
  have q := le_sup' (fun u => ((go b j u).map (F u)).getD 0) (mem_univ s)
  simp only [e,Option.map_some,Option.getD_some] at q
  exact q.trans (le_max_right _ _)

theorem capBound (j : ℕ) (F : ∀ s : State k H, Turn pool s → ℝ) (z : ℝ)
    (zp : 0 ≤ z) (h : ∀ s t, go b j s = some t → F s t ≤ z) :
    cap b j F ≤ z := by
  refine max_le zp (sup'_le _ _ (fun s _ => ?_))
  cases e : go b j s with
  | none => exact zp
  | some t => exact h s t e

theorem clock {j : ℕ} {s : State k H} {t : Turn pool s} (e : go b j s = some t) :
    s.1.val = j ∧ j < p.len ∧ ∀ u, 0 < t.m.step.p u → u.1.val = j+1 := by
  unfold go at e
  split at e
  · rename_i h
    cases e
    refine ⟨h.2.1.1,h.1,fun u hu => ?_⟩
    obtain ⟨x,_,rfl⟩ := StarRun.preimage _ _ _ hu
    exact congrArg Nat.succ h.2.1.1
  contradiction

def sched : Schedule (State k H) H where
  W := pool
  start := p.start
  turn := go b
  clock := fun s => min s.1.val p.len
  len := p.len
  r := fun j => cap b j (fun _ t => overhead t.m)
  c := fun j => cap b j (fun _ t => t.toll)
  rp := fun _ => le_max_left _ _
  cp := fun _ => le_max_left _ _
  zero := by simp [p.zero]
  endAt := fun _ => min_le_right _ _
  progress := by
    intro j s t e u hu
    obtain ⟨a,d,f⟩ := clock b e
    rw [f _ hu,a];omega
  riskCap := by
    intro j s t e
    obtain ⟨a,d,_⟩ := clock b e
    rw [a,min_eq_left d.le]
    exact atCap b j s t e (fun _ t => overhead t.m)
  costCap := by
    intro j s t e
    obtain ⟨a,d,_⟩ := clock b e
    rw [a,min_eq_left d.le]
    exact atCap b j s t e (fun _ t => t.toll)

def law (j : ℕ) := (sched b).plan.paths j

theorem project (n : ℕ) (f : State k H → ℝ) :
    mean (law b n) (fun x => f x.1) =
    mean (stopped (process pool b.chooseMove) put b.Y b.radius p.start n) f := by
  induction n generalizing f with
  | zero => simp [law,Plan.paths,stopped,run,mean_pure,sched,Schedule.plan]
  | succ n ih =>
    unfold law Plan.paths stopped
    rw [evolve,evolve]
    refine Eq.trans ?_ (ih _)
    refine sum_congr rfl ?_
    rintro ⟨s,G⟩ _
    apply congrArg (_ * ·)
    change mean ((sched b).plan.K n (s,G)) (fun z => f z.1) =
      mean (process pool b.chooseMove n s) (fun v => f (stop b.Y b.radius put n s v))
    by_cases hg : b.Good n s
    · have e := hg.2.2
      simp only [Plan.K,Schedule.plan,sched,go,process,Budget.chooseMove,dif_pos hg,
        Turn.draw,Move.step,StarRun.pushmean,stop,if_neg e,put]
      exact StarRun.pushmean _ _ _
    · simp only [Plan.K,Schedule.plan,sched,go,process,Budget.chooseMove,dif_neg hg,mean_pure]
      unfold stop
      split <;> rfl

def fail (x : Hist (State k H) H) := bad b.Y b.radius x.1
variable [Fintype I]
def loss := (Fintype.card (Tests H I):ℝ)*(2*Real.exp (-(b.gap^2)/(2*p.len*b.c^2)))

open StarEdge
theorem failure (hp : 0 < p.len) : mass (law b p.len).p (fail b) ≤ loss b := by
  have ctl := StarFair.control pool (sets p T) b.ref b.radius b.chooseMove b.c p.len b.cp.le
    (fun _ _ _ _ _ h => ⟨(b.live h).1,fun x hx => ((b.live h).2 x hx).1⟩)
  have hs : ∀ i, |b.Y i p.start| + b.gap ≤ b.radius p.start := by
    intro i;unfold Budget.radius; rw [p.zero];exact b.start i
  have safe : ¬bad b.Y b.radius p.start := fun ⟨i,hi⟩ => by linarith [hs i,b.margin]
  rw [mass_mean]
  unfold fail
  rw [project b _ (fun s => if bad b.Y b.radius s then 1 else 0),← mass_mean,
    first_exit,if_neg safe,zero_add]
  exact stopped_bound _ _ _ _ _ _ _ _ b.cp b.margin hp ctl hs

theorem survive (hp : 0 < p.len) :
    1-loss b ≤ mass (law b p.len).p (fun x => ¬ fail b x) := by
  have t := split_mass (law b p.len).p (fail b) (fun _ => True)
  simp only [true_and,show mass (law b p.len).p (fun _ => True) = 1 by
    simp [mass,(law b p.len).total]] at t
  linarith [failure b hp]

variable (hp : 0 < p.len) (small : loss b < 1)
def realLaw := reject (law b p.len) (fail b) ((sub_pos.mpr small).trans_le (survive b hp))

theorem edge (x y : H) (ne : x ≠ y) :
    mass (realLaw b hp small).p (fun z => y ∈ z.2 x) ≤
    (if x ∈ pool p.start ∧ y ∈ pool p.start then (sched b).plan.price else 0)/(1-loss b) := by
  unfold realLaw
  rw [accepted_law,conditional (law b p.len).total]
  have hi := (sched b).plan.edge x y ne p.len
  refine div_le_div₀ ((StarEdge.nonneg (law b p.len).pos _).trans hi) ?_ (sub_pos.mpr small) (survive b hp)
  exact le_trans (StarEdge.mono (law b p.len).pos (fun _ h => h.1)) hi

theorem support (x : Hist (State k H) H) (hx : 0 < (realLaw b hp small).p x) :
    b.Trace p.len x.1 ∧ p.Valid p.len x.1 := by
  have g : ¬fail b x := by
    by_contra h
    simp [realLaw,reject,h] at hx
  have pos : 0 < (law b p.len).p x := by
    simp only [realLaw,reject,if_pos g] at hx
    simpa using (lt_div_iff₀ ((sub_pos.mpr small).trans_le (survive b hp))).mp hx
  suffices ht : b.Trace p.len x.1 from ⟨ht,(b.valid _ le_rfl _ ht).1⟩
  apply recover _ _ _ _ _ _ _ g
  have h := project b p.len (fun s => if s = x.1 then 1 else 0)
  simp only [mean,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at h
  rw [← h]
  exact sum_pos' (fun i _ => by split <;> simp [Law.pos]) ⟨x,mem_univ _,by simpa using pos⟩
end
end StarRunE

namespace StarBud
open StarFive Finset
open scoped Classical
noncomputable section
variable {k d m : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}

theorem rooted (t : G.IsTree) (lk : Linked G B) (x : Fin k) (hx : x ∈ B)
    (hm : 0 < m) (le : m ≤ B.card) : ∃ f p, f 0 = x ∧ Listing G B m f p := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m
      refine ⟨fun _ => x,fun _ => 0,rfl,?_,?_,?_,?_⟩
      · simpa using hx
      · simp [Linked]
      · intro i hi j hj _
        simp only [mem_coe,mem_range] at hi hj
        omega
      · intro j hj h; omega
    obtain ⟨f,p,r,u⟩ := ih (by omega) (by omega)
    let S := (range m).image f
    have sz : S.card = m := (card_image_of_injOn u.inj).trans (card_range m)
    obtain ⟨x,hx,y,hy,e⟩ := within lk
      (show S.Nonempty from card_pos.mp (by omega)) u.sub (by intro eq; rw [eq] at sz; omega)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨yb,ys⟩ := mem_sdiff.mp hy
    let g := Function.update f m y
    have old (i) (hi : i < m) : g i = f i := Function.update_of_ne hi.ne _ _
    have new : g m = y := Function.update_self _ _ _
    have eq : (range (m+1)).image g = insert y S := by
      rw [range_add_one,image_insert,new]
      exact congrArg (insert y) (image_congr fun i hi => old i (mem_range.mp hi))
    refine ⟨g,Function.update p m a,(old 0 (by omega)).trans r,?_,?_,?_,?_⟩
    · rw [eq]; exact insert_subset yb u.sub
    · rw [eq]; exact link_step u.conn (mem_image_of_mem _ ha) e
    · apply injOn_of_card_image_eq
      rw [eq,card_insert_of_notMem ys,sz,card_range]
    intro j hj pos
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [Function.update_self,new]
      refine ⟨mem_range.mp ha,fun i hi => ?_⟩
      rw [old _ hi]
      exact ⟨fun adj => u.inj (mem_range.mpr hi) ha
        (unique_old t u.conn (mem_image_of_mem _ ha) ys e _ (mem_image_of_mem _ (mem_range.mpr hi)) adj),
        fun b => b.symm ▸ e⟩
    rw [Function.update_of_ne lt.ne,old _ lt]
    obtain ⟨b,c⟩ := u.parent j lt pos
    refine ⟨b,fun i hi => ?_⟩
    rw [old _ (hi.trans lt)]
    exact c i hi

structure Levels (G : SimpleGraph (Fin k)) (x : Fin k) where
  l : Fin k → ℕ
  start : l x = 0
  grad : ∀ u v, G.Adj u v → l u + 1 = l v ∨ l v + 1 = l u
  down : ∀ u, 0 < l u → ∃ a, G.Adj u a ∧ l a + 1 = l u ∧
    ∀ v, G.Adj u v → l v + 1 = l u → v = a
  tall : ∃ u, 7 ≤ l u

theorem levels (t : G.IsTree) (deg : G.maxDegree ≤ d)
    (big : (d+1)^7 < k) (x : Fin k) : Nonempty (Levels G x) := by
  have lk : Linked G univ := by
    intro H h i _ j _
    exact (t.connected.preconnected i j).mono (show G ≤ H from
      fun i j e => h i (mem_univ _) j (mem_univ _) e)
  obtain ⟨f,p,r,u⟩ := rooted t lk x (mem_univ _) (m := k) (by omega) (by simp)
  have full : (range k).image f = univ :=
    eq_of_subset_of_card_le u.sub (by rw [card_image_of_injOn u.inj];simp)
  have all (a : Fin k) : ∃ i, i < k ∧ f i = a := by
    simpa [mem_image] using (show a ∈ (range k).image f by rw [full];simp)
  choose g hg fg using all
  have inv (i : ℕ) (hi : i < k) : g (f i) = i :=
    u.inj (mem_range.mpr (hg _)) (mem_range.mpr hi) (fg _)
  let l := fun a => height p (g a)
  have lf (i : ℕ) (hi : i < k) : l (f i) = height p i := by simp [l,inv i hi]
  have zero : height p 0 = 0 := by rw [height];simp
  have step (i : ℕ) (hi : i < k) (h : 0 < i) :
      p i < i ∧ height p i = height p (p i)+1 := by
    have z := (u.parent i hi h).1
    exact ⟨z,by rw [height,dif_pos z]⟩
  have dir (a b : Fin k) (e : G.Adj a b) (o : g a < g b) :
      g a = p (g b) ∧ l a + 1 = l b := by
    have z := ((u.parent _ (hg b) (by omega)).2 _ o).mp (by rwa [fg,fg])
    exact ⟨z,by unfold l;rw [z];exact (step _ (hg b) (by omega)).2.symm⟩
  have diff (a b : Fin k) (e : G.Adj a b) : g a ≠ g b :=
    fun z => e.ne (by rw [← fg a,z,fg])
  refine ⟨l,by rw [← r,lf 0 (by omega),zero],?_,?_,?_⟩
  · intro a b e
    rcases lt_or_gt_of_ne (diff a b e) with h|h
    · exact Or.inl (dir a b e h).2
    exact Or.inr (dir b a e.symm h).2
  · intro a ha
    have pos : 0 < g a := Nat.pos_of_ne_zero fun h => by simp [l,h,zero] at ha
    obtain ⟨s,w⟩ := step _ (hg a) pos
    refine ⟨f (p (g a)),?_,by rw [lf _ (s.trans (hg a))];exact w.symm,?_⟩
    · have e := ((u.parent _ (hg a) pos).2 _ s).mpr rfl
      rwa [fg,SimpleGraph.adj_comm] at e
    intro b e hb
    rcases lt_or_gt_of_ne (diff a b e) with h|h
    · have := (dir a b e h).2;omega
    rw [← (dir b a e.symm h).1,fg]
  · by_contra! h
    have z := StarCut.shallow (r := 0) (p := p) (height p)
      (fun i hi nz => by
        obtain ⟨a,b⟩ := step i (mem_range.mp hi) (by omega)
        exact ⟨mem_range.mpr (a.trans (mem_range.mp hi)),a,b⟩) (u.degree deg) 7
    rw [filter_true_of_mem (fun i hi => by rw [← lf i (mem_range.mp hi)];exact h _),card_range] at z
    omega
end
end StarBud

namespace StarBud
open StarFive Finset
open scoped Classical
noncomputable section
variable {k d m : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}

structure Bud (G : SimpleGraph (Fin k)) (c a : Fin k) : Prop where
  base : G.Adj c a
  rich : ∃ y, G.Adj c y ∧ y ≠ a
  leaf : ∀ y, G.Adj c y → y ≠ a → ∀ z, G.Adj y z → z = c

variable {x c a : Fin k}
theorem deep (u : Levels G x) : ∃ c a, Bud G c a ∧ 6 ≤ u.l c ∧ u.l a + 1 = u.l c := by
  obtain ⟨z,hz⟩ := u.tall
  obtain ⟨y,_,hy⟩ := exists_max_image univ u.l ⟨z,mem_univ _⟩
  have hi := hz.trans (hy _ (mem_univ z))
  obtain ⟨c,e,w,_⟩ := u.down y (by omega)
  obtain ⟨a,b,r,h⟩ := u.down c (by omega)
  refine ⟨c,a,⟨b,⟨y,e.symm,by intro eq;subst a;omega⟩,?_⟩,by omega,r⟩
  intro i ci ia j ij
  have q := (u.grad c i ci).resolve_right (fun t => ia (h i ci t))
  have m := hy _ (mem_univ j)
  obtain ⟨v,_,_,unique⟩ := u.down i (by omega)
  exact (unique j ij (by have := u.grad i j ij;omega)).trans (unique c ci.symm q).symm

def leaves (G : SimpleGraph (Fin k)) (c a : Fin k) := (G.neighborFinset c).erase a
def cut (G : SimpleGraph (Fin k)) (c a : Fin k) := insert c (leaves G c a)
theorem mem {i : Fin k} : i ∈ leaves G c a ↔ i ≠ a ∧ G.Adj c i := by
  simp [leaves]

theorem Bud.size (b : Bud G c a) (deg : G.maxDegree ≤ d) :
    ∃ h ≤ d, (leaves G c a).card = h+1 ∧ (cut G c a).card = h+2 ∧ h+2 ≤ d+1 := by
  obtain ⟨y,e,ne⟩ := b.rich
  have hp := card_pos.mpr (show (leaves G c a).Nonempty from ⟨y,mem.mpr ⟨ne,e⟩⟩)
  have he : (leaves G c a).card + 1 = G.degree c := by
    rw [leaves,card_erase_add_one ((G.mem_neighborFinset _ _).mpr b.base),G.card_neighborFinset_eq_degree]
  have hl := (G.degree_le_maxDegree c).trans deg
  have out : c ∉ leaves G c a := fun h => (mem.mp h).2.ne rfl
  rw [cut,card_insert_of_notMem out]
  exact ⟨(leaves G c a).card-1,by omega,by omega,by omega,by omega⟩

theorem Bud.boundary (b : Bud G c a) {i j : Fin k} (hi : i ∈ cut G c a) (hj : j ∉ cut G c a) :
    G.Adj i j ↔ i = c ∧ j = a := by
  constructor
  · intro e
    rcases mem_insert.mp hi with h|h
    · subst i
      exact ⟨rfl,by_contra fun ne => hj (mem_insert_of_mem (mem.mpr ⟨ne,e⟩))⟩
    obtain ⟨z,y⟩ := mem.mp h
    exact False.elim (hj (mem_insert.mpr (Or.inl (b.leaf _ y z j e))))
  rintro ⟨rfl,rfl⟩
  exact b.base

theorem Bud.remove (b : Bud G c a) (link : Linked G B) :
    Linked G (B \ cut G c a) := by
  intro H sub i hi j hj
  let f := fun y => if y ∈ cut G c a then a else y
  have lift (s) (hs : s ∈ B) (v) (hv : v ∈ B) (e : G.Adj s v) :
      H.Reachable (f s) (f v) := by
    by_cases u : s ∈ cut G c a
    · by_cases w : v ∈ cut G c a
      · simp [f,u,w]
      simp [f,u,((b.boundary u w).mp e).2]
    by_cases w : v ∈ cut G c a
    · simp [f,w,((b.boundary w u).mp e.symm).2]
    simp only [f,if_neg u,if_neg w]
    exact (sub _ (mem_sdiff.mpr ⟨hs,u⟩) _ (mem_sdiff.mpr ⟨hv,w⟩) e).reachable
  let J : SimpleGraph (Fin k) := SimpleGraph.mk (fun x y => x ≠ y ∧ H.Reachable (f x) (f y))
    (by constructor;intro x y h;exact ⟨h.1.symm,h.2.symm⟩) (by constructor;intro x;exact fun h => h.1 rfl)
  have tr {v w} (p : J.Walk v w) : H.Reachable (f v) (f w) := by
    induction p with
    | nil => exact .rfl
    | cons e _ ih => exact e.2.trans ih
  obtain ⟨p⟩ := link J (fun s hs v hv e => ⟨e.ne,lift s hs v hv e⟩)
    i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  simpa [f,(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).2] using tr p
end
end StarBud

namespace StarBud
open StarFive Finset
open scoped Classical
noncomputable section
variable {k d m : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}

theorem wholeLink (t : G.IsTree) : Linked G univ := by
  intro H h i _ j _
  exact (t.connected.preconnected i j).mono (show G ≤ H from
    fun i j e => h i (mem_univ _) j (mem_univ _) e)

theorem two (t : G.IsTree) (deg : G.maxDegree ≤ d) (big : (d+1)^7 < k) :
    ∃ c a v w, Bud G c a ∧ Bud G v w ∧
    Disjoint (cut G c a) (cut G v w) ∧
    (∀ i ∈ cut G c a, ∀ j ∈ cut G v w, ¬ G.Adj i j) ∧
    a ≠ w ∧ ¬ G.Adj a w ∧
    let B := (univ \ cut G c a) \ cut G v w
    a ∈ B ∧ w ∈ B ∧ Linked G B := by
  obtain ⟨x⟩ := t.connected.nonempty
  obtain ⟨r⟩ := levels t deg big x
  obtain ⟨c,a,h,_,_⟩ := deep r
  obtain ⟨s⟩ := levels t deg big c
  obtain ⟨v,w,j,hv,hw⟩ := deep s
  have z := s.start
  have ha : s.l a = 1 := by have := s.grad c a h.base;omega
  have low (i) (hi : i ∈ cut G c a) : s.l i ≤ 1 := by
    rcases mem_insert.mp hi with e|e
    · subst i;omega
    have := s.grad c i (mem.mp e).2;omega
  have high (i) (hi : i ∈ cut G v w) : 5 ≤ s.l i := by
    rcases mem_insert.mp hi with e|e
    · subst i;omega
    have := s.grad v i (mem.mp e).2;omega
  refine ⟨c,a,v,w,h,j,disjoint_left.mpr (fun i l g => ?_),?_,?_,?_,?_,?_,
    j.remove (h.remove (wholeLink t))⟩
  · have := low i l;have := high i g;omega
  · intro i l y g e;have := low i l;have := high y g;have := s.grad i y e;omega
  · intro e;subst a;omega
  · intro e;have := s.grad a w e;omega
  · refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simp [cut,mem,h.base.ne.symm]
    intro e;have := high a e;omega
  · refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro e;have := low w e;omega
    simp [cut,mem,j.base.ne.symm]

theorem Bud.internal {c a : Fin k} (b : Bud G c a)
    {i j : Fin k} (hi : i ∈ cut G c a) (hj : j ∈ cut G c a) :
    G.Adj i j ↔ (i = c ∧ j ∈ leaves G c a) ∨ (j = c ∧ i ∈ leaves G c a) := by
  constructor
  · intro e
    rcases mem_insert.mp hi with h|h
    · subst i
      exact Or.inl ⟨rfl,(mem_insert.mp hj).resolve_left e.ne.symm⟩
    exact Or.inr ⟨b.leaf _ (mem.mp h).2 (mem.mp h).1 _ e,h⟩
  rintro (⟨rfl,h⟩|⟨rfl,h⟩)
  · exact (mem.mp h).2
  exact (mem.mp h).2.symm
end
end StarBud

namespace StarBud
open StarFive Finset
open scoped Classical
noncomputable section
variable {k d m : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}

variable {H : Type} {J : H → Finset H} {W : Finset H}

structure Placed (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (J : H → Finset H)
    (W : Finset H) (g : Fin k → H) : Prop where
  inj : Set.InjOn g ↑B
  inside : ∀ x ∈ B, g x ∈ W
  edges : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → g y ∈ J (g x)

theorem add (sym : ∀ x y, y ∈ J x ↔ x ∈ J y) {g : Fin k → H} (u : Placed G B J W g)
    (v : Fin k) (out : v ∉ B) (A : Finset H) (sub : A ⊆ W) (rich : B.card < A.card)
    (ok : ∀ w ∈ B, G.Adj w v → A ⊆ J (g w)) :
    ∃ l, Placed G (insert v B) J W l ∧ ∀ y ∈ B, l y = g y := by
  obtain ⟨z,hz,free⟩ := Finset.not_subset.mp (show ¬A ⊆ B.image g from fun s =>
    rich.not_ge ((card_le_card s).trans card_image_le))
  let l := Function.update g v z
  have old (y) (h : y ∈ B) : l y = g y := Function.update_of_ne
    (show y ≠ v from fun e => out (e ▸ h)) _ _
  have atv : l v = z := Function.update_self _ _ _
  have fresh (y) (h : y ∈ B) : l y ≠ l v := by
    rw [old _ h,atv]
    exact fun e => free (mem_image.mpr ⟨y,h,e⟩)
  refine ⟨l,⟨?_,?_,?_⟩,old⟩
  · intro x his y hjs e
    rcases mem_insert.mp his with rfl|hx <;> rcases mem_insert.mp hjs with rfl|hy
    · rfl
    · exact (fresh y hy e.symm).elim
    · exact (fresh x hx e).elim
    exact u.inj hx hy (by rwa [old _ hx,old _ hy] at e)
  · intro y hjs
    rcases mem_insert.mp hjs with rfl|hy
    · rw [atv];exact sub hz
    rw [old _ hy];exact u.inside _ hy
  intro x his y hjs e
  rcases mem_insert.mp his with rfl|hx <;> rcases mem_insert.mp hjs with rfl|hy
  · exact (e.ne rfl).elim
  · rw [sym,old _ hy,atv];exact ok _ hy e.symm hz
  · rw [old _ hx,atv];exact ok _ hx e hz
  rw [old _ hx,old _ hy];exact u.edges _ hx _ hy e

theorem order (t : G.IsTree) (lk : Linked G B) {a w : Fin k}
    (ha : a ∈ B) (hw : w ∈ B) (ne : a ≠ w) (na : ¬G.Adj a w) :
    ∃ f p q, Listing G B B.card f p ∧ (range B.card).image f = B ∧
    f 0 = a ∧ f q = w ∧ q < B.card ∧ 0 < p q ∧ p q < q ∧
    ∀ i < q, G.Adj (f i) w ↔ i = p q := by
  obtain ⟨f,p,r,u⟩ := rooted t lk a ha (card_pos.mpr ⟨a,ha⟩) le_rfl
  have full := eq_of_subset_of_card_le u.sub (by rw [card_image_of_injOn u.inj,card_range])
  obtain ⟨q,hq,z⟩ := mem_image.mp (full.symm ▸ hw : w ∈ (range B.card).image f)
  have qp := Nat.pos_of_ne_zero (show q ≠ 0 by intro e;subst q;exact ne (r.symm.trans z))
  obtain ⟨h,j⟩ := u.parent q (mem_range.mp hq) qp
  refine ⟨f,p,q,u,full,r,z,mem_range.mp hq,Nat.pos_of_ne_zero ?_,h,by rw [← z];exact j⟩
  intro e
  exact na (by rw [← r,← z];exact (j 0 qp).mpr e.symm)
end
end StarBud

namespace StarBud
open StarFive Finset
open scoped Classical
noncomputable section
variable {k d m : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}

variable {H : Type} {J : H → Finset H} {W : Finset H}

theorem join (t : G.IsTree) (lk : Linked G B) {a w : Fin k}
    (ha : a ∈ B) (hw : w ∈ B) (ne : a ≠ w) (na : ¬G.Adj a w)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    {X Y : H} (hx : X ∈ W) (hy : Y ∈ W) (diff : X ≠ Y)
    (rich : ∀ x ∈ W, B.card ≤ (W ∩ J x).card)
    (co : ∀ x ∈ W, B.card ≤ (W ∩ J x ∩ J Y).card) :
    ∃ g, Placed G B J W g ∧ g a = X ∧ g w = Y := by
  obtain ⟨f,p,q,u,full,r,z,hq,hp,lt,edge⟩ := order t lk ha hw ne na
  let S := fun i => insert w ((range i).image f)
  have first (i : ℕ) (hi : 0 < i) : a ∈ S i :=
    mem_insert_of_mem (mem_image.mpr ⟨0,mem_range.mpr hi,r⟩)
  have claim (i : ℕ) (hi : i ≤ B.card) (pos : 0 < i) :
      ∃ g, Placed G (S i) J W g ∧ g a = X ∧ g w = Y := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases zero : i = 0
      · subst i
        have s : S 1 = insert w {a} := by simp [S,range_one,r]
        rw [s]
        let g := fun y => if y = w then Y else X
        refine ⟨g,⟨?_,?_,?_⟩,by simp [g,ne],by simp [g]⟩
        · intro y ys v vs h
          simp only [mem_coe,mem_insert,mem_singleton] at ys vs
          rcases ys with rfl|rfl <;> rcases vs with rfl|rfl <;>
            simp_all only [g,if_true,if_neg ne,diff.symm]
        · intro y _;unfold g;split <;> assumption
        intro y ys v vs e
        simp only [mem_insert,mem_singleton] at ys vs
        rcases ys with rfl|rfl <;> rcases vs with rfl|rfl
        · exact (e.ne rfl).elim
        · exact (na e.symm).elim
        · exact (na e).elim
        exact (e.ne rfl).elim
      obtain ⟨g,b,ga,gw⟩ := ih (by omega) (by omega)
      have s : S (i+1) = insert (f i) (S i) := by simp [S,range_add_one,insert_comm]
      rw [s]
      by_cases out : f i ∈ S i
      · rw [insert_eq_of_mem out];exact ⟨g,b,ga,gw⟩
      have sub : S i ⊆ B := insert_subset hw
        ((image_mono f (range_mono (show i ≤ B.card by omega))).trans u.sub)
      have small : (S i).card < B.card :=
        card_lt_card ⟨sub,fun h => out (h (u.sub (mem_image_of_mem _ (mem_range.mpr hi))))⟩
      obtain ⟨pi,e⟩ := u.parent i hi (by omega)
      have par : f (p i) ∈ S i := mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr pi))
      let A := W ∩ J (g (f (p i)))
      let L := if i = p q then A ∩ J Y else A
      have enough : (S i).card < L.card := by
        unfold L
        split
        · exact small.trans_le (co _ (b.inside _ par))
        exact small.trans_le (rich _ (b.inside _ par))
      have left : L ⊆ A := by unfold L;split;exact inter_subset_left;exact Subset.rfl
      have old (y) (h : y ∈ S i) (e' : G.Adj y (f i)) : L ⊆ J (g y) := by
        rcases mem_insert.mp h with h|h
        · subst y
          rcases lt_trichotomy i q with l|l|l
          · have key := (edge i l).mp e'.symm
            rw [gw,show L = A ∩ J Y from if_pos key]
            exact inter_subset_right
          · subst i;exact (e'.ne z.symm).elim
          rw [← z] at e' ⊢
          rw [(e q l).mp e']
          exact left.trans inter_subset_right
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        rw [(e j (mem_range.mp hj)).mp e']
        exact left.trans inter_subset_right
      obtain ⟨l,ok,fix⟩ := add sym b (f i) out L (left.trans inter_subset_left) enough old
      exact ⟨l,ok,(fix _ (first i (by omega))).trans ga,(fix _ (mem_insert_self _ _)).trans gw⟩
  have eq : S B.card = B := by simp [S,full,hw]
  simpa only [eq] using claim B.card le_rfl (by omega)
end
end StarBud

namespace StarSupply
open Finset SimpleGraph StarEarly
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem shortOwners (S : Finset ℕ) (sub : S ⊆ Icc 2 n) (many : 7*n/8 ≤ S.card)
    (hn : 64 ≤ n) (m : ℕ) (hm : m ≤ n/8) :
    ∃ o : ℕ → S,
      (∀ i, n/32 ≤ (o i).val ∧ (o i).val ≤ 2*n/3 ∧ (o i).val ∉ front S n m) ∧
      (∀ i j, i < j → j < n-1 → o i = o j → j = i + (n/2+1)) ∧
      ∀ x, ((range (n-1)).filter (fun i => o i = x)).card ≤ 2 := by
  let A := Icc (n/32) (2*n/3)
  let O := S ∩ A
  have c : (S ∪ A).card ≤ (Icc 2 n).card := by
    apply card_le_card
    refine union_subset sub ?_
    intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  have e := card_union_add_card_inter S A
  have enough : n/2+1 ≤ O.card := by
    unfold O
    rw [Nat.card_Icc] at c
    unfold A at e c ⊢
    rw [Nat.card_Icc] at e
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (n/2+1)) (β := O)
    (by simpa using enough)
  let id' (i : ℕ) : Fin (n/2+1) :=
    ⟨if i < n/2+1 then i else if i < n then i-(n/2+1) else 0,by split_ifs <;> omega⟩
  let o (i : ℕ) : S := ⟨(f (id' i)).val,(mem_inter.mp (f (id' i)).property).1⟩
  have same (i j : ℕ) (h : o i = o j) : (id' i).val = (id' j).val :=
    congrArg Fin.val (f.injective (Subtype.ext (congrArg (fun z : S => z.val) h)))
  refine ⟨o,?_,?_,?_⟩
  · intro i
    have h := mem_Icc.mp (mem_inter.mp (f (id' i)).property).2
    change n/32 ≤ (o i).val ∧ (o i).val ≤ 2*n/3 at h
    simp only [front,mem_filter]
    omega
  · intro i j hi hj eq
    have h := same i j eq
    simp only [id'] at h
    split_ifs at h <;> omega
  intro x
  let F := (range (n-1)).filter (fun i => o i = x)
  by_cases ne : F.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have sub' : F ⊆ {(id' i).val,(id' i).val+(n/2+1)} := by
      intro j hj
      have l := mem_range.mp (mem_filter.mp hj).1
      have h := same i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      rw [mem_insert,mem_singleton,h]
      simp only [id']
      split_ifs <;> omega
    exact (card_le_card sub').trans ((card_insert_le _ _).trans (by simp))
  change F.card ≤ 2
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  omega
theorem separated (G : SimpleGraph (Fin n)) (η p : ℝ)
    (ep : 0 < η) (eu : η ≤ 1/1000) (pu : p ≤ 1/10)
    (reg : ∀ x, |(G.degree x : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n)
    (S : Finset ℕ) (sub : S ⊆ Icc 2 n) (many : 7*n/8 ≤ S.card)
    (m L q : ℕ) (hm : m ≤ n/8) (lp : 600 ≤ L) (big : 768*q*L ≤ n) (qp : 1 ≤ q)
    (u : ℕ → Fin n) (inj : ∀ i < n, ∀ j < n, u i = u j → i = j) :
    ∃ (a : ℕ → Fin n) (o : ℕ → S) (D : SimpleGraph (Fin n)) (Z : ℕ → Finset (Fin n)),
    let A := fun i => ({u i,u (i+1),a i} : Finset (Fin n))
    let B := fun i => insert (u i) (insert (u (i+1)) (Z i))
    D ≤ G ∧ (∀ v, q*D.degree v ≤ n) ∧
    (∀ v, 40*((range (n-1)).filter fun i => v ∈ A i).card ≤ L) ∧
    (∀ i < n-1, (A i).card = 3 ∧ Disjoint (A i) (Z i) ∧
      2*L ≤ ((Z i).filter fun x => ∀ y ∈ A i, D.Adj x y).card ∧
      (∀ x ∈ Z i, 2*L ≤ ((Z i).filter (D.Adj x)).card) ∧ (B i).card ≤ 6*L+2) ∧
    (∀ i j, i < j → j < n-1 → o i = o j → Disjoint (insert (a i) (B i)) (insert (a j) (B j))) ∧
    (∀ i, n/32 ≤ (o i).val ∧ (o i).val ≤ 2*n/3 ∧ (o i).val ∉ front S n m) ∧
    ∀ x, ((range (n-1)).filter fun i => o i = x).card ≤ 2 := by
  have hlarge : 768*L ≤ n := le_trans (by nlinarith) big
  have hn : 64 ≤ n := by omega
  have hd (x) : 8*n ≤ 9*G.degree x := by
    have y := (abs_le.mp (reg x)).1
    have h : 8/9 ≤ 1-p+3/2*η-η^2 := by nlinarith
    have c : 8*(n:ℝ) ≤ 9*G.degree x := by
      linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)]
    exact_mod_cast c
  obtain ⟨o,h,g,two⟩ := shortOwners S sub many hn m hm
  let r := fun i => if i+2 < n then i+2 else 0
  let a := fun i => u (r i)
  let A := fun i => ({u i,u (i+1),a i} : Finset (Fin n))
  have rlt (i) : r i < n := by unfold r;split <;> omega
  have size (i) (hi : i < n-1) : (A i).card = 3 := by
    have ab : u i ≠ u (i+1) := fun e => by
      have := inj i (by omega) (i+1) (by omega) e
      omega
    have ac : u i ≠ a i := fun e => by
      have z := inj i (by omega) _ (rlt i) e
      unfold r at z;split at z <;> omega
    have bc : u (i+1) ≠ a i := fun e => by
      have z := inj (i+1) (by omega) _ (rlt i) e
      unfold r at z;split at z <;> omega
    simp [A,ab,ac,bc]
  have load (v) : ((range (n-1)).filter fun i => v ∈ A i).card ≤ 4 := by
    refine (endpointCount u a inj v).trans ?_
    have one : ((range (n-1)).filter fun i => a i = v).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      simp only [mem_filter,mem_range] at hi hj
      have z := inj _ (rlt i) _ (rlt j) (hi.2.trans hj.2.symm)
      unfold r at z
      split_ifs at z <;> omega
    omega
  obtain ⟨D,Z,d,b,w,sep⟩ := owned G hd (by omega : 3 ≤ L) hlarge A
    (fun i hi => (size i hi).le) load o two
  refine ⟨a,o,D,Z,d,fun v => ?_,fun v => ?_,?_,?_,h,two⟩
  · exact (Nat.mul_le_mul_left q (b v)).trans (le_trans (by nlinarith) big)
  · have z := load v
    change 40*((range (n-1)).filter fun i => v ∈ A i).card ≤ L
    omega
  · intro i hi
    obtain ⟨z,c,u',q'⟩ := w i hi
    refine ⟨size i hi,z,u',q',?_⟩
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ c)))
  intro i j hij hj same
  have hi : i < n-1 := by omega
  have diff := g i j hij hj same
  obtain ⟨zz,za⟩ := sep i hi j hj hij.ne same
  have az := (sep j hj i hi hij.ne.symm same.symm).2.symm
  have far : Disjoint (A i) (A j) := by
    refine disjoint_left.mpr ?_
    intro x l r'
    simp only [A,a,mem_insert,mem_singleton] at l r'
    rcases l with e|e|e <;> rcases r' with f|f|f <;>
      have eq := e.symm.trans f <;>
      have t := (show ∀ x y, u x = u y → x < n → y < n → x = y from fun x y z a b => inj x a y b z) _ _ eq (by first | apply rlt | omega) (by first | apply rlt | omega) <;>
      (try unfold r at t) <;> (try split_ifs at t) <;> omega
  have eq (i) : insert (a i) (insert (u i) (insert (u (i+1)) (Z i))) = A i ∪ Z i := by
    ext x
    simp [A];tauto
  rw [eq,eq]
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨far,az⟩,
    disjoint_union_right.mpr ⟨za,zz⟩⟩
end
end StarSupply

namespace StarBud
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {I : Finset ℕ}
  {B : Finset (Fin k)} {c a : ℕ → Fin k}

structure Carve (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (I : Finset ℕ)
    (c a : ℕ → Fin k) : Prop where
  bud : ∀ i ∈ I, Bud G (c i) (a i)
  stay : ∀ i ∈ I, a i ∈ B
  sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (cut G (c i) (a i)) (cut G (c j) (a j))
  core : ∀ v, v ∈ B ↔ ∀ i ∈ I, v ∉ cut G (c i) (a i)

abbrev Label (n : ℕ) := Fin n ⊕ ℕ × ℕ

variable (G c a)
def slot (i : ℕ) (v : Fin k) :=
  if h : v ∈ leaves G (c i) (a i) then
    ((leaves G (c i) (a i)).equivFin ⟨v,h⟩).val+1 else 0

theorem center (i : ℕ) : slot G c a i (c i) = 0 := by
  exact dif_neg (fun h => (mem.mp h).2.ne rfl)

theorem number (i : ℕ) (v : Fin k) (h : v ∈ leaves G (c i) (a i)) :
    ∃ j < (leaves G (c i) (a i)).card, slot G c a i v = j+1 :=
  ⟨_,Fin.isLt ((leaves G (c i) (a i)).equivFin ⟨v,h⟩),dif_pos h⟩

theorem onto (i j : ℕ) (h : j < (leaves G (c i) (a i)).card) :
    ∃ v ∈ leaves G (c i) (a i), slot G c a i v = j+1 := by
  let e := (leaves G (c i) (a i)).equivFin
  let v := e.symm ⟨j,h⟩
  refine ⟨v,v.property,?_⟩
  rw [slot,dif_pos v.property]
  exact congrArg (fun u => u.val+1) (e.apply_symm_apply ⟨j,h⟩)

theorem slots (i : ℕ) {x y : Fin k} (hx : x ∈ cut G (c i) (a i))
    (hy : y ∈ cut G (c i) (a i)) (e : slot G c a i x = slot G c a i y) : x = y := by
  rcases mem_insert.mp hx with h|h <;> rcases mem_insert.mp hy with l|l
  · exact h.trans l.symm
  · rw [h,center,slot,dif_pos l] at e;omega
  · rw [l,center,slot,dif_pos h] at e;omega
  rw [slot,dif_pos h,slot,dif_pos l] at e
  exact congrArg Subtype.val ((leaves G (c i) (a i)).equivFin.injective
    (Fin.ext (Nat.succ.inj e)))

variable {G c a}
def Matches (f : Fin k → Fin n) (g : Fin k → Label n) (G : SimpleGraph (Fin k))
    (B : Finset (Fin k)) (I : Finset ℕ) (c a : ℕ → Fin k) :=
  (∀ x ∈ B, g x = .inl (f x)) ∧
  ∀ i ∈ I, ∀ x ∈ cut G (c i) (a i), g x = .inr (i,slot G c a i x)

theorem Carve.label (b : Carve G B I c a) (f : Fin k → Fin n) (fi : Set.InjOn f ↑B) :
    ∃ g : Fin k ↪ Label n, Matches f g G B I c a := by
  have all (x) (h : x ∉ B) : ∃ i ∈ I, x ∈ cut G (c i) (a i) := by
    rw [b.core] at h;push Not at h;exact h
  let g : Fin k → Label n := fun x => if h : x ∈ B then .inl (f x) else
    .inr ((all x h).choose,slot G c a (all x h).choose x)
  have m : Matches f g G B I c a := by
    refine ⟨fun x hx => dif_pos hx,?_⟩
    intro i hi x hx
    have out : x ∉ B := fun r => (b.core x).mp r i hi hx
    have z := (all x out).choose_spec
    have e : (all x out).choose = i := by
      by_contra ne;exact disjoint_left.mp (b.sep _ z.1 _ hi ne) z.2 hx
    simp [g,out,e]
  refine ⟨⟨g,?_⟩,m⟩
  intro x y eq
  by_cases l : x ∈ B
  · rw [m.1 x l] at eq
    by_cases r : y ∈ B
    · rw [m.1 y r] at eq;exact fi l r (Sum.inl.inj eq)
    obtain ⟨i,hi,h⟩ := all y r
    rw [m.2 i hi y h] at eq;contradiction
  obtain ⟨i,hi,h⟩ := all x l
  rw [m.2 i hi x h] at eq
  by_cases r : y ∈ B
  · rw [m.1 y r] at eq;contradiction
  obtain ⟨j,hj,w⟩ := all y r
  rw [m.2 j hj y w] at eq
  obtain ⟨rfl,u⟩ := Prod.mk.inj (Sum.inr.inj eq)
  exact slots _ _ _ _ h w u
end
end StarBud

namespace StarBud
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {I : Finset ℕ}
  {B : Finset (Fin k)} {c a : ℕ → Fin k}

variable {f : Fin k → Fin n} {g : Fin k ↪ Label n} {A : ℕ → Fin n} {h : ℕ → ℕ}

def physical (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (f : Fin k → Fin n) :
    SimpleGraph (Fin n) := SimpleGraph.mk
    (fun x y => x ≠ y ∧ ∃ i ∈ B, ∃ j ∈ B, G.Adj i j ∧ f i = x ∧ f j = y)
    (by
      constructor
      rintro x y ⟨ne,i,hi,j,hj,e,rfl,rfl⟩
      exact ⟨ne.symm,j,hj,i,hi,e.symm,rfl,rfl⟩)
    (by constructor;intro x;exact fun r => r.1 rfl)

def Virtual (A : ℕ → Fin n) (h : ℕ → ℕ) (i : ℕ) (e : Sym2 (Label n)) :=
  (∃ j < h i+1, e = s(.inr (i,0),.inr (i,j+1))) ∨ e = s(.inr (i,0),.inl (A i))

theorem virtualEdge (b : Carve G B I c a) (m : Matches f g G B I c a)
    (atA : ∀ i ∈ I, f (a i) = A i) (cnt : ∀ i ∈ I, (leaves G (c i) (a i)).card = h i+1)
    (i) (hi : i ∈ I) {x y} (hx : x ∈ cut G (c i) (a i)) (e : G.Adj x y) :
    Virtual A h i s(g x,g y) := by
  have z : g (c i) = .inr (i,0) := by rw [m.2 i hi _ (mem_insert_self _ _),center]
  have leaf (v) (hv : v ∈ leaves G (c i) (a i)) :
      Virtual A h i s(g (c i),g v) := by
    obtain ⟨j,l,r⟩ := number G c a i v hv
    rw [cnt i hi] at l
    exact Or.inl ⟨j,l,by rw [z,m.2 i hi _ (mem_insert_of_mem hv),r]⟩
  by_cases hy : y ∈ cut G (c i) (a i)
  · rcases ((b.bud i hi).internal hx hy).mp e with ⟨rfl,u⟩|⟨rfl,u⟩
    · exact leaf _ u
    rw [Sym2.eq_swap]
    exact leaf _ u
  obtain ⟨l,r⟩ := ((b.bud i hi).boundary hx hy).mp e
  exact Or.inr (by rw [l,r,z,m.1 _ (b.stay i hi),atA i hi])

theorem exactEdges (b : Carve G B I c a) (m : Matches f g G B I c a)
    (atA : ∀ i ∈ I, f (a i) = A i) (cnt : ∀ i ∈ I, (leaves G (c i) (a i)).card = h i+1)
    (e : Sym2 (Label n)) :
    e ∈ (G.map g).edgeSet ↔
    (∃ z ∈ (physical G B f).edgeSet, e = Sym2.map Sum.inl z) ∨ ∃ i ∈ I, Virtual A h i e := by
  have put {x y} (l : G.Adj x y) : s(g x,g y) ∈ (G.map g).edgeSet :=
    SimpleGraph.map_adj_apply.mpr l
  constructor
  · induction e using Sym2.inductionOn with
    | _ x y =>
      intro p
      obtain ⟨v,w,t,rfl,rfl⟩ := (SimpleGraph.map_adj g G x y).mp p
      by_cases u : v ∈ B
      · by_cases r : w ∈ B
        · have ne : f v ≠ f w := fun h => t.ne (g.injective (by rw [m.1 _ u,m.1 _ r,h]))
          refine Or.inl ⟨s(f v,f w),?_,by rw [m.1 _ u,m.1 _ r,Sym2.map_mk]⟩
          exact ⟨ne,v,u,w,r,t,rfl,rfl⟩
        rw [b.core] at r;push Not at r
        obtain ⟨i,hi,r⟩ := r
        exact Or.inr ⟨i,hi,by rw [Sym2.eq_swap];exact virtualEdge b m atA cnt i hi r t.symm⟩
      rw [b.core] at u;push Not at u
      obtain ⟨i,hi,u⟩ := u
      exact Or.inr ⟨i,hi,virtualEdge b m atA cnt i hi u t⟩
  rintro (⟨z,hz,rfl⟩|⟨i,hi,p⟩)
  · induction z using Sym2.inductionOn with
    | _ x y =>
      change (physical G B f).Adj x y at hz
      obtain ⟨_,v,hv,w,hw,l,rfl,rfl⟩ := hz
      rw [Sym2.map_mk,← m.1 _ hv,← m.1 _ hw]
      exact put l
  have z : g (c i) = .inr (i,0) := by rw [m.2 i hi _ (mem_insert_self _ _),center]
  rcases p with ⟨j,l,rfl⟩|rfl
  · rw [← cnt i hi] at l
    obtain ⟨v,hv,eq⟩ := onto G c a i j l
    have r := put (mem.mp hv).2
    rwa [z,m.2 i hi _ (mem_insert_of_mem hv),eq] at r
  have r := put (b.bud i hi).base
  rwa [z,m.1 _ (b.stay i hi),atA i hi] at r
end
end StarBud

namespace StarBud
open Finset SimpleGraph StarFive
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {I : Finset ℕ}
  {B : Finset (Fin k)} {c a : ℕ → Fin k}

theorem pick (t : G.IsTree) (deg : G.maxDegree ≤ d) (large : (d+1)^7 < k)
    (one : I.Nonempty) (few : I.card ≤ 2) {A : ℕ → Fin n} {W : Finset (Fin n)}
    (inside : ∀ i ∈ I, A i ∈ W) (diff : Set.InjOn A ↑I) (room : 2 ≤ W.card) :
    ∃ B c a v w X Y, Carve G B I c a ∧ Linked G B ∧
      v ∈ B ∧ w ∈ B ∧ v ≠ w ∧ ¬G.Adj v w ∧ X ∈ W ∧ Y ∈ W ∧ X ≠ Y ∧
      ∀ f : Fin k → Fin n, f v = X → f w = Y → ∀ i ∈ I, f (a i) = A i := by
  obtain ⟨l,v,r,w,b,u,s,_,ne,no,p,q,z⟩ := two t deg large
  have sz := card_pos.mpr one
  rcases (show I.card = 1 ∨ I.card = 2 by omega) with h|h
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    obtain ⟨y,hy,yd⟩ := Finset.not_subset.mp (show ¬W ⊆ {A i} from
      fun e => by have := card_le_card e;rw [card_singleton] at this;omega)
    refine ⟨univ \ cut G l v,fun _ => l,fun _ => v,v,w,A i,y,
      ⟨fun _ _ => b,fun _ _ => (mem_sdiff.mp p).1,?_,?_⟩,b.remove (wholeLink t),
      (mem_sdiff.mp p).1,(mem_sdiff.mp q).1,ne,no,inside i (mem_singleton_self i),hy,
      (show y ≠ A i by simpa using yd).symm,?_⟩
    · simp
    · simp
    intro f fv _ j hj
    rw [mem_singleton.mp hj];exact fv
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp h
  let c := fun m => if m = i then l else r
  let a := fun m => if m = i then v else w
  have x := mem_insert_self i ({j} : Finset ℕ)
  have y : j ∈ ({i,j} : Finset ℕ) := mem_insert_of_mem (mem_singleton_self j)
  refine ⟨_,c,a,v,w,A i,A j,⟨?_,?_,?_,?_⟩,z,p,q,ne,no,inside i x,inside j y,
    fun e => ij (diff x y e),?_⟩
  · simp [c,a,ij.symm,b,u]
  · intro u hu;rcases mem_insert.mp hu with rfl|u'
    · simpa only [a,if_pos rfl] using p
    rw [mem_singleton.mp u'];simpa only [a,if_neg ij.symm] using q
  · simp [c,a,ij,ij.symm,s,s.symm]
  · simp [c,a,ij.symm]
  intro f fv fw
  simp [a,ij.symm,fv,fw]

set_option maxHeartbeats 270000 in
theorem make (t : G.IsTree) (deg : G.maxDegree ≤ d) (large : (d+1)^7 < k)
    (one : I.Nonempty) (few : I.card ≤ 2) {A : ℕ → Fin n} {W : Finset (Fin n)}
    (inside : ∀ i ∈ I, A i ∈ W) (diff : Set.InjOn A ↑I)
    (F : SimpleGraph (Fin n))
    (wide : ∀ x y, k ≤ (W ∩ F.neighborFinset x ∩ F.neighborFinset y).card) :
    ∃ (C : SimpleGraph (Fin n)) (g : Fin k ↪ Label n) (h : ℕ → ℕ),
      C ≤ F ∧ (∀ i ∈ I, h i ≤ d) ∧
      (∀ v i j, g v = .inr (i,j) → i ∈ I ∧ j < h i + 2) ∧
      (∀ v x, g v = .inl x → x ∈ W) ∧
      ∀ e, e ∈ (G.map g).edgeSet ↔
      (∃ z ∈ C.edgeSet, e = Sym2.map Sum.inl z) ∨ ∃ i ∈ I, Virtual A h i e := by
  obtain ⟨i,hi⟩ := one
  have l : k ≤ W.card := (wide (A i) (A i)).trans
    (card_le_card (inter_subset_left.trans inter_subset_left))
  have base : 0 < (d+1)^7 := by positivity
  obtain ⟨B,c,a,v,w,X,Y,b,lk,hv,hw,ne,no,hx,hy,xy,eq⟩ :=
    pick (I := I) (A := A) (W := W) t deg large ⟨i,hi⟩ few inside diff (by omega)
  have sub : B.card ≤ k := by simpa using card_le_univ B
  obtain ⟨f,r,s,z⟩ := StarBud.join (W := W) (X := X) (Y := Y) (J := fun x => F.neighborFinset x) t lk hv hw ne no
    (by intro x y;rw [mem_neighborFinset,mem_neighborFinset];exact F.adj_comm x y) hx hy xy
    (fun x _ => by
      have t : B.card ≤ (W ∩ F.neighborFinset x).card := (sub.trans (wide x x)).trans (card_le_card inter_subset_left)
      convert t using 1;congr 1;ext;simp)
    (fun x _ => by convert sub.trans (wide x Y) using 1 <;> congr!)
  obtain ⟨g,m⟩ := b.label f r.inj
  let h := fun i => (leaves G (c i) (a i)).card-1
  have cnt (i) (hi : i ∈ I) : (leaves G (c i) (a i)).card = h i+1 ∧ h i ≤ d := by
    obtain ⟨p,hp,l,_,_⟩ := (b.bud i hi).size deg
    unfold h;omega
  refine ⟨physical G B f,g,h,?_,fun i hi => (cnt i hi).2,?_,?_,
    exactEdges b m (eq f s z) (fun i hi => (cnt i hi).1)⟩
  · rintro x y ⟨_,p,hp,q,hq,e,rfl,rfl⟩
    exact (F.mem_neighborFinset _ _).mp (r.edges _ hp _ hq e)
  · intro v j l e
    by_cases hv : v ∈ B
    · rw [m.1 _ hv] at e;contradiction
    rw [b.core] at hv;push Not at hv
    obtain ⟨u,hu,t⟩ := hv
    rw [m.2 u hu v t] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
    refine ⟨hu,?_⟩
    rcases mem_insert.mp t with e|e
    · rw [e,center];omega
    obtain ⟨j,l,y⟩ := number G c a u v e
    rw [(cnt u hu).1] at l;omega
  intro v x e
  by_cases hv : v ∈ B
  · rw [m.1 _ hv] at e;rw [← Sum.inl.inj e];exact r.inside _ hv
  rw [b.core] at hv;push Not at hv
  obtain ⟨u,hu,t⟩ := hv
  rw [m.2 u hu v t] at e;contradiction
end
end StarBud

namespace StarBud
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {I : Finset ℕ}
  {B : Finset (Fin k)} {c a : ℕ → Fin k}

def free (I : Finset ℕ) (Z : ℕ → Finset (Fin n)) := univ \ I.biUnion Z

theorem available {Z : ℕ → Finset (Fin n)} {A : ℕ → Fin n}
    (inA : ∀ i ∈ I, A i ∉ Z i)
    (sep : ∀ i j, i ∈ I → j ∈ I → i < j →
      Disjoint (insert (A i) (Z i)) (insert (A j) (Z j))) :
    (∀ i ∈ I, A i ∈ free I Z) ∧ Set.InjOn A ↑I := by
  have e (i j) (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) :
      A i ∉ insert (A j) (Z j) := by
    have s := (lt_or_gt_of_ne ne).elim (sep i j hi hj) (fun h => (sep j i hj hi h).symm)
    exact disjoint_left.mp s (mem_insert_self _ _)
  refine ⟨?_,fun i hi j hj h => by_contra fun z => e i j hi hj z (mem_insert.mpr (.inl h))⟩
  intro i hi
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro h
  obtain ⟨j,hj,r⟩ := mem_biUnion.mp h
  by_cases q : i = j
  · exact inA j hj (q ▸ r)
  exact e i j hi hj q (mem_insert_of_mem r)

theorem wide (Z : ℕ → Finset (Fin n)) (L : ℕ) (few : I.card ≤ 2)
    (small : ∀ i ∈ I, (Z i).card ≤ 6*L+2)
    (lp : 1 ≤ L) (big : 768*L ≤ n) (order : k ≤ 2*n/3)
    (F : SimpleGraph (Fin n)) (deg : ∀ x, 17*n ≤ 20*F.degree x) (x y : Fin n) :
    k ≤ (free I Z ∩ F.neighborFinset x ∩ F.neighborFinset y).card := by
  have cap : (I.biUnion Z).card ≤ 2*(6*L+2) := calc
    _ ≤ ∑ i ∈ I, (Z i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, (6*L+2) := sum_le_sum small
    _ = I.card * (6*L+2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ few
  have lo := card_sdiff_add_card_eq_card (subset_univ (I.biUnion Z))
  rw [card_univ,Fintype.card_fin] at lo
  have bound (U V : Finset (Fin n)) : U.card+V.card ≤ n+(U ∩ V).card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add_right (by simpa using card_le_univ (U ∪ V)) _
  have z := bound (free I Z) (F.neighborFinset x)
  have t := bound (free I Z ∩ F.neighborFinset x) (F.neighborFinset y)
  rw [card_neighborFinset_eq_degree] at z t
  have a := deg x
  have b := deg y
  unfold free at *
  omega
end
end StarBud

namespace StarBud
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {I : Finset ℕ}
  {B : Finset (Fin k)} {c a : ℕ → Fin k}

theorem owner (t : G.IsTree) (deg : G.maxDegree ≤ d)
    (large : 32*((d+1)^7+1) ≤ n) (lo : n/32 ≤ k) (up : k ≤ 2*n/3)
    (one : I.Nonempty) (few : I.card ≤ 2) {Z : ℕ → Finset (Fin n)} {A : ℕ → Fin n}
    (inA : ∀ i ∈ I, A i ∉ Z i)
    (sep : ∀ i j, i ∈ I → j ∈ I → i < j →
      Disjoint (insert (A i) (Z i)) (insert (A j) (Z j)))
    (L : ℕ) (small : ∀ i ∈ I, (Z i).card ≤ 6*L+2)
    (lp : 1 ≤ L) (big : 768*L ≤ n) (F : SimpleGraph (Fin n))
    (high : ∀ x, 17*n ≤ 20*F.degree x) :
    ∃ (C : SimpleGraph (Fin n)) (g : Fin k ↪ Label n) (h : ℕ → ℕ),
      C ≤ F ∧ (∀ i ∈ I, h i ≤ d) ∧
      (∀ v i j, g v = .inr (i,j) → i ∈ I ∧ j < h i + 2) ∧
      (∀ i ∈ I, ∀ v x, g v = .inl x → x ∉ Z i) ∧
      ∀ e, e ∈ (G.map g).edgeSet ↔
      (∃ z ∈ C.edgeSet, e = Sym2.map Sum.inl z) ∨ ∃ i ∈ I, Virtual A h i e := by
  obtain ⟨hi,fi⟩ := available inA sep
  obtain ⟨C,g,h,r,s,z,m,e⟩ := make t deg (by omega) one few hi fi F (wide Z L few small lp big up F high)
  exact ⟨C,g,h,r,s,z,fun i u v x q h => (mem_sdiff.mp (m v x q)).2
    (mem_biUnion.mpr ⟨i,u,h⟩),e⟩
end
end StarBud


namespace StarRunE
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal
open scoped Classical
noncomputable section
variable {S H I : Type} {W : S → Finset H} {s : S}

theorem viaBill (m : Move W s) (two : 2 ≤ m.L) :
    risk m ≤ 4*m.bal.bill m.o m.B := by
  let P := StarEdge.pairs m.L
  let r := m.bal.r
  let l := (m.L : ℝ)
  have sizep := m.w.pos
  have head : 1 / size (W s) ≤ r := by
    have h : m.w.β * size (W s) ≤ size (W s) :=
      (m.w.deg m.v).trans (by exact_mod_cast card_le_univ _)
    exact (one_div_le_one_div_of_le (mul_pos m.w.db sizep) h).trans (le_max_left _ _)
  have hp : 0 ≤ P := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have rp : 0 < r := m.bal.rp
  have hi : 0 < 1-P*r := sub_pos.mpr m.small
  have lp : 2 ≤ l := by unfold l;exact_mod_cast two
  have pl : l ≤ 2*P := by unfold P;rw [StarEdge.pairs_eq];unfold l at *;nlinarith
  have cost : l*(r*(P*r)/(1-P*r)) ≤ m.bal.bill m.o m.B := by
    refine le_add_of_nonneg_right (sum_nonneg ?_)
    intro i h
    exact (abs_nonneg _).trans (m.bal.decay m.o m.v m.ρ m.B m.start i (mem_range.mp h) m.v)
  have main : l^2*r^2/(1-P*r) ≤ 2*m.bal.bill m.o m.B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hi.le
    nlinarith only [mul_le_mul_of_nonneg_right pl (show 0 ≤ l*r^2 by positivity)]
  have extra : (l*(1/size (W s)))^2 ≤ 2*m.bal.bill m.o m.B := by
    refine le_trans ?_ main
    rw [le_div_iff₀ hi,mul_pow]
    have z := pow_le_pow_left₀ (one_div_pos.mpr sizep).le head 2
    exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans
      (mul_le_mul_of_nonneg_left z (sq_nonneg _))
  unfold risk
  linarith only [max_le main extra]

theorem charge [Fintype S] (m : Move W s) (two : 2 ≤ m.L) (c : ℝ) (cn : m.noise ≤ c) :
    overhead m ≤ 4*(1+c)*m.toll := by
  let M := size (W s)
  let l := (m.L : ℝ)
  have pos : 0 < M-l := sub_pos.mpr m.spare
  have id : M/(M-l) = 1+m.noise := by
    change M/(M-l) = 1+l/(M-l)
    field_simp;ring
  have q : 0 ≤ m.toll := (abs_nonneg _).trans (m.drift ∅ 0).1
  calc
    _ ≤ 4*m.bal.bill m.o m.B * (M/(M-l))^2 :=
      mul_le_mul_of_nonneg_right (viaBill m two) (sq_nonneg _)
    _ = 4*(1+m.noise)*m.toll := by
      rw [← id]
      change _ = 4*(M/(M-l))*(M*m.bal.bill m.o m.B/(M-l))
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) q

variable [Fintype H] {k : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)
omit [Fintype H] in
theorem rise (gu : b.γ ≤ 1) (j : ℕ) (hj : j < p.len) : 0 ≤ b.R (j+1)-b.R j := by
  have sp : 0 < p.left j - p.L j := by
    have z := (p.monotone (j+1) p.len hj le_rfl).trans_lt p.room
    rw [p.add j hj] at z
    unfold Book.left;rw [sub_sub];exact sub_pos.mpr (by exact_mod_cast z)
  have mp : 0 < p.left j := by linarith [Nat.cast_nonneg (α := ℝ) (p.L j)]
  have ap : 0 < scale b.β := by have := b.bp;unfold scale;positivity
  have z : 0 ≤ (if p.parent j = none then 0 else scale b.β) := by split <;> positivity
  have cp : 0 ≤ StarEdge.pairs (p.L j) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have rho : 0 ≤ 1-b.γ/4 := by linarith
  apply le_trans _ (b.grow j hj)
  unfold drift StarFair.charge
  dsimp only
  exact div_nonneg (mul_nonneg mp.le (add_nonneg (by positivity)
    (sum_nonneg fun i _ => by positivity))) sp.le

theorem daily (gu : b.γ ≤ 1) (j : ℕ) (hj : j < p.len) (two : 2 ≤ p.L j) :
    (sched b).r j ≤ 4*(1+b.c)*(b.R (j+1)-b.R j) := by
  have cp := b.cp
  refine capBound b j _ _ (mul_nonneg (by positivity) (rise b gu j hj)) ?_
  intro s t e
  unfold go at e
  split at e
  · rename_i h
    cases e
    have u := (b.cell h).choose_spec
    exact (charge (turn h.1 h.2.1 (b.cell h).choose) two b.c u.1).trans
      (mul_le_mul_of_nonneg_left u.2 (by positivity))
  contradiction

theorem total (gu : b.γ ≤ 1) (two : ∀ j < p.len, 0 < j → 2 ≤ p.L j) :
    ∑ i ∈ range p.len, (sched b).r i ≤
      (sched b).r 0 + 4*(1+b.c)*(b.R p.len-b.R 0) := by
  have aux (n : ℕ) (hn : n ≤ p.len) : ∑ i ∈ range n, (sched b).r i ≤
      (sched b).r 0 + 4*(1+b.c)*(b.R n-b.R 0) := by
    induction n with
    | zero => simpa using (sched b).rp 0
    | succ j ih =>
      rw [sum_range_succ]
      by_cases z : j = 0
      · subst j
        simp only [range_zero,sum_empty,zero_add]
        have cp := b.cp
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (rise b gu 0 hn))
      linarith [ih (by omega),daily b gu j hn (two j hn (by omega))]
  exact aux _ le_rfl
end
end StarRunE

namespace StarRunE
open StarFlow StarWalk StarState StarClock Finset StarFair StarLocal StarRates
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)

theorem cost (D : ℝ) (dp : 0 < D) (F : ℕ → ℝ) (fp : ∀ j, 0 ≤ F j)
    (h : ∀ j < p.len, ∀ s t, go b j s = some t →
      D ≤ t.m.w.D ∧ t.m.bal.fee t.m.o t.m.B * size (pool s)^2 ≤ F j) :
    ∑ i ∈ range p.len, (sched b).c i ≤
      2*(∑ i ∈ range p.len, ((p.L i-1 : ℕ):ℝ))/D + ∑ i ∈ range p.len, F i := by
  rw [← sumCost]
  refine sum_le_sum ?_
  intro j hj
  have f := fp j
  refine capBound b j _ _ (by unfold costRate;positivity) ?_
  intro s t e
  obtain ⟨l,r⟩ := h j (mem_range.mp hj) s t e
  have q := localCost t D (F j) dp l r f
  unfold go at e
  split at e
  · cases e;exact q
  contradiction

theorem tariff (gu : b.γ ≤ 1) (two : ∀ j < p.len, 0 < j → 2 ≤ p.L j)
    (D : ℝ) (dp : 0 < D) (F : ℕ → ℝ) (fp : ∀ j, 0 ≤ F j)
    (h : ∀ j < p.len, ∀ s t, go b j s = some t →
      D ≤ t.m.w.D ∧ t.m.bal.fee t.m.o t.m.B * size (pool s)^2 ≤ F j) :
    (sched b).plan.price ≤
      Real.exp ((sched b).r 0 + 4*(1+b.c)*(b.R p.len-b.R 0)) *
      (2*(∑ i ∈ range p.len, ((p.L i-1 : ℕ):ℝ))/D + ∑ i ∈ range p.len, F i) /
      size (pool p.start)^2 := by
  rw [Schedule.exactPrice]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_mul (Real.exp_le_exp.mpr (total b gu two)) (cost b D dp F fp h)
    (sum_nonneg fun i _ => (sched b).cp i) (Real.exp_pos _).le
end
end StarRunE
