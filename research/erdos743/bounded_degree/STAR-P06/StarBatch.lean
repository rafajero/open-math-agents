import StarResidual

/-! Conditional row accounting for a shared random permutation.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. STAR-P06. -/
namespace StarBatch
open StarWalk StarMasks Finset
open scoped Classical
noncomputable section
variable {H S T : Type} [Fintype S]

def charge (I X : Finset H) : ℝ := (I ∩ X).card

theorem row (p : Law S) (I : Finset H) (X : S → Finset H) :
    mean p (fun s => charge I (X s)) =
      ∑ w ∈ I, StarEdge.mass p.p (fun s => w ∈ X s) := by
  unfold mean StarEdge.mass
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro s _
  have z : I.filter (fun w => w ∈ X s) = I ∩ X s := by ext; simp
  have a := sum_filter (s := I) (fun w => w ∈ X s) (fun _ => p.p s)
  rw [z, sum_const, nsmul_eq_mul] at a
  simp only [charge]
  rw [mul_comm,a]
  exact sum_congr rfl fun w _ => by by_cases h : w ∈ X s <;> simp [h]
theorem upper (p : Law S) (f g : S → ℝ) (h : ∀ s, f s ≤ g s) :
    mean p f ≤ mean p g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (p.pos s)

variable [Fintype H] [Fintype (Equiv.Perm H)]
def weight (A B : Finset H) : ℝ :=
  (A.card*(B.card : ℝ) - (A ∩ B).card) /
    ((Fintype.card H : ℝ) * (Fintype.card H - (1:ℝ)))

theorem maskedRow (A B I : Finset H) (v : H) (hv : v ∉ I)
    (K : Equiv.Perm H → Law S) (X : Equiv.Perm H → S → Finset H)
    (q : ℝ) (err : Equiv.Perm H → H → ℝ)
    (localBound : ∀ σ w, w ∈ I → StarEdge.mass (K σ).p (fun s => w ∈ X σ s) ≤
      (if σ v ∈ A ∧ σ w ∈ B then q else 0) + err σ w) :
    mean (permLaw H) (fun σ => mean (K σ) (fun s => charge I (X σ s))) ≤
      I.card * (weight A B * q) + mean (permLaw H) (fun σ => ∑ w ∈ I, err σ w) := by
  simp only [row]
  let p := permLaw H
  refine le_trans (upper p _ (fun σ => ∑ w ∈ I,
    ((if σ v ∈ A ∧ σ w ∈ B then q else 0) + err σ w))
    (fun σ => sum_le_sum (localBound σ))) ?_
  simp only [mean,sum_add_distrib,mul_add, mul_sum]
  apply le_of_eq
  congr 1
  rw [sum_comm]
  calc
    _ = ∑ _w ∈ I, weight A B * q := by
      refine sum_congr rfl fun w hw => ?_
      have ne : v ≠ w := by rintro rfl; contradiction
      have a : weight A B = inclusion A B v w := (jointCells A B v w ne).symm
      rw [a,inclusion,StarEdge.mass,sum_mul]
      apply sum_congr rfl
      intro σ _
      split <;> simp [p]
    _ = _ := by rw [sum_const,nsmul_eq_mul]


omit [Fintype H] [Fintype (Equiv.Perm H)] in
theorem unionCharge (L : Finset T) (I Z : Finset H) (X : T → Finset H)
    (cover : ∀ w ∈ I, w ∈ Z → ∃ t ∈ L, w ∈ X t) :
    charge I Z ≤ ∑ t ∈ L, charge I (X t) := by
  have h : I ∩ Z ⊆ L.biUnion (fun t => I ∩ X t) := by
    intro w hw
    obtain ⟨a,b⟩ := mem_inter.mp hw
    obtain ⟨t,ht,u⟩ := cover w a b
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨a,u⟩⟩
  unfold charge
  exact_mod_cast (card_le_card h).trans card_biUnion_le

theorem batch (L : Finset T) (A B : T → Finset H) (I : Finset H) (v : H)
    (hv : v ∉ I) (K : Equiv.Perm H → Law S)
    (Z : Equiv.Perm H → S → Finset H) (X : T → Equiv.Perm H → S → Finset H)
    (q : T → ℝ) (err : T → Equiv.Perm H → H → ℝ)
    (cover : ∀ σ s w, w ∈ I → w ∈ Z σ s → ∃ t ∈ L, w ∈ X t σ s)
    (bound : ∀ t ∈ L, ∀ σ w, w ∈ I → StarEdge.mass (K σ).p (fun s => w ∈ X t σ s) ≤
      (if σ v ∈ A t ∧ σ w ∈ B t then q t else 0) + err t σ w) :
    mean (permLaw H) (fun σ => mean (K σ) (fun s => charge I (Z σ s))) ≤
      I.card * (∑ t ∈ L, weight (A t) (B t) * q t) +
      ∑ t ∈ L, mean (permLaw H) (fun σ => ∑ w ∈ I, err t σ w) := by
  refine le_trans (upper _ _ (fun σ => mean (K σ)
    (fun s => ∑ t ∈ L, charge I (X t σ s)))
    (fun σ => upper _ _ _ fun s => unionCharge L I _ _ (cover σ s))) ?_
  have swap {U : Type} [Fintype U] (p : Law U) (F : U → T → ℝ) :
      mean p (fun u => ∑ t ∈ L, F u t) = ∑ t ∈ L, mean p (fun u => F u t) := by
    simp only [mean,mul_sum]
    rw [sum_comm]
  simp only [swap]
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun t ht => maskedRow _ _ _ _ hv K _ _ _ (bound t ht)

omit [Fintype (Equiv.Perm H)] in
theorem cancelMask (A : Finset H) (D e : ℝ) (ha : 1 < (A.card : ℝ)) :
    weight A A * (2*e/(D*(A.card : ℝ)^2)) =
      (1-1/(A.card : ℝ)) * (2*e/(D*(Fintype.card H : ℝ)*(Fintype.card H-1 : ℝ))) := by
  have h : (A.card : ℝ) ≠ 0 := by linarith
  unfold weight
  rw [inter_self]
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  field_simp

omit [Fintype H] [Fintype (Equiv.Perm H)] in
theorem pairStep (A B : Finset H) (p : Law S) (X Y : S → Finset H)
    (n x ε : ℝ) (hn : 0 < n)
    (cap : mean p (fun s => charge (A ∩ B) (X s) + charge (A ∩ B) (Y s)) ≤
      2*x*((A ∩ B).card : ℝ) + ε*n) :
    let Z := fun s => (charge (A ∩ B) (X s) + charge (A ∩ B) (Y s))/n
    (mean p (fun s => Z s - mean p Z) = 0) ∧
    ∀ s, ((A ∩ B).card : ℝ)/n - (((A \ X s) ∩ (B \ Y s)).card : ℝ)/n ≤
      2*x*(((A ∩ B).card : ℝ)/n) + ε + (Z s - mean p Z) := by
  intro Z
  constructor
  · have hc := mean_const p (mean p Z)
    unfold mean at hc ⊢
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr hc.symm
  intro s
  have a : mean p Z ≤ (2*x*((A ∩ B).card : ℝ) + ε*n)/n := by
    simpa only [Z, mean,div_eq_mul_inv,← mul_assoc,← sum_mul] using
      div_le_div_of_nonneg_right cap hn.le
  have b : ((A ∩ B).card : ℝ) ≤ (((A \ X s) ∩ (B \ Y s)).card : ℝ) +
      charge (A ∩ B) (X s) + charge (A ∩ B) (Y s) := by
    unfold charge
    exact_mod_cast StarFive.pairLoss A B (X s) (Y s)
  have c : ((A ∩ B).card : ℝ)/n - (((A \ X s) ∩ (B \ Y s)).card : ℝ)/n ≤ Z s := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  rw [add_div,mul_div_cancel_right₀ _ hn.ne',mul_div_assoc] at a
  linarith

open StarLocal StarTree
omit [Fintype (Equiv.Perm H)] in
theorem sampledRow {L : ℕ} (o : Window.Order L) (v x : H) (w : Window H)
    (I : Finset H) (ne : x ∉ I) (sub : I ⊆ w.N x)
    (hd : 0 < w.D) (small : StarEdge.pairs L*w.r < 1) (hl : 0 < L) :
    let q := w.sample o v w.π w.capπ small
    let e := w.r^2*(StarEdge.pairs L*w.r)/(1-StarEdge.pairs L*w.r) +
      (w.θ/w.D)/vol w.N
    let X := fun a => I.filter fun y => ∃ i ∈ indices L, present o v x y i a
    mean q (fun a => charge I (X a)) ≤
      I.card * (2*((L-1 : ℕ) : ℝ)/(w.D*size H^2) + 2*((L-1 : ℕ) : ℝ)*e) := by
  intro q e X
  rw [row,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have hxy : x ≠ y := by rintro rfl; contradiction
  have b := (abs_le.mp (oneTree o v x y w hxy (sub hy) hd small hl).2).2
  have h : (fun a => y ∈ X a) = (fun a => ∃ i ∈ indices L, present o v x y i a) := by
    funext a
    simp [X,hy]
  rw [h,add_comm]
  exact sub_le_iff_le_add.mp b


def joint (K : Equiv.Perm H → Law S) : Law (Equiv.Perm H × S) where
  p z := (permLaw H).p z.1 * (K z.1).p z.2
  pos z := mul_nonneg ((permLaw H).pos _) ((K z.1).pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Law.total, mul_one]

omit [Fintype H] in
theorem disintegrate (K : Equiv.Perm H → Law S) (F : Equiv.Perm H × S → ℝ) :
    mean (joint K) F = mean (permLaw H) (fun σ => mean (K σ) (fun s => F (σ,s))) := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp only [joint,mul_assoc,mul_sum]

omit [Fintype H] in
theorem step (K : Equiv.Perm H → Law S) (A B : Finset H)
    (X Y : Equiv.Perm H → S → Finset H) (n x e₁ e₂ : ℝ) (hn : 0 < n)
    (left : mean (permLaw H) (fun σ => mean (K σ) (fun s => charge (A ∩ B) (X σ s))) ≤
      ((A ∩ B).card : ℝ)*x + e₁)
    (right : mean (permLaw H) (fun σ => mean (K σ) (fun s => charge (A ∩ B) (Y σ s))) ≤
      ((A ∩ B).card : ℝ)*x + e₂) :
    let Z := fun z : Equiv.Perm H × S =>
      (charge (A ∩ B) (X z.1 z.2) + charge (A ∩ B) (Y z.1 z.2))/n
    (mean (joint K) (fun z => Z z - mean (joint K) Z) = 0) ∧
    ∀ z : Equiv.Perm H × S, ((A ∩ B).card : ℝ)/n -
      (((A \ X z.1 z.2) ∩ (B \ Y z.1 z.2)).card : ℝ)/n ≤
      2*x*(((A ∩ B).card : ℝ)/n) + (e₁+e₂)/n + (Z z - mean (joint K) Z) := by
  apply pairStep A B (joint K) (fun z => X z.1 z.2) (fun z => Y z.1 z.2)
    n x ((e₁+e₂)/n) hn
  rw [disintegrate,div_mul_cancel₀ _ hn.ne']
  simp only [mean,mul_add,sum_add_distrib] at left right ⊢
  linarith

end
end StarBatch
