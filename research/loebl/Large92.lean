import Large91
/- Loebl–Komlós–Sós, partial result. Rafael Jerônimo de Lima e Silva (@rafajero)
with Codex. Requires Large91, P248 and their research dependencies. Lean 4.33.1.
Generalizes the five-anchor counting method and the six-anchor decomposition.
Earlier minimum-host deletion due to @PhantasticUniverse.
See LKS.Round92.range92, excess92Combined and reduced92. See also dual, joint, singleArm and rankGroups.
The trivalent case for arbitrary host orders and all small parameters remains open. -/

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round92
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {W U R L : Finset (Fin n)} {x y : Fin n}
open LKS.Round90

section
def lossNew (t h w : ℕ) := if w < 14 then 6 else min 6 (t+4-h)
def rateNew (t h m w : ℕ) :=
  if h ≤ t+4 then (t-4+2*lossNew t h w)*(2*t+2-m) else 0
def CheapNew (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H U W : Finset (Fin n)) (x : Fin n) :=
  (∑ y ∈ G.neighborFinset x ∩ Hᶜ, rateNew t (degIn G H y) (degIn G U y) (degIn G W y)) <
    (((t-4)*(t+7))*(t-2))+((t-4)*(t+7))*degIn G (H \ U) x

open LKS.Round89 (cost invoice prune rich thick rowSix)
set_option maxHeartbeats 6500000 in
theorem billNew (ht : 30 ≤ t) (h w m b i : ℕ) (hm : m=w+b) (le : m ≤ h) :
    w*rateNew t h m w+b*tax t h m+(t-4)*(t+7)*min (t+4) i+2*((t-4)*(t+7))*min (t+4) h <
      (t-4)*(t+7)*(t-2)+2*((t-4)*(t+7))*(t+3)+((t-4)*(t+7))*cost t i w := by
  let k := t-4
  let K := k*(t+7)
  have ke : k+4=t := by unfold k;omega
  have kp : 26 ≤ k := by omega
  have a : k*(t+7) = K := rfl
  have z := Nat.mul_le_mul_left K (show min (t+4) i ≤ cost t i w + (7-w) by unfold cost;omega)
  have p := congrArg (fun v => K*v) (show t-2+2=t by omega)
  have L : 37 ≤ t+7 := by omega
  have j := Nat.mul_le_mul_left K (show 7-w ≤ 7 by omega)
  have r : 26*K ≤ K*k := by rw [mul_comm 26];exact Nat.mul_le_mul_left _ kp
  have pos : 0 < K := by unfold K;positivity
  change _ + _ + K*_+2*K*_ < K*_+2*K*_+K*_
  by_cases u : h ≤ t+4
  · have e : 2*t+2-m+m=2*t+2 := by omega
    have sq : m*(2*t+2-m) ≤ (t+1)^2 := by
      nlinarith [congrArg (fun v => m*v) e,sq_nonneg ((m:ℤ)-(t:ℤ)-1)]
    have wm : w ≤ m := by omega
    let d := lossNew t h w
    have db : d ≤ 6 := by unfold d lossNew;split <;> omega
    have cap : w*rateNew t h m w+b*tax t h m ≤ k*(t+1)^2+2*d*(w*(2*t+2-m)) := by
      have v : tax t h m ≤ k*(2*t+2-m) := by unfold tax k;split <;> omega
      rw [rateNew,if_pos u]
      change w*((k+2*d)*_) + _ ≤ _
      subst m
      nlinarith only [Nat.mul_le_mul_left b v,Nat.mul_le_mul_left k sq]
    have big : w*rateNew t h m w+b*tax t h m < K*k+2*d*K := by
      have b0 := (Nat.mul_le_mul_right (2*t+2-m) wm).trans sq
      have id2 : (t+1)^2+t=K+29 := by
        unfold K
        nlinarith only [congrArg (fun v => v*(t+7)) ke]
      nlinarith only [cap,Nat.mul_le_mul_left (2*d) b0,
        congrArg (fun v => (k+2*d)*v) id2,Nat.mul_le_mul kp (show 1 ≤ t-29 by omega),
        Nat.mul_le_mul_left k (show 30 ≤ t by omega),Nat.mul_le_mul_left (2*d) (show 29 ≤ t by omega),kp]
    rw [min_eq_right u]
    by_cases small : w < 7
    · have bd : w*(2*t+2-m) ≤ (5*K/12) := by
        have top := Nat.mul_le_mul (show w ≤ 6 by omega) (show 2*t+2-m ≤ 2*t+2 by omega)
        apply Nat.le_div_iff_mul_le (by decide) |>.mpr
        unfold K
        nlinarith only [top,Nat.mul_le_mul_right (t+7) kp,ht,congrArg (fun v => v*(t+7)) ke,sq_nonneg ((t:ℤ)-30)]
      by_cases lab : h ≤ t-2
      · have e2 : (t+1)^2 < K := by
          unfold K
          nlinarith only [ht,congrArg (fun v => v*(t+7)) ke]
        nlinarith only [cap,Nat.mul_lt_mul_of_pos_left e2 (show 0 < k by omega),Nat.mul_le_mul db bd,
          Nat.mul_le_mul_left K (show h+6 ≤ t+4 by omega),j,z,p,congrArg (fun v => K*v) ke,pos,
          show (5*K/12)*12 ≤ 5*K by omega]
      rw [tax,if_neg lab,mul_zero,rateNew,if_pos u]
      have b1 : w*((k+2*d)*(2*t+2-m)) ≤ (k+12)*((5*K/12)) := by
        rw [←mul_assoc,mul_comm w,mul_assoc]
        exact Nat.mul_le_mul (by omega) bd
      change w*((k+2*d)*_)+_+K*_+2*K*_ < _
      nlinarith only [b1,p,r,j,z,Nat.mul_le_mul_left K u,congrArg (fun v => K*v) ke,
        Nat.mul_le_mul_left (k+12) (show (5*K/12)*12 ≤ 5*K by omega),pos]
    rw [show 7-w=0 by omega] at z
    by_cases dh : d+h ≤ t+4
    · nlinarith only [big,z,p,Nat.mul_le_mul_left K dh,congrArg (fun v => K*v) ke,
        show 1 ≤ K from pos]
    have sm : w ≤ 13 := by unfold d lossNew at dh;split at dh <;> omega
    rw [rateNew,if_pos u,tax,if_neg (show ¬h ≤ t-2 by omega),mul_zero]
    change w*((k+2*d)*_)+_+K*_+2*K*_ < _
    have b0 : w*(2*t+2-m) ≤ 13*(2*t+2-13) := by
      have g := Nat.mul_le_mul sm (show w ≤ 13 by omega)
      nlinarith only [Nat.mul_le_mul_left w (show 2*t+2-m+w ≤ 2*t+2 by omega),
        Nat.mul_le_mul_right (2*t+2-26) sm,show 2*t+2-26+26=2*t+2 by omega,
        congrArg (fun j => w*j) (show 2*t+2-26+26=2*t+2 by omega),
        show 2*t+2-13+13=2*t+2 by omega,sq_nonneg ((w:ℤ)-13)]
    have b1 := Nat.mul_le_mul (show k+2*d ≤ k+12 by omega) b0
    have margin : (k+12)*(13*(2*t+2-13)) < K*k := by
      unfold K
      nlinarith only [congrArg (fun v => (k+12)*v) ke,congrArg (fun v => k*k*v) ke,
        Nat.mul_le_mul_left (k*k) kp,Nat.mul_le_mul_left k kp,kp,
        congrArg (fun v => (k+12)*v) (show 2*t+2-13+13=2*t+2 by omega),
        sq_nonneg ((k:ℤ)-26)]
    nlinarith only [margin,b1,p,z,Nat.mul_le_mul_left K u,congrArg (fun v => K*v) ke]
  rw [rateNew,if_neg u,tax,if_neg (by omega)]
  nlinarith only [p,r,j,z,Nat.mul_le_mul_left K (min_le_left (t+4) h),congrArg (fun v => K*v) ke,pos]


end


section
open LKS.Round89 (invoice)
set_option maxHeartbeats 3800000 in
theorem fund91New (ht : 30 ≤ t) (bk : Blacklist t G H B g) (xx : X ⊆ H) :
    (((t-4)*(t+7))*(t-2))*B.card+((t-4)*(t+7))*(∑ u ∈ B, degIn G X u) ≤
      ∑ y ∈ Hᶜ, degIn G B y * tax t (degIn G H y) (degIn G (H \ X) y) := by
  let A (u : Fin n) := Hᶜ.filter (mark G H g u)
  let fee (y : Fin n) := tax t (degIn G H y) (degIn G (H \ X) y)
  have each (u) (m : u ∈ B) : (((t-4)*(t+7))*(t-2))+((t-4)*(t+7))*degIn G X u ≤ ∑ y ∈ A u, fee y := by
    obtain ⟨sh,sz,l⟩ := bk.labels u m
    have count : (A u).card*((((t-4)*(t+7))*(t-2))+((t-4)*(t+7))*degIn G X u) ≤ (∑ y ∈ A u, (t+7)*fee y) := by
      rw [← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro y ym
      have q := (mem_filter.mp ym).2.2
      have s : zone62 G (H \ X) y ⊆ g u := (inter_subset_inter (Subset.refl _) sdiff_subset).trans q
      have r : zone62 G X u ⊆ g u := (inter_subset_inter (Subset.refl _) xx).trans (mem_filter.mp sh).2
      have d : Disjoint (zone62 G (H \ X) y) (zone62 G X u) :=
        sdiff_disjoint.mono inter_subset_right inter_subset_right
      have p := card_le_card (union_subset s r)
      rw [card_union_of_disjoint d] at p
      change degIn G (H \ X) y + degIn G X u ≤ _ at p
      have c : degIn G H y ≤ t-2 := (card_le_card q).trans sz
      unfold fee tax
      rw [if_pos c,←mul_add,←mul_assoc,mul_comm (t+7) (t-4)]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [← mul_sum] at count
    have b := (Nat.mul_le_mul_right _ l).trans count
    exact Nat.le_of_mul_le_mul_left b (by omega)
  have e := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm B.card,← mul_sum] at e
  apply e.trans
  unfold A
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y yl
  rw [← sum_filter,sum_const,smul_eq_mul]
  unfold fee
  have q : debits G H B g y ⊆ G.neighborFinset y ∩ B := by
    intro u um
    obtain ⟨m,h,_⟩ := mem_filter.mp um
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,m⟩
  have l : (debits G H B g y).card ≤ degIn G B y := card_le_card q
  unfold tax
  split
  · exact Nat.mul_le_mul_right _ l
  simp

set_option maxHeartbeats 3800000 in
theorem pick91New (ht : 30 ≤ t) (bk : Blacklist t G H B g) (xs : X ⊆ H \ B) (wh : W=(H \ B) \ X)
    (hp : 0<H.card) (med : Hᶜ.card ≤ H.card) (bl : invoice t G Hᶜ X W ≤ 5*X.card)
    (cap : (t+3)*X.card ≤ (∑ y ∈ Hᶜ, min (t+4) (degIn G X y)) + ∑ u ∈ X, degIn G (H \ X) u)
    (full : (t+3)*H.card ≤ ∑ y ∈ Hᶜ, min (t+4) (degIn G H y)) :
    ∃ x ∈ W, CheapNew t G H (H \ X) W x := by
  have xx := xs.trans sdiff_subset
  have base := fund91New ht bk xx
  have wb : W ∪ B=H \ X := by
    ext i
    rw [wh]
    simp only [mem_union,mem_sdiff]
    have p := @xs i
    have b := @bk.sub i
    simp only [mem_sdiff] at p
    tauto
  have dw : Disjoint W B := wh.symm ▸ sdiff_disjoint.mono_left sdiff_subset
  have e (y) : degIn G W y+degIn G B y=degIn G (H \ X) y := by
    rw [← degIn_union_of_disjoint G dw,wb]
  have colsum :
      (∑ y ∈ Hᶜ, degIn G W y * rateNew t (degIn G H y) (degIn G (H \ X) y) (degIn G W y)) +
      (∑ y ∈ Hᶜ, degIn G B y * tax t (degIn G H y) (degIn G (H \ X) y)) +
      ((t-4)*(t+7))*(∑ y ∈ Hᶜ, min (t+4) (degIn G X y)) + (2*((t-4)*(t+7)))*(∑ y ∈ Hᶜ, min (t+4) (degIn G H y)) <
      ((((t-4)*(t+7))*(t-2))+(2*((t-4)*(t+7)))*(t+3))*Hᶜ.card+((t-4)*(t+7))*invoice t G Hᶜ X W := by
    unfold invoice
    rw [show ((((t-4)*(t+7))*(t-2))+(2*((t-4)*(t+7)))*(t+3))*Hᶜ.card=∑ _ ∈ Hᶜ,((((t-4)*(t+7))*(t-2))+(2*((t-4)*(t+7)))*(t+3):ℕ) by simp [mul_comm],
      mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    have tpos : 0<t-4 := by omega
    have ne : Hᶜ.Nonempty := by
      by_contra! nil
      rw [nil,sum_empty] at full
      exact (Nat.not_le_of_gt (by positivity)) full
    apply sum_lt_sum_of_nonempty ne
    intro y _
    apply billNew ht _ _ _ _ _ (e y).symm
    have := degIn_sdiff_add G xx y
    omega
  by_contra! no
  have score : (((t-4)*(t+7))*(t-2))*W.card+((t-4)*(t+7))*(∑ u ∈ W, degIn G X u) ≤
      ∑ y ∈ Hᶜ, degIn G W y * rateNew t (degIn G H y) (degIn G (H \ X) y) (degIn G W y) := by
    unfold CheapNew at no
    rw [Finset.sdiff_sdiff_eq_self xx] at no
    push Not at no
    have l := sum_le_sum no
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm W.card,← mul_sum] at l
    apply l.trans
    have a (u) : G.neighborFinset u ∩ Hᶜ=Hᶜ.filter fun y => G.Adj y u := by
      ext; simp [G.adj_comm,and_comm]
    simp_rw [a,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    simp only [← sum_filter,sum_const,smul_eq_mul,degIn_eq_filter,le_refl]
  have q := card_sdiff_add_card_eq_card xx
  rw [← wb,card_union_of_disjoint dw] at q
  rw [sum_degIn_comm G X,← wb,sum_union dw] at cap
  have g := Nat.mul_le_mul_left ((((t-4)*(t+7))*(t-2))+(2*((t-4)*(t+7)))*(t+3)) med
  have h0 := Nat.sub_add_cancel (show 2 ≤ t by omega)
  nlinarith only [g,colsum,base,score,Nat.mul_le_mul_left ((t-4)*(t+7)) bl,
    Nat.mul_le_mul_left ((t-4)*(t+7)) cap,Nat.mul_le_mul_left (2*((t-4)*(t+7))) full,
    congrArg (fun v => ((t-4)*(t+7))*(t-2)*v) q,
    congrArg (fun v => ((t-4)*(t+7))*X.card*v) h0]


end


section
def poorNew (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W : Finset (Fin n)) (y : Fin n) :=
  degIn G H y < t-1 ∨ degIn G W y < 14

noncomputable def poolNew (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W R : Finset (Fin n)) (x : Fin n) :=
  (low G H x ∩ trap70 G H R).filter (fun y => ¬poorNew t G H W y)

def creditNew (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W : Finset (Fin n)) (y : Fin n) :=
  6-lossNew t (degIn G H y) (degIn G W y)

noncomputable def stockNew (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W R : Finset (Fin n)) (x : Fin n) :=
  ∑ y ∈ poolNew t G H W R x, creditNew t G H W y

theorem ceilingNew (rc : R.card ≤ t+4) :
    stockNew t G H W R x ≤ (poolNew t G H W R x).card * (6-(t+4-R.card)) := by
  rw [stockNew,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y m
  have h : degIn G H y ≤ R.card := card_le_card (mem_filter.mp (mem_inter.mp (mem_filter.mp m).1).2).2
  unfold creditNew lossNew
  split <;> omega

variable {E : Finset (Fin n)}
set_option maxHeartbeats 3000000 in
theorem rowsPoolNew (wh : W ⊆ H) (xm : x ∈ W) (rc : R.card ≤ t+4)
    (eq : Y = poolNew t G H W R x) (ys : 19 ≤ Y.card) :
    ∃ X ⊆ W, x ∈ X ∧ (∀ u ∈ X, 6 ≤ degIn G Y u) ∧ ∀ y ∈ Y, 8 ≤ degIn G X y := by
  let A := R ∩ W
  let X := A.filter (fun u => 6 ≤ degIn G Y u)
  let B := A \ X
  have f (y) (m : y ∈ Y) : zone62 G W y ⊆ A ∧ 14 ≤ degIn G W y ∧
      A.card+(t-1) ≤ R.card + degIn G A y ∧ x ∈ zone62 G W y := by
    rw [eq] at m
    obtain ⟨l,g⟩ := mem_filter.mp m
    unfold poorNew at g
    obtain ⟨i,j⟩ := mem_inter.mp l
    have z := (mem_filter.mp j).2
    have ar : A ⊆ R := inter_subset_left
    have l1 := card_le_card (show A \ zone62 G A y ⊆ R \ zone62 G H y from by
      intro v vm
      obtain ⟨u,o⟩ := mem_sdiff.mp vm
      exact mem_sdiff.mpr ⟨ar u,fun b => o (zone69.mpr ⟨(zone69.mp b).1,u⟩)⟩)
    have l2 : (A \ zone62 G A y).card+degIn G A y=A.card := card_sdiff_add_card_eq_card inter_subset_right
    have l3 : (R \ zone62 G H y).card+degIn G H y=R.card := card_sdiff_add_card_eq_card z
    exact ⟨subset_inter ((inter_subset_inter (Subset.refl _) wh).trans z) inter_subset_right,by omega,
      by omega,zone69.mpr ⟨(zone69.mp i).1.symm,xm⟩⟩
  have bx : B ⊆ A := sdiff_subset
  have bc : B.card ≤ 6 := by
    have up (u) (m : u ∈ B) : degIn G Y u ≤ 5 := by
      obtain ⟨l,g⟩ := mem_sdiff.mp m
      exact Nat.le_of_not_gt fun h => g (mem_filter.mpr ⟨l,h⟩)
    have lo (y) (m : y ∈ Y) : B.card+(t-1) ≤ R.card + degIn G B y := by
      have e := (f y m).2.2.1
      have b := degIn_sdiff_add G bx y
      have d := card_sdiff_add_card_eq_card bx
      have u : degIn G (A \ B) y ≤ (A \ B).card := card_le_card inter_subset_right
      omega
    have a := sum_le_sum up
    rw [sum_const,smul_eq_mul,sum_degIn_comm] at a
    have b := sum_le_sum lo
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at b
    by_contra! no
    nlinarith only [a,b,Nat.mul_le_mul_left Y.card (show R.card ≤ t-1+5 by omega),ys,no,
        mul_nonneg (show (0:ℤ) ≤ (Y.card:ℤ)-19 by omega) (show (0:ℤ) ≤ (B.card:ℤ)-7 by omega)]
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<Y.card by omega)
  have hx : x ∈ A := (f y ym).1 (f y ym).2.2.2
  have xrow : Y ⊆ zone62 G Y x := fun v vm => zone69.mpr ⟨(zone69.mp (f v vm).2.2.2).1.symm,vm⟩
  refine ⟨X,(filter_subset ..).trans inter_subset_right,mem_filter.mpr ⟨hx,
    le_trans (by omega : 6 ≤ Y.card) (card_le_card xrow)⟩,fun _ m => (mem_filter.mp m).2,?_⟩
  intro v vm
  have de : 14 ≤ degIn G A v := (f v vm).2.1.trans (card_le_card
    (show zone62 G W v ⊆ zone62 G A v from fun _ q => zone69.mpr ⟨(zone69.mp q).1,(f v vm).1 q⟩))
  have z := degIn_sdiff_add G (show X ⊆ A from filter_subset ..) v
  have c : degIn G (A \ X) v ≤ B.card := card_le_card inter_subset_right
  omega


end


section
variable {E : Finset (Fin n)}
set_option maxHeartbeats 3400000 in
theorem seedNew (ht : 30 ≤ t) (uh : U ⊆ H) (ch : CheapNew t G H U W x)
    (cl : Cell t G H F E R x) :
    3*(t+6) < stockNew t G H W R x := by
  let S := low G H x ∩ trap70 G H R
  let e := degIn G (H \ U) x
  let p := t-2+e
  let q := t+4-R.card
  have rc := cl.rc
  have f := cl.fc
  have h := cl.deg
  have sub : low G H x ⊆ (F ∪ E) ∪ S := by
    intro y m
    rcases mem_union.mp (cl.near m) with l|l
    · exact mem_union_left _ l
    exact mem_union_right _ (mem_inter.mpr ⟨m,l⟩)
  have u := (card_le_card sub).trans (card_union_le ..)
  have fc := card_union_le F E
  have lo : t+1 ≤ S.card := by omega
  have ex : zone62 G (H \ U) x ⊆ R :=
    (inter_subset_inter (Subset.refl _) sdiff_subset).trans (mem_filter.mp cl.sh).2
  have ep : e ≤ R.card := card_le_card ex
  let k := t-4
  have pos : 0<k := by unfold k;omega
  have sum : S.card*(6*(2*p)) + S.card*(k*p) < (k*(t+7))*p + stockNew t G H W R x*(2*p) := by
    have eq : stockNew t G H W R x = ∑ y ∈ S, creditNew t G H W y := by
      unfold stockNew poolNew
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      split
      · rfl
      next no =>
        unfold poorNew at no
        unfold creditNew lossNew
        split <;> omega
    let f y := rateNew t (degIn G H y) (degIn G U y) (degIn G W y)
    have point (y) (m : y ∈ S) :
        6*(2*p)+k*p ≤ f y + creditNew t G H W y*(2*p) := by
      have z := (mem_filter.mp (mem_inter.mp m).2).2
      have yh : degIn G H y ≤ R.card := card_le_card z
      have r : zone62 G U y ⊆ R := (inter_subset_inter (Subset.refl _) uh).trans z
      have ds : Disjoint (zone62 G (H \ U) x) (zone62 G U y) :=
        sdiff_disjoint.mono inter_subset_right inter_subset_right
      have vx := card_le_card (union_subset ex r)
      rw [card_union_of_disjoint ds] at vx
      change e + degIn G U y ≤ R.card at vx
      let l := lossNew t (degIn G H y) (degIn G W y)
      have l6 : 6-l+l=6 := by unfold l lossNew;split <;> omega
      have sm : p ≤ 2*t+2-degIn G U y := by unfold p;omega
      unfold f
      rw [rateNew,if_pos (show degIn G H y ≤ t+4 by omega)]
      change _ ≤ (k+2*l)*(2*t+2-degIn G U y)+(6-l)*(2*p)
      nlinarith only [Nat.mul_le_mul_left (k+2*l) sm,congrArg (fun v => v*p) l6]
    have b := sum_le_sum point
    rw [sum_const,smul_eq_mul,sum_add_distrib,←sum_mul,←eq] at b
    unfold CheapNew at ch
    rw [←mul_add] at ch
    have subf : (∑ y ∈ S, f y) < (k*(t+7))*p :=
      lt_of_le_of_lt (sum_le_sum_of_subset inter_subset_left) ch
    nlinarith only [subf,b]
  have pp : 0<p := by unfold p;omega
  have stockCap : stockNew t G H W R x ≤ S.card*6 := by
    have c := ceilingNew (G:=G) (W:=W) (H:=H) (x:=x) (show R.card ≤ t+4 by omega)
    exact c.trans (Nat.mul_le_mul (card_le_card (filter_subset ..)) (by omega))
  have le : 12*S.card+k*S.card < k*(t+7)+2*stockNew t G H W R x := by
    by_contra! no
    nlinarith only [sum,Nat.mul_le_mul_right p no]
  have ub : S.card<t+7 := by
    by_contra! g
    nlinarith only [le,stockCap,Nat.mul_le_mul_left k g]
  have good : 3*(t+6) < stockNew t G H W R x := by
    nlinarith only [le,Nat.mul_le_mul_left k lo,lo,show k+4=t by unfold k;omega]
  exact good

def eligibleNew (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H U : Finset (Fin n)) (x : Fin n) :=
  (low G H x).filter fun y => degIn G H y ≤ t+4 ∧ degIn G (H \ U) x + degIn G U y ≤ t+4

theorem seesNew (uh : U ⊆ H) (cl : Cell t G H F E R x) :
    low G H x ∩ trap70 G H R ⊆ eligibleNew t G H U x := by
  intro y m
  have rc := cl.rc
  let e := degIn G (H \ U) x
  have ex : zone62 G (H \ U) x ⊆ R :=
    (inter_subset_inter (Subset.refl _) sdiff_subset).trans (mem_filter.mp cl.sh).2
  have z := (mem_filter.mp (mem_inter.mp m).2).2
  have yh : degIn G H y ≤ R.card := card_le_card z
  have r : zone62 G U y ⊆ R := (inter_subset_inter (Subset.refl _) uh).trans z
  have ds : Disjoint (zone62 G (H \ U) x) (zone62 G U y) :=
    sdiff_disjoint.mono inter_subset_right inter_subset_right
  have vx := card_le_card (union_subset ex r)
  rw [card_union_of_disjoint ds] at vx
  change e + degIn G U y ≤ R.card at vx

  exact mem_filter.mpr ⟨(mem_inter.mp m).1,by omega,by change e+_ ≤ _;omega⟩

set_option maxHeartbeats 2000000 in
theorem escapeNew (ht : 30 ≤ t) (uh : U ⊆ H) (ch : CheapNew t G H U W x)
    (cl : Cell t G H F E R x) : ¬ F ⊆ eligibleNew t G H U x := by
  intro sub
  let S := eligibleNew t G H U x
  let e := degIn G (H \ U) x
  let p := t-2+e
  let k := t-4
  have l : low G H x ⊆ S ∪ E := by
    intro y m
    rcases mem_union.mp (cl.near m) with i|i
    · exact union_subset_union sub Subset.rfl i
    exact mem_union_left _ (seesNew uh cl (mem_inter.mpr ⟨m,i⟩))
  have b := (card_le_card l).trans (card_union_le ..)
  have := cl.rc
  have := cl.deg
  have lo : t+7 ≤ S.card := by omega
  let f y := rateNew t (degIn G H y) (degIn G U y) (degIn G W y)
  have point (y) (m : y ∈ S) : k*p ≤ f y := by
    obtain ⟨_,h,v⟩ := mem_filter.mp m
    change e + _ ≤ _ at v
    unfold f
    rw [rateNew,if_pos h]
    exact Nat.mul_le_mul (by unfold k;omega) (by unfold p;omega)
  have sum := sum_le_sum point
  rw [sum_const,smul_eq_mul] at sum
  unfold CheapNew at ch
  rw [←mul_add] at ch
  have lim : (∑ y ∈ S, f y) < (k*(t+7))*p :=
    lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset ..)) ch
  nlinarith only [lim,sum,Nat.mul_le_mul_right (k*p) lo]

open LKS.Round89 (rich thick)
set_option maxHeartbeats 6400000 in
theorem directNew (ht : 30 ≤ t) (wh : W ⊆ H) (uh : U ⊆ H) (xm : x ∈ W)
    (cheap : CheapNew t G H U W x) (rows : ∀ u ∈ W, 6 ≤ (rich G Hᶜ W u).card)
    (cut : ∀ X ⊆ W, x ∈ X → ∀ Y ⊆ Hᶜ, (∀ u ∈ X, 6 ≤ degIn G Y u) →
      (∀ y ∈ Y, 8 ≤ degIn G X y) → ∃ F ⊆ Y, ∃ E R, Cell t G H F E R x) : False := by

  obtain ⟨F,_,E,R,cl⟩ := cut W Subset.rfl xm (thick G Hᶜ W) (filter_subset ..) rows
    (fun _ m => (mem_filter.mp m).2)
  have hi := seedNew ht uh cheap cl
  have rc : R.card ≤ t+4 := by have := cl.rc;omega
  let S := poolNew t G H W R x
  have c : stockNew t G H W R x ≤ S.card*6 :=
    (ceilingNew rc).trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨X,xs,xm',dx,dy⟩ := rowsPoolNew wh xm rc (show S=poolNew t G H W R x from rfl) (by omega)
  have yt : S ⊆ trap70 G H R := (filter_subset ..).trans inter_subset_right
  obtain ⟨F',fy,E',Q,cl'⟩ := cut X xs xm' S (yt.trans (filter_subset ..)) dx dy
  exact escapeNew ht uh cheap cl' (fy.trans ((filter_subset ..).trans (seesNew uh cl)))


end


section
open LKS.Round89 (cost invoice prune rich thick rowSix)
set_option maxHeartbeats 4400000 in
theorem frameDirectNew (sz : 30 ≤ t) (mass : 31 ≤ d) (ka : k=2*(t+5)) (au : A.card=t+5)
    (hn : 0 < n) (ht : T.IsTree) (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (many : t+2 ≤ (univ.filter fun i => T.degree i = 1).card)
    (six : (A.filter fun v => T.degree v ≠ 1).card=6) (b : Frame T A z (t+5) r d) : Nonempty (T.Copy G) := by
  by_contra fail
  have e := card_add_card_compl A
  rw [Fintype.card_fin] at e
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have hi : ∀ i ∈ H, 2*(t+5) ≤ G.degree i := by
    intro i h
    have := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
    omega
  have cap (X : Finset (Fin n)) (s : X ⊆ H) :
      (t+3)*X.card ≤ (∑ y ∈ Hᶜ, min (t+4) (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x := by
    apply clipAll77 (by omega : 8 ≤ t+5) hi _ s
    intro Y ys
    have z := rectangle69 hn ht eq med part (by omega) (by omega) (by omega) fail s ys
    rwa [au,show Aᶜ.card=t+5+1 by omega] at z
  have full : (t+3)*H.card ≤ ∑ y ∈ Hᶜ, min (t+4) (degIn G H y) := by
    simpa [degIn] using cap H Subset.rfl
  obtain ⟨B,g,bk,clear⟩ := blacklist t G H
  have hp : 0 < H.card := by omega
  have hm : Hᶜ.card ≤ H.card := by omega
  have base : 5*(H \ B).card < invoice t G Hᶜ (H \ B) ∅ := by
    by_contra! small
    obtain ⟨_,m,_⟩ := pick91New sz bk Subset.rfl (Finset.sdiff_self _).symm hp hm small (cap _ sdiff_subset) full
    exact notMem_empty _ m
  obtain ⟨X,xs,pay,f,g1⟩ := prune (show (H \ B).Nonempty by
    by_contra! z
    rw [z] at base
    simp [invoice,cost,degIn] at base) base.le
  let W := (H \ B) \ X
  obtain ⟨x,xm,cheap⟩ := pick91New sz bk xs.1 rfl hp hm pay (cap _ (xs.1.trans sdiff_subset)) full
  have rows (u) (m : u ∈ W) := rowSix g1 m f
  have ws : W ⊆ H \ X := sdiff_subset_sdiff sdiff_subset Subset.rfl
  obtain ⟨o,om,rep⟩ := owner ht b six (s:=5) (by have := b.bound;have := b.total;omega)
  have wb : W ⊆ H \ B := sdiff_subset
  have wh := wb.trans sdiff_subset
  apply directNew sz wh sdiff_subset xm cheap rows
  intro V vs xv Y yl dx dy
  have vh := vs.trans wh
  have dis : Disjoint V Y := disjoint_left.mpr fun _ h l => mem_compl.mp (yl l) (vh h)
  have := b.bound
  obtain ⟨p,par,up,f,fx,fj,fc⟩ := grow ht part b dis
    (fun u m => le_trans (by rw [b.cc];omega) (dx u m))
    (fun u m => le_trans (by rw [b.jc];omega) (dy u m)) (.inl ⟨om,xv⟩)
  have hh : H ⊆ high G (2*(t+5)) := le_of_eq (by rwa [←ka])
  have no := mt (graft ka hh b p par up f (fun i h => vh (fj i h))) fail
  rw [image_union] at no
  let Q := b.J.image f.toFun
  let F := b.C.image f.toFun
  have qc : Q.card=6+r := (card_image_of_injOn (f:=f.toFun) (s:=b.J)
    (fun _ m _ l => f.injOn (mem_union_left _ m) (mem_union_left _ l))).trans b.jc
  have cc : F.card=4+r := (card_image_of_injOn (f:=f.toFun) (s:=b.C)
    (fun _ m _ l => f.injOn (mem_union_right _ m) (mem_union_right _ l))).trans b.cc
  have qx : Q ⊆ V := image_subset_iff.mpr fj
  have fl : F ⊆ Hᶜ := (image_subset_iff.mpr fc).trans yl
  have qr (i) : (f.toFun ∘ b.u) i ∈ Q := mem_image_of_mem _ (b.root i)
  have rx : 6 ≤ (univ.filter fun i => (f.toFun ∘ b.u) i=x).card := by
    apply rep.trans
    apply card_le_card
    intro i m
    exact mem_filter.mpr ⟨mem_univ _,by rw [comp_apply,(mem_filter.mp m).2,fx]⟩
  obtain ⟨_,_,E,R,cl,_⟩ := pinned hh b.total b.bound (qx.trans (vs.trans wb)) qc fl cc qr no clear rx
  exact ⟨F,image_subset_iff.mpr fc,E,R,cl⟩

theorem large91New (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    {v : Fin (2*a+1)} (vo : v ∉ A) (dv : T.degree v=3)
    (two : ∀ i ∉ A, i ≠ v → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 37+((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i v)).card ≤ a) :
    Nonempty (T.Copy G) := by
  by_contra bad
  have le := tight hn med ht ac part many bad
  obtain ⟨r,d,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  rw [b.children] at size
  have := b.total
  have six := (sizes ht rfl ac part vo dv two le).2.2.2
  have bb : Frame T A v (a-5+5) r d := by rw [show a-5+5=a by omega];exact b
  exact bad (frameDirectNew (t:=a-5) (by omega) (by omega) (by omega) (by omega) hn ht rfl med part (by omega) six bb)



end


section
open LKS.Round91 (short)
open LKS.Round89 (oneTripleEdge)
theorem range92 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    {v : Fin (2*a+1)} (vo : v ∉ A) (dv : T.degree v=3)
    (two : ∀ i ∉ A, i ≠ v → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 37+((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i v)).card ≤ a ∨
      n ≤ 2*a+8 ∨ n+1+((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i v)).card ≤ 3*a) :
    Nonempty (T.Copy G) := by
  rcases size with h|h|h
  · exact large91New G T A hn med ac ht part vo dv two many h
  · exact short G T A hn med ac ht part vo dv two many h
  exact oneTripleEdge G T A hn med ac ht part vo dv two many h

theorem excess92Combined (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 39 ≤ a ∨ n+3 ≤ 3*a ∨ n ≤ 2*a+8 ∨ a ≤ 5 ∨ 28 ≤ a ∧ ¬ DenseBlock a 2 G (high G (2*a))) :
    Nonempty (T.Copy G) := by
  by_cases big : 39 ≤ a
  · rcases dichotomy excess with two|⟨v,vo,dv,two⟩
    · exact LKS.Round87.p248 G T A hn med ac ht part two many
    by_contra bad
    have le := tight hn med ht ac part many bad
    obtain ⟨r,d,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
    exact bad (large91New G T A hn med ac ht part vo dv two many (by rw [b.children];have := b.bound;omega))
  by_cases h : n ≤ 2*a+8
  · rcases dichotomy excess with two|⟨v,vo,dv,two⟩
    · exact LKS.Round87.p248 G T A hn med ac ht part two many
    exact short G T A hn med ac ht part vo dv two many h
  exact excess90Combined G T A hn med ac ht part excess many (by tauto)

theorem reduced92 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    6 ≤ a ∧ a ≤ 38 ∧ (univ.filter fun i => T.degree i=1).card+3=a ∧
    ∃ z ∉ A, T.degree z=3 ∧ (∀ y ∉ A, y ≠ z → T.degree y ≤ 2) ∧
    ∃ r t, Nonempty (Frame T A z a r t) ∧
    ∃ m, ∃ J : SimpleGraph (Fin m), ∃ _ : DecidableRel J.Adj,
      m ≤ n ∧ Nonempty (J.Copy G) ∧ Reduced75 T J ∧
      a ≤ 36+r ∧ 2*a+9 ≤ m ∧ 3*a ≤ m+r ∧
      (28 ≤ a → DenseBlock a 2 J (high J (2*a))) ∧
      (∀ S ⊆ high J (2*a), S.card < (high J (2*a)).card → (shut70 J (high J (2*a)) S).Nonempty →
        2*(high J (2*a)).card-m+(shut70 J (high J (2*a)) S).card+
          (trap70 J (high J (2*a)) S).card+1 ≤ 2*S.card) ∧
      ∀ U : Finset (Fin m), U.Nonempty → U ⊆ (high J (2*a))ᶜ →
        U.card+(2*(high J (2*a)).card-m) < 2*(highNeighbors J (2*a) U).card := by
  obtain ⟨lo,le,_⟩ := excessReduction G T A hn med ac ht part excess many fail
  have top : a ≤ 38 := by
    by_contra! no
    exact fail (excess92Combined G T A hn med ac ht part excess many (.inl no))
  rcases dichotomy excess with two|⟨v,vo,dv,two⟩
  · exact (fail (LKS.Round87.p248 G T A hn med ac ht part two many)).elim
  obtain ⟨r,t,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  obtain ⟨m,J,d,l,c,red⟩ := local75 (T:=T) (G:=G) ⟨hn,med,fail⟩
  obtain ⟨hm,mj,bad⟩ := red.1
  have no := mt (excess92Combined J T A hm mj ac ht part excess many) bad
  have far := mt (range92 J T A hm mj ac ht part vo dv two many) bad
  rw [b.children] at far
  have := b.total
  push Not at no
  refine ⟨lo,top,le,v,vo,dv,two,r,t,⟨b⟩,m,J,d,l,c,red,by omega,by omega,by omega,?_,?_,expand75 red⟩
  · intro h
    by_contra abs
    exact bad (excessSparse J T A hm mj ac ht part excess many (.inr ⟨h,abs⟩))
  exact fun _ s => bound75 red rfl s

end


section

def exits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Q S Z : Finset (Fin n)) :=
  Hᶜ.filter fun y => (∃ v ∈ S, G.Adj v y) ∧ ∃ w ∈ H \ Q, w ∉ Z ∧ G.Adj y w

def directOut (G : SimpleGraph (Fin n)) (H Q S Z : Finset (Fin n)) :=
  ∀ v ∈ S, ∀ w ∈ H \ Q, G.Adj v w → w ∈ Z

def loadOf (j : Fin d → Fin n) (S : Finset (Fin n)) :=
  (univ.filter fun i => j i ∈ S).card

variable {j : Fin d → Fin n}
set_option maxHeartbeats 4000000 in
theorem dual (qh : Q ⊆ H) (fl : F ⊆ Hᶜ) :
    Pack69 G H (Q ∪ F) j ↔ ∀ S ⊆ univ.image j, S.Nonempty →
      ∀ Z ⊆ H \ Q, directOut G H Q S Z → Z.card < loadOf j S →
        loadOf j S ≤ (exits G H Q S Z \ F).card + Z.card := by
  rw [pack69]
  constructor
  · intro pack S _ _ Z _ out _
    apply pack
    intro i m y w h
    obtain ⟨adj,o,hw,u,e⟩ := h
    have v := (mem_filter.mp m).2
    have a := mem_sdiff.mpr ⟨hw,fun b => u (mem_union_left _ b)⟩
    rcases e with rfl|⟨l,b⟩
    · exact Or.inr (out _ v _ a adj)
    by_cases z : w ∈ Z
    · exact Or.inr z
    exact Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_compl.mpr l,⟨_,v,adj⟩,w,a,z,b⟩,
      fun g => o (mem_union_right _ g)⟩)
  intro all D C B cov
  by_cases emp : D.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp emp,card_empty];omega
  let S := D.image j
  let Z := (B ∪ (C ∩ H)) ∩ (H \ Q)
  have ss : S ⊆ univ.image j := image_mono j (subset_univ _)
  have dl : D.card ≤ loadOf j S := card_le_card fun i m =>
    mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ m⟩
  have free (w) (h : w ∈ H \ Q) : w ∉ Q ∪ F := by
    obtain ⟨l,o⟩ := mem_sdiff.mp h
    exact fun m => (mem_union.mp m).elim o (fun f => mem_compl.mp (fl f) l)
  have out : directOut G H Q S Z := by
    intro v vm w wm h
    obtain ⟨i,m,rfl⟩ := mem_image.mp vm
    have l := free w wm
    have hw := (mem_sdiff.mp wm).1
    refine mem_inter.mpr ⟨?_,wm⟩
    rcases cov i m w w ⟨h,l,hw,l,.inl rfl⟩ with c|c
    · exact mem_union_right _ (mem_inter.mpr ⟨c,hw⟩)
    exact mem_union_left _ c
  have ub : Z.card ≤ B.card + (C ∩ H).card :=
    (card_le_card inter_subset_left).trans (card_union_le ..)
  have de := card_sdiff_add_card_inter C H
  by_cases lo : Z.card < loadOf j S
  case neg => omega
  have t := all S ss (emp.image j) Z inter_subset_right out lo
  have sub : exits G H Q S Z \ F ⊆ C \ H := by
    intro y m
    obtain ⟨a,f⟩ := mem_sdiff.mp m
    obtain ⟨l,⟨v,vm,h⟩,w,wm,z,b⟩ := mem_filter.mp a
    obtain ⟨i,im,rfl⟩ := mem_image.mp vm
    have no := mem_compl.mp l
    have q : y ∉ Q := fun p => no (qh p)
    have yy : y ∉ Q ∪ F := fun p => (mem_union.mp p).elim q f
    have g := cov i im y w ⟨h,yy,(mem_sdiff.mp wm).1,free w wm,.inr ⟨no,b⟩⟩
    exact mem_sdiff.mpr ⟨g.resolve_right (fun p => z (mem_inter.mpr ⟨mem_union_left _ p,wm⟩)),no⟩
  have := card_le_card sub
  omega
end


section
variable {ι : Type} [Fintype ι] {j : Fin d → Fin n}

theorem groups (ht : T.IsTree) (b : Frame T A z a r d)
    (six : (A.filter fun v => T.degree v ≠ 1).card=6) (f : Fin (k+1) → Fin n) :
    ((univ.image (f ∘ b.u)).powerset.erase ∅).card ≤ 63 := by
  have l : univ.image (f ∘ b.u) ⊆ (A.filter fun v => T.degree v ≠ 1).image f :=
    image_subset_iff.mpr fun i _ => mem_image_of_mem f (effective ht b i)
  have s := (card_le_card l).trans card_image_le
  rw [six] at s
  rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset]
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) s) 1

theorem smallCut (qh : Q ⊆ H) (fl : F ⊆ Hᶜ) (two : d ≤ 2)
    (zero : ∀ S ⊆ univ.image j, S.Nonempty → directOut G H Q S ∅ →
      loadOf j S ≤ (exits G H Q S ∅ \ F).card)
    (one : ∀ S ⊆ univ.image j, loadOf j S = 2 → ∀ w ∈ H \ Q,
      directOut G H Q S {w} → (exits G H Q S {w} \ F).Nonempty) :
    Pack69 G H (Q ∪ F) j := by
  apply (dual qh fl).mpr
  intro S s ne Z z o l
  have top : loadOf j S ≤ d := (card_le_univ _).trans (Fintype.card_fin _).le
  by_cases e : Z = ∅
  · subst Z
    simpa using zero S s ne o
  have p := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  obtain ⟨w,rfl⟩ := card_eq_one.mp (show Z.card = 1 by omega)
  have := card_pos.mpr (one S s (by omega) w (z (mem_singleton_self _)) o)
  omega

theorem avoid (L : ι → Finset (Fin n)) (P : Finset (Fin n)) :
    (∃ f : ι → Fin n, Injective f ∧ ∀ i, f i ∈ L i ∧ f i ∉ P) ↔
    ∀ S : Finset ι, S.card ≤ (S.biUnion L \ P).card := by
  have e (S : Finset ι) : S.biUnion (fun i => L i \ P) = S.biUnion L \ P := by
    ext
    simp only [mem_biUnion,mem_sdiff]
    grind
  simp_rw [← e]
  rw [all_card_le_biUnion_card_iff_existsInjective']
  simp only [mem_sdiff]

omit [DecidableRel G.Adj] in
theorem joint (L : ι → Finset (Fin n)) (lowL : ∀ i, L i ⊆ Hᶜ) :
    (∃ f : ι → Fin n, Injective f ∧ (∀ i, f i ∈ L i) ∧
      Pack69 G H (Q ∪ univ.image f) j) ↔
    ∃ c w, Injective c ∧ Injective w ∧ (∀ i, Offer57 G H Q (j i) (c i) (w i)) ∧
      ∀ S : Finset ι, S.card ≤ (S.biUnion L \ univ.image c).card := by
  constructor
  · rintro ⟨f,fi,fm,c,w,ci,wi,h⟩
    refine ⟨c,w,ci,wi,?_,(avoid ..).mp ⟨f,fi,?_⟩⟩
    · intro i
      obtain ⟨a,b,u,v,z⟩ := h i
      exact ⟨a,fun p => b (mem_union_left _ p),u,fun p => v (mem_union_left _ p),z⟩
    intro i
    refine ⟨fm i,?_⟩
    rintro m
    obtain ⟨k,_,e⟩ := mem_image.mp m
    exact (h k).2.1 (mem_union_right _ (e.symm ▸ mem_image_of_mem f (mem_univ i)))
  rintro ⟨c,w,ci,wi,h,hall⟩
  obtain ⟨f,fi,fm⟩ := (avoid ..).mpr hall
  refine ⟨f,fi,fun i => (fm i).1,c,w,ci,wi,?_⟩
  intro i
  obtain ⟨a,b,u,v,z⟩ := h i
  refine ⟨a,?_,u,?_,z⟩
  · intro m
    obtain ⟨k,_,e⟩ := mem_image.mp ((mem_union.mp m).resolve_left b)
    exact (fm k).2 (e.symm ▸ mem_image_of_mem c (mem_univ i))
  intro m
  obtain ⟨k,_,e⟩ := mem_image.mp ((mem_union.mp m).resolve_left v)
  exact mem_compl.mp (lowL k (fm k).1) (e.symm ▸ u)
end


section
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem spare (M : ι → Finset (Fin n)) (hall : ∀ S : Finset ι, S.card ≤ (S.biUnion M).card) :
    (∀ S : Finset ι, S.card ≤ (S.biUnion M \ {x}).card) ↔
      ∀ S : Finset ι, S.card = (S.biUnion M).card → x ∉ S.biUnion M := by
  simp only [sdiff_singleton_eq_erase]
  constructor
  · intro h S e m
    have q := h S
    rw [card_erase_of_mem m] at q
    have := card_pos.mpr (show (S.biUnion M).Nonempty from ⟨_,m⟩)
    omega
  intro h S
  have := hall S
  by_cases m : x ∈ S.biUnion M
  · have l : S.card ≠ (S.biUnion M).card := fun e => h S e m
    rw [card_erase_of_mem m]
    omega
  rwa [erase_eq_of_notMem m]

omit [DecidableRel G.Adj] in
theorem singleArm (M : ι → Finset (Fin n)) (l : ∀ i, M i ⊆ Hᶜ)
    (hall : ∀ S : Finset ι, S.card ≤ (S.biUnion M).card) (x : Fin n) :
    (∃ f : ι → Fin n, Injective f ∧ (∀ i, f i ∈ M i) ∧
      Pack69 G H (Q ∪ univ.image f) (fun _ : Fin 1 => x)) ↔
    ∃ y w, Offer57 G H Q x y w ∧
      ∀ S : Finset ι, S.card = (S.biUnion M).card → y ∉ S.biUnion M := by
  rw [joint M l]
  constructor
  · rintro ⟨c,w,_,_,h,b⟩
    refine ⟨c 0,w 0,h 0,(spare M hall).mp ?_⟩
    intro S
    exact (b S).trans (card_le_card (sdiff_subset_sdiff Subset.rfl
      (singleton_subset_iff.mpr (mem_image_of_mem c (mem_univ 0)))))
  rintro ⟨y,w,h,b⟩
  refine ⟨fun _ => y,fun _ => w,fun _ _ _ => Subsingleton.elim ..,
    fun _ _ _ => Subsingleton.elim ..,fun _ => h,?_⟩
  intro S
  exact ((spare M hall).mpr b S).trans (card_le_card (sdiff_subset_sdiff Subset.rfl
    (image_subset_iff.mpr fun _ _ => mem_singleton_self _)))

open LKS.Round91 (risk)
theorem nested {i j : ℕ} (le : i ≤ j) :
    risk t j G H Q F x ⊆ risk t i G H Q F x := by
  intro y m
  obtain ⟨l,b⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨l,b.imp_right (by omega)⟩

theorem rankGroups (j : Fin d → Fin n) :
    (∀ i < d, i < (univ.filter fun u => (risk t i G H Q F (j u)).card < t+7+i).card) ↔
    ∀ S ⊆ univ.image j, S.Nonempty →
      ∃ v ∈ S, (risk t (d-loadOf j S) G H Q F v).card < t+7+(d-loadOf j S) := by
  constructor
  · intro h S s ne
    obtain ⟨v,m⟩ := ne
    obtain ⟨u,_,rfl⟩ := mem_image.mp (s m)
    let D := univ.filter fun i => j i ∈ S
    have p : 0 < D.card := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,m⟩⟩
    change ∃ v ∈ S, (risk t (d-D.card) G H Q F v).card < t+7+(d-D.card)
    by_contra! bad
    have := u.isLt
    have q := h (d-D.card) (by omega)
    have z := card_le_card (show (univ.filter fun i =>
        (risk t (d-D.card) G H Q F (j i)).card < t+7+(d-D.card)) ⊆ univ \ D from by
      intro i l
      exact mem_sdiff.mpr ⟨mem_univ _,fun a => ((bad _ (mem_filter.mp a).2).not_gt (mem_filter.mp l).2)⟩)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at z
    omega
  intro h i hi
  let P := univ.filter fun u => (risk t i G H Q F (j u)).card < t+7+i
  change i < P.card
  by_contra! no
  let D := univ \ P
  have dc : D.card = d-P.card := by unfold D;rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have dl : D.card ≤ loadOf j (D.image j) := card_le_card fun u m =>
    mem_filter.mpr ⟨mem_univ _,mem_image_of_mem j m⟩
  obtain ⟨v,m,e⟩ := h _ (image_mono j (subset_univ D)) ((card_pos.mp (show 0 < D.card by omega)).image j)
  obtain ⟨u,l,rfl⟩ := mem_image.mp m
  have z := card_le_card (nested (t:=t) (G:=G) (H:=H) (Q:=Q) (F:=F) (x:=j u)
    (show d-loadOf j (D.image j) ≤ i by omega))
  exact (mem_sdiff.mp l).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
end


end LKS.Round92
