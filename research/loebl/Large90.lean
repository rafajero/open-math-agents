import Large89
/- Loebl–Komlós–Sós, partial result. Rafael Jerônimo de Lima e Silva (@rafajero)
with Codex. Requires Large89, P248 and their research dependencies. Lean 4.33.1.
Generalizes the five-anchor counting method and the six-anchor decomposition.
Earlier minimum-host deletion due to @PhantasticUniverse.
See LKS.Round90.oneTripleRange, excess90Combined and reduced90.
The trivalent case for arbitrary host orders and all small parameters remains open. -/

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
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
structure Blacklist (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) : Prop where
  sub : B ⊆ H
  labels : ∀ u ∈ B, u ∈ shut70 G H (g u) ∧ (g u).card ≤ t-2 ∧
    t+7 ≤ (Hᶜ.filter (mark G H g u)).card
set_option maxHeartbeats 3800000 in
theorem blacklist (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    ∃ B g, Blacklist t G H B g ∧
      ∀ R ⊆ H, R.card ≤ t-2 → 
        ∀ u ∈ shut70 G H R \ B, t+7 ≤ (low G H u ∩ trap70 G H R).card →
          False := by
  let S := H.powerset.filter fun B => ∃ g, Blacklist t G H B g
  have nil : ∅ ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => ∅,empty_subset _,by simp⟩

  obtain ⟨B,m,maxi⟩ := exists_max_image S card ⟨_,nil⟩
  obtain ⟨_,g,bk⟩ := mem_filter.mp m
  refine ⟨B,g,bk,?_⟩
  intro R rh rc u um many
  obtain ⟨ur,out⟩ := mem_sdiff.mp um

  let g' := update g u R
  have sub : insert u B ⊆ H := insert_subset (rh (mem_filter.mp ur).1) bk.sub
  have nb : Blacklist t G H (insert u B) g' := by
    refine ⟨sub,?_⟩
    · intro v vm
      by_cases e : v=u
      · subst v
        have e : g' u=R := update_self ..
        rw [e]
        refine ⟨ur,rc,many.trans (card_le_card ?_)⟩
        intro y ym
        obtain ⟨l,t⟩ := mem_inter.mp ym
        exact mem_filter.mpr ⟨(zone69.mp l).2,(zone69.mp l).1,e.symm ▸ (mem_filter.mp t).2⟩
      have o := bk.labels v ((mem_insert.mp vm).resolve_left e)
      have ee : mark G H g' v=mark G H g v := by ext; simp [mark,g',e]
      rw [ee,show g' v=g v from update_of_ne e ..]
      exact o
  have l := maxi (insert u B) (mem_filter.mpr ⟨mem_powerset.mpr sub,g',nb⟩)
  rw [card_insert_of_notMem out] at l
  omega
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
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
open LKS.Round89 (cost invoice prune rich thick rowSix)
def loss (t h w : ℕ) := if w < 18 then 6 else min 6 (t+4-h)
def rate (t h m w : ℕ) :=
  if h ≤ t+4 then (t-4+2*loss t h w)*(2*t+2-m) else 0
def tax (t h m : ℕ) := if h ≤ t-2 then (t-4)*(2*t+2-m) else 0

set_option maxHeartbeats 6500000 in
theorem invoiceBound (ht : 39 ≤ t) (h w m b i : ℕ) (hm : m=w+b) (le : m ≤ h) :
    w*rate t h m w+b*tax t h m+(t-4)*(t+7)*min (t+4) i+2*((t-4)*(t+7))*min (t+4) h <
      (t-4)*(t+7)*(t-2)+2*((t-4)*(t+7))*(t+3)+((t-4)*(t+7))*cost t i w := by
  let k := t-4
  let K := k*(t+7)
  have ke : k+4=t := by unfold k;omega
  have kp : 35 ≤ k := by omega
  have a : k*(t+7) = K := rfl
  have z := Nat.mul_le_mul_left K (show min (t+4) i ≤ cost t i w + (7-w) by unfold cost;omega)
  have p := congrArg (fun v => K*v) (show t-2+2=t by omega)
  have L : 46 ≤ t+7 := by omega
  have j := Nat.mul_le_mul_left K (show 7-w ≤ 7 by omega)
  have r : 35*K ≤ K*k := by rw [mul_comm 35];exact Nat.mul_le_mul_left _ kp
  have pos : 0 < K := by unfold K;positivity
  change _ + _ + K*_+2*K*_ < K*_+2*K*_+K*_
  by_cases u : h ≤ t+4
  · have e : 2*t+2-m+m=2*t+2 := by omega
    have sq : m*(2*t+2-m) ≤ (t+1)^2 := by
      nlinarith [congrArg (fun v => m*v) e,sq_nonneg ((m:ℤ)-(t:ℤ)-1)]
    have wm : w ≤ m := by omega
    let d := loss t h w
    have db : d ≤ 6 := by unfold d loss;split <;> omega
    have cap : w*rate t h m w+b*tax t h m ≤ k*(t+1)^2+2*d*(w*(2*t+2-m)) := by
      have v : tax t h m ≤ k*(2*t+2-m) := by unfold tax k;split <;> omega
      rw [rate,if_pos u]
      change w*((k+2*d)*_) + _ ≤ _
      subst m
      nlinarith only [Nat.mul_le_mul_left b v,Nat.mul_le_mul_left k sq]
    have big : w*rate t h m w+b*tax t h m < K*k+2*d*K := by
      have b0 := (Nat.mul_le_mul_right (2*t+2-m) wm).trans sq
      have id2 : (t+1)^2+t=K+29 := by
        unfold K
        nlinarith only [congrArg (fun v => v*(t+7)) ke]
      nlinarith only [cap,Nat.mul_le_mul_left (2*d) b0,
        congrArg (fun v => (k+2*d)*v) id2,Nat.mul_le_mul kp (show 10 ≤ t-29 by omega),
        Nat.mul_le_mul_left k (show 39 ≤ t by omega),Nat.mul_le_mul_left (2*d) (show 29 ≤ t by omega),kp]
    rw [min_eq_right u]
    by_cases small : w < 7
    · have bd : w*(2*t+2-m) ≤ K/3 := by
        have top := Nat.mul_le_mul (show w ≤ 6 by omega) (show 2*t+2-m ≤ 2*t+2 by omega)
        apply Nat.le_div_iff_mul_le (by decide) |>.mpr
        unfold K
        nlinarith only [top,Nat.mul_le_mul_right (t+7) kp,ht,congrArg (fun v => v*(t+7)) ke,sq_nonneg ((t:ℤ)-39)]
      by_cases lab : h ≤ t-2
      · have e2 : (t+1)^2 ≤ K := by
          unfold K
          nlinarith only [ht,congrArg (fun v => v*(t+7)) ke]
        nlinarith only [cap,Nat.mul_le_mul_left k e2,Nat.mul_le_mul db bd,
          Nat.mul_le_mul_left K (show h+6 ≤ t+4 by omega),j,z,p,congrArg (fun v => K*v) ke,pos,
          show K/3*3 ≤ K by omega]
      rw [tax,if_neg lab,mul_zero,rate,if_pos u]
      have b1 : w*((k+2*d)*(2*t+2-m)) ≤ (k+12)*(K/3) := by
        rw [←mul_assoc,mul_comm w,mul_assoc]
        exact Nat.mul_le_mul (by omega) bd
      change w*((k+2*d)*_)+_+K*_+2*K*_ < _
      nlinarith only [b1,p,r,j,z,Nat.mul_le_mul_left K u,congrArg (fun v => K*v) ke,
        Nat.mul_le_mul_left (k+12) (show K/3*3 ≤ K by omega),pos]
    rw [show 7-w=0 by omega] at z
    by_cases dh : d+h ≤ t+4
    · nlinarith only [big,z,p,Nat.mul_le_mul_left K dh,congrArg (fun v => K*v) ke,
        show 1 ≤ K from pos]
    have sm : w ≤ 17 := by unfold d loss at dh;split at dh <;> omega
    rw [rate,if_pos u,tax,if_neg (show ¬h ≤ t-2 by omega),mul_zero]
    change w*((k+2*d)*_)+_+K*_+2*K*_ < _
    have b0 : w*(2*t+2-m) ≤ 17*(2*t+2-17) := by
      have g := Nat.mul_le_mul sm (show w ≤ 17 by omega)
      nlinarith only [Nat.mul_le_mul_left w (show 2*t+2-m+w ≤ 2*t+2 by omega),
        Nat.mul_le_mul_right (2*t+2-34) sm,show 2*t+2-34+34=2*t+2 by omega,
        congrArg (fun j => w*j) (show 2*t+2-34+34=2*t+2 by omega),
        show 2*t+2-17+17=2*t+2 by omega,sq_nonneg ((w:ℤ)-17)]
    have b1 := Nat.mul_le_mul (show k+2*d ≤ k+12 by omega) b0
    have margin : (k+12)*(17*(2*t+2-17)) < K*k := by
      unfold K
      nlinarith only [congrArg (fun v => (k+12)*v) ke,congrArg (fun v => k*k*v) ke,
        Nat.mul_le_mul_left (k*k) kp,Nat.mul_le_mul_left k kp,kp,
        congrArg (fun v => (k+12)*v) (show 2*t+2-17+17=2*t+2 by omega),
        sq_nonneg ((k:ℤ)-35)]
    nlinarith only [margin,b1,p,z,Nat.mul_le_mul_left K u,congrArg (fun v => K*v) ke]
  rw [rate,if_neg u,tax,if_neg (by omega)]
  nlinarith only [p,r,j,z,Nat.mul_le_mul_left K (min_le_left (t+4) h),congrArg (fun v => K*v) ke,pos]
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
open LKS.Round89 (invoice)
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
def Cheap (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H U W : Finset (Fin n)) (x : Fin n) :=
  (∑ y ∈ G.neighborFinset x ∩ Hᶜ, rate t (degIn G H y) (degIn G U y) (degIn G W y)) <
    (((t-4)*(t+7))*(t-2))+((t-4)*(t+7))*degIn G (H \ U) x

set_option maxHeartbeats 3800000 in
theorem fund (ht : 39 ≤ t) (bk : Blacklist t G H B g) (xx : X ⊆ H) :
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
theorem pick (ht : 39 ≤ t) (bk : Blacklist t G H B g) (xs : X ⊆ H \ B) (wh : W=(H \ B) \ X)
    (hp : 0<H.card) (med : Hᶜ.card ≤ H.card) (bl : invoice t G Hᶜ X W ≤ 5*X.card)
    (cap : (t+3)*X.card ≤ (∑ y ∈ Hᶜ, min (t+4) (degIn G X y)) + ∑ u ∈ X, degIn G (H \ X) u)
    (full : (t+3)*H.card ≤ ∑ y ∈ Hᶜ, min (t+4) (degIn G H y)) :
    ∃ x ∈ W, Cheap t G H (H \ X) W x := by
  have xx := xs.trans sdiff_subset
  have base := fund ht bk xx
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
      (∑ y ∈ Hᶜ, degIn G W y * rate t (degIn G H y) (degIn G (H \ X) y) (degIn G W y)) +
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
    apply invoiceBound ht _ _ _ _ _ (e y).symm
    have := degIn_sdiff_add G xx y
    omega
  by_contra! no
  have score : (((t-4)*(t+7))*(t-2))*W.card+((t-4)*(t+7))*(∑ u ∈ W, degIn G X u) ≤
      ∑ y ∈ Hᶜ, degIn G W y * rate t (degIn G H y) (degIn G (H \ X) y) (degIn G W y) := by
    unfold Cheap at no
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
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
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
def Clear (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) :=
  ∀ R ⊆ H, R.card ≤ t-2 → ∀ u ∈ shut70 G H R \ B,
    t+7 ≤ (low G H u ∩ trap70 G H R).card → False

structure Cell (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H F E R : Finset (Fin n)) (x : Fin n) : Prop where
  rh : R ⊆ H
  rc : R.card+E.card ≤ t+4
  sh : x ∈ shut70 G H R
  near : low G H x ⊆ (F ∪ E) ∪ trap70 G H R
  deg : 2*(t+5)+1 ≤ R.card+(low G H x).card
  fc : F.card ≤ 6

theorem effective (ht : T.IsTree) (b : Frame T A z a r d) (i : Fin d) :
    b.u i ∈ A.filter (fun v => T.degree v ≠ 1) := by
  refine mem_filter.mpr ⟨b.jsub (b.root i),?_⟩
  intro one
  have ad : T.Adj (b.u i) (b.mid i) := by
    apply Adj.symm
    rw [←mem_neighborFinset,b.hood]
    simp
  obtain ⟨_,_,h⟩ := degree_eq_one_iff_existsUnique_adj.mp one
  have sep : b.mid i ∉ b.J ∪ b.C := (disjoint_insert_right.mp (b.sep i)).1
  have m := mem_union_left b.C (b.root i)
  have eq := connected ht b _ (singleton_subset_iff.mpr m) (singleton_nonempty _) (by
    intro j jm v vm e
    rw [mem_singleton.mp jm] at e
    exact (sep ((h _ e).trans (h _ ad).symm ▸ vm)).elim)
  have sc := card_le_card (show b.J ⊆ b.J ∪ b.C from subset_union_left)
  rw [←eq,card_singleton,b.jc] at sc
  omega

theorem owner (ht : T.IsTree) (b : Frame T A z (t+5) r d)
    (six : (A.filter fun v => T.degree v ≠ 1).card=6) {s : ℕ} (sz : 6*s < d) :
    ∃ o ∈ b.J, s+1 ≤ (univ.filter fun i => b.u i=o).card := by
  by_contra! small
  let I := univ.image b.u
  have ic : I.card ≤ 6 := (card_le_card (image_subset_iff.mpr (fun i _ => effective ht b i))).trans six.le
  have ij : I ⊆ b.J := image_subset_iff.mpr (fun i _ => b.root i)
  have l := sum_le_sum (s:=I) (f:=fun y => (univ.filter fun i => b.u i=y).card)
    (g:=fun _ => s) (fun y ym => Nat.le_of_lt_succ (small y (ij ym)))
  have sub : (univ : Finset (Fin d)) ⊆ I.biUnion (fun y => univ.filter fun i => b.u i=y) :=
    fun i h => mem_biUnion.mpr ⟨b.u i,mem_image_of_mem _ h,mem_filter.mpr ⟨h,rfl⟩⟩
  have bad := (card_le_card sub).trans (card_biUnion_le.trans l)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at bad
  exact sz.not_ge (bad.trans (Nat.mul_le_mul_right s ic))

set_option maxHeartbeats 3200000 in
theorem groupCut (eq : H ⊆ high G (2*(t+5))) (sz : d+6+r=t+5) (hr : r ≤ 2)
    (qh : Q ⊆ H \ B) (qc : Q.card=6+r) (fl : F ⊆ Hᶜ) (fc : F.card=4+r)
    {j : Fin d → Fin n} (qr : ∀ i, j i ∈ Q)
    (no : ¬ Pack69 G H (Q ∪ F) j) (clear : Clear t G H B)
    (P : Finset (Fin n)) (rep : 6 ≤ (univ.filter fun i => j i ∈ P).card) :
    ∃ D : Finset (Fin d), ∃ x ∈ P, x ∈ D.image j ∧ ∃ E R, Cell t G H F E R x ∧
      R.card + E.card + (d-D.card) ≤ t+4 ∧ Q ⊆ R ∧ D.image j ⊆ shut70 G H R ∧
      ∀ v ∈ D.image j, low G H v ⊆ (F ∪ E) ∪ trap70 G H R := by
  obtain ⟨D,C,Z,s⟩ := (shortage69 j).mp no
  have h := clean80 s
  have bd := h.2.2.1
  let R := Q ∪ (Z \ Q)
  have box := cage80 (qh.trans sdiff_subset) fl qr h
  have rc : R.card ≤ Q.card+(Z \ Q).card := card_union_le _ _
  have dc := card_le_univ D
  rw [Fintype.card_fin] at dc
  have deg (v) (im : v ∈ D.image j) : 2*(t+5)+1 ≤ R.card + (low G H v).card := by
    obtain ⟨u,w⟩ := mem_filter.mp (box.shut im)
    have l := (mem_filter.mp (eq (box.subHigh u))).2
    have g : degIn G H v + 1 ≤ R.card := grp69 _ u w
    have ds := LKS.Nine.splitDegree G H v
    change _ ≤ _ + degIn G Hᶜ v
    omega
  have meet : ∃ x ∈ P, x ∈ D.image j := by
    by_contra nx
    have sub : (univ.filter fun i => j i ∈ P) ⊆ univ \ D := by
      intro i m
      exact mem_sdiff.mpr ⟨mem_univ _,fun w => nx ⟨j i,(mem_filter.mp m).2,mem_image_of_mem _ w⟩⟩
    have rem := rep.trans (card_le_card sub)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at rem
    obtain ⟨i,m⟩ := card_pos.mp (show 0<D.card by omega)
    have im := mem_image_of_mem j m
    have dg := deg _ im
    have up : low G H (j i) ⊆ (F ∪ (C \ F)) ∪ (low G H (j i) ∩ trap70 G H R) := by
      intro y ym
      rcases mem_union.mp (box.near _ im ym) with l|l
      · exact mem_union_left _ l
      exact mem_union_right _ (mem_inter.mpr ⟨ym,l⟩)
    have c := (card_le_card up).trans (card_union_le ..)
    have a := card_union_le F (C \ F)
    exact clear R box.subHigh (by omega) _ (mem_sdiff.mpr ⟨box.shut im,(mem_sdiff.mp (qh (qr i))).2⟩) (by omega)
  obtain ⟨x,xp,xi⟩ := meet
  exact ⟨D,x,xp,xi,C \ F,R,⟨box.subHigh,by omega,box.shut xi,box.near _ xi,deg _ xi,by omega⟩,
    by omega,subset_union_left,box.shut,fun v m => box.near v m⟩

set_option maxHeartbeats 3200000 in
theorem pinned (eq : H ⊆ high G (2*(t+5))) (sz : d+6+r=t+5) (hr : r ≤ 2)
    (qh : Q ⊆ H \ B) (qc : Q.card=6+r) (fl : F ⊆ Hᶜ) (fc : F.card=4+r)
    {j : Fin d → Fin n} (qr : ∀ i, j i ∈ Q)
    (no : ¬ Pack69 G H (Q ∪ F) j) (clear : Clear t G H B)
    (rep : 6 ≤ (univ.filter fun i => j i=x).card) :
    ∃ D : Finset (Fin d), x ∈ D.image j ∧ ∃ E R, Cell t G H F E R x ∧
      R.card + E.card + (d-D.card) ≤ t+4 ∧ Q ⊆ R ∧ D.image j ⊆ shut70 G H R ∧
      ∀ v ∈ D.image j, low G H v ⊆ (F ∪ E) ∪ trap70 G H R := by
  obtain ⟨D,u,m,h⟩ := groupCut eq sz hr qh qc fl fc qr no clear {x} (by simpa using rep)
  rw [mem_singleton.mp m] at h
  exact ⟨D,h⟩
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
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
def poor (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W : Finset (Fin n)) (y : Fin n) :=
  degIn G H y < t-1 ∨ degIn G W y < 18

noncomputable def pool (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W R : Finset (Fin n)) (x : Fin n) :=
  (low G H x ∩ trap70 G H R).filter (fun y => ¬poor t G H W y)

def credit (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W : Finset (Fin n)) (y : Fin n) :=
  6-loss t (degIn G H y) (degIn G W y)

noncomputable def stock (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W R : Finset (Fin n)) (x : Fin n) :=
  ∑ y ∈ pool t G H W R x, credit t G H W y

theorem ceiling (rc : R.card ≤ t+4) :
    stock t G H W R x ≤ (pool t G H W R x).card * (6-(t+4-R.card)) := by
  rw [stock,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y m
  have h : degIn G H y ≤ R.card := card_le_card (mem_filter.mp (mem_inter.mp (mem_filter.mp m).1).2).2
  unfold credit loss
  split <;> omega

variable {E : Finset (Fin n)}
set_option maxHeartbeats 3400000 in
theorem balance (ht : 39 ≤ t) (uh : U ⊆ H) (ch : Cheap t G H U W x)
    (wide : 48 ≤ t ∨ 41 ≤ t ∧ F.card ≤ 5 ∨ F.card ≤ 4) (cl : Cell t G H F E R x) :
    E.card ≤ t+4-R.card ∧ t+2 ≤ R.card ∧ ¬F ⊆ trap70 G H R ∧ 163 ≤ stock t G H W R x := by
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
  have sum : S.card*(6*(2*p)) + S.card*(k*p) < (k*(t+7))*p + stock t G H W R x*(2*p) := by
    have eq : stock t G H W R x = ∑ y ∈ S, credit t G H W y := by
      unfold stock pool
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      split
      · rfl
      next no =>
        unfold poor at no
        unfold credit loss
        split <;> omega
    let f y := rate t (degIn G H y) (degIn G U y) (degIn G W y)
    have point (y) (m : y ∈ S) :
        6*(2*p)+k*p ≤ f y + credit t G H W y*(2*p) := by
      have z := (mem_filter.mp (mem_inter.mp m).2).2
      have yh : degIn G H y ≤ R.card := card_le_card z
      have r : zone62 G U y ⊆ R := (inter_subset_inter (Subset.refl _) uh).trans z
      have ds : Disjoint (zone62 G (H \ U) x) (zone62 G U y) :=
        sdiff_disjoint.mono inter_subset_right inter_subset_right
      have vx := card_le_card (union_subset ex r)
      rw [card_union_of_disjoint ds] at vx
      change e + degIn G U y ≤ R.card at vx
      let l := loss t (degIn G H y) (degIn G W y)
      have l6 : 6-l+l=6 := by unfold l loss;split <;> omega
      have sm : p ≤ 2*t+2-degIn G U y := by unfold p;omega
      unfold f
      rw [rate,if_pos (show degIn G H y ≤ t+4 by omega)]
      change _ ≤ (k+2*l)*(2*t+2-degIn G U y)+(6-l)*(2*p)
      nlinarith only [Nat.mul_le_mul_left (k+2*l) sm,congrArg (fun v => v*p) l6]
    have b := sum_le_sum point
    rw [sum_const,smul_eq_mul,sum_add_distrib,←sum_mul,←eq] at b
    unfold Cheap at ch
    rw [←mul_add] at ch
    have subf : (∑ y ∈ S, f y) < (k*(t+7))*p :=
      lt_of_le_of_lt (sum_le_sum_of_subset inter_subset_left) ch
    nlinarith only [subf,b]
  have pp : 0<p := by unfold p;omega
  have stockCap : stock t G H W R x ≤ S.card*6 := by
    have c := ceiling (G:=G) (W:=W) (H:=H) (x:=x) (show R.card ≤ t+4 by omega)
    exact c.trans (Nat.mul_le_mul (card_le_card (filter_subset ..)) (by omega))
  have le : 12*S.card+k*S.card < k*(t+7)+2*stock t G H W R x := by
    by_contra! no
    nlinarith only [sum,Nat.mul_le_mul_right p no]
  have ub : S.card<t+7 := by
    by_contra! g
    nlinarith only [le,stockCap,Nat.mul_le_mul_left k g]
  have good : 3*(t+6) < stock t G H W R x := by
    nlinarith only [le,Nat.mul_le_mul_left k lo,lo,show k+4=t by unfold k;omega]
  have hr : t+2 ≤ R.card := by
    by_contra! no
    have c := ceiling (G:=G) (W:=W) (H:=H) (x:=x) (show R.card ≤ t+4 by omega)
    have h' : stock t G H W R x ≤ S.card*3 :=
      c.trans (Nat.mul_le_mul (card_le_card (filter_subset ..)) (by omega))
    omega
  have high : 163 ≤ stock t G H W R x := by
    rcases wide with w|⟨w,v⟩|w
    · omega
    · have e : t+2 ≤ S.card := by omega
      nlinarith only [le,Nat.mul_le_mul_left k e,e,show k+4=t by unfold k;omega,w]
    have e : t+3 ≤ S.card := by omega
    nlinarith only [le,Nat.mul_le_mul_left k e,e,show k+4=t by unfold k;omega,ht]
  refine ⟨by omega,hr,?_,high⟩
  · intro trapped
    have sub' : low G H x ⊆ E ∪ S := by
      intro y m
      rcases mem_union.mp (cl.near m) with l|l
      · rcases mem_union.mp l with g|g
        · exact mem_union_right _ (mem_inter.mpr ⟨m,trapped g⟩)
        exact mem_union_left _ g
      exact mem_union_right _ (mem_inter.mpr ⟨m,l⟩)
    have u' := (card_le_card sub').trans (card_union_le ..)
    omega
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
open LKS.Round89 (rich thick)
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
def needed (q : ℕ) : ℕ :=
  if q=0 then 163 else if q=1 then 121 else if q=2 then 81 else if q=3 then 49 else if q=4 then 25 else 9

set_option maxHeartbeats 3000000 in
theorem rowsPool (wh : W ⊆ H) (xm : x ∈ W) (rc : R.card ≤ t+4)
    (eq : Y = pool t G H W R x) (ys : 9 ≤ Y.card) (many : R.card = t+4 → 10 ≤ Y.card) :
    ∃ X ⊆ W, x ∈ X ∧ (∀ u ∈ X, 6 ≤ degIn G Y u) ∧ ∀ y ∈ Y, 8 ≤ degIn G X y := by
  let A := R ∩ W
  let X := A.filter (fun u => 6 ≤ degIn G Y u)
  let B := A \ X
  have f (y) (m : y ∈ Y) : zone62 G W y ⊆ A ∧ 18 ≤ degIn G W y ∧
      A.card+(t-1) ≤ R.card + degIn G A y ∧ x ∈ zone62 G W y := by
    rw [eq] at m
    obtain ⟨l,g⟩ := mem_filter.mp m
    unfold poor at g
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
  have bc : B.card ≤ 10 := by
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
    by_cases g : R.card=t+4
    · nlinarith only [a,b,Nat.mul_le_mul_left Y.card (show R.card ≤ t-1+5 by omega),many g,no,
        mul_nonneg (show (0:ℤ) ≤ (Y.card:ℤ)-10 by omega) (show (0:ℤ) ≤ (B.card:ℤ)-11 by omega)]
    nlinarith only [a,b,Nat.mul_le_mul_left Y.card (show R.card ≤ t-1+4 by omega),ys,no,
      mul_nonneg (show (0:ℤ) ≤ (Y.card:ℤ)-9 by omega) (show (0:ℤ) ≤ (B.card:ℤ)-11 by omega)]
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<Y.card by omega)
  have hx : x ∈ A := (f y ym).1 (f y ym).2.2.2
  have xrow : Y ⊆ zone62 G Y x := fun v vm => zone69.mpr ⟨(zone69.mp (f v vm).2.2.2).1.symm,vm⟩
  refine ⟨X,(filter_subset ..).trans inter_subset_right,mem_filter.mpr ⟨hx,
    le_trans (by omega : 6 ≤ Y.card) (card_le_card xrow)⟩,fun _ m => (mem_filter.mp m).2,?_⟩
  intro v vm
  have de : 18 ≤ degIn G A v := (f v vm).2.1.trans (card_le_card
    (show zone62 G W v ⊆ zone62 G A v from fun _ q => zone69.mpr ⟨(zone69.mp q).1,(f v vm).1 q⟩))
  have z := degIn_sdiff_add G (show X ⊆ A from filter_subset ..) v
  have c : degIn G (A \ X) v ≤ B.card := card_le_card inter_subset_right
  omega

set_option maxHeartbeats 6400000 in
theorem rotate (ht : 39 ≤ t) (wh : W ⊆ H) (uh : U ⊆ H) (xm : x ∈ W)
    (cheap : Cheap t G H U W x) (rows : ∀ u ∈ W, 6 ≤ (rich G Hᶜ W u).card)
    (cut : ∀ X ⊆ W, x ∈ X → ∀ Y ⊆ Hᶜ, (∀ u ∈ X, 6 ≤ degIn G Y u) →
      (∀ y ∈ Y, 8 ≤ degIn G X y) → ∃ F ⊆ Y, ∃ E R, (48 ≤ t ∨ 41 ≤ t ∧ F.card ≤ 5 ∨ F.card ≤ 4) ∧ Cell t G H F E R x) : False := by
  let P := H.powerset.filter fun R => R.card ≤ t+4 ∧
    needed (t+4-R.card) ≤ stock t G H W R x
  have ne : P.Nonempty := by
    obtain ⟨F,_,E,R,wide,cl⟩ := cut W Subset.rfl xm (thick G Hᶜ W) (filter_subset ..) rows
      (fun _ m => (mem_filter.mp m).2)
    have b := (balance ht uh cheap wide cl).2.2.2
    have := cl.rc
    have bn : needed (t+4-R.card) ≤ 163 := by unfold needed;split_ifs <;> omega
    exact ⟨R,mem_filter.mpr ⟨mem_powerset.mpr cl.rh,by omega,by omega⟩⟩
  obtain ⟨R,rm,mini⟩ := exists_min_image P card ne
  obtain ⟨rh,rc,many⟩ := mem_filter.mp rm
  have floor : 9 ≤ needed (t+4-R.card) := by unfold needed;split_ifs <;> omega
  let S := pool t G H W R x
  have maxC : stock t G H W R x ≤ S.card * (6-(t+4-R.card)) := ceiling rc
  have cs : 9 ≤ S.card := by
    by_contra! no
    have l := Nat.mul_le_mul_right (6-(t+4-R.card)) (show S.card ≤ 8 by omega)
    unfold needed at many
    split_ifs at many <;> omega
  have many' (e : R.card=t+4) : 10 ≤ S.card := by
    rw [e,Nat.sub_self] at maxC many
    norm_num [needed] at maxC many
    omega
  obtain ⟨X,xs,xm',dx,dy⟩ := rowsPool wh xm rc (show S=pool t G H W R x from rfl) cs many'
  have yt : S ⊆ trap70 G H R := (filter_subset ..).trans inter_subset_right
  obtain ⟨F,fy,E,Q,wide,cl⟩ := cut X xs xm' S (yt.trans (filter_subset ..)) dx dy
  obtain ⟨ec,qc,out,_⟩ := balance ht uh cheap wide cl
  have strict : (R ∩ Q).card < R.card := by
    apply card_lt_card
    refine ⟨inter_subset_left,fun le => out ?_⟩
    intro y m
    obtain ⟨l,s⟩ := mem_filter.mp (yt (fy m))
    exact mem_filter.mpr ⟨l,s.trans (le.trans inter_subset_right)⟩
  have sub : S ⊆ (F ∪ E) ∪ pool t G H W (R ∩ Q) x := by
    intro y ym
    obtain ⟨l,g⟩ := mem_filter.mp ym
    obtain ⟨h,b⟩ := mem_inter.mp l
    rcases mem_union.mp (cl.near h) with f|f
    · exact mem_union_left _ f
    obtain ⟨i,j⟩ := mem_filter.mp b
    exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨h,mem_filter.mpr
      ⟨i,subset_inter j (mem_filter.mp f).2⟩⟩,g⟩)
  let V := pool t G H W (R ∩ Q) x
  have diff : S \ V ⊆ F ∪ E := by
    intro y m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    exact (mem_union.mp (sub a)).resolve_right b
  have cn := (card_le_card diff).trans (card_union_le ..)
  have charge (y) (m : y ∈ S \ V) : credit t G H W y ≤ 6-(t+4-R.card) := by
    have h : degIn G H y ≤ R.card := card_le_card
      (mem_filter.mp (mem_inter.mp (mem_filter.mp (mem_sdiff.mp m).1).1).2).2
    unfold credit loss
    split <;> omega
  have sc : stock t G H W R x ≤ (6+E.card)*(6-(t+4-R.card))+stock t G H W (R ∩ Q) x := by
    have a := sum_le_sum charge
    rw [sum_const,smul_eq_mul] at a
    have f := cl.fc
    have ss : S ⊆ (S \ V) ∪ V := fun y m => by
      by_cases u : y ∈ V
      · exact mem_union_right _ u
      exact mem_union_left _ (mem_sdiff.mpr ⟨m,u⟩)
    unfold stock
    apply (sum_le_sum_of_subset ss).trans
    rw [sum_union sdiff_disjoint]
    exact Nat.add_le_add (a.trans (Nat.mul_le_mul_right _ (by omega))) le_rfl
  have pos : 0 < stock t G H W (R ∩ Q) x := by
    have le := Nat.mul_le_mul_right (6-(t+4-R.card)) (show 6+E.card ≤ 8 by omega)
    unfold needed at many
    split_ifs at many <;> omega
  have inter : t-1 ≤ (R ∩ Q).card := by
    by_contra! no
    have b := ceiling (G:=G) (W:=W) (H:=H) (x:=x) (show (R ∩ Q).card ≤ t+4 by omega)
    rw [show 6-(t+4-(R ∩ Q).card)=0 by omega,mul_zero] at b
    omega
  have lq : (R ∩ Q).card ≤ Q.card := card_le_card inter_subset_right
  have dl : (6+E.card)*(6-(t+4-R.card)) ≤ (6+min 2 (t+4-(R ∩ Q).card))*(6-(t+4-R.card)) :=
    Nat.mul_le_mul_right _ (by omega)
  have cost (q q' : ℕ) (inc : q < q') (last : q' ≤ 5) :
      needed q'+(6+min 2 q')*(6-q) ≤ needed q := by
    have f : ∀ i j : Fin 6, i.val < j.val → needed j.val+(6+min 2 j.val)*(6-i.val) ≤ needed i.val := by decide
    exact f ⟨q,by omega⟩ ⟨q',by omega⟩ inc
  have step := cost (t+4-R.card) (t+4-(R ∩ Q).card) (by omega) (by omega)
  exact strict.not_ge (mini _ (mem_filter.mpr ⟨mem_powerset.mpr
    (inter_subset_left.trans (mem_powerset.mp rh)),by omega,by omega⟩))
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
open LKS.Round89 (cost invoice prune rich thick rowSix)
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
set_option maxHeartbeats 4400000 in
theorem frameLarge (sz : 39 ≤ t) (wide : 48 ≤ t ∨ 41 ≤ t ∧ r ≤ 1 ∨ r=0) (ka : k=2*(t+5)) (au : A.card=t+5)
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
    obtain ⟨_,m,_⟩ := pick sz bk Subset.rfl (Finset.sdiff_self _).symm hp hm small (cap _ sdiff_subset) full
    exact notMem_empty _ m
  obtain ⟨X,xs,pay,f,g1⟩ := prune (show (H \ B).Nonempty by
    by_contra! z
    rw [z] at base
    simp [invoice,cost,degIn] at base) base.le
  let W := (H \ B) \ X
  obtain ⟨x,xm,cheap⟩ := pick sz bk xs.1 rfl hp hm pay (cap _ (xs.1.trans sdiff_subset)) full
  have rows (u) (m : u ∈ W) := rowSix g1 m f
  have ws : W ⊆ H \ X := sdiff_subset_sdiff sdiff_subset Subset.rfl
  obtain ⟨o,om,rep⟩ := owner ht b six (s:=5) (by have := b.bound;have := b.total;omega)
  have wb : W ⊆ H \ B := sdiff_subset
  have wh := wb.trans sdiff_subset
  apply rotate sz wh sdiff_subset xm cheap rows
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
  exact ⟨F,image_subset_iff.mpr fc,E,R,by omega,cl⟩

theorem oneTripleLarge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (special : ∃ z, z ∉ A ∧ T.degree z=3 ∧ ∀ i ∉ A, i ≠ z → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 53 ≤ a ∨ ∀ z ∉ A, T.degree z=3 →
      46 ≤ a ∧ ((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i z)).card ≤ 1 ∨
      44 ≤ a ∧ ((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i z)).card=0) : Nonempty (T.Copy G) := by
  obtain ⟨v,vo,dv,two⟩ := special
  by_contra bad
  have le := tight hn med ht ac part many bad
  obtain ⟨r,d,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  have range : 53 ≤ a ∨ 46 ≤ a ∧ r ≤ 1 ∨ 44 ≤ a ∧ r=0 :=
    size.imp_right (fun w => by simpa only [b.children] using w v vo dv)
  have six := (sizes ht rfl ac part vo dv two le).2.2.2
  have bb : Frame T A v (a-5+5) r d := by rw [show a-5+5=a by omega];exact b
  exact bad (frameLarge (t:=a-5) (by omega) (by omega) (by omega) (by omega) hn ht rfl med part (by omega) six bb)
theorem excessLarge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 53 ≤ a) :
    Nonempty (T.Copy G) := by
  rcases dichotomy excess with two|⟨v,vo,dv,two⟩
  · exact LKS.Round87.p248 G T A hn med ac ht part two many
  exact oneTripleLarge G T A hn med ac ht part ⟨v,vo,dv,two⟩ many (.inl size)
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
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
open LKS.Round89 (Holes)
theorem selectEven (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (cap : a ≤ H.card) (even : a%2=0) :
    ∃ S ⊆ H, S.card=a ∧
      ((∀ u ∈ S, Holes G S u) ∨ ∀ v ∈ H \ S, ∀ u ∈ S, G.Adj v u) := by
  let P := H.powerset.filter fun S => S.card ≤ a ∧ S.card%2=0 ∧ ∀ u ∈ S, Holes G S u
  have nil : ∅ ∈ P := by simp [P]
  obtain ⟨R,m,mx⟩ := exists_max_image P card ⟨_,nil⟩
  obtain ⟨l,c,e,h⟩ := mem_filter.mp m
  have rh := mem_powerset.mp l
  let U := R ∪ (H.filter (Holes G R))
  have uh : U ⊆ H := union_subset rh (filter_subset ..)
  have ru : R ⊆ U := subset_union_left
  by_cases g : a ≤ U.card
  · obtain ⟨S,rs,su,sc⟩ := exists_subsuperset_card_eq ru c g
    refine ⟨S,su.trans uh,sc,.inl ?_⟩
    intro u um
    have q : Holes G R u := (mem_union.mp (su um)).elim (h u) fun w => (mem_filter.mp w).2
    obtain ⟨v,w,p⟩ := q
    exact ⟨v,rs w,p⟩
  obtain ⟨S,us,sh,sc⟩ := exists_subsuperset_card_eq uh (by omega) cap
  have rs := ru.trans us
  refine ⟨S,sh,sc,.inr ?_⟩
  intro v vm u um
  by_contra no
  obtain ⟨vh,vs⟩ := mem_sdiff.mp vm
  have nv : v ≠ u := by intro e;exact vs (e.symm ▸ um)
  have ur : u ∉ R := fun w => vs (us (mem_union_right _ (mem_filter.mpr
    ⟨vh,u,w,nv.symm,fun p => no p.symm⟩)))
  have eq : (insert v (insert u R)).card=R.card+2 := by
    rw [card_insert_of_notMem (by simp [nv,show v ∉ R from fun a => vs (rs a)]),card_insert_of_notMem ur]
  have := card_le_card ru
  have big : insert v (insert u R) ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset vh (insert_subset (sh um) rh)),by omega,by omega,?_⟩
    intro x xm
    simp only [mem_insert] at xm
    rcases xm with rfl|rfl|m'
    · exact ⟨u,by simp,Ne.symm nv,fun e => no e.symm⟩
    · exact ⟨v,by simp,nv,no⟩
    obtain ⟨y,w,p⟩ := h x m'
    exact ⟨y,by simp [w],p⟩
  have b := mx _ big
  omega

def Four (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (r : ℕ) :=
  ∃ y ∈ Hᶜ, 4 ≤ degIn G H y ∧
    (∀ u ∈ H, ∀ v ∈ H, 3+r ≤ (zone62 G Hᶜ u ∩ zone62 G Hᶜ v).card) ∧
    ∃ u ∈ zone62 G H y, ∃ v ∈ zone62 G H y, u ≠ v ∧
      4+r ≤ (zone62 G Hᶜ u ∩ zone62 G Hᶜ v).card

theorem completeFour (hc : 4 ≤ H.card) (zl : X ⊆ Hᶜ) (xc : 4+r ≤ X.card)
    (all : ∀ v ∈ X, ∀ u ∈ H, G.Adj v u) : Four G H r := by
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<X.card by omega)
  have base (u) (m : u ∈ H) : X ⊆ zone62 G Hᶜ u := fun i l => zone69.mpr ⟨(all i l u m).symm,zl l⟩
  have pair (u) (m : u ∈ H) (v) (l : v ∈ H) :=
    xc.trans (card_le_card (subset_inter (base u m) (base v l)))
  have ys : H ⊆ zone62 G H y := fun i l => zone69.mpr ⟨all y ym i l,l⟩
  obtain ⟨u,m⟩ := card_pos.mp (show 0<H.card by omega)
  obtain ⟨v,l,ne⟩ := exists_mem_notMem_of_card_lt_card (show ({u} : Finset _).card < H.card by simp;omega)
  exact ⟨y,zl ym,hc.trans (card_le_card ys),fun u m v l => le_trans (by omega) (pair u m v l),
    u,ys m,v,ys l,by simpa [eq_comm] using ne,pair u m v l⟩

set_option maxHeartbeats 4000000 in
theorem denseFour (hc : H.card=a) (ha : 6 ≤ a) (hr : r ≤ 2)
    (row : ∀ u ∈ H, a+2 ≤ degIn G Hᶜ u) (size : n+r ≤ 3*a+1) : Four G H r := by
  have l := card_add_card_compl H
  rw [Fintype.card_fin] at l
  have pin : ∃ y ∈ Hᶜ, 4 ≤ degIn G H y := by
    by_contra! no
    have up := sum_le_card_nsmul Hᶜ (degIn G H) 3 (fun y h => Nat.le_of_lt_succ (no y h))
    rw [smul_eq_mul,sum_degIn_comm] at up
    have s := sum_le_sum row
    rw [sum_const,smul_eq_mul,hc] at s
    nlinarith
  obtain ⟨y,ym,hi⟩ := pin
  refine ⟨y,ym,hi,?_,?_⟩
  · intro u um v vm
    have := card_union_add_card_inter (zone62 G Hᶜ u) (zone62 G Hᶜ v)
    have := card_le_card (show zone62 G Hᶜ u ∪ zone62 G Hᶜ v ⊆ Hᶜ from union_subset inter_subset_right inter_subset_right)
    have s := row u um
    have t := row v vm
    change a+2 ≤ (zone62 G Hᶜ u).card at s
    change a+2 ≤ (zone62 G Hᶜ v).card at t
    omega
  let X := zone62 G H y
  have xc : 4 ≤ X.card := hi
  have rows (x) (m : x ∈ X) : a+2 ≤ (zone62 G Hᶜ x).card := row _ (zone69.mp m).2
  by_contra! no
  let D (u : Fin n) := Hᶜ \ zone62 G Hᶜ u
  have all (u) (m : u ∈ X) (v) (k : v ∈ X) (ne : u ≠ v) :
      a-1-r ≤ (D u).card ∧ Disjoint (D u) (D v) := by
    have q := no u m v k ne
    have h := card_union_add_card_inter (zone62 G Hᶜ u) (zone62 G Hᶜ v)
    have c : zone62 G Hᶜ u ∪ zone62 G Hᶜ v ⊆ Hᶜ := union_subset inter_subset_right inter_subset_right
    have b := card_le_card c
    have := rows u m
    have := rows v k
    have e : zone62 G Hᶜ u ∪ zone62 G Hᶜ v = Hᶜ := eq_of_subset_of_card_le c (by omega)
    have a0 : (D u).card + (zone62 G Hᶜ u).card = Hᶜ.card := card_sdiff_add_card_eq_card inter_subset_right
    refine ⟨by omega,disjoint_left.mpr ?_⟩
    intro y i j
    exact (mem_union.mp (show y ∈ zone62 G Hᶜ u ∪ zone62 G Hᶜ v by rw [e];exact (mem_sdiff.mp i).1)).elim
      (mem_sdiff.mp i).2 (mem_sdiff.mp j).2
  have each (u) (m : u ∈ X) : a-1-r ≤ (D u).card := by
    obtain ⟨v,k,h⟩ := exists_mem_notMem_of_card_lt_card (show ({u} : Finset _).card < X.card by simp;omega)
    exact (all u m v k (by simpa [eq_comm] using h)).1
  have b := sum_le_sum each
  rw [sum_const,smul_eq_mul,←card_biUnion (show (X : Set _).PairwiseDisjoint D from fun u m v k h => (all u m v k h).2)] at b
  have c := card_le_card (show X.biUnion D ⊆ Hᶜ from biUnion_subset.mpr fun _ _ => sdiff_subset)
  have := Nat.mul_le_mul_right (a-1-r) xc
  omega
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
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
theorem joint (ht : T.IsTree) (b : Frame T A z a r t)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A)) (dz : T.degree z=3) :
    ∃ j ∈ b.C, j ≠ z ∧ ∃ v, T.Adj z v ∧ T.Adj j v := by
  by_contra! no
  let S := insert z (T.neighborFinset z ∩ b.J)
  have s : S ⊆ b.J ∪ b.C := insert_subset (mem_union_right _ b.special) (inter_subset_right.trans subset_union_left)
  have e := connected ht b S s ⟨z,mem_insert_self ..⟩ (by
    intro i m w wk h
    rcases mem_insert.mp m with rfl|m
    · rcases mem_union.mp wk with jm|cm
      · exact mem_insert_of_mem (mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr h,jm⟩)
      exact (mem_compl.mp (b.csub b.special) ((part _ _ h).mpr (mem_compl.mp (b.csub cm)))).elim
    obtain ⟨ad,j⟩ := mem_inter.mp m
    rcases mem_union.mp wk with jm|cm
    · exact ((part _ _ h).mp (b.jsub j) (b.jsub jm)).elim
    by_cases wz : w=z
    · exact mem_insert.mpr (.inl wz)
    exact (no w cm wz i ((T.mem_neighborFinset _ _).mp ad) h.symm).elim)
  have u := card_le_card (show b.J ⊆ b.J ∪ b.C from subset_union_left)
  rw [←e,b.jc] at u
  have h := card_insert_le z (T.neighborFinset z ∩ b.J)
  have c := card_le_card (show T.neighborFinset z ∩ b.J ⊆ T.neighborFinset z from inter_subset_left)
  rw [card_neighborFinset_eq_degree,dz] at c
  unfold S at u
  omega

set_option maxHeartbeats 5200000 in
theorem placeFour (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (b : Frame T A z a r t) (dz : T.degree z=3)
    (hc : H.card=a) (data : Four G H r) :
    ∃ f : Fin (k+1) → Fin n, Set.InjOn f b.J ∧ (∀ i ∈ b.J, f i ∈ H) ∧
      ∃ g : Fin (k+1) → Fin n, Set.InjOn g b.C ∧ (∀ i ∈ b.C, g i ∈ Hᶜ) ∧
        ∀ i ∈ b.C, ∀ u ∈ b.J, T.Adj i u → G.Adj (g i) (f u) := by
  have sz := b.total
  obtain ⟨y,ym,hi,pair,u',um,v',vm,ne',sur⟩ := data
  obtain ⟨j,jm,jo,vj,a1,a2⟩ := joint ht b part dz
  have tj := (b.links j jm jo).1
  let L (i : ↥b.J) := if T.Adj j i.val then ({u',v'} : Finset _) else
    if T.Adj z i.val then zone62 G H y else H
  have hall (S : Finset ↥b.J) : S.card ≤ (S.biUnion L).card := by
    by_cases h : ∃ i ∈ S, ¬T.Adj j i.val ∧ ¬T.Adj z i.val
    · obtain ⟨i,m,u,w⟩ := h
      have s := card_le_univ S
      rw [Fintype.card_coe,b.jc] at s
      have h' : H ⊆ S.biUnion L := fun v vH => mem_biUnion.mpr ⟨i,m,by simp [L,u,w,vH]⟩
      exact le_trans (by omega) (card_le_card h')
    by_cases g : ∃ i ∈ S, ¬T.Adj j i.val
    · obtain ⟨i,m,o⟩ := g
      have p : T.Adj z i.val := Classical.byContradiction fun a => h ⟨i,m,o,a⟩
      have q : S.image Subtype.val ⊆ T.neighborFinset j ∪ T.neighborFinset z := by
        intro u um
        obtain ⟨w,wm,rfl⟩ := mem_image.mp um
        simp only [mem_union,mem_neighborFinset]
        exact or_iff_not_imp_left.mpr fun l => Classical.byContradiction fun a => h ⟨w,wm,l,a⟩
      have union := card_union_add_card_inter (T.neighborFinset j) (T.neighborFinset z)
      have l : 0<(T.neighborFinset j ∩ T.neighborFinset z).card :=
        card_pos.mpr ⟨vj,by simp [a1,a2]⟩
      rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,tj,dz] at union
      have e := (card_le_card q).trans (show (T.neighborFinset j ∪ T.neighborFinset z).card ≤ 4 by omega)
      rw [card_image_of_injective _ Subtype.val_injective] at e
      have h' : zone62 G H y ⊆ S.biUnion L := fun v vH => mem_biUnion.mpr ⟨i,m,by simp [L,o,p,vH]⟩
      exact e.trans (hi.trans (card_le_card h'))
    push Not at g
    by_cases ns : S.Nonempty
    · obtain ⟨i,m⟩ := ns
      have q : S.image Subtype.val ⊆ T.neighborFinset j := by
        intro u um
        obtain ⟨w,wm,rfl⟩ := mem_image.mp um
        exact (T.mem_neighborFinset _ _).mpr (g w wm)
      have e := card_le_card q
      rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree,tj] at e
      have h' : ({u',v'} : Finset _) ⊆ S.biUnion L := fun v vH => mem_biUnion.mpr ⟨i,m,by simp [L,g i m,vH]⟩
      exact e.trans ((by simp [ne'] : 2 ≤ ({u',v'} : Finset _).card).trans (card_le_card h'))
    simp [not_nonempty_iff_eq_empty.mp ns]
  obtain ⟨f,fi,fm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let F (i) := if h : i ∈ b.J then f ⟨i,h⟩ else y
  have fh (i) (m : i ∈ b.J) : F i ∈ H := by
    have := fm ⟨i,m⟩
    rw [show F i=f ⟨i,m⟩ by simp [F,m]]
    by_cases e : T.Adj j i
    · simp only [L,e,if_true,mem_insert,mem_singleton] at this
      rcases this with a|a
      · rw [a];exact (zone69.mp um).2
      rw [a];exact (zone69.mp vm).2
    simp only [L,e,if_false] at this
    split at this
    · exact (zone69.mp this).2
    exact this
  let M (i : ↥b.C) := Hᶜ.filter (fun v => ∀ u ∈ b.J, T.Adj i.val u → G.Adj v (F u))
  have root (i : ↥b.C) (e : i.val=z) : y ∈ M i := by
    refine mem_filter.mpr ⟨ym,?_⟩
    intro u m h
    have hz : T.Adj z u := e ▸ h
    have := fm ⟨u,m⟩
    have zy : f ⟨u,m⟩ ∈ zone62 G H y := by
      by_cases t : T.Adj j u
      · simp only [L,t,if_true,mem_insert,mem_singleton] at this
        exact this.elim (fun e => e.symm ▸ um) (fun e => e.symm ▸ vm)
      simpa [L,t,hz] using this
    simpa only [F,dif_pos m] using (zone69.mp zy).1
  have hall2 (S : Finset ↥b.C) : S.card ≤ (S.biUnion M).card := by
    have bound := card_le_univ S
    rw [Fintype.card_coe,b.cc] at bound
    by_cases big : 4+r ≤ S.card
    · have full : S=univ := eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ,Fintype.card_coe,b.cc])
      apply bound.trans (sur.trans (card_le_card ?_))
      intro w wm
      obtain ⟨wu,wv⟩ := mem_inter.mp wm
      refine mem_biUnion.mpr ⟨⟨j,jm⟩,by rw [full];simp,mem_filter.mpr ⟨(zone69.mp wu).2,?_⟩⟩
      intro l ml il
      change T.Adj j l at il
      have q := fm ⟨l,ml⟩
      simp only [L,il,if_true,mem_insert,mem_singleton] at q
      simp only [F,dif_pos ml]
      rcases q with e|e
      · rw [e];exact (zone69.mp wu).1.symm
      rw [e];exact (zone69.mp wv).1.symm
    by_cases h : ∃ i ∈ S, i.val ≠ z
    · obtain ⟨i,m,o⟩ := h
      have two := (b.links i.val i.property o).1
      rw [←card_neighborFinset_eq_degree] at two
      obtain ⟨u,v,_,eq⟩ := card_eq_two.mp two
      have s := card_le_univ S
      rw [Fintype.card_coe,b.cc] at s
      obtain ⟨w,wh⟩ := card_pos.mp (show 0<H.card by omega)
      let P (l) := if l ∈ b.J then F l else w
      have ph (l) : P l ∈ H := by
        unfold P;split
        · exact fh _ (by assumption)
        exact wh
      apply (show S.card ≤ 3+r by omega).trans ((pair _ (ph u) _ (ph v)).trans (card_le_card ?_))
      intro w wm
      obtain ⟨wu,wv⟩ := mem_inter.mp wm
      refine mem_biUnion.mpr ⟨i,m,mem_filter.mpr ⟨(zone69.mp wu).2,?_⟩⟩
      intro l ml il
      have q := (T.mem_neighborFinset _ _).mpr il
      rw [eq,mem_insert,mem_singleton] at q
      rcases q with rfl|rfl
      · simpa only [P,if_pos ml] using (zone69.mp wu).1.symm
      simpa only [P,if_pos ml] using (zone69.mp wv).1.symm
    push Not at h
    by_cases ne : S.Nonempty
    · obtain ⟨i,m⟩ := ne
      have sc : S.card ≤ 1 := card_le_one.mpr fun u um v vm => Subtype.ext ((h u um).trans (h v vm).symm)
      exact sc.trans (card_pos.mpr ⟨y,mem_biUnion.mpr ⟨i,m,root i (h i m)⟩⟩)
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gm⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall2
  refine ⟨F,?_,fh,fun i => if h : i ∈ b.C then g ⟨i,h⟩ else y,?_,?_,?_⟩
  · intro i mi j mj e
    change i ∈ b.J at mi
    change j ∈ b.J at mj
    simp only [F,dif_pos mi,dif_pos mj] at e
    exact congrArg Subtype.val (fi e)
  · intro i mi j mj e
    change i ∈ b.C at mi
    change j ∈ b.C at mj
    simp only [dif_pos mi,dif_pos mj] at e
    exact congrArg Subtype.val (gi e)
  · intro i m
    simp only [dif_pos m]
    exact (mem_filter.mp (gm ⟨i,m⟩)).1
  intro i m
  simp only [dif_pos m]
  exact (mem_filter.mp (gm ⟨i,m⟩)).2
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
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
theorem selectFour (ha : 6 ≤ a) (hr : r ≤ 2) (ev : a%2=0)
    (size : n+r ≤ 3*a+1) (big : a+4+r ≤ (high G (2*a)).card) :
    ∃ H ⊆ high G (2*a), H.card=a ∧ Four G H r := by
  obtain ⟨H,hh,c,h⟩ := selectEven G (high G (2*a)) (by omega) ev
  refine ⟨H,hh,c,?_⟩
  rcases h with h|h
  · apply denseFour c ha hr _ size
    intro u b
    obtain ⟨v,w,ne,o⟩ := h u b
    have s : zone62 G H u ⊆ H.erase v := by
      intro i k
      exact mem_erase.mpr ⟨fun e => o (e ▸ (zone69.mp k).1.symm),(zone69.mp k).2⟩
    have q : degIn G H u+1 ≤ (H.erase v).card := grp69 _ (mem_erase.mpr ⟨ne.symm,b⟩) s
    rw [card_erase_of_mem w] at q
    have := (mem_filter.mp (hh b)).2
    have := LKS.Nine.splitDegree G H u
    omega
  have := card_sdiff_add_card_eq_card hh
  exact completeFour (by omega) (fun _ m => mem_compl.mpr (mem_sdiff.mp m).2) (by omega) h

set_option maxHeartbeats 3000000 in
theorem frameFour (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (b : Frame T A z a r t) (ka : k=2*a) (dz : T.degree z=3)
    (sub : H ⊆ high G (2*a)) (hc : H.card=a) (data : Four G H r)
    (safe : t=0 ∨ Safe a r G H H) :
    Nonempty (T.Copy G) := by
  obtain ⟨f,fi,fh,g,gi,gl,adj⟩ := placeFour ht part b dz hc data
  obtain ⟨p,pr,par⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.parents ht z
  let K := b.J ∪ b.C
  have zk : z ∈ K := mem_union_right _ b.special
  let good (i) := ∃ S ⊆ K, i ∈ S ∧ ∀ j ∈ S, p j ∈ S
  have init : good z := by
    refine ⟨{z},singleton_subset_iff.mpr zk,mem_singleton_self _,?_⟩
    intro j jm
    rw [mem_singleton.mp jm,pr];exact mem_singleton_self _
  have closed : K.filter good = K := by
    apply connected ht b _ (filter_subset ..) ⟨z,mem_filter.mpr ⟨zk,init⟩⟩
    intro i m w wk h
    obtain ⟨S,ss,im,ps⟩ := (mem_filter.mp m).2
    refine mem_filter.mpr ⟨wk,?_⟩
    rcases par _ _ h with e|e
    · exact ⟨S,ss,e ▸ ps i im,ps⟩
    refine ⟨insert w S,insert_subset wk ss,mem_insert_self ..,?_⟩
    intro j jm
    rcases mem_insert.mp jm with rfl|m'
    · exact mem_insert_of_mem (e.symm ▸ im : p j ∈ S)
    exact mem_insert_of_mem (ps j m')
  have up (i) (m : i ∈ K) : p i ∈ K := by
    obtain ⟨S,ss,im,ps⟩ := (mem_filter.mp (show i ∈ K.filter good by rwa [closed])).2
    exact ss (ps i im)
  let w (i) := if i ∈ A then f i else g i
  have wf (i) (m : i ∈ b.J) : w i = f i := if_pos (b.jsub m)
  have wg (i) (m : i ∈ b.C) : w i = g i := if_neg (mem_compl.mp (b.csub m))
  have wh (i) (m : i ∈ b.J) : w i ∈ H := (wf _ m).symm ▸ fh _ m
  have wl (i) (m : i ∈ b.C) : w i ∈ Hᶜ := (wg _ m).symm ▸ gl _ m
  let emb : PartEmb T G K := {
    toFun := w
    injOn := by
      intro i m j l h
      rcases mem_union.mp m with u|u <;> rcases mem_union.mp l with v|v
      · rw [wf _ u,wf _ v] at h; exact fi u v h
      · exact (mem_compl.mp (wl j v) (h ▸ wh i u)).elim
      · exact (mem_compl.mp (wl i u) (h.symm ▸ wh j v)).elim
      rw [wg _ u,wg _ v] at h; exact gi u v h
    mapAdj := by
      intro i m j l h
      rcases mem_union.mp m with u|u <;> rcases mem_union.mp l with v|v
      · exact ((part i j h).mp (b.jsub u) (b.jsub v)).elim
      · rw [wf _ u,wg _ v];exact (adj j v i u h.symm).symm
      · rw [wg _ u,wf _ v];exact adj i u j v h
      exact (mem_compl.mp (b.csub u) ((part i j h).mpr (mem_compl.mp (b.csub v)))).elim }
  apply graft ka sub b p par up emb wh
  change Pack69 G H ((b.J ∪ b.C).image w) (w ∘ b.u)
  rw [image_union]
  have qc := (card_image_of_injOn (show Set.InjOn w b.J from
    fun _ m _ l => emb.injOn (mem_union_left _ m) (mem_union_left _ l))).trans b.jc
  have cc := (card_image_of_injOn (show Set.InjOn w b.C from
    fun _ m _ l => emb.injOn (mem_union_right _ m) (mem_union_right _ l))).trans b.cc
  have qr (i) : (w ∘ b.u) i ∈ b.J.image w := mem_image_of_mem _ (b.root i)
  by_contra no
  obtain ⟨D,⟨i,m⟩,R,rh,rc,sh,many⟩ := obstruction sub b.total (image_subset_iff.mpr wh) qc
    (image_subset_iff.mpr wl) cc qr no
  rcases safe with u|safe
  · exact (Nat.not_lt_zero _ (show i.val < 0 from i.isLt.trans_le u.le)).elim
  have im := mem_image_of_mem (w ∘ b.u) m
  have g' := many _ im
  have := safe R rh (by omega) _ (wh _ (b.root i)) (sh im)
  simp only [comp_apply] at g'
  omega

theorem oneTripleEven (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    {v : Fin (2*a+1)} (vo : v ∉ A) (dv : T.degree v=3)
    (two : ∀ i ∉ A, i ≠ v → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : a=6 ∧ n≤19 ∨ a=8 ∧ n≤23 ∧ ((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i v)).card=2 ∧ 14 ≤ (high G (2*a)).card) :
    Nonempty (T.Copy G) := by
  by_cases old : a=6 ∧ n≤18
  · by_cases small : n≤2*a+5
    · exact Old73LKS.Finish.up_to_five n (2*a) hn small G med T ht
    exact LKS.Round89.oneTripleSix G T A hn med ac ht part vo dv two many old.1 (by omega)
  by_contra bad
  have le := tight hn med ht ac part many bad
  obtain ⟨r,t,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  rw [b.children] at size
  have := b.total
  obtain ⟨H,hh,c,h⟩ := selectFour (G:=G) (a:=a) (by omega) b.bound (by omega) (by omega) (by omega)
  exact bad (frameFour ht part b rfl dv hh c h (.inl (by omega)))
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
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
def Hub (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (r : ℕ) :=
  ∃ y ∈ high G (2*(6+r)) \ H, ∃ P ⊆ zone62 G H y, 3-r ≤ P.card ∧
    ∃ D ⊆ Hᶜ, y ∉ D ∧ ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧
      (P=H ∨ (∀ i ∈ H, ∀ j ∈ H, 3+r ≤ (zone62 G D i ∩ zone62 G D j).card)) ∧
      (∀ i ∈ H, ∀ j ∈ H, 2+r ≤ (zone62 G D i ∩ zone62 G D j).card) ∧
      3+r ≤ (zone62 G D u ∩ zone62 G D v).card

set_option maxHeartbeats 5500000 in
theorem frameHub (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (b : Frame T A z a r t) (ka : k=2*a) (dz : T.degree z=3)
    (sub : H ⊆ high G (2*a)) (hc : H.card=6) (ac : A.card=a) (zero : t=0)
    (six : (A.filter fun i => T.degree i≠1).card=6) (data : Hub G H r) : Nonempty (T.Copy G) := by
  have ar : a=6+r := by have := b.total;omega
  obtain ⟨y,ym,P,ps,pc,D,ds,yd,u,um,v,vm,ne,mode,base,strong⟩ := data
  have yh : y ∈ high G (2*a) := by rw [ar];exact (mem_sdiff.mp ym).1
  have yo := (mem_sdiff.mp ym).2
  let I := A.filter fun i => T.degree i≠1
  let L := (A.filter fun i => T.degree i=1).filter (fun i => T.Adj i z)
  have ls : L ⊆ A.filter (fun i => T.degree i=1) := filter_subset ..
  have lc : L.card=r := b.children
  have all : A.filter (fun i => T.degree i=1) = L :=
    (eq_of_subset_of_card_le ls (by have := card_filter_add_card_filter_not (s:=A) (fun i => T.degree i=1);change (A.filter fun i => T.degree i=1).card+I.card=A.card at this;change I.card=6 at six;omega)).symm
  have bound : (I.filter fun i => T.Adj z i).card ≤ 3-r := by
    have ss : (I.filter fun i => T.Adj z i) ∪ L ⊆ T.neighborFinset z := by
      intro i m
      exact (T.mem_neighborFinset _ _).mpr ((mem_union.mp m).elim (fun w => (mem_filter.mp w).2)
        (fun w => (mem_filter.mp w).2.symm))
    have d : Disjoint (I.filter fun i => T.Adj z i) L :=
      disjoint_left.mpr fun _ m l => (mem_filter.mp (mem_filter.mp m).1).2 (mem_filter.mp (ls l)).2
    have c := card_le_card ss
    rw [card_union_of_disjoint d,card_neighborFinset_eq_degree,dz] at c
    omega
  obtain ⟨j,jm,jo,_⟩ := joint ht b part dz
  have tj := (b.links _ jm jo).1
  let M (i : ↥I) := if P=H then (if T.Adj j i.val then ({u,v}:Finset _) else H)
    else (if T.Adj z i.val then P else H)
  have hall (S : Finset ↥I) : S.card ≤ (S.biUnion M).card := by
    by_cases free : ∃ i ∈ S, M i=H
    · obtain ⟨i,m,e⟩ := free
      have l := card_le_univ S
      rw [Fintype.card_coe,show I.card=6 from six] at l
      exact (show S.card ≤ H.card by omega).trans (card_le_card (fun _ w => mem_biUnion.mpr ⟨i,m,by rwa [e]⟩))
    push Not at free
    by_cases empty : S.Nonempty
    · obtain ⟨i,m⟩ := empty
      have sub' : M i ⊆ S.biUnion M := fun _ w => mem_biUnion.mpr ⟨i,m,w⟩
      apply le_trans _ (card_le_card sub')
      by_cases e : P=H
      · have ad (l) (w : l ∈ S) : T.Adj j l.val := by
          by_contra no
          exact free _ w (by simp [M,e,no])
        have c := card_le_card (show S.image Subtype.val ⊆ T.neighborFinset j from image_subset_iff.mpr
          (fun l w => (T.mem_neighborFinset _ _).mpr (ad l w)))
        rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree,tj] at c
        simpa [M,e,ad i m,ne] using c
      have ad (l) (w : l ∈ S) : T.Adj z l.val := by
        by_contra no
        exact free _ w (by simp [M,e,no])
      have c := card_le_card (show S.image Subtype.val ⊆ I.filter (fun i => T.Adj z i) from
        image_subset_iff.mpr (fun l w => mem_filter.mpr ⟨l.property,ad l w⟩))
      rw [card_image_of_injective _ Subtype.val_injective] at c
      simpa [M,e,ad i m] using c.trans (bound.trans pc)
    simp [not_nonempty_iff_eq_empty.mp empty]
  obtain ⟨f,fi,fm⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  let F i := if h : i ∈ I then f ⟨i,h⟩ else u
  have fh (i) : F i ∈ H := by
    unfold F;split
    next h =>
      have l := fm ⟨i,h⟩
      unfold M at l
      split at l
      · split at l
        · simp only [mem_insert,mem_singleton] at l
          exact l.elim (fun e => e.symm ▸ um) (fun e => e.symm ▸ vm)
        exact l
      split at l
      · exact (zone69.mp (ps l)).2
      exact l
    exact um
  have root (i) (m : i ∈ I) (ad : T.Adj z i) : G.Adj y (F i) := by
    by_cases e : P=H
    · exact (zone69.mp (ps (e.symm ▸ fh i))).1
    have l := fm ⟨i,m⟩
    simp only [M,e,if_false,ad,if_true] at l
    simpa only [F,dif_pos m] using (zone69.mp (ps l)).1
  let B := b.C.erase z
  let N (i : ↥B) := D.filter fun w => ∀ l ∈ I, T.Adj i.val l → G.Adj w (F l)
  have pairs (i : ↥B) : 2+r ≤ (N i).card ∧ (P ≠ H → 3+r ≤ (N i).card) := by
    have two := (b.links _ (mem_erase.mp i.property).2 (mem_erase.mp i.property).1).1
    rw [←card_neighborFinset_eq_degree] at two
    obtain ⟨l,p,_,eq⟩ := card_eq_two.mp two
    have ss : zone62 G D (F l) ∩ zone62 G D (F p) ⊆ N i := by
      intro w wm
      obtain ⟨a1,a2⟩ := mem_inter.mp wm
      refine mem_filter.mpr ⟨(zone69.mp a1).2,?_⟩
      intro b _ h
      have q := (T.mem_neighborFinset _ _).mpr h
      rw [eq,mem_insert,mem_singleton] at q
      rcases q with rfl|rfl
      · exact (zone69.mp a1).1.symm
      exact (zone69.mp a2).1.symm
    exact ⟨(base _ (fh l) _ (fh p)).trans (card_le_card ss),fun h =>
      (mode.resolve_left h _ (fh l) _ (fh p)).trans (card_le_card ss)⟩
  have hall2 (S : Finset ↥B) : S.card ≤ (S.biUnion N).card := by
    have bc : B.card=3+r := by unfold B;rw [card_erase_of_mem b.special,b.cc];omega
    have l := card_le_univ S
    rw [Fintype.card_coe,bc] at l
    by_cases empty : S.Nonempty
    · obtain ⟨i,m⟩ := empty
      have sub' : N i ⊆ S.biUnion N := fun _ w => mem_biUnion.mpr ⟨i,m,w⟩
      by_cases sm : S.card ≤ 2+r
      · exact sm.trans ((pairs i).1.trans (card_le_card sub'))
      by_cases e : P=H
      · have full : S=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_coe,bc];omega)
        apply l.trans (strong.trans (card_le_card ?_))
        intro w wm
        obtain ⟨wu,wv⟩ := mem_inter.mp wm
        refine mem_biUnion.mpr ⟨⟨j,mem_erase.mpr ⟨jo,jm⟩⟩,by simp [full],mem_filter.mpr ⟨(zone69.mp wu).2,?_⟩⟩
        intro l ml il
        change T.Adj j l at il
        have q := fm ⟨l,ml⟩
        simp only [M,e,il,if_true,mem_insert,mem_singleton] at q
        simp only [F,dif_pos ml]
        rcases q with a|a
        · rw [a];exact (zone69.mp wu).1.symm
        rw [a];exact (zone69.mp wv).1.symm
      exact l.trans (((pairs i).2 e).trans (card_le_card sub'))
    simp [not_nonempty_iff_eq_empty.mp empty]
  obtain ⟨g,gi,gm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall2
  let R i := if h : i ∈ B then g ⟨i,h⟩ else y
  have rz : R z=y := by simp [R,B]
  have ri : Set.InjOn R b.C := by
    intro i mi l ml e
    change i ∈ b.C at mi
    change l ∈ b.C at ml
    by_cases iz : i=z
    · subst i
      by_contra ne
      have m : l ∈ B := mem_erase.mpr ⟨Ne.symm ne,ml⟩
      rw [rz,show R l=g ⟨l,m⟩ from dif_pos m] at e
      exact yd (e.symm ▸ (mem_filter.mp (gm ⟨l,m⟩)).1)
    have a1 : i ∈ B := mem_erase.mpr ⟨iz,mi⟩
    by_cases lz : l=z
    · subst l
      rw [rz,show R i=g ⟨i,a1⟩ from dif_pos a1] at e
      exact (yd (e ▸ (mem_filter.mp (gm ⟨i,a1⟩)).1)).elim
    have a2 : l ∈ B := mem_erase.mpr ⟨lz,ml⟩
    simp only [R,dif_pos a1,dif_pos a2] at e
    exact congrArg Subtype.val (gi e)
  have gl (i) (_ : i ∈ b.C) : R i ∈ Hᶜ := by
    unfold R;split
    next m => exact ds (mem_filter.mp (gm ⟨i,m⟩)).1
    exact mem_compl.mpr yo
  have adj (i) (m : i ∈ b.C) (l) (ml : l ∈ I) (h : T.Adj i l) : G.Adj (R i) (F l) := by
    by_cases e : i=z
    · subst i;rw [rz];exact root l ml h
    have bm : i ∈ B := mem_erase.mpr ⟨e,m⟩
    rw [show R i=g ⟨i,bm⟩ from dif_pos bm]
    exact (mem_filter.mp (gm ⟨i,bm⟩)).2 _ ml h
  have inj : Set.InjOn F I := by
    intro i m j l e
    change i ∈ I at m
    change j ∈ I at l
    simp only [F,dif_pos m,dif_pos l] at e
    exact congrArg Subtype.val (fi e)
  have ia : I ⊆ A := filter_subset ..
  let K := I ∪ b.C
  let w (i) := if i ∈ A then F i else R i
  have wf (i) (m : i ∈ I) : w i = F i := if_pos (ia m)
  have wg (i) (m : i ∈ b.C) : w i = R i := if_neg (mem_compl.mp (b.csub m))
  have wh (i) (m : i ∈ I) : w i ∈ H := (wf _ m).symm ▸ fh _
  have wl (i) (m : i ∈ b.C) : w i ∈ Hᶜ := (wg _ m).symm ▸ gl _ m
  let emb : PartEmb T G K := {
    toFun := w
    injOn := by
      intro i m j l h
      rcases mem_union.mp m with u|u <;> rcases mem_union.mp l with v|v
      · rw [wf _ u,wf _ v] at h; exact inj u v h
      · exact (mem_compl.mp (wl j v) (h ▸ wh i u)).elim
      · exact (mem_compl.mp (wl i u) (h.symm ▸ wh j v)).elim
      rw [wg _ u,wg _ v] at h; exact ri u v h
    mapAdj := by
      intro i m j l h
      rcases mem_union.mp m with u|u <;> rcases mem_union.mp l with v|v
      · exact ((part i j h).mp (ia u) (ia v)).elim
      · rw [wf _ u,wg _ v];exact (adj j v i u h.symm).symm
      · rw [wg _ u,wf _ v];exact adj i u j v h
      exact (mem_compl.mp (b.csub u) ((part i j h).mpr (mem_compl.mp (b.csub v)))).elim }
  have left (i) (o : i ∉ K) : ∃ v ∈ K, k ≤ G.degree (w v) ∧ ∀ l, T.Adj i l → l=v := by
    by_cases a0 : i ∈ A
    · have d : T.degree i=1 := Classical.byContradiction fun d => o (mem_union_left _ (mem_filter.mpr ⟨a0,d⟩))
      have m : i ∈ L := by rw [←all];exact mem_filter.mpr ⟨a0,d⟩
      obtain ⟨_,_,p⟩ := degree_eq_one_iff_existsUnique_adj.mp d
      exact ⟨z,mem_union_right _ b.special,by rw [wg _ b.special,rz,ka];exact (mem_filter.mp yh).2,
        fun _ ad => (p _ ad).trans (p _ (mem_filter.mp m).2).symm⟩
    have out : i ∉ b.J ∪ b.C := fun m => (mem_union.mp m).elim (fun q => a0 (b.jsub q))
      (fun q => o (mem_union_right _ q))
    obtain ⟨v,m,p⟩ := b.rest i out (fun j => by have := j.isLt;omega)
    have vi : v ∈ I := by
      refine mem_filter.mpr ⟨b.jsub m,?_⟩
      intro d
      have m' : v ∈ L := by rw [←all];exact mem_filter.mpr ⟨b.jsub m,d⟩
      obtain ⟨_,_,p'⟩ := degree_eq_one_iff_existsUnique_adj.mp d
      have inst : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
      obtain ⟨j,h⟩ := ht.connected.preconnected.exists_adj_of_nontrivial i
      rw [p j h] at h
      have iz := (p' i h.symm).trans (p' z (mem_filter.mp m').2).symm
      exact o (mem_union_right _ (iz.symm ▸ b.special))
    exact ⟨v,mem_union_left _ vi,by rw [ka];exact (mem_filter.mp (sub (wh _ vi))).2,p⟩
  choose! p m d q using left
  exact emb.extendLeaves p m q d
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
open LKS.Round89 (Holes)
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
theorem opened (hh : H ⊆ high G (2*a)) (c : H.card=m)
    (h : ∀ u ∈ H, Holes G H u) (u) (b : u ∈ H) : 2*a+2 ≤ degIn G Hᶜ u+m := by
    obtain ⟨v,w,ne,o⟩ := h u b
    have s : zone62 G H u ⊆ H.erase v := by
      intro i k
      exact mem_erase.mpr ⟨fun e => o (e ▸ (zone69.mp k).1.symm),(zone69.mp k).2⟩
    have q : degIn G H u+1 ≤ (H.erase v).card := grp69 _ (mem_erase.mpr ⟨ne.symm,b⟩) s
    rw [card_erase_of_mem w] at q
    have := (mem_filter.mp (hh b)).2
    have := LKS.Nine.splitDegree G H u
    omega

set_option maxHeartbeats 3900000 in
theorem hubOrFour (ar : a=6+r) (hr : 1 ≤ r) (rb : r ≤ 2)
    (med : n ≤ 2*(high G (2*a)).card) (size : 2*a+6 ≤ n ∧ n ≤ 2*a+7) :
    ∃ H ⊆ high G (2*a), (H.card=6 ∧ Hub G H r) ∨ (H.card=a ∧ Four G H r) := by
  let U := high G (2*a)
  have big : a+3 ≤ U.card := by unfold U;omega
  obtain ⟨H,hh,c,h⟩ := selectEven G U (a:=6) (by omega) (by decide)
  let X := U \ H
  have xc : 3+r ≤ X.card := by have := card_sdiff_add_card_eq_card hh;unfold X;omega
  have xl : X ⊆ Hᶜ := fun _ m => mem_compl.mpr (mem_sdiff.mp m).2
  have l := card_add_card_compl H
  rw [Fintype.card_fin] at l
  rcases h with h|h
  · by_cases good : ∃ y ∈ X, 3-r ≤ degIn G H y
    · obtain ⟨y,ym,dy⟩ := good
      let D := Hᶜ.erase y
      have pair (i) (im : i ∈ H) (j) (jm : j ∈ H) :
          3+r ≤ (zone62 G D i ∩ zone62 G D j).card := by
        have g := opened (a:=a) hh c h i im
        have k := opened (a:=a) hh c h j jm
        have p := card_union_add_card_inter (zone62 G Hᶜ i) (zone62 G Hᶜ j)
        have e := card_le_card (show zone62 G Hᶜ i ∪ zone62 G Hᶜ j ⊆ Hᶜ from union_subset inter_subset_right inter_subset_right)
        have sub : (zone62 G Hᶜ i ∩ zone62 G Hᶜ j).erase y ⊆ zone62 G D i ∩ zone62 G D j := by
          intro w wm
          obtain ⟨ne,mem⟩ := mem_erase.mp wm
          obtain ⟨u,v⟩ := mem_inter.mp mem
          exact mem_inter.mpr ⟨zone69.mpr ⟨(zone69.mp u).1,mem_erase.mpr ⟨ne,(zone69.mp u).2⟩⟩,
            zone69.mpr ⟨(zone69.mp v).1,mem_erase.mpr ⟨ne,(zone69.mp v).2⟩⟩⟩
        have d := card_le_card sub
        rw [card_erase_eq_ite] at d
        change _ ≤ (zone62 G Hᶜ i).card+6 at g
        change _ ≤ (zone62 G Hᶜ j).card+6 at k
        split at d <;> omega
      obtain ⟨i,im⟩ := card_pos.mp (show 0<H.card by omega)
      obtain ⟨j,jm,ne⟩ := exists_mem_notMem_of_card_lt_card (show ({i}:Finset _).card<H.card by simp;omega)
      refine ⟨H,hh,.inl ⟨c,y,?_,_,Subset.rfl,dy,D,erase_subset _ _,by simp [D],i,im,j,jm,
        by simpa [eq_comm] using ne,.inr pair,fun i m j w => le_trans (by omega) (pair i m j w),pair i im j jm⟩⟩
      rw [←ar];exact ym
    push Not at good
    obtain ⟨Z,zs,zc⟩ := exists_subset_card_eq (show r ≤ X.card by omega)
    have dis : Disjoint H Z := disjoint_left.mpr fun _ m w => (mem_sdiff.mp (zs w)).2 m
    have un : H ∪ Z ⊆ high G (2*a) := union_subset hh (zs.trans sdiff_subset)
    have eq : (H ∪ Z).card=a := by rw [card_union_of_disjoint dis];omega
    refine ⟨_,un,.inr ⟨eq,denseFour eq (by omega) rb ?_ (by omega)⟩⟩
    have openings : ∀ u ∈ H ∪ Z, Holes G (H ∪ Z) u := by
      intro u m
      rcases mem_union.mp m with um|um
      · obtain ⟨v,w,p⟩ := h u um
        exact ⟨v,mem_union_left _ w,p⟩
      have b := good u (zs um)
      obtain ⟨v,w,o⟩ := exists_mem_notMem_of_card_lt_card (show (zone62 G H u).card<H.card from lt_of_lt_of_le b (by omega))
      exact ⟨v,mem_union_left _ w,fun e => (mem_sdiff.mp (zs um)).2 (e ▸ w),fun p => o (zone69.mpr ⟨p.symm,w⟩)⟩
    intro i m
    have := opened un eq openings i m
    omega
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<X.card by omega)
  let D := Hᶜ.erase y
  let Z := X.erase y
  have zc : 2+r ≤ Z.card := by unfold Z;rw [card_erase_of_mem ym];omega
  have sub (i) (m : i ∈ H) : Z ⊆ zone62 G D i := by
    intro v w
    obtain ⟨o,b⟩ := mem_erase.mp w
    exact zone69.mpr ⟨(h v b i m).symm,mem_erase.mpr ⟨o,xl b⟩⟩
  have base (i) (m : i ∈ H) (j) (w : j ∈ H) := subset_inter (sub i m) (sub j w)
  have strong : ∃ i ∈ H, ∃ j ∈ H, i ≠ j ∧ 3+r ≤ (zone62 G D i ∩ zone62 G D j).card := by
    by_cases many : 3+r ≤ Z.card
    · obtain ⟨i,im⟩ := card_pos.mp (show 0<H.card by omega)
      obtain ⟨j,jm,ne⟩ := exists_mem_notMem_of_card_lt_card (show ({i}:Finset _).card<H.card by simp;omega)
      exact ⟨i,im,j,jm,by simpa [eq_comm] using ne,many.trans (card_le_card (base i im j jm))⟩
    have xz : X.card=3+r := by unfold Z at many;rw [card_erase_of_mem ym] at many;omega
    have find : ∃ w ∈ Hᶜ \ X, 2 ≤ degIn G H w := by
      by_contra! no
      have up := sum_le_card_nsmul (Hᶜ \ X) (degIn G H) 1 (fun i m => Nat.le_of_lt_succ (no i m))
      rw [smul_eq_mul,sum_degIn_comm] at up
      have lo (i) (m : i ∈ H) : 4 ≤ degIn G (Hᶜ \ X) i := by
        have := grp69 (G:=G) H m inter_subset_right
        have := (mem_filter.mp (hh m)).2
        have := LKS.Nine.splitDegree G H i
        have := degIn_sdiff_add G xl i
        have t : degIn G X i ≤ X.card := card_le_card inter_subset_right
        omega
      have a1 := sum_le_sum lo
      rw [sum_const,smul_eq_mul,c] at a1
      have := card_sdiff_add_card_eq_card xl
      omega
    obtain ⟨w,wm,d⟩ := find
    obtain ⟨i,im⟩ := card_pos.mp (show 0<(zone62 G H w).card from lt_of_lt_of_le (by decide) d)
    obtain ⟨j,jm,ne⟩ := exists_mem_notMem_of_card_lt_card (show ({i}:Finset _).card<(zone62 G H w).card from lt_of_lt_of_le (by simp) d)
    have dw : w ∈ D := mem_erase.mpr ⟨fun e => (mem_sdiff.mp wm).2 (e.symm ▸ ym),(mem_sdiff.mp wm).1⟩
    obtain ⟨wi,iH⟩ := zone69.mp im
    obtain ⟨wj,jH⟩ := zone69.mp jm
    have c1 := card_le_card (insert_subset (mem_inter.mpr ⟨zone69.mpr ⟨wi.symm,dw⟩,zone69.mpr ⟨wj.symm,dw⟩⟩) (base i iH j jH))
    rw [card_insert_of_notMem (fun m => (mem_sdiff.mp wm).2 (mem_erase.mp m).2)] at c1
    unfold Z at zc
    exact ⟨i,iH,j,jH,by simpa [eq_comm] using ne,by omega⟩
  obtain ⟨i,im,j,jm,ne,p⟩ := strong
  refine ⟨H,hh,.inl ⟨c,y,?_,H,fun i m => zone69.mpr ⟨h y ym i m,m⟩,by omega,D,erase_subset _ _,
    by simp [D],i,im,j,jm,ne,.inl rfl,fun i m j w => zc.trans (card_le_card (base i m j w)),p⟩⟩
  rw [←ar];exact ym
end LKS.Round90


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round90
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
open LKS.Round89 (oneTripleEdge)
theorem oneTripleBare (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    {v : Fin (2*a+1)} (vo : v ∉ A) (dv : T.degree v=3)
    (two : ∀ i ∉ A, i ≠ v → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : n≤2*a+7) (bare : 6+((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i v)).card=a) :
    Nonempty (T.Copy G) := by
  by_cases small : n≤2*a+5
  · exact Old73LKS.Finish.up_to_five n (2*a) hn small G med T ht
  by_contra bad
  have le := tight hn med ht ac part many bad
  obtain ⟨r,t,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  rw [b.children] at bare
  have := b.total
  by_cases lo : r=0
  · exact bad (oneTripleEven G T A hn med ac ht part vo dv two many (.inl ⟨by omega,by omega⟩))
  obtain ⟨H,sub,h⟩ := hubOrFour bare.symm (by omega) b.bound med ⟨by omega,size⟩
  rcases h with ⟨hc,g⟩|⟨hc,g⟩
  · exact bad (frameHub ht part b rfl dv sub hc ac (by omega)
      (sizes ht rfl ac part vo dv two le).2.2.2 g)
  exact bad (frameFour ht part b rfl dv sub hc g (.inl (by omega)))

theorem oneTripleRange (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    {v : Fin (2*a+1)} (vo : v ∉ A) (dv : T.degree v=3)
    (two : ∀ i ∉ A, i ≠ v → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : let r := ((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i v)).card
            53 ≤ a ∨ 46 ≤ a ∧ r ≤ 1 ∨ 44 ≤ a ∧ r=0 ∨ n+1+r ≤ 3*a ∨
            n≤2*a+6 ∨ 6+r=a ∧ n≤2*a+7) : Nonempty (T.Copy G) := by
  by_contra bad
  have le := tight hn med ht ac part many bad
  obtain ⟨r,t,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  dsimp only at size
  rw [b.children] at size
  have := b.total
  have far := mt (oneTripleEdge G T A hn med ac ht part vo dv two many) bad
  rw [b.children] at far
  have few : ¬ (6+r=a ∧ n≤2*a+7) := fun g => bad (oneTripleBare G T A hn med ac ht part vo dv two many g.2 (by rw [b.children];exact g.1))
  apply bad (oneTripleLarge G T A hn med ac ht part ⟨v,vo,dv,two⟩ many ?_)
  by_cases h : 53 ≤ a
  · exact .inl h
  right
  intro w wo dw
  have eq : w=v := by
    by_contra ne
    have := two w wo ne
    omega
  rw [eq,b.children]
  omega

theorem excess90Combined (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 53 ≤ a ∨ n+3 ≤ 3*a ∨ n ≤ 2*a+6 ∨ a ≤ 5 ∨
      a=6 ∧ n≤19 ∨ 28 ≤ a ∧ ¬ DenseBlock a 2 G (high G (2*a))) :
    Nonempty (T.Copy G) := by
  rcases size with h|h|h|h|h|h
  · exact excessLarge G T A hn med ac ht part excess many h
  · exact LKS.Round89.excess89Range G T A hn med ac ht part excess many (.inr (.inl h))
  · rcases dichotomy excess with two|⟨v,vo,dv,two⟩
    · exact LKS.Round87.p248 G T A hn med ac ht part two many
    exact oneTripleRange G T A hn med ac ht part vo dv two many (by dsimp only;omega)
  · exact excessSparse G T A hn med ac ht part excess many (.inl h)
  · rcases dichotomy excess with two|⟨v,vo,dv,two⟩
    · exact LKS.Round87.p248 G T A hn med ac ht part two many
    exact oneTripleEven G T A hn med ac ht part vo dv two many (.inl h)
  exact excessSparse G T A hn med ac ht part excess many (.inr h)

theorem reduced90 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    6 ≤ a ∧ a ≤ 52 ∧ (univ.filter fun i => T.degree i=1).card+3=a ∧
    ∃ z ∉ A, T.degree z=3 ∧ (∀ y ∉ A, y ≠ z → T.degree y ≤ 2) ∧
    ∃ r t, Nonempty (Frame T A z a r t) ∧
    ∃ m, ∃ J : SimpleGraph (Fin m), ∃ _ : DecidableRel J.Adj,
      m ≤ n ∧ Nonempty (J.Copy G) ∧ Reduced75 T J ∧
      2*a+7 ≤ m ∧ 3*a ≤ m+r ∧ (t=0 → 2*a+8 ≤ m) ∧ (r=0 → a≤43) ∧ (r=1 → a≤45) ∧
      (28 ≤ a → DenseBlock a 2 J (high J (2*a))) ∧
      (∀ S ⊆ high J (2*a), S.card < (high J (2*a)).card → (shut70 J (high J (2*a)) S).Nonempty →
        2*(high J (2*a)).card-m+(shut70 J (high J (2*a)) S).card+
          (trap70 J (high J (2*a)) S).card+1 ≤ 2*S.card) ∧
      ∀ U : Finset (Fin m), U.Nonempty → U ⊆ (high J (2*a))ᶜ →
        U.card+(2*(high J (2*a)).card-m) < 2*(highNeighbors J (2*a) U).card := by
  obtain ⟨lo,le,_⟩ := excessReduction G T A hn med ac ht part excess many fail
  have top : a ≤ 52 := by
    by_contra! no
    exact fail (excessLarge G T A hn med ac ht part excess many no)
  rcases dichotomy excess with two|⟨v,vo,dv,two⟩
  · exact (fail (LKS.Round87.p248 G T A hn med ac ht part two many)).elim
  obtain ⟨r,t,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  obtain ⟨m,J,d,l,c,red⟩ := local75 (T:=T) (G:=G) ⟨hn,med,fail⟩
  obtain ⟨hm,mj,bad⟩ := red.1
  have no := mt (excess90Combined J T A hm mj ac ht part excess many) bad
  have far := mt (oneTripleRange J T A hm mj ac ht part vo dv two many) bad
  dsimp only at far
  rw [b.children] at far
  have := b.total
  push Not at no
  refine ⟨lo,top,le,v,vo,dv,two,r,t,⟨b⟩,m,J,d,l,c,red,by omega,by omega,by omega,by omega,by omega,?_,?_,expand75 red⟩
  · intro h
    by_contra abs
    exact bad (excessSparse J T A hm mj ac ht part excess many (.inr ⟨h,abs⟩))
  exact fun _ s => bound75 red rfl s
end LKS.Round90

