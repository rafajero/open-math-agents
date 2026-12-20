import Large92
/- Loebl–Komlós–Sós, partial result. Rafael Jerônimo de Lima e Silva (@rafajero)
with Codex. Requires Large92, P248 and their research dependencies. Lean 4.33.1.
Generalizes the five-anchor counting method and the six-anchor decomposition.
Earlier minimum-host deletion due to @PhantasticUniverse.
See LKS.Round93.range93, excess93Combined and reduced93. See also mixedDual, mixedJoint, reserveSpace blockedRegion and realizeMixed.
The trivalent case for arbitrary host orders and all small parameters remains open. -/

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round93
open LKS.Round92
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
structure Blacklist93 (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) : Prop where
  sub : B ⊆ H
  labels : ∀ u ∈ B, u ∈ shut70 G H (g u) ∧ (g u).card ≤ t ∧
    t+5 ≤ (Hᶜ.filter (mark G H g u)).card
set_option maxHeartbeats 3800000 in
theorem blacklist93 (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    ∃ B g, Blacklist93 t G H B g ∧
      ∀ R ⊆ H, R.card ≤ t → 
        ∀ u ∈ shut70 G H R \ B, t+5 ≤ (low G H u ∩ trap70 G H R).card →
          False := by
  let S := H.powerset.filter fun B => ∃ g, Blacklist93 t G H B g
  have nil : ∅ ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => ∅,empty_subset _,by simp⟩

  obtain ⟨B,m,maxi⟩ := exists_max_image S card ⟨_,nil⟩
  obtain ⟨_,g,bk⟩ := mem_filter.mp m
  refine ⟨B,g,bk,?_⟩
  intro R rh rc u um many
  obtain ⟨ur,out⟩ := mem_sdiff.mp um

  let g' := update g u R
  have sub : insert u B ⊆ H := insert_subset (rh (mem_filter.mp ur).1) bk.sub
  have nb : Blacklist93 t G H (insert u B) g' := by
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
def Clear93 (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) :=
  ∀ R ⊆ H, R.card ≤ t → ∀ u ∈ shut70 G H R \ B,
    t+5 ≤ (low G H u ∩ trap70 G H R).card → False

set_option maxHeartbeats 3200000 in
theorem groupCut93 (eq : H ⊆ high G (2*(t+5))) (sz : d+6+r=t+5) (hr : r ≤ 2)
    (qh : Q ⊆ H \ B) (qc : Q.card=6+r) (fl : F ⊆ Hᶜ) (fc : F.card=4+r)
    {j : Fin d → Fin n} (qr : ∀ i, j i ∈ Q)
    (no : ¬ Pack69 G H (Q ∪ F) j) (clear : Clear93 t G H B)
    (P : Finset (Fin n)) (rep : 4 ≤ (univ.filter fun i => j i ∈ P).card) :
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
theorem pinned93 (eq : H ⊆ high G (2*(t+5))) (sz : d+6+r=t+5) (hr : r ≤ 2)
    (qh : Q ⊆ H \ B) (qc : Q.card=6+r) (fl : F ⊆ Hᶜ) (fc : F.card=4+r)
    {j : Fin d → Fin n} (qr : ∀ i, j i ∈ Q)
    (no : ¬ Pack69 G H (Q ∪ F) j) (clear : Clear93 t G H B)
    (rep : 4 ≤ (univ.filter fun i => j i=x).card) :
    ∃ D : Finset (Fin d), x ∈ D.image j ∧ ∃ E R, Cell t G H F E R x ∧
      R.card + E.card + (d-D.card) ≤ t+4 ∧ Q ⊆ R ∧ D.image j ⊆ shut70 G H R ∧
      ∀ v ∈ D.image j, low G H v ⊆ (F ∪ E) ∪ trap70 G H R := by
  obtain ⟨D,u,m,h⟩ := groupCut93 eq sz hr qh qc fl fc qr no clear {x} (by simpa using rep)
  rw [mem_singleton.mp m] at h
  exact ⟨D,h⟩


end LKS.Round93



open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round93
open LKS.Round92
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
def tax93 (t h m : ℕ) := if h ≤ t then (t-4)*(2*t+2-m) else 0
open LKS.Round89 (cost invoice prune rich thick rowSix)
set_option maxHeartbeats 6500000 in
theorem bill93 (ht : 30 ≤ t) (h w m b i : ℕ) (hm : m=w+b) (le : m ≤ h) :
    w*rateNew t h m w+b*tax93 t h m+(t-4)*(t+7)*min (t+4) i+2*((t-4)*(t+7))*min (t+4) h <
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
    have cap : w*rateNew t h m w+b*tax93 t h m ≤ k*(t+1)^2+2*d*(w*(2*t+2-m)) := by
      have v : tax93 t h m ≤ k*(2*t+2-m) := by unfold tax93 k;split <;> omega
      rw [rateNew,if_pos u]
      change w*((k+2*d)*_) + _ ≤ _
      subst m
      nlinarith only [Nat.mul_le_mul_left b v,Nat.mul_le_mul_left k sq]
    have big : w*rateNew t h m w+b*tax93 t h m < K*k+2*d*K := by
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
      by_cases lab : h ≤ t
      · have e2 : (t+1)^2 < K := by
          unfold K
          nlinarith only [ht,congrArg (fun v => v*(t+7)) ke]
        have lim : 12*(2*t+2-m) ≤ K := by
          unfold K
          nlinarith only [ht,congrArg (fun v => v*(t+7)) ke,sq_nonneg ((t:ℤ)-30),show 2*t+2-m ≤ 2*t+2 by omega]
        nlinarith only [cap,Nat.mul_lt_mul_of_pos_left e2 (show 0 < k by omega),
          Nat.mul_le_mul_right (w*(2*t+2-m)) db,Nat.mul_le_mul_left w lim,Nat.mul_le_mul_left K lab,
          z,p,congrArg (fun v => K*v) ke,pos,congrArg (fun v => K*v) (show 7-w+w=7 by omega)]
      rw [tax93,if_neg lab,mul_zero,rateNew,if_pos u]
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
    have b0 : w*(2*t+2-m) ≤ 13*(2*t+2-13) := by
      have g := Nat.mul_le_mul sm (show w ≤ 13 by omega)
      nlinarith only [Nat.mul_le_mul_left w (show 2*t+2-m+w ≤ 2*t+2 by omega),
        Nat.mul_le_mul_right (2*t+2-26) sm,show 2*t+2-26+26=2*t+2 by omega,
        congrArg (fun j => w*j) (show 2*t+2-26+26=2*t+2 by omega),
        show 2*t+2-13+13=2*t+2 by omega,sq_nonneg ((w:ℤ)-13)]
    by_cases lab : h ≤ t
    · have e2 : (t+1)^2 < K := by
        unfold K
        nlinarith only [ht,congrArg (fun v => v*(t+7)) ke]
      have lim : 12*(13*(2*t+2-13)) ≤ 8*K := by
        unfold K
        nlinarith only [ht,congrArg (fun v => v*(t+7)) ke,sq_nonneg ((t:ℤ)-30),show 2*t+2-13+13=2*t+2 by omega]
      nlinarith only [cap,Nat.mul_lt_mul_of_pos_left e2 (show 0 < k by omega),
        Nat.mul_le_mul db b0,lim,Nat.mul_le_mul_left K lab,z,p,congrArg (fun v => K*v) ke]
    rw [rateNew,if_pos u,tax93,if_neg lab,mul_zero]
    change w*((k+2*d)*_)+_+K*_+2*K*_ < _
    have b1 := Nat.mul_le_mul (show k+2*d ≤ k+12 by omega) b0
    have margin : (k+12)*(13*(2*t+2-13)) < K*k := by
      unfold K
      nlinarith only [congrArg (fun v => (k+12)*v) ke,congrArg (fun v => k*k*v) ke,
        Nat.mul_le_mul_left (k*k) kp,Nat.mul_le_mul_left k kp,kp,
        congrArg (fun v => (k+12)*v) (show 2*t+2-13+13=2*t+2 by omega),
        sq_nonneg ((k:ℤ)-26)]
    nlinarith only [margin,b1,p,z,Nat.mul_le_mul_left K u,congrArg (fun v => K*v) ke]
  rw [rateNew,if_neg u,tax93,if_neg (by omega)]
  nlinarith only [p,r,j,z,Nat.mul_le_mul_left K (min_le_left (t+4) h),congrArg (fun v => K*v) ke,pos]


end LKS.Round93



open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round93
open LKS.Round92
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
open LKS.Round89 (invoice)
set_option maxHeartbeats 3800000 in
theorem fund93 (ht : 30 ≤ t) (bk : Blacklist93 t G H B g) (xx : X ⊆ H) :
    (((t-4)*(t+7))*(t-2))*B.card+((t-4)*(t+7))*(∑ u ∈ B, degIn G X u) ≤
      ∑ y ∈ Hᶜ, degIn G B y * tax93 t (degIn G H y) (degIn G (H \ X) y) := by
  let A (u : Fin n) := Hᶜ.filter (mark G H g u)
  let fee (y : Fin n) := tax93 t (degIn G H y) (degIn G (H \ X) y)
  have each (u) (m : u ∈ B) : (((t-4)*(t+7))*(t-2))+((t-4)*(t+7))*degIn G X u ≤ ∑ y ∈ A u, fee y := by
    obtain ⟨sh,sz,l⟩ := bk.labels u m
    have count : (A u).card*((((t-4)*(t+7))*(t-2))+((t-4)*(t+7))*degIn G X u) ≤ (∑ y ∈ A u, (t+5)*fee y) := by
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
      have c : degIn G H y ≤ t := (card_le_card q).trans sz
      unfold fee tax93
      rw [if_pos c,←mul_add,←mul_assoc,mul_comm (t+5) (t-4),mul_assoc,mul_assoc]
      apply Nat.mul_le_mul_left
      nlinarith only [Nat.mul_le_mul_left (t+5) (show t+2+degIn G X u ≤ 2*t+2-degIn G (H \ X) y by omega),
        show degIn G X u ≤ t by omega,congrArg (fun j => (t+7)*j) (show t-2+2=t by omega)]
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
  unfold tax93
  split
  · exact Nat.mul_le_mul_right _ l
  simp

set_option maxHeartbeats 3800000 in
theorem pick93 (ht : 30 ≤ t) (bk : Blacklist93 t G H B g) (xs : X ⊆ H \ B) (wh : W=(H \ B) \ X)
    (hp : 0<H.card) (med : Hᶜ.card ≤ H.card) (bl : invoice t G Hᶜ X W ≤ 5*X.card)
    (cap : (t+3)*X.card ≤ (∑ y ∈ Hᶜ, min (t+4) (degIn G X y)) + ∑ u ∈ X, degIn G (H \ X) u)
    (full : (t+3)*H.card ≤ ∑ y ∈ Hᶜ, min (t+4) (degIn G H y)) :
    ∃ x ∈ W, CheapNew t G H (H \ X) W x := by
  have xx := xs.trans sdiff_subset
  have base := fund93 ht bk xx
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
      (∑ y ∈ Hᶜ, degIn G B y * tax93 t (degIn G H y) (degIn G (H \ X) y)) +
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
    apply bill93 ht _ _ _ _ _ (e y).symm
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


end LKS.Round93


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round93
open LKS.Round92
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
open LKS.Round89 (cost invoice prune rich thick rowSix)
set_option maxHeartbeats 4400000 in
theorem frameDirect93 (sz : 30 ≤ t) (mass : 25 ≤ d) (ka : k=2*(t+5)) (au : A.card=t+5)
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
  obtain ⟨B,g,bk,clear⟩ := blacklist93 t G H
  have hp : 0 < H.card := by omega
  have hm : Hᶜ.card ≤ H.card := by omega
  have base : 5*(H \ B).card < invoice t G Hᶜ (H \ B) ∅ := by
    by_contra! small
    obtain ⟨_,m,_⟩ := pick93 sz bk Subset.rfl (Finset.sdiff_self _).symm hp hm small (cap _ sdiff_subset) full
    exact notMem_empty _ m
  obtain ⟨X,xs,pay,f,g1⟩ := prune (show (H \ B).Nonempty by
    by_contra! z
    rw [z] at base
    simp [invoice,cost,degIn] at base) base.le
  let W := (H \ B) \ X
  obtain ⟨x,xm,cheap⟩ := pick93 sz bk xs.1 rfl hp hm pay (cap _ (xs.1.trans sdiff_subset)) full
  have rows (u) (m : u ∈ W) := rowSix g1 m f
  have ws : W ⊆ H \ X := sdiff_subset_sdiff sdiff_subset Subset.rfl
  obtain ⟨o,om,rep⟩ := owner ht b six (s:=3) (by have := b.bound;have := b.total;omega)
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
  have rx : 4 ≤ (univ.filter fun i => (f.toFun ∘ b.u) i=x).card := by
    apply rep.trans
    apply card_le_card
    intro i m
    exact mem_filter.mpr ⟨mem_univ _,by rw [comp_apply,(mem_filter.mp m).2,fx]⟩
  obtain ⟨_,_,E,R,cl,_⟩ := pinned93 hh b.total b.bound (qx.trans (vs.trans wb)) qc fl cc qr no clear rx
  exact ⟨F,image_subset_iff.mpr fc,E,R,cl⟩

theorem large93 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    {v : Fin (2*a+1)} (vo : v ∉ A) (dv : T.degree v=3)
    (two : ∀ i ∉ A, i ≠ v → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 35 ≤ a) :
    Nonempty (T.Copy G) := by
  by_contra bad
  have le := tight hn med ht ac part many bad
  obtain ⟨r,d,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  have := b.bound
  have := b.total
  have six := (sizes ht rfl ac part vo dv two le).2.2.2
  have bb : Frame T A v (a-5+5) r d := by rw [show a-5+5=a by omega];exact b
  exact bad (frameDirect93 (t:=a-5) (by omega) (by omega) (by omega) (by omega) hn ht rfl med part (by omega) six bb)



end LKS.Round93


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round93
open LKS.Round92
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
open LKS.Round91 (short)
open LKS.Round89 (oneTripleEdge)
theorem range93 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    {v : Fin (2*a+1)} (vo : v ∉ A) (dv : T.degree v=3)
    (two : ∀ i ∉ A, i ≠ v → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 35 ≤ a ∨
      n ≤ 2*a+8 ∨ n+1+((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i v)).card ≤ 3*a) :
    Nonempty (T.Copy G) := by
  rcases size with h|h|h
  · exact large93 G T A hn med ac ht part vo dv two many h
  · exact short G T A hn med ac ht part vo dv two many h
  exact oneTripleEdge G T A hn med ac ht part vo dv two many h

theorem excess93Combined (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 35 ≤ a ∨ n+3 ≤ 3*a ∨ n ≤ 2*a+8 ∨ a ≤ 5 ∨ 28 ≤ a ∧ ¬ DenseBlock a 2 G (high G (2*a))) :
    Nonempty (T.Copy G) := by
  by_cases big : 35 ≤ a
  · rcases dichotomy excess with two|⟨v,vo,dv,two⟩
    · exact LKS.Round87.p248 G T A hn med ac ht part two many
    by_contra bad
    have le := tight hn med ht ac part many bad
    obtain ⟨r,d,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
    exact bad (large93 G T A hn med ac ht part vo dv two many big)
  by_cases h : n ≤ 2*a+8
  · rcases dichotomy excess with two|⟨v,vo,dv,two⟩
    · exact LKS.Round87.p248 G T A hn med ac ht part two many
    exact short G T A hn med ac ht part vo dv two many h
  exact excess90Combined G T A hn med ac ht part excess many (by tauto)

theorem reduced93 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    6 ≤ a ∧ a ≤ 34 ∧ (univ.filter fun i => T.degree i=1).card+3=a ∧
    ∃ z ∉ A, T.degree z=3 ∧ (∀ y ∉ A, y ≠ z → T.degree y ≤ 2) ∧
    ∃ r t, Nonempty (Frame T A z a r t) ∧
    ∃ m, ∃ J : SimpleGraph (Fin m), ∃ _ : DecidableRel J.Adj,
      m ≤ n ∧ Nonempty (J.Copy G) ∧ Reduced75 T J ∧
      a ≤ 34 ∧ 2*a+9 ≤ m ∧ 3*a ≤ m+r ∧
      (28 ≤ a → DenseBlock a 2 J (high J (2*a))) ∧
      (∀ S ⊆ high J (2*a), S.card < (high J (2*a)).card → (shut70 J (high J (2*a)) S).Nonempty →
        2*(high J (2*a)).card-m+(shut70 J (high J (2*a)) S).card+
          (trap70 J (high J (2*a)) S).card+1 ≤ 2*S.card) ∧
      ∀ U : Finset (Fin m), U.Nonempty → U ⊆ (high J (2*a))ᶜ →
        U.card+(2*(high J (2*a)).card-m) < 2*(highNeighbors J (2*a) U).card := by
  obtain ⟨lo,le,_⟩ := excessReduction G T A hn med ac ht part excess many fail
  have top : a ≤ 34 := by
    by_contra! no
    exact fail (excess93Combined G T A hn med ac ht part excess many (.inl no))
  rcases dichotomy excess with two|⟨v,vo,dv,two⟩
  · exact (fail (LKS.Round87.p248 G T A hn med ac ht part two many)).elim
  obtain ⟨r,t,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  obtain ⟨m,J,d,l,c,red⟩ := local75 (T:=T) (G:=G) ⟨hn,med,fail⟩
  obtain ⟨hm,mj,bad⟩ := red.1
  have no := mt (excess93Combined J T A hm mj ac ht part excess many) bad
  have far := mt (range93 J T A hm mj ac ht part vo dv two many) bad
  rw [b.children] at far
  have := b.total
  push Not at no
  refine ⟨lo,top,le,v,vo,dv,two,r,t,⟨b⟩,m,J,d,l,c,red,by omega,by omega,by omega,?_,?_,expand75 red⟩
  · intro h
    by_contra abs
    exact bad (excessSparse J T A hm mj ac ht part excess many (.inr ⟨h,abs⟩))
  exact fun _ s => bound75 red rfl s

end LKS.Round93


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round93
open LKS.Round92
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
variable {j : Fin d → Fin n}
set_option maxHeartbeats 4000000 in
theorem mixedDual (qh : Q ⊆ H) :
    Pack69 G H (Q ∪ F) j ↔ ∀ S ⊆ univ.image j, S.Nonempty →
      ∀ Z ⊆ H \ Q, directOut G H Q S Z → (Z \ F).card < loadOf j S →
        loadOf j S ≤ (exits G H Q S Z \ F).card + (Z \ F).card := by
  rw [pack69]
  constructor
  · intro pack S _ _ Z _ out _
    apply pack
    intro i m y w h
    obtain ⟨adj,o,hw,u,e⟩ := h
    have v := (mem_filter.mp m).2
    have a := mem_sdiff.mpr ⟨hw,fun b => u (mem_union_left _ b)⟩
    rcases e with rfl|⟨l,b⟩
    · exact Or.inr (mem_sdiff.mpr ⟨out _ v _ a adj,fun f => u (mem_union_right _ f)⟩)
    by_cases z : w ∈ Z
    · exact Or.inr (mem_sdiff.mpr ⟨z,fun f => u (mem_union_right _ f)⟩)
    exact Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_compl.mpr l,⟨_,v,adj⟩,w,a,z,b⟩,
      fun g => o (mem_union_right _ g)⟩)
  intro all D C B cov
  by_cases emp : D.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp emp,card_empty];omega
  let S := D.image j
  let Z := (B ∪ (C ∩ H) ∪ F) ∩ (H \ Q)
  have ss : S ⊆ univ.image j := image_mono j (subset_univ _)
  have dl : D.card ≤ loadOf j S := card_le_card fun i m =>
    mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ m⟩
  have free (w) (h : w ∈ H \ Q) (nf : w ∉ F) : w ∉ Q ∪ F := by
    obtain ⟨l,o⟩ := mem_sdiff.mp h
    exact fun m => (mem_union.mp m).elim o nf
  have out : directOut G H Q S Z := by
    intro v vm w wm h
    obtain ⟨i,m,rfl⟩ := mem_image.mp vm
    refine mem_inter.mpr ⟨?_,wm⟩
    by_cases nf : w ∈ F
    · exact mem_union_right _ nf
    apply mem_union_left
    have l := free w wm nf
    have hw := (mem_sdiff.mp wm).1
    rcases cov i m w w ⟨h,l,hw,l,.inl rfl⟩ with c|c
    · exact mem_union_right _ (mem_inter.mpr ⟨c,hw⟩)
    exact mem_union_left _ c
  have ub : (Z \ F).card ≤ B.card + (C ∩ H).card :=
    (card_le_card (show Z \ F ⊆ B ∪ (C ∩ H) from fun _ m =>
      (mem_union.mp (mem_inter.mp (mem_sdiff.mp m).1).1).resolve_right (mem_sdiff.mp m).2)).trans (card_union_le ..)
  have de := card_sdiff_add_card_inter C H
  by_cases lo : (Z \ F).card < loadOf j S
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
    have g := cov i im y w ⟨h,yy,(mem_sdiff.mp wm).1,free w wm (fun f => z (mem_inter.mpr ⟨mem_union_right _ f,wm⟩)),.inr ⟨no,b⟩⟩
    exact mem_sdiff.mpr ⟨g.resolve_right (fun p => z (mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ p),wm⟩)),no⟩
  have := card_le_card sub
  omega

variable {ι : Type} [Fintype ι]
omit [DecidableRel G.Adj] in
theorem mixedJoint (L : ι → Finset (Fin n)) :
    (∃ f : ι → Fin n, Injective f ∧ (∀ i, f i ∈ L i) ∧
      Pack69 G H (Q ∪ univ.image f) j) ↔
    ∃ c w, Injective c ∧ Injective w ∧ (∀ i, Offer57 G H Q (j i) (c i) (w i)) ∧
      ∀ S : Finset ι, S.card ≤ (S.biUnion L \ (univ.image c ∪ univ.image w)).card := by
  constructor
  · rintro ⟨f,fi,fm,c,w,ci,wi,h⟩
    refine ⟨c,w,ci,wi,?_,(avoid ..).mp ⟨f,fi,?_⟩⟩
    · intro i
      obtain ⟨a,b,u,v,z⟩ := h i
      exact ⟨a,fun p => b (mem_union_left _ p),u,fun p => v (mem_union_left _ p),z⟩
    intro i
    refine ⟨fm i,?_⟩
    rintro m
    rcases mem_union.mp m with l|l
    · obtain ⟨k,_,e⟩ := mem_image.mp l
      exact (h k).2.1 (mem_union_right _ (e.symm ▸ mem_image_of_mem f (mem_univ i)))
    obtain ⟨k,_,e⟩ := mem_image.mp l
    exact (h k).2.2.2.1 (mem_union_right _ (e.symm ▸ mem_image_of_mem f (mem_univ i)))
  rintro ⟨c,w,ci,wi,h,hall⟩
  obtain ⟨f,fi,fm⟩ := (avoid ..).mpr hall
  refine ⟨f,fi,fun i => (fm i).1,c,w,ci,wi,?_⟩
  intro i
  obtain ⟨a,b,u,v,z⟩ := h i
  refine ⟨a,?_,u,?_,z⟩
  · intro m
    obtain ⟨k,_,e⟩ := mem_image.mp ((mem_union.mp m).resolve_left b)
    exact (fm k).2 (mem_union_left _ (e.symm ▸ mem_image_of_mem c (mem_univ i)))
  intro m
  obtain ⟨k,_,e⟩ := mem_image.mp ((mem_union.mp m).resolve_left v)
  exact (fm k).2 (mem_union_right _ (e.symm ▸ mem_image_of_mem w (mem_univ i)))
end LKS.Round93


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round93
open LKS.Round92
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
variable {ι : Type} {M : ι → Finset (Fin n)} {I J : Finset ι}
def Free93 (M : ι → Finset (Fin n)) (x : Fin n) :=
  ∀ S : Finset ι, S.card = (S.biUnion M).card → x ∉ S.biUnion M

theorem slackSum (M : ι → Finset (Fin n)) (I J : Finset ι) :
    (I.biUnion M).card + (J.biUnion M).card =
    ((I ∪ J).biUnion M).card + ((I ∩ J).biUnion M).card +
    ((I.biUnion M ∩ J.biUnion M) \ (I ∩ J).biUnion M).card := by
  have sub : (I ∩ J).biUnion M ⊆ I.biUnion M ∩ J.biUnion M :=
    subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
  rw [union_biUnion,card_sdiff_of_subset sub]
  have := card_union_add_card_inter (I.biUnion M) (J.biUnion M)
  have := card_le_card sub
  omega

theorem tightJoin (h : ∀ S : Finset ι, S.card ≤ (S.biUnion M).card)
    (i : I.card=(I.biUnion M).card) (j : J.card=(J.biUnion M).card) :
    (I ∪ J).card = ((I ∪ J).biUnion M).card := by
  have := slackSum M I J
  have := card_union_add_card_inter I J
  have := h (I ∩ J)
  have := h (I ∪ J)
  omega

theorem conflictJoin (h : ∀ S : Finset ι, S.card ≤ (S.biUnion M).card)
    (i : I.card+1=(I.biUnion M).card) (j : J.card+1=(J.biUnion M).card)
    (fr : Free93 M x) (ix : x ∈ I.biUnion M) (jx : x ∈ J.biUnion M) :
    (I ∪ J).card+1 = ((I ∪ J).biUnion M).card := by
  have := slackSum M I J
  have := card_union_add_card_inter I J
  have := h (I ∩ J)
  have := h (I ∪ J)
  have ne : (I ∪ J).card ≠ ((I ∪ J).biUnion M).card :=
    fun e => fr _ e (biUnion_subset_biUnion_of_subset_left M subset_union_left ix)
  by_cases e : (I ∩ J).card = ((I ∩ J).biUnion M).card
  · have := card_pos.mpr (show ((I.biUnion M ∩ J.biUnion M) \ (I ∩ J).biUnion M).Nonempty
      from ⟨x,mem_sdiff.mpr ⟨mem_inter.mpr ⟨ix,jx⟩,fr _ e⟩⟩)
    omega
  omega

theorem pairRemoval (h : ∀ S : Finset ι, S.card ≤ (S.biUnion M).card) :
    (∀ S : Finset ι, S.card ≤ (S.biUnion M \ {x,y}).card) ↔
    Free93 M x ∧ Free93 M y ∧ (x ≠ y → ∀ S : Finset ι, S.card+1=(S.biUnion M).card →
      x ∈ S.biUnion M → y ∉ S.biUnion M) := by
  have ee (D : Finset (Fin n)) : D \ {x,y} = (D.erase x).erase y := by
    ext v
    simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]
    tauto
  simp only [ee]
  constructor
  · intro a
    refine ⟨?_,?_,?_⟩
    · intro S e m
      have := a S
      have := card_le_card (erase_subset y ((S.biUnion M).erase x))
      have := card_pos.mpr (show (S.biUnion M).Nonempty from ⟨_,m⟩)
      have := card_erase_of_mem m
      omega
    · intro S e m
      have := a S
      have := card_le_card (show ((S.biUnion M).erase x).erase y ⊆ (S.biUnion M).erase y by
        intro z hz
        exact mem_erase.mpr ⟨(mem_erase.mp hz).1, (mem_erase.mp (mem_erase.mp hz).2).2⟩)
      have := card_pos.mpr (show (S.biUnion M).Nonempty from ⟨_,m⟩)
      have := card_erase_of_mem m
      omega
    intro ne S e m l
    have := a S
    have p := mem_erase.mpr ⟨Ne.symm ne,l⟩
    have := card_pos.mpr (show ((S.biUnion M).erase x).Nonempty from ⟨_,p⟩)
    have := card_erase_of_mem p
    have := card_erase_of_mem m
    omega
  rintro ⟨f,g,k⟩ S
  have := h S
  by_cases m : x ∈ S.biUnion M
  · have ne : S.card ≠ (S.biUnion M).card := fun e => f S e m
    by_cases l : y ∈ (S.biUnion M).erase x
    · have no : S.card+1 ≠ (S.biUnion M).card := fun e => k (Ne.symm (mem_erase.mp l).1) S e m (mem_erase.mp l).2
      rw [card_erase_of_mem l,card_erase_of_mem m]
      omega
    rw [erase_eq_of_notMem l,card_erase_of_mem m]
    omega
  rw [erase_eq_of_notMem m]
  by_cases l : y ∈ S.biUnion M
  · have ne : S.card ≠ (S.biUnion M).card := fun e => g S e l
    rw [card_erase_of_mem l]
    omega
  rw [erase_eq_of_notMem l]
  assumption
end LKS.Round93


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round93
open LKS.Round92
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
variable {ι : Type} {M : ι → Finset (Fin n)} {I J : Finset ι}
variable [Fintype ι]
set_option maxHeartbeats 1800000 in
theorem reserveSpace (H : Finset (Fin n))
    (h : ∀ S : Finset ι, S.card ≤ (S.biUnion M).card) :
    ∃ D : Finset (Fin n), D.card ≤ Fintype.card ι ∧
      (∀ x ∉ D, Free93 M x) ∧
      ∀ x ∉ H, x ∉ D → ∀ w ∈ H, w ∉ D →
        ∀ S : Finset ι, S.card ≤ (S.biUnion M \ {x,w}).card := by
  let W := Hᶜ.filter (Free93 M)
  let P := (univ : Finset ι).powerset.filter fun S => (S.biUnion M \ W).card ≤ S.card
  have nil : ∅ ∈ P := by simp [P]
  obtain ⟨I,m,mx⟩ := exists_max_image P card ⟨_,nil⟩
  let D := I.biUnion M \ W
  have di : D.card ≤ I.card := (mem_filter.mp m).2
  have add (S : Finset ι) (lim : (S.biUnion M \ (I.biUnion M ∪ W)).card + (I ∩ S).card ≤ S.card) :
      S.biUnion M ⊆ I.biUnion M := by
    have sub : (I ∪ S).biUnion M \ W ⊆ D ∪ (S.biUnion M \ (I.biUnion M ∪ W)) := by
      rw [union_biUnion]
      unfold D
      intro v
      simp only [mem_sdiff,mem_union]
      tauto
    have e := (card_le_card sub).trans (card_union_le ..)
    have := card_union_add_card_inter I S
    have a := mx (I ∪ S) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),by omega⟩)
    have eq := eq_of_subset_of_card_le (show I ⊆ I ∪ S from subset_union_left) a
    exact biUnion_subset_biUnion_of_subset_left _ (by rw [eq];exact subset_union_right)
  have diff (S : Finset ι) : (S.biUnion M \ (I.biUnion M ∪ W)).card +
      (S.biUnion M ∩ (I.biUnion M ∪ W)).card = (S.biUnion M).card := card_sdiff_add_card_inter .. 
  have sub (S : Finset ι) : (I ∩ S).biUnion M ⊆ S.biUnion M ∩ (I.biUnion M ∪ W) :=
    subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
      ((biUnion_subset_biUnion_of_subset_left _ inter_subset_left).trans subset_union_left)
  have free (x) (o : x ∉ D) : Free93 M x := by
    intro S e p
    have l := (h (I ∩ S)).trans (card_le_card (sub S))
    have := diff S
    exact o (mem_sdiff.mpr ⟨add S (by omega) p,fun q => (mem_filter.mp q).2 S e p⟩)
  refine ⟨D,di.trans (card_le_univ _),free,?_⟩
  intro x lo xo w wh wo
  refine (pairRemoval h).mpr ⟨free _ xo,free _ wo,?_⟩
  intro _ S e p q
  have b := sub S
  have := diff S
  have l := h (I ∩ S)
  have ub := card_le_card b
  have big : (I ∩ S).card < (S.biUnion M ∩ (I.biUnion M ∪ W)).card := by
    by_contra! small
    have eq := eq_of_subset_of_card_le b (small.trans l)
    apply free x xo (I ∩ S) (by omega)
    rw [eq]
    exact mem_inter.mpr ⟨p,mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr lo,free _ xo⟩)⟩
  exact wo (mem_sdiff.mpr ⟨add S (by omega) q,fun z => mem_compl.mp (mem_filter.mp z).1 wh⟩)
end LKS.Round93


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round93
open LKS.Round92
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
variable {ι : Type} {M : ι → Finset (Fin n)} {I J : Finset ι}
variable [Fintype ι]
set_option maxHeartbeats 1600000 in
theorem blockedRegion (h : ∀ S : Finset ι, S.card ≤ (S.biUnion M).card)
    (xs : X ⊆ Q ∩ H)
    (block : ∀ x ∈ X, ∀ y w, Offer57 G H Q x y w →
      (∀ S : Finset ι, S.card ≤ (S.biUnion M \ {y,w}).card) → False) :
    ∃ R E : Finset (Fin n), R ⊆ H ∧ E ⊆ Hᶜ ∧ Q ∩ H ⊆ R ∧ R.card+E.card ≤ Q.card + Fintype.card ι ∧
      X ⊆ shut70 G H R ∧ ∀ x ∈ X, low G H x ⊆ E ∪ trap70 G H R := by
  obtain ⟨D,sz,fr,pair⟩ := reserveSpace H h
  let R := (Q ∪ D) ∩ H
  have bd := card_sdiff_add_card_inter (Q ∪ D) H
  have := card_union_le Q D
  refine ⟨R,(Q ∪ D) \ H,inter_subset_right,fun _ m => mem_compl.mpr (mem_sdiff.mp m).2,
    inter_subset_inter subset_union_left (Subset.refl _),by unfold R;omega,?_,?_⟩
  · intro x m
    obtain ⟨q,l⟩ := mem_inter.mp (xs m)
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_union_left _ q,l⟩,?_⟩
    intro w a
    obtain ⟨b,c⟩ := mem_inter.mp a
    refine mem_inter.mpr ⟨?_,c⟩
    by_contra no
    obtain ⟨u,v⟩ := not_or.mp (mt mem_union.mpr no)
    apply block x m w w ⟨(G.mem_neighborFinset _ _).mp b,u,c,u,.inl rfl⟩
    exact (pairRemoval h).mpr ⟨fr _ v,fr _ v,fun e => (e rfl).elim⟩
  intro x m y a
  obtain ⟨b,c⟩ := mem_inter.mp a
  by_cases p : y ∈ Q ∪ D
  · exact mem_union_left _ (mem_sdiff.mpr ⟨p,mem_compl.mp c⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨c,?_⟩)
  intro w z
  obtain ⟨l,r⟩ := mem_inter.mp z
  refine mem_inter.mpr ⟨?_,r⟩
  by_contra no
  obtain ⟨u,v⟩ := not_or.mp (mt mem_union.mpr no)
  obtain ⟨i,j⟩ := not_or.mp (mt mem_union.mpr p)
  exact block x m y w ⟨(G.mem_neighborFinset _ _).mp b,i,r,u,
    .inr ⟨mem_compl.mp c,(G.mem_neighborFinset _ _).mp l⟩⟩ (pair _ (mem_compl.mp c) j _ r v)
end LKS.Round93


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round93
open LKS.Round92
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
set_option maxHeartbeats 2400000 in
theorem realizeMixed (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ka : k=2*a) (eq : H ⊆ high G (2*a)) (b : Frame T A z a r d)
    (φ : Fin (k+1) → Fin n) (inj : Set.InjOn φ b.J) (hi : ∀ i ∈ b.J, φ i ∈ H)
    (M : b.C → Finset (Fin n))
    (ok : ∀ c y, y ∈ M c → y ∉ b.J.image φ ∧ ∀ i ∈ b.J, T.Adj i c → G.Adj (φ i) y)
    (jointly : ∃ u w, Injective u ∧ Injective w ∧
      (∀ i, Offer57 G H (b.J.image φ) (φ (b.u i)) (u i) (w i)) ∧
      ∀ S : Finset b.C, S.card ≤ (S.biUnion M \ (univ.image u ∪ univ.image w)).card) :
    Nonempty (T.Copy G) := by
  have sep (i) (m : i ∈ b.C) : i ∉ b.J := fun h => mem_compl.mp (b.csub m) (b.jsub h)
  have dis : Disjoint b.J b.C := disjoint_left.mpr fun _ l m => sep _ m l
  let K : SimpleGraph (Fin (k+1)) := ⊤
  have full (S : Finset (Fin (k+1))) (i) (o : i ∉ S) : S.card ≤ degIn K S i := by
    apply card_le_card
    intro j m
    exact mem_inter.mpr ⟨(K.mem_neighborFinset _ _).mpr (show i ≠ j from fun e => o (e ▸ m)),m⟩
  obtain ⟨p,par,up,_⟩ := grow (G:=K) (i:=z) (x:=z) ht part b dis
    (fun i m => full _ i (disjoint_left.mp dis m)) (fun i m => full _ i (sep i m)) (.inr ⟨b.special,b.special⟩)
  obtain ⟨f,fi,fm,pack⟩ := (mixedJoint (j:=φ ∘ b.u) (Q:=b.J.image φ) (G:=G) (H:=H) M).mpr jointly
  let g (i) := if l : i ∈ b.C then f ⟨i,l⟩ else φ i
  have gj (i) (m : i ∈ b.J) : g i = φ i := dif_neg (disjoint_left.mp dis m)
  have gc (i) (m : i ∈ b.C) : g i = f ⟨i,m⟩ := dif_pos m
  have diff (i j) (l : i ∈ b.J) (m : j ∈ b.C) : g i ≠ g j := by
    rw [gj i l,gc j m]
    exact fun e => (ok _ _ (fm ⟨j,m⟩)).1 (e ▸ mem_image_of_mem _ l)
  have edge (i j) (l : i ∈ b.J) (m : j ∈ b.C) (e : T.Adj i j) : G.Adj (g i) (g j) := by
    rw [gj i l,gc j m]
    exact (ok _ _ (fm ⟨j,m⟩)).2 i l e
  let F : PartEmb T G (b.J ∪ b.C) := {
    toFun := g
    injOn := by
      intro i l j m e
      rcases mem_union.mp l with l|l <;> rcases mem_union.mp m with m|m
      · exact inj l m ((gj i l).symm.trans (e.trans (gj j m)))
      · exact (diff _ _ l m e).elim
      · exact (diff _ _ m l e.symm).elim
      exact congrArg Subtype.val (fi ((gc i l).symm.trans (e.trans (gc j m))))
    mapAdj := by
      intro i l j m e
      rcases mem_union.mp l with l|l <;> rcases mem_union.mp m with m|m
      · exact ((part i j e).mp (b.jsub l) (b.jsub m)).elim
      · exact edge i j l m e
      · exact (edge j i m l e.symm).symm
      exact (mem_compl.mp (b.csub l) ((part i j e).mpr (mem_compl.mp (b.csub m)))).elim }
  refine graft ka eq b p par up F (fun i l => (gj i l).symm ▸ hi i l : ∀ i ∈ b.J, g i ∈ H) ?_
  have im : b.C.image g = univ.image f := by
    ext v
    constructor
    · intro m
      obtain ⟨i,l,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨⟨i,l⟩,mem_univ _,(gc _ l).symm⟩
    intro m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨i.val,i.property,gc _ i.property⟩
  have jm : b.J.image g = b.J.image φ := image_congr gj
  have co : g ∘ b.u = φ ∘ b.u := funext fun i => gj _ (b.root i)
  change Pack69 G H ((b.J ∪ b.C).image g) (g ∘ b.u)
  rw [image_union,im,jm,co]
  exact pack
end LKS.Round93

