import Frontier88
/- Loebl–Komlós–Sós, partial result. Rafael Jerônimo de Lima e Silva (@rafajero)
with Codex. Requires Frontier88, P248 and their research dependencies. Lean 4.33.1.
Generalizes the five-anchor counting method and the six-anchor decomposition.
Earlier minimum-host deletion due to @PhantasticUniverse.
See LKS.Round89.oneTripleLarge, excess89Combined and reduced89.
The trivalent case for arbitrary host orders and all small parameters remains open. -/

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
def cost (t d e : ℕ) := min (t+4) d - (7-e)
noncomputable def thick (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L W : Finset (Fin n)) :=
  L.filter (fun y => 8 ≤ degIn G W y)
noncomputable def rich (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L W : Finset (Fin n)) (x : Fin n) :=
  G.neighborFinset x ∩ thick G L W

def invoice (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L X W : Finset (Fin n)) :=
  ∑ y ∈ L, cost t (degIn G X y) (degIn G W y)

set_option maxHeartbeats 2600000 in
theorem chain (s : F ⊆ W) (d : Disjoint X W) :
    invoice t G L (X ∪ F) (W \ F) ≤ invoice t G L X W + invoice t G L F (W \ F) := by
  unfold invoice
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [degIn_union_of_disjoint G (d.mono_right s)]
  have := degIn_sdiff_add G s y
  unfold cost
  omega

set_option maxHeartbeats 2600000 in
theorem prune (ne : H.Nonempty)
    (ok : 5*H.card ≤ invoice t G L H ∅) :
    ∃ X ⊂ H, invoice t G L X (H \ X) ≤ 5*X.card ∧
    5*(H \ X).card ≤ invoice t G L (H \ X) ∅ ∧
    ∀ A ⊂ H \ X, A.Nonempty → 5*A.card < invoice t G L A ((H \ X) \ A) := by
  let P := H.powerset.filter fun X => X ⊂ H ∧ invoice t G L X (H \ X) ≤ 5*X.card
  have nil : (∅ : Finset (Fin n)) ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_ssubset.mpr ne,?_⟩
    simp [invoice,cost,degIn]
  obtain ⟨X,h,mx⟩ := exists_max_image P card ⟨_,nil⟩
  obtain ⟨_,sub,b⟩ := mem_filter.mp h
  have add (A : Finset (Fin n)) (asub : A ⊆ H \ X) :
      invoice t G L (X ∪ A) (H \ (X ∪ A)) ≤ 5*X.card + invoice t G L A ((H \ X) \ A) := by
    rw [show H \ (X ∪ A)=(H \ X) \ A by ext; simp; tauto]
    exact (chain asub sdiff_disjoint.symm).trans (Nat.add_le_add_right b _)
  refine ⟨X,sub,b,?_,?_⟩
  · have e := add _ Subset.rfl
    rw [union_comm,sdiff_union_of_subset sub.1,sdiff_self,sdiff_self] at e
    change invoice t G L H ∅ ≤ 5*X.card + invoice t G L (H \ X) ∅ at e
    have := card_sdiff_add_card_eq_card sub.1
    omega
  intro A s live
  have dis : Disjoint X A := sdiff_disjoint.symm.mono_right s.1
  have u : X ∪ A ⊂ H := by
    refine ⟨union_subset sub.1 (s.1.trans sdiff_subset),fun hyp => s.2 ?_⟩
    intro i hi
    exact (mem_union.mp (hyp (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  by_contra! bad
  have c := add A s.1
  have h := mx (X ∪ A) (mem_filter.mpr ⟨mem_powerset.mpr u.1,u,by
    rw [card_union_of_disjoint dis];omega⟩)
  rw [card_union_of_disjoint dis] at h
  have := card_pos.mpr live
  omega


set_option maxHeartbeats 2600000 in
theorem rowSix (pay : ∀ A ⊂ W, A.Nonempty → 5*A.card < invoice t G L A (W \ A))
    (m : x ∈ W) (ne : 5*W.card ≤ invoice t G L W ∅) : 6 ≤ (rich G L W x).card := by
  have sub := singleton_subset_iff.mpr m
  have p : ({x} : Finset _) ⊂ W := by
    refine ⟨sub,fun h => ?_⟩
    have e := Subset.antisymm h sub
    rw [e,card_singleton] at ne
    have z : invoice t G L {x} ∅ = 0 := by
      apply sum_eq_zero
      intro y _
      have l : degIn G {x} y ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
      unfold cost
      rw [show degIn G ∅ y=0 by simp [degIn]]
      omega
    omega
  have b := pay _ p (singleton_nonempty _)
  have e : invoice t G L {x} (W \ {x}) ≤ (rich G L W x).card := by
    unfold invoice rich
    rw [show G.neighborFinset x ∩ thick G L W =
      L.filter fun y => G.Adj y x ∧ 8 ≤ degIn G W y by
        ext; simp [thick,G.adj_comm];tauto,card_filter]
    apply sum_le_sum
    intro y _
    have t := degIn_sdiff_add G sub y
    have u : degIn G {x} y = if G.Adj y x then 1 else 0 := by
      rw [degIn_eq_filter, filter_singleton];split <;> simp
    unfold cost
    by_cases e : G.Adj y x
    · rw [if_pos e] at u
      simp only [e,true_and]; split <;> omega
    · rw [if_neg e] at u
      omega
  rw [card_singleton] at b
  omega


end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
  labels : ∀ u ∈ B, u ∈ shut70 G H (g u) ∧ (g u).card ≤ t-4 ∧
    t+7 ≤ (Hᶜ.filter (mark G H g u)).card
set_option maxHeartbeats 3800000 in
theorem blacklist (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    ∃ B g, Blacklist t G H B g ∧
      ∀ R ⊆ H, R.card ≤ t-4 → 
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
end LKS.Round89


namespace LKS.Round89
def loss (t h w : ℕ) := if w < 38 then 6 else min 6 (t+4-h)
def levy (t h m w : ℕ) := (2*loss t h w*(2*t+2-m)+(t-24))/(t+1)
def rate (t h m w : ℕ) :=
  if h ≤ t+4 then 2*t+2-m + levy t h m w else 0
def tax (t h m : ℕ) := if h ≤ t-4 then 2*t+2-m else 0

set_option maxHeartbeats 4200000 in
theorem ticket {t : ℕ} (ht : 68 ≤ t) (w b i : ℕ) :
    let m := w+b
    let h := m+i
    w*rate t h m w+b*tax t h m+(t+7)*min (t+4) i+2*(t+7)*min (t+4) h <
      (t+7)*(t-2)+2*(t+7)*(t+3)+(t+7)*cost t i w := by
  intro m h
  have le : m ≤ h := by unfold h;omega
  have wm : w ≤ m := by unfold m;omega
  have z : min (t+4) i ≤ cost t i w + (7-w) := by unfold cost;omega
  have l := Nat.mul_le_mul_left (t+7) z
  have sub := Nat.sub_add_cancel (show 2 ≤ t by omega)
  have p := congrArg (fun v => (t+7)*v) sub
  by_cases u : h ≤ t+4
  · have e : 2*t+2-m+m=2*t+2 := by omega
    have sq : m*(2*t+2-m) ≤ (t+1)^2 := by
      nlinarith [congrArg (fun v => m*v) e,sq_nonneg ((m:ℤ)-(t:ℤ)-1)]
    have base : w*(2*t+2-m)+b*tax t h m ≤ (t+1)^2 := by
      have v : tax t h m ≤ 2*t+2-m := by unfold tax;split <;> omega
      apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left b v) _)
      rw [←add_mul];exact sq
    let d := loss t h w
    have db : d ≤ 6 := by unfold d loss;split <;> omega
    have vb : levy t h m w ≤ 24 := by
      unfold levy
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      have a := Nat.mul_le_mul (show 2*d ≤ 12 by omega) (show 2*t+2-m ≤ 2*t+2 by omega)
      unfold d at a
      omega
    have alt : w*levy t h m w ≤ 2*d*(t+1)+w := by
      have v : levy t h m w*(t+1) ≤ 2*d*(2*t+2-m)+(t-24) := Nat.div_mul_le_self _ _
      have j := (Nat.mul_le_mul_right (2*t+2-m) wm).trans sq
      apply Nat.le_of_mul_le_mul_right _ (show 0<t+1 by omega)
      nlinarith only [Nat.mul_le_mul_left w v,Nat.mul_le_mul_left (2*d) j,
        Nat.mul_le_mul_left w (show t-24 ≤ t+1 by omega)]
    rw [rate,if_pos u,min_eq_right u,mul_add]
    by_cases sm : w < 38
    · have j := Nat.mul_le_mul_left (t+7) (show 7-w ≤ 7 by omega)
      by_cases b0 : h ≤ t-4
      · by_cases k : w < 7
        · nlinarith only [ht,p,l,j,base,Nat.mul_le_mul_left (t+7) (show h+4 ≤ t by omega),k,
            Nat.mul_le_mul_left w vb]
        rw [show 7-w=0 by omega] at l
        nlinarith only [ht,p,l,base,Nat.mul_le_mul_left (t+7) (show h+4 ≤ t by omega),sm,alt,
          Nat.mul_le_mul_right (t+1) db]
      rw [tax,if_neg b0,mul_zero]
      by_cases k : w < 7
      · nlinarith only [ht,p,l,j,Nat.mul_le_mul (show w ≤ 7 by omega) (show 2*t+2-m ≤ 2*t+2 by omega),
          Nat.mul_le_mul_left (t+7) u,Nat.mul_le_mul_left t ht,k,Nat.mul_le_mul_left w vb]
      rw [show 7-w=0 by omega] at l
      have mw := Nat.mul_le_mul_left w wm
      have sqw : w*(2*t+2-m)+w*24 ≤ 37*(2*t+2-37)+37*24 := by
        have v := mul_nonneg (show (0:ℤ) ≤ 37-w by omega) (show (0:ℤ) ≤ 2*t+26-w-37 by omega)
        nlinarith only [v,mw,congrArg (fun u => w*u) e,show 2*t+2-37+37=2*t+2 by omega]
      nlinarith only [ht,p,l,Nat.mul_le_mul_left (t+7) u,Nat.mul_le_mul_left t ht,
        Nat.mul_le_mul_left w vb,sqw,show 2*t+2-37+37=2*t+2 by omega]
    rw [show 7-w=0 by omega] at l
    by_cases z0 : d=0
    · have v0 : levy t h m w=0 := by
        unfold levy
        unfold d at z0
        rw [z0]
        exact Nat.div_eq_of_lt (by omega)
      rw [v0,mul_zero,add_zero]
      nlinarith only [base,ht,l,p,Nat.mul_le_mul_left (t+7) u]
    have v : levy t h m w*(t+1) ≤ 2*d*(2*t+2-m)+(t-24) := Nat.div_mul_le_self _ _
    have j := (Nat.mul_le_mul_right (2*t+2-m) wm).trans sq
    have dh : d+h ≤ t+4 := by unfold d loss;rw [if_neg sm];omega
    have price : w*levy t h m w ≤ 2*d*(t+1)+(t-21) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<t+1 by omega)
      nlinarith only [Nat.mul_le_mul_left w v,Nat.mul_le_mul_left (2*d) j,
        Nat.mul_le_mul_right (t-24) (wm.trans (le.trans u)),congrArg (fun a => a*t) (show t-24+24=t by omega),congrArg (fun a => a*t) (show t-21+21=t by omega),show t-24+24=t by omega,show t-21+21=t by omega,ht]
    nlinarith only [price,base,ht,l,p,Nat.mul_le_mul_left (t+7) dh,show 1 ≤ d by omega,show t-21+21=t by omega]
  rw [rate,if_neg u,tax,if_neg (by omega)]
  nlinarith only [ht,p,l,Nat.mul_le_mul_left (t+7) (show 7-w ≤ 7 by omega),
    Nat.mul_le_mul_left (t+7) (min_le_left (t+4) h),Nat.mul_le_mul_left t ht]
end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
    ((t+7)*(t-2))+(t+7)*degIn G (H \ U) x

set_option maxHeartbeats 3800000 in
theorem fund (ht : 68 ≤ t) (bk : Blacklist t G H B g) (xx : X ⊆ H) :
    ((t+7)*(t-2))*B.card+(t+7)*(∑ u ∈ B, degIn G X u) ≤
      ∑ y ∈ Hᶜ, degIn G B y * tax t (degIn G H y) (degIn G (H \ X) y) := by
  let A (u : Fin n) := Hᶜ.filter (mark G H g u)
  let fee (y : Fin n) := tax t (degIn G H y) (degIn G (H \ X) y)
  have each (u) (m : u ∈ B) : ((t+7)*(t-2))+(t+7)*degIn G X u ≤ ∑ y ∈ A u, fee y := by
    obtain ⟨sh,sz,l⟩ := bk.labels u m
    have count : (A u).card*(((t+7)*(t-2))+(t+7)*degIn G X u) ≤ (∑ y ∈ A u, (t+7)*fee y) := by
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
      have c : degIn G H y ≤ t-4 := (card_le_card q).trans sz
      unfold fee tax
      rw [if_pos c,←mul_add]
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
theorem pick (ht : 68 ≤ t) (bk : Blacklist t G H B g) (xs : X ⊆ H \ B) (wh : W=(H \ B) \ X)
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
      (t+7)*(∑ y ∈ Hᶜ, min (t+4) (degIn G X y)) + (2*(t+7))*(∑ y ∈ Hᶜ, min (t+4) (degIn G H y)) <
      (((t+7)*(t-2))+(2*(t+7))*(t+3))*Hᶜ.card+(t+7)*invoice t G Hᶜ X W := by
    unfold invoice
    rw [show (((t+7)*(t-2))+(2*(t+7))*(t+3))*Hᶜ.card=∑ _ ∈ Hᶜ,(((t+7)*(t-2))+(2*(t+7))*(t+3):ℕ) by simp [mul_comm],
      mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    have ne : Hᶜ.Nonempty := by
      by_contra! nil
      rw [nil,sum_empty] at full
      exact (Nat.not_le_of_gt (by positivity)) full
    apply sum_lt_sum_of_nonempty ne
    intro y _
    have z := ticket ht (degIn G W y) (degIn G B y) (degIn G X y)
    dsimp only at z
    rwa [e,degIn_sdiff_add G xx] at z
  by_contra! no
  have score : ((t+7)*(t-2))*W.card+(t+7)*(∑ u ∈ W, degIn G X u) ≤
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
  have g := Nat.mul_le_mul_left (((t+7)*(t-2))+(2*(t+7))*(t+3)) med
  have h0 := Nat.sub_add_cancel (show 2 ≤ t by omega)
  nlinarith only [g,colsum,base,score,Nat.mul_le_mul_left (t+7) bl,
    Nat.mul_le_mul_left (t+7) cap,Nat.mul_le_mul_left (2*(t+7)) full,
    congrArg (fun v => (t+7)*(t-2)*v) q,
    congrArg (fun v => (t+7)*X.card*v) h0]
end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
  ∀ R ⊆ H, R.card ≤ t-4 → ∀ u ∈ shut70 G H R \ B,
    t+7 ≤ (low G H u ∩ trap70 G H R).card → False

structure Cell (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H F E R : Finset (Fin n)) (x : Fin n) : Prop where
  rh : R ⊆ H
  rc : R.card+E.card ≤ t+4
  sh : x ∈ shut70 G H R
  near : low G H x ⊆ (F ∪ E) ∪ trap70 G H R
  deg : 2*(t+5)+1 ≤ R.card+(low G H x).card
  fc : F.card ≤ 6

theorem owner (sz : 68 ≤ t) (b : Frame T A z (t+5) r d) :
    ∃ o ∈ b.J, 9 ≤ (univ.filter fun i => b.u i=o).card := by
  by_contra! small
  have l := sum_le_sum (s:=b.J) (f:=fun y => (univ.filter fun i => b.u i=y).card)
    (g:=fun _ => 8) (fun y ym => Nat.le_of_lt_succ (small y ym))
  have sub : (univ : Finset (Fin d)) ⊆ b.J.biUnion (fun y => univ.filter fun i => b.u i=y) :=
    fun i h => mem_biUnion.mpr ⟨b.u i,b.root i,mem_filter.mpr ⟨h,rfl⟩⟩
  have bad := (card_le_card sub).trans (card_biUnion_le.trans l)
  simp [b.jc] at bad
  have := b.total
  have := b.bound
  omega

set_option maxHeartbeats 3200000 in
theorem pinned (eq : H ⊆ high G (2*(t+5))) (sz : d+6+r=t+5) (hr : r ≤ 2)
    (qh : Q ⊆ H \ B) (qc : Q.card=6+r) (fl : F ⊆ Hᶜ) (fc : F.card=4+r)
    {j : Fin d → Fin n} (qr : ∀ i, j i ∈ Q)
    (no : ¬ Pack69 G H (Q ∪ F) j) (clear : Clear t G H B)
    (rep : 9 ≤ (univ.filter fun i => j i=x).card) :
    ∃ D : Finset (Fin d), x ∈ D.image j ∧ ∃ E R, Cell t G H F E R x ∧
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
  have xi : x ∈ D.image j := by
    by_contra nx
    have sub : (univ.filter fun i => j i=x) ⊆ univ \ D := by
      intro i m
      exact mem_sdiff.mpr ⟨mem_univ _,fun w => nx (mem_image.mpr ⟨i,w,(mem_filter.mp m).2⟩)⟩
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
  exact ⟨D,xi,C \ F,R,⟨box.subHigh,by omega,box.shut xi,box.near _ xi,deg _ xi,by omega⟩,
    by omega,subset_union_left,box.shut,fun v m => box.near v m⟩

end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
  degIn G H y < t-1 ∨ degIn G W y < 38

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
theorem balance (ht : 68 ≤ t) (uh : U ⊆ H) (ch : Cheap t G H U W x)
    (cl : Cell t G H F E R x) :
    E.card ≤ t+4-R.card ∧ t-1 ≤ R.card ∧ ¬F ⊆ trap70 G H R ∧ 182 ≤ stock t G H W R x := by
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
  let fee (y) := (2*loss t (degIn G H y) (degIn G W y)*p+(t-24))/(t+1)
  have sum : S.card*(p+q) + (∑ y ∈ S, fee y) < (t+7)*p := by
    have point (y) (m : y ∈ S) :
        p+q+fee y ≤ rate t (degIn G H y) (degIn G U y) (degIn G W y) := by
      have z := (mem_filter.mp (mem_inter.mp m).2).2
      have yh : degIn G H y ≤ R.card := card_le_card z
      have r : zone62 G U y ⊆ R := (inter_subset_inter (Subset.refl _) uh).trans z
      have ds : Disjoint (zone62 G (H \ U) x) (zone62 G U y) :=
        sdiff_disjoint.mono inter_subset_right inter_subset_right
      have vx := card_le_card (union_subset ex r)
      rw [card_union_of_disjoint ds] at vx
      change e + degIn G U y ≤ R.card at vx
      rw [rate,if_pos (show degIn G H y ≤ t+4 by omega)]
      have lev : fee y ≤ levy t (degIn G H y) (degIn G U y) (degIn G W y) := by
        apply Nat.div_le_div_right
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by unfold p;omega)) _
      unfold p q
      omega
    have b := sum_le_sum point
    rw [sum_add_distrib,sum_const,smul_eq_mul] at b
    unfold Cheap at ch
    rw [←mul_add] at ch
    exact lt_of_le_of_lt (b.trans (sum_le_sum_of_subset inter_subset_left)) ch
  have pp : 0<p := by unfold p;omega

  have ub : S.card<t+7 := by
    by_contra! g
    exact (not_le_of_gt sum) ((Nat.mul_le_mul g (Nat.le_add_right p q)).trans (Nat.le_add_right ..))
  have aux : (∑ y ∈ S, fee y) < 6*p := by
    nlinarith only [sum,Nat.mul_le_mul_right (p+q) lo,Nat.zero_le ((t+1)*q)]
  have good : 182 ≤ stock t G H W R x := by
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
    have val (y) (_ : y ∈ S) :
        12*p ≤ credit t G H W y*(2*p) + fee y*(t+1)+24 := by
      let d := loss t (degIn G H y) (degIn G W y)
      have ds : 6-d+d=6 := by unfold d loss;split <;> omega
      have a := Nat.mod_add_div (2*d*p+(t-24)) (t+1)
      have b := Nat.mod_lt (2*d*p+(t-24)) (show 0<t+1 by omega)
      change _ ≤ (6-d)*(2*p)+((2*d*p+(t-24))/(t+1))*(t+1)+24
      nlinarith only [a,b,congrArg (fun v => v*p) ds,show t-24+24=t by omega]
    have sum' := sum_le_sum val
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,sum_const,smul_eq_mul,←eq] at sum'
    by_contra! no
    have p0 : t-2 ≤ p := by unfold p;omega
    nlinarith only [sum',Nat.mul_le_mul_right p lo,Nat.mul_lt_mul_of_pos_right aux (show 0<t+1 by omega),
      Nat.mul_le_mul_right p (show stock t G H W R x ≤ 181 by omega),ub,ht,show t ≤ p+2 by omega,show 66 ≤ p by omega,Nat.mul_le_mul_left p ht,
      mul_nonneg (show (0:ℤ) ≤ (t:ℤ)-68 by omega) (show (0:ℤ) ≤ (p:ℤ)-66 by omega)]
  have bound := ceiling (x:=x) (W:=W) (G:=G) (H:=H) (show R.card ≤ t+4 by omega)
  have hr : t-1 ≤ R.card := by
    by_contra! no
    rw [show 6-(t+4-R.card)=0 by omega,mul_zero] at bound
    omega
  refine ⟨by omega,by omega,?_,good⟩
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
end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
  if q=0 then 182 else if q=1 then 140 else if q=2 then 100 else if q=3 then 64 else if q=4 then 34 else 12

theorem group (wh : W ⊆ H) (xm : x ∈ W) (rc : R.card ≤ t+4)
    (fs : F ⊆ pool t G H W R x) (fp : F.Nonempty) (fc : F.card ≤ 6) :
    ∃ X ⊆ W, x ∈ X ∧ 8 ≤ X.card ∧ ∀ y ∈ F, ∀ u ∈ X, G.Adj y u := by
  let D := fun y => R \ zone62 G H y
  let M := F.biUnion D
  have each (y) (m : y ∈ F) : (D y).card ≤ 5 := by
    obtain ⟨l,g⟩ := mem_filter.mp (fs m)
    have b := card_sdiff_add_card_eq_card (mem_filter.mp (mem_inter.mp l).2).2
    change (D y).card + degIn G H y = R.card at b
    unfold poor at g
    omega
  have mc : M.card ≤ 30 := by
    have e := card_biUnion_le.trans (sum_le_sum each)
    rw [sum_const,smul_eq_mul] at e
    unfold M
    omega
  have ax (y) (m : y ∈ F) : x ∈ zone62 G H y :=
    zone69.mpr ⟨(zone69.mp (mem_inter.mp (mem_filter.mp (fs m)).1).1).1.symm,wh xm⟩
  obtain ⟨y,m⟩ := fp
  obtain ⟨l,g⟩ := mem_filter.mp (fs m)
  have z := (mem_filter.mp (mem_inter.mp l).2).2
  have a : zone62 G W y ⊆ R ∩ W :=
    subset_inter ((inter_subset_inter (Subset.refl _) wh).trans z) inter_subset_right
  have wc : degIn G W y ≤ (R ∩ W).card := card_le_card a
  refine ⟨(R ∩ W) \ M,sdiff_subset.trans inter_subset_right,
    mem_sdiff.mpr ⟨mem_inter.mpr ⟨z (ax y m),xm⟩,?_⟩,?_,?_⟩
  · intro v
    obtain ⟨i,h,u⟩ := mem_biUnion.mp v
    exact (mem_sdiff.mp u).2 (ax i h)
  · have b := le_card_sdiff M (R ∩ W)
    unfold poor at g
    omega
  intro i h u um
  obtain ⟨v,o⟩ := mem_sdiff.mp um
  by_contra no
  exact o (mem_biUnion.mpr ⟨i,h,mem_sdiff.mpr ⟨(mem_inter.mp v).1,fun ad => no (zone69.mp ad).1⟩⟩)

set_option maxHeartbeats 6400000 in
theorem rotate (ht : 68 ≤ t) (wh : W ⊆ H) (uh : U ⊆ H) (xm : x ∈ W)
    (cheap : Cheap t G H U W x) (rows : ∀ u ∈ W, 6 ≤ (rich G Hᶜ W u).card)
    (cut : ∀ X ⊆ W, x ∈ X → ∀ Y ⊆ Hᶜ, (∀ u ∈ X, 6 ≤ degIn G Y u) →
      (∀ y ∈ Y, 8 ≤ degIn G X y) → ∃ F ⊆ Y, ∃ E R, Cell t G H F E R x) : False := by
  let P := H.powerset.filter fun R => R.card ≤ t+4 ∧
    needed (t+4-R.card) ≤ stock t G H W R x
  have ne : P.Nonempty := by
    obtain ⟨F,_,E,R,cl⟩ := cut W Subset.rfl xm (thick G Hᶜ W) (filter_subset ..) rows
      (fun _ m => (mem_filter.mp m).2)
    have b := (balance ht uh cheap cl).2.2.2
    have := cl.rc
    have bn : needed (t+4-R.card) ≤ 182 := by unfold needed;split_ifs <;> omega
    exact ⟨R,mem_filter.mpr ⟨mem_powerset.mpr cl.rh,by omega,by omega⟩⟩
  obtain ⟨R,rm,mini⟩ := exists_min_image P card ne
  obtain ⟨rh,rc,many⟩ := mem_filter.mp rm
  have floor : 12 ≤ needed (t+4-R.card) := by unfold needed;split_ifs <;> omega
  let S := pool t G H W R x
  have maxC : stock t G H W R x ≤ S.card * (6-(t+4-R.card)) := ceiling rc
  have cs : 6 ≤ S.card := by
    by_contra! no
    have l := Nat.mul_le_mul_right (6-(t+4-R.card)) (show S.card ≤ 5 by omega)
    unfold needed at many
    split_ifs at many <;> omega
  obtain ⟨Y,ys,yc⟩ := exists_subset_card_eq cs
  obtain ⟨X,xs,xm',xc,adj⟩ := group wh xm rc ys (card_pos.mp (by omega)) yc.le
  have yt : Y ⊆ trap70 G H R := ys.trans ((filter_subset ..).trans inter_subset_right)
  have dx (u) (m : u ∈ X) : 6 ≤ degIn G Y u := by
    rw [←yc]
    exact card_le_card (show Y ⊆ zone62 G Y u from fun y l => zone69.mpr ⟨(adj y l u m).symm,l⟩)
  have dy (y) (m : y ∈ Y) : 8 ≤ degIn G X y :=
    xc.trans (card_le_card (show X ⊆ zone62 G X y from fun u l => zone69.mpr ⟨adj y m u l,l⟩))
  obtain ⟨F,fy,E,Q,cl⟩ := cut X xs xm' Y (yt.trans (filter_subset ..)) dx dy
  obtain ⟨ec,qc,out,_⟩ := balance ht uh cheap cl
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
    have le := Nat.mul_le_mul_right (6-(t+4-R.card)) (show 6+E.card ≤ 11 by omega)
    unfold needed at many
    split_ifs at many <;> omega
  have inter : t-1 ≤ (R ∩ Q).card := by
    by_contra! no
    have b := ceiling (G:=G) (W:=W) (H:=H) (x:=x) (show (R ∩ Q).card ≤ t+4 by omega)
    rw [show 6-(t+4-(R ∩ Q).card)=0 by omega,mul_zero] at b
    omega
  have lq : (R ∩ Q).card ≤ Q.card := card_le_card inter_subset_right
  have dl : (6+E.card)*(6-(t+4-R.card)) ≤ (6+(t+4-(R ∩ Q).card))*(6-(t+4-R.card)) :=
    Nat.mul_le_mul_right _ (by omega)
  have cost (q q' : ℕ) (inc : q < q') (last : q' ≤ 5) :
      needed q'+(6+q')*(6-q) ≤ needed q := by
    have f : ∀ i j : Fin 6, i.val < j.val → needed j.val+(6+j.val)*(6-i.val) ≤ needed i.val := by decide
    exact f ⟨q,by omega⟩ ⟨q',by omega⟩ inc
  have step := cost (t+4-R.card) (t+4-(R ∩ Q).card) (by omega) (by omega)
  exact strict.not_ge (mini _ (mem_filter.mpr ⟨mem_powerset.mpr
    (inter_subset_left.trans (mem_powerset.mp rh)),by omega,by omega⟩))
end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
theorem frameLarge (sz : 68 ≤ t) (ka : k=2*(t+5)) (au : A.card=t+5)
    (hn : 0 < n) (ht : T.IsTree) (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (many : t+2 ≤ (univ.filter fun i => T.degree i = 1).card)
    (b : Frame T A z (t+5) r d) : Nonempty (T.Copy G) := by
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
  obtain ⟨o,om,rep⟩ := owner (by omega) b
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
  have rx : 9 ≤ (univ.filter fun i => (f.toFun ∘ b.u) i=x).card := by
    apply rep.trans
    apply card_le_card
    intro i m
    exact mem_filter.mpr ⟨mem_univ _,by rw [comp_apply,(mem_filter.mp m).2,fx]⟩
  obtain ⟨_,_,E,R,cl,_⟩ := pinned hh b.total b.bound (qx.trans (vs.trans wb)) qc fl cc qr no clear rx
  exact ⟨F,image_subset_iff.mpr fc,E,R,cl⟩

theorem oneTripleLarge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (special : ∃ z, z ∉ A ∧ T.degree z=3 ∧ ∀ i ∉ A, i ≠ z → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 73 ≤ a) : Nonempty (T.Copy G) := by
  obtain ⟨v,vo,dv,two⟩ := special
  by_contra bad
  have le := tight hn med ht ac part many bad
  obtain ⟨r,d,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  have bb : Frame T A v (a-5+5) r d := by rw [show a-5+5=a by omega];exact b
  exact bad (frameLarge (t:=a-5) (by omega) (by omega) (by omega) hn ht rfl med part (by omega) bb)
theorem excessLarge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 73 ≤ a) :
    Nonempty (T.Copy G) := by
  rcases dichotomy excess with two|⟨v,vo,dv,two⟩
  · exact LKS.Round87.p248 G T A hn med ac ht part two many
  exact oneTripleLarge G T A hn med ac ht part ⟨v,vo,dv,two⟩ many size
end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
theorem safeEdge (sub : H ⊆ high G (2*a)) (hc : H.card=a)
    (size : n+1+r ≤ 3*a) : Safe a r G H H := by
  intro R _ rc x xm sh
  obtain ⟨v,m,o⟩ := exists_mem_notMem_of_card_lt_card (show R.card < H.card by omega)
  let L := low G H x ∩ trap70 G H R
  have dis : Disjoint (insert v (G.neighborFinset v)) L := by
    refine disjoint_left.mpr ?_
    intro u um h
    obtain ⟨l,t⟩ := mem_filter.mp (mem_inter.mp h).2
    rcases mem_insert.mp um with rfl|g
    · exact mem_compl.mp l m
    exact o (t (zone69.mpr ⟨((G.mem_neighborFinset _ _).mp g).symm,m⟩))
  have c := card_le_univ (insert v (G.neighborFinset v) ∪ L)
  rw [card_union_of_disjoint dis,card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,Fintype.card_fin] at c
  have := (mem_filter.mp (sub m)).2
  have missing : x ∉ insert v (G.neighborFinset v) ∪ L := by
    intro m'
    rcases mem_union.mp m' with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact o (mem_filter.mp sh).1
      exact o ((mem_filter.mp sh).2 (zone69.mpr ⟨((G.mem_neighborFinset _ _).mp h).symm,m⟩))
    exact mem_compl.mp (zone69.mp (mem_inter.mp h).1).2 xm
  have l := card_lt_card (show insert v (G.neighborFinset v) ∪ L ⊂ univ from ⟨subset_univ _,fun a => missing (a (mem_univ x))⟩)
  rw [card_union_of_disjoint dis,card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,card_univ,Fintype.card_fin] at l
  change L.card+2+r < a
  omega

theorem pairEdge (sub : H ⊆ high G (2*a)) (hc : H.card=a)
    (size : n+1+r ≤ 3*a) {u v} (um : u ∈ H) (vm : v ∈ H) :
    3+r ≤ (zone62 G Hᶜ u ∩ zone62 G Hᶜ v).card := by
  have row (x) (m : x ∈ H) : a+1 ≤ (zone62 G Hᶜ x).card := by
    have := grp69 (G:=G) (H:=H) H m inter_subset_right
    have hi := (mem_filter.mp (sub m)).2
    have := LKS.Nine.splitDegree G H x
    change a+1 ≤ degIn G Hᶜ x
    omega
  have sum := card_union_add_card_inter (zone62 G Hᶜ u) (zone62 G Hᶜ v)
  have c := card_le_card (show zone62 G Hᶜ u ∪ zone62 G Hᶜ v ⊆ Hᶜ from
    union_subset inter_subset_right inter_subset_right)
  have l := card_add_card_compl H
  rw [Fintype.card_fin] at l
  have := row u um
  have := row v vm
  omega

theorem pinEdge (sub : H ⊆ high G (2*a)) (hc : H.card=a)
    (size : n+1+r ≤ 3*a) (ha : 7 ≤ a) : ∃ y ∈ Hᶜ, 5 ≤ degIn G H y := by
  by_contra! no
  have up := sum_le_card_nsmul Hᶜ (degIn G H) 4 (fun y h => Nat.le_of_lt_succ (no y h))
  rw [smul_eq_mul,sum_degIn_comm] at up
  have lo (x) (m : x ∈ H) : a+1 ≤ degIn G Hᶜ x := by
    have := grp69 (G:=G) (H:=H) H m inter_subset_right
    have hi := (mem_filter.mp (sub m)).2
    have := LKS.Nine.splitDegree G H x
    omega
  have s := sum_le_sum lo
  rw [sum_const,smul_eq_mul,hc] at s
  have l := card_add_card_compl H
  rw [Fintype.card_fin] at l
  nlinarith

set_option maxHeartbeats 3000000 in

set_option maxHeartbeats 3000000 in
theorem extra (sub : H ⊆ high G (2*a)) (hc : H.card=a)
    (size : n+1+r ≤ 3*a) (ha : 7 ≤ a) (hr : r ≤ 2) (xs : X ⊆ H) (xc : 5 ≤ X.card) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ 4+r ≤ (zone62 G Hᶜ u ∩ zone62 G Hᶜ v).card := by
  by_contra! no
  let D (u : Fin n) := Hᶜ \ zone62 G Hᶜ u
  have row (x) (m : x ∈ X) : a+1 ≤ (zone62 G Hᶜ x).card := by
    have := grp69 (G:=G) (H:=H) H (xs m) inter_subset_right
    have hi := (mem_filter.mp (sub (xs m))).2
    have := LKS.Nine.splitDegree G H x
    change a+1 ≤ degIn G Hᶜ x
    omega
  have l := card_add_card_compl H
  rw [Fintype.card_fin] at l
  have all (u) (m : u ∈ X) (v) (k : v ∈ X) (ne : u ≠ v) :
      a-2-r ≤ (D u).card ∧ Disjoint (D u) (D v) := by
    have q := no u m v k ne
    have h := card_union_add_card_inter (zone62 G Hᶜ u) (zone62 G Hᶜ v)
    have c : zone62 G Hᶜ u ∪ zone62 G Hᶜ v ⊆ Hᶜ := union_subset inter_subset_right inter_subset_right
    have b := card_le_card c
    have := row u m
    have := row v k
    have e : zone62 G Hᶜ u ∪ zone62 G Hᶜ v = Hᶜ := eq_of_subset_of_card_le c (by omega)
    have a0 : (D u).card + (zone62 G Hᶜ u).card = Hᶜ.card := card_sdiff_add_card_eq_card inter_subset_right
    refine ⟨by omega,disjoint_left.mpr ?_⟩
    intro y i j
    exact (mem_union.mp (show y ∈ zone62 G Hᶜ u ∪ zone62 G Hᶜ v by rw [e];exact (mem_sdiff.mp i).1)).elim
      (mem_sdiff.mp i).2 (mem_sdiff.mp j).2
  have each (u) (m : u ∈ X) : a-2-r ≤ (D u).card := by
    obtain ⟨v,k,h⟩ := exists_mem_notMem_of_card_lt_card (show ({u} : Finset _).card < X.card by simp;omega)
    exact (all u m v k (by simpa [eq_comm] using h)).1
  have b := sum_le_sum each
  rw [sum_const,smul_eq_mul,←card_biUnion (show (X : Set _).PairwiseDisjoint D from fun u m v k h => (all u m v k h).2)] at b
  have c := card_le_card (show X.biUnion D ⊆ Hᶜ from biUnion_subset.mpr fun _ _ => sdiff_subset)
  have := Nat.mul_le_mul_right (a-2-r) xc
  omega
end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
set_option maxHeartbeats 5200000 in
theorem placeEdge (b : Frame T A z a r t) (dz : T.degree z=3)
    (sub : H ⊆ high G (2*a)) (hc : H.card=a) (size : n+1+r ≤ 3*a) (ha : 7 ≤ a) :
    ∃ f : Fin (k+1) → Fin n, Set.InjOn f b.J ∧ (∀ i ∈ b.J, f i ∈ H) ∧
      ∃ g : Fin (k+1) → Fin n, Set.InjOn g b.C ∧ (∀ i ∈ b.C, g i ∈ Hᶜ) ∧
        ∀ i ∈ b.C, ∀ u ∈ b.J, T.Adj i u → G.Adj (g i) (f u) := by
  have sz := b.total
  obtain ⟨y,ym,hi⟩ := pinEdge sub hc size (by omega)
  obtain ⟨u',um,v',vm,ne',sur⟩ := extra sub hc size ha b.bound
    (show zone62 G H y ⊆ H from inter_subset_right) hi
  obtain ⟨j,jm,jn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z} : Finset _).card < b.C.card by rw [card_singleton,b.cc];omega)
  have jo : j ≠ z := by simpa using jn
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
      have e := (card_le_card q).trans (card_union_le ..)
      rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree,tj,dz] at e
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
      apply (show S.card ≤ 3+r by omega).trans ((pairEdge sub hc size (ph u) (ph v)).trans (card_le_card ?_))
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
end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
set_option maxHeartbeats 3000000 in
theorem frameEdge (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (b : Frame T A z a r t) (ka : k=2*a) (dz : T.degree z=3)
    (sub : H ⊆ high G (2*a)) (hc : H.card=a) (size : n+1+r ≤ 3*a) (ha : 7 ≤ a) :
    Nonempty (T.Copy G) := by
  obtain ⟨f,fi,fh,g,gi,gl,adj⟩ := placeEdge b dz sub hc size ha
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
  have im := mem_image_of_mem (w ∘ b.u) m
  have g' := many _ im
  have := safeEdge sub hc size R rh (by omega) _ (wh _ (b.root i)) (sh im)
  simp only [comp_apply] at g'
  omega

theorem oneTripleEdge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    {v : Fin (2*a+1)} (vo : v ∉ A) (dv : T.degree v=3)
    (two : ∀ i ∉ A, i ≠ v → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : n+1+((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i v)).card ≤ 3*a) :
    Nonempty (T.Copy G) := by
  by_cases sm : a ≤ 6
  · exact Old73LKS.Finish.up_to_five n (2*a) hn (by omega) G med T ht
  by_contra bad
  have le := tight hn med ht ac part many bad
  obtain ⟨r,t,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  rw [b.children] at size
  obtain ⟨i,mi⟩ := card_pos.mp (show 0<(high G (2*a)).card by omega)
  have hi := (mem_filter.mp mi).2
  have deg := G.degree_lt_card_verts i
  rw [Fintype.card_fin] at deg
  obtain ⟨H,hs,hc⟩ := exists_subset_card_eq (show a ≤ (high G (2*a)).card by omega)
  exact bad (frameEdge ht part b rfl dv hs hc size (by omega))

theorem excess89Range (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : 73 ≤ a ∨ n+3 ≤ 3*a ∨ n ≤ 2*a+5 ∨ a ≤ 5 ∨ 28 ≤ a ∧ ¬ DenseBlock a 2 G (high G (2*a))) :
    Nonempty (T.Copy G) := by
  rcases size with h|h|h|h
  · exact excessLarge G T A hn med ac ht part excess many h
  case inr.inr.inl => exact Old73LKS.Finish.up_to_five n (2*a) hn h G med T ht
  case inr.inr.inr => exact excessSparse G T A hn med ac ht part excess many h
  rcases dichotomy excess with two|⟨v,vo,dv,two⟩
  · exact LKS.Round87.p248 G T A hn med ac ht part two many
  apply oneTripleEdge G T A hn med ac ht part vo dv two many
  by_cases ka : 4 ≤ 2*a
  · have := (branches ht ka part vo dv).1
    omega
  omega


end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
def Holes (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u : Fin n) :=
  ∃ v ∈ S, v ≠ u ∧ ¬G.Adj v u

theorem chooseSix (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (hc : 9 ≤ H.card) :
    ∃ S ⊆ H, S.card=6 ∧
      (5 ≤ (S.filter (Holes G S)).card ∨ ∀ v ∈ H \ S, ∀ u ∈ S, G.Adj v u) := by
  let P := H.powerset.filter fun S => S.card ≤ 6 ∧ ∀ u ∈ S, Holes G S u
  have nil : ∅ ∈ P := by simp [P]
  obtain ⟨R,m,mx⟩ := exists_max_image P card ⟨_,nil⟩
  obtain ⟨l,c,h⟩ := mem_filter.mp m
  have rh := mem_powerset.mp l
  obtain ⟨S,rs,sh,sc⟩ := exists_subsuperset_card_eq rh c (show 6 ≤ H.card by omega)
  refine ⟨S,sh,sc,?_⟩
  by_cases g : 5 ≤ R.card
  · left
    apply g.trans
    apply card_le_card
    intro u um
    obtain ⟨v,w,p⟩ := h u um
    exact mem_filter.mpr ⟨rs um,v,rs w,p⟩
  right
  intro v vm u um
  by_contra no
  obtain ⟨vh,vs⟩ := mem_sdiff.mp vm
  have nv : v ≠ u := by intro e;exact vs (e.symm ▸ um)
  have big : insert v (insert u R) ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset vh (insert_subset (sh um) rh)),?_,?_⟩
    · have := card_insert_le v (insert u R)
      have := card_insert_le u R
      omega
    intro x xm
    simp only [mem_insert] at xm
    rcases xm with rfl|rfl|m'
    · exact ⟨u,by simp,Ne.symm nv,fun e => no e.symm⟩
    · exact ⟨v,by simp,nv,no⟩
    obtain ⟨y,w,p⟩ := h x m'
    exact ⟨y,by simp [w],p⟩
  have b := mx _ big
  have t := card_le_card (subset_insert u R)
  rw [card_insert_of_notMem (by simp [nv,show v ∉ R from fun a => vs (rs a)])] at b
  omega

def SixData (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H P : Finset (Fin n)) (y : Fin n) :=
  P ⊆ H ∧ 5 ≤ P.card ∧ y ∈ Hᶜ ∧ 3 ≤ degIn G P y ∧
  (∀ u ∈ H, ∀ v ∈ H, u ≠ v → 3 ≤ (zone62 G Hᶜ u ∩ zone62 G Hᶜ v).card) ∧
  ∀ u ∈ P, ∀ v ∈ P, 4 ≤ (insert y (zone62 G Hᶜ u ∩ zone62 G Hᶜ v)).card

set_option maxHeartbeats 4200000 in
theorem geometry (hn : n=18) (med : n ≤ 2*(high G 12).card) :
    ∃ H ⊆ high G 12, H.card=6 ∧ ∃ P y, SixData G H P y := by
  obtain ⟨H,hh,c,h⟩ := chooseSix G (high G 12) (by omega)
  refine ⟨H,hh,c,?_⟩
  have l := card_add_card_compl H
  rw [Fintype.card_fin] at l
  have row (u) (m : u ∈ H) : 7 ≤ degIn G Hᶜ u := by
    have := grp69 (G:=G) H m inter_subset_right
    have := (mem_filter.mp (hh m)).2
    have := LKS.Nine.splitDegree G H u
    omega
  have pickY (P : Finset (Fin n)) (p : P ⊆ H) (pc : 5 ≤ P.card)
      (Z : Finset (Fin n)) (zs : Z ⊆ Hᶜ) (zc : Z.card ≤ 3) :
      ∃ y ∈ Hᶜ \ Z, 3 ≤ degIn G P y := by
    by_contra! no
    have z := sum_le_card_nsmul Z (degIn G P) P.card (fun y _ => card_le_card inter_subset_right)
    have o := sum_le_card_nsmul (Hᶜ \ Z) (degIn G P) 2 (fun y m => Nat.le_of_lt_succ (no y m))
    have a := Nat.add_le_add o z
    rw [sum_sdiff zs,smul_eq_mul,smul_eq_mul,sum_degIn_comm] at a
    have t := sum_le_sum (s:=P) (fun u m => row u (p m))
    rw [sum_const,smul_eq_mul] at t
    have := card_sdiff_add_card_eq_card zs
    have p := Nat.mul_le_mul_right (P.card-2) zc
    nlinarith only [p,a,t,pc,congrArg (fun w => Z.card*w) (show P.card-2+2=P.card by omega),show P.card-2+2=P.card by omega,show (Hᶜ \ Z).card+Z.card=12 by omega]
  rcases h with h|h
  · let P := H.filter (Holes G H)
    have ps : P ⊆ H := filter_subset ..
    have more (u) (m : u ∈ P) : 8 ≤ degIn G Hᶜ u := by
      obtain ⟨b,v,w,ne,o⟩ := mem_filter.mp m
      have s : zone62 G H u ⊆ H.erase v := by
        intro i k
        exact mem_erase.mpr ⟨fun e => o (e ▸ (zone69.mp k).1.symm),(zone69.mp k).2⟩
      have q : degIn G H u+1 ≤ (H.erase v).card := grp69 _ (mem_erase.mpr ⟨ne.symm,b⟩) s
      rw [card_erase_of_mem w] at q
      have := (mem_filter.mp (hh b)).2
      have := LKS.Nine.splitDegree G H u
      omega
    obtain ⟨y,ym,d⟩ := pickY P ps h ∅ (empty_subset _) (by simp)
    have pair (u v) : degIn G Hᶜ u + degIn G Hᶜ v ≤ Hᶜ.card + (zone62 G Hᶜ u ∩ zone62 G Hᶜ v).card := by
      have := card_union_add_card_inter (zone62 G Hᶜ u) (zone62 G Hᶜ v)
      have := card_le_card (show zone62 G Hᶜ u ∪ zone62 G Hᶜ v ⊆ Hᶜ from union_subset inter_subset_right inter_subset_right)
      change (zone62 G Hᶜ u).card + (zone62 G Hᶜ v).card ≤ _
      omega
    refine ⟨P,y,ps,h,(mem_sdiff.mp ym).1,d,?_,?_⟩
    · intro u um v vm ne
      have := pair u v
      have := row u um
      have := row v vm
      by_cases m : u ∈ P
      · have := more u m; omega
      by_cases w : v ∈ P
      · have := more v w; omega
      have b := card_le_card (show insert u (insert v P) ⊆ H from insert_subset um (insert_subset vm ps))
      rw [card_insert_of_notMem (by simp [ne,m]),card_insert_of_notMem w] at b
      change 5 ≤ P.card at h
      omega
    intro u um v vm
    have := pair u v
    have := more u um
    have := more v vm
    exact le_trans (by omega) (card_le_card (subset_insert ..))
  obtain ⟨Z,zs,zc⟩ := exists_subset_card_eq (show 3 ≤ (high G 12 \ H).card by
    have := card_sdiff_add_card_eq_card hh
    omega)
  have zl : Z ⊆ Hᶜ := fun _ m => mem_compl.mpr (mem_sdiff.mp (zs m)).2
  obtain ⟨y,ym,d⟩ := pickY H Subset.rfl (by omega) Z zl zc.le
  have sub (u) (um : u ∈ H) : Z ⊆ zone62 G Hᶜ u :=
    fun v m => zone69.mpr ⟨(h v (zs m) u um).symm,zl m⟩
  refine ⟨H,y,Subset.rfl,by omega,(mem_sdiff.mp ym).1,d,fun u m v w _ =>
    zc.ge.trans (card_le_card (subset_inter (sub u m) (sub v w))),?_⟩
  intro u m v w
  have zc' : (insert y Z).card=4 := by rw [card_insert_of_notMem (mem_sdiff.mp ym).2,zc]
  exact zc'.ge.trans (card_le_card (insert_subset_insert y (subset_inter (sub u m) (sub v w))))
end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
set_option maxHeartbeats 5200000 in
theorem placeSix (b : Frame T A z a r t) (dz : T.degree z=3) (ac : A.card=a) (ha : a=6)
    (hc : H.card=6) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A)) (data : SixData G H X y) :
    ∃ f : Fin (k+1) → Fin n, Set.InjOn f b.J ∧ (∀ i ∈ b.J, f i ∈ H) ∧
      ∃ g : Fin (k+1) → Fin n, Set.InjOn g b.C ∧ (∀ i ∈ b.C, g i ∈ Hᶜ) ∧
        ∀ i ∈ b.C, ∀ u ∈ b.J, T.Adj i u → G.Adj (g i) (f u) := by
  have sz := b.total
  have rz : r=0 := by omega
  subst r
  have ja : b.J=A := eq_of_subset_of_card_le b.jsub (by rw [b.jc];omega)
  obtain ⟨xs,xc,ym,hi,pair,sur⟩ := data
  obtain ⟨j,jm,jn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z} : Finset _).card < b.C.card by rw [card_singleton,b.cc];omega)
  have jo : j ≠ z := by simpa using jn
  have tj := (b.links j jm jo).1
  let L (i : ↥b.J) := if T.Adj z i.val then zone62 G X y else
    if T.Adj j i.val then X else H
  have hall (S : Finset ↥b.J) : S.card ≤ (S.biUnion L).card := by
    by_cases h : ∃ i ∈ S, ¬T.Adj j i.val ∧ ¬T.Adj z i.val
    · obtain ⟨i,m,u,w⟩ := h
      have s := card_le_univ S
      rw [Fintype.card_coe,b.jc] at s
      have h' : H ⊆ S.biUnion L := fun v vH => mem_biUnion.mpr ⟨i,m,by simp [L,u,w,vH]⟩
      exact le_trans (by omega) (card_le_card h')
    by_cases g : ∃ i ∈ S, ¬T.Adj z i.val
    · obtain ⟨i,m,o⟩ := g
      have p : T.Adj j i.val := Classical.byContradiction fun a => h ⟨i,m,a,o⟩
      have q : S.image Subtype.val ⊆ T.neighborFinset j ∪ T.neighborFinset z := by
        intro u um
        obtain ⟨w,wm,rfl⟩ := mem_image.mp um
        simp only [mem_union,mem_neighborFinset]
        exact or_iff_not_imp_left.mpr fun l => Classical.byContradiction fun a => h ⟨w,wm,l,a⟩
      have e := (card_le_card q).trans (card_union_le ..)
      rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree,tj,dz] at e
      have h' : X ⊆ S.biUnion L := fun v vH => mem_biUnion.mpr ⟨i,m,by simp [L,o,p,vH]⟩
      exact e.trans (xc.trans (card_le_card h'))
    push Not at g
    by_cases ns : S.Nonempty
    · obtain ⟨i,m⟩ := ns
      have q : S.image Subtype.val ⊆ T.neighborFinset z := by
        intro u um
        obtain ⟨w,wm,rfl⟩ := mem_image.mp um
        exact (T.mem_neighborFinset _ _).mpr (g w wm)
      have e := card_le_card q
      rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree,dz] at e
      have h' : zone62 G X y ⊆ S.biUnion L := fun v vH => mem_biUnion.mpr ⟨i,m,by simp [L,g i m,vH]⟩
      exact e.trans (hi.trans (card_le_card h'))
    simp [not_nonempty_iff_eq_empty.mp ns]
  obtain ⟨f,fi,fm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let F (i) := if h : i ∈ b.J then f ⟨i,h⟩ else y
  have fh (i) (m : i ∈ b.J) : F i ∈ H := by
    have := fm ⟨i,m⟩
    rw [show F i=f ⟨i,m⟩ by simp [F,m]]
    unfold L at this
    split at this
    · exact xs (zone69.mp this).2
    split at this
    · exact xs this
    exact this
  have fj (i) (m : i ∈ b.J) (p : T.Adj j i) : F i ∈ X := by
    have h := fm ⟨i,m⟩
    rw [show F i=f ⟨i,m⟩ by simp [F,m]]
    simp only [L,p,if_true] at h
    split at h
    · exact (zone69.mp h).2
    exact h
  let M (i : ↥b.C) := Hᶜ.filter (fun v => ∀ u ∈ b.J, T.Adj i.val u → G.Adj v (F u))
  have root (i : ↥b.C) (e : i.val=z) : y ∈ M i := by
    refine mem_filter.mpr ⟨ym,?_⟩
    intro u m h
    have hz : T.Adj z u := e ▸ h
    have := fm ⟨u,m⟩
    simp only [L,hz,if_true] at this
    simpa only [F,dif_pos m] using (zone69.mp this).1
  have jhigh (i) (m : i ∈ b.C) {l} (p : T.Adj i l) : l ∈ b.J := by
    rw [ja]
    exact (part _ _ p.symm).mpr (mem_compl.mp (b.csub m))
  have hall2 (S : Finset ↥b.C) : S.card ≤ (S.biUnion M).card := by
    have bound := card_le_univ S
    rw [Fintype.card_coe,b.cc] at bound
    by_cases big : 4 ≤ S.card
    · have full : S=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_coe,b.cc];exact big)
      rw [←card_neighborFinset_eq_degree] at tj
      obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp tj
      have hu : T.Adj j u := (T.mem_neighborFinset _ _).mp (by simp [eq])
      have hv : T.Adj j v := (T.mem_neighborFinset _ _).mp (by simp [eq])
      apply bound.trans ((sur _ (fj u (jhigh j jm hu) hu) _ (fj v (jhigh j jm hv) hv)).trans (card_le_card ?_))
      intro w wm
      rcases mem_insert.mp wm with rfl|m
      · exact mem_biUnion.mpr ⟨⟨z,b.special⟩,by simp [full],root _ rfl⟩
      obtain ⟨wu,wv⟩ := mem_inter.mp m
      refine mem_biUnion.mpr ⟨⟨j,jm⟩,by simp [full],mem_filter.mpr ⟨(zone69.mp wu).2,?_⟩⟩
      intro l ml il
      have q := (T.mem_neighborFinset _ _).mpr (show T.Adj j l from il)
      rw [eq,mem_insert,mem_singleton] at q
      rcases q with rfl|rfl
      · exact (zone69.mp wu).1.symm
      exact (zone69.mp wv).1.symm
    by_cases h : ∃ i ∈ S, i.val ≠ z
    · obtain ⟨i,m,o⟩ := h
      have two := (b.links i.val i.property o).1
      rw [←card_neighborFinset_eq_degree] at two
      obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp two
      have um := jhigh i.val i.property (show T.Adj i.val u from (T.mem_neighborFinset _ _).mp (by simp [eq]))
      have vm := jhigh i.val i.property (show T.Adj i.val v from (T.mem_neighborFinset _ _).mp (by simp [eq]))
      have diff : F u ≠ F v := by
        simp only [F,dif_pos um,dif_pos vm]
        exact fun h => ne (congrArg Subtype.val (fi h))
      apply (show S.card ≤ 3 by omega).trans ((pair _ (fh _ um) _ (fh _ vm) diff).trans (card_le_card ?_))
      intro w wm
      obtain ⟨wu,wv⟩ := mem_inter.mp wm
      refine mem_biUnion.mpr ⟨i,m,mem_filter.mpr ⟨(zone69.mp wu).2,?_⟩⟩
      intro l ml il
      have q := (T.mem_neighborFinset _ _).mpr il
      rw [eq,mem_insert,mem_singleton] at q
      rcases q with rfl|rfl
      · exact (zone69.mp wu).1.symm
      exact (zone69.mp wv).1.symm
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
end LKS.Round89


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round89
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
set_option maxHeartbeats 3000000 in
theorem frameSix (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (b : Frame T A z a r t) (ka : k=2*a) (dz : T.degree z=3)
    (sub : H ⊆ high G (2*a)) (hc : H.card=6) (ac : A.card=a) (ha : a=6) (data : SixData G H X y) :
    Nonempty (T.Copy G) := by
  obtain ⟨f,fi,fh,g,gi,gl,adj⟩ := placeSix b dz ac ha hc part data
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
  have e := b.total
  have u : t=0 := by omega
  exact (Nat.not_lt_zero _ (show i.val < 0 from i.isLt.trans_le u.le)).elim

theorem oneTripleSix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    {v : Fin (2*a+1)} (vo : v ∉ A) (dv : T.degree v=3)
    (two : ∀ i ∉ A, i ≠ v → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (ha : a=6) (size : n=18) :
    Nonempty (T.Copy G) := by
  subst a
  by_contra bad
  have le := tight hn med ht ac part many bad
  obtain ⟨r,t,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  obtain ⟨H,hh,hc,X,y,data⟩ := geometry size med
  exact bad (frameSix ht part b rfl dv hh hc ac rfl data)

theorem excess89Combined (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : a=6 ∧ n=18 ∨ 73 ≤ a ∨ n+3 ≤ 3*a ∨ n ≤ 2*a+5 ∨ a ≤ 5 ∨ 28 ≤ a ∧ ¬ DenseBlock a 2 G (high G (2*a))) :
    Nonempty (T.Copy G) := by
  rcases size with ⟨ha,sz⟩|sz
  · rcases dichotomy excess with two|⟨v,vo,dv,two⟩
    · exact LKS.Round87.p248 G T A hn med ac ht part two many
    exact oneTripleSix G T A hn med ac ht part vo dv two many ha sz
  exact excess89Range G T A hn med ac ht part excess many sz

theorem reduced89 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    6 ≤ a ∧ a ≤ 72 ∧ (univ.filter fun i => T.degree i=1).card+3=a ∧
    ∃ z ∉ A, T.degree z=3 ∧ (∀ y ∉ A, y ≠ z → T.degree y ≤ 2) ∧
    ∃ r t, Nonempty (Frame T A z a r t) ∧
    ∃ m, ∃ J : SimpleGraph (Fin m), ∃ _ : DecidableRel J.Adj,
      m ≤ n ∧ Nonempty (J.Copy G) ∧ Reduced75 T J ∧
      2*a+6 ≤ m ∧ 3*a ≤ m+r ∧ (a=6 → 19 ≤ m) ∧
      (28 ≤ a → DenseBlock a 2 J (high J (2*a))) ∧
      (∀ S ⊆ high J (2*a), S.card < (high J (2*a)).card → (shut70 J (high J (2*a)) S).Nonempty →
        2*(high J (2*a)).card-m+(shut70 J (high J (2*a)) S).card+
          (trap70 J (high J (2*a)) S).card+1 ≤ 2*S.card) ∧
      ∀ U : Finset (Fin m), U.Nonempty → U ⊆ (high J (2*a))ᶜ →
        U.card+(2*(high J (2*a)).card-m) < 2*(highNeighbors J (2*a) U).card := by
  obtain ⟨lo,le,_⟩ := excessReduction G T A hn med ac ht part excess many fail
  have top : a ≤ 72 := by
    by_contra! no
    exact fail (excessLarge G T A hn med ac ht part excess many no)
  rcases dichotomy excess with two|⟨v,vo,dv,two⟩
  · exact (fail (LKS.Round87.p248 G T A hn med ac ht part two many)).elim
  obtain ⟨r,t,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  obtain ⟨m,J,d,l,c,red⟩ := local75 (T:=T) (G:=G) ⟨hn,med,fail⟩
  obtain ⟨hm,mj,bad⟩ := red.1
  have no := mt (excess89Combined J T A hm mj ac ht part excess many) bad
  have far := mt (oneTripleEdge J T A hm mj ac ht part vo dv two many) bad
  rw [b.children] at far
  push Not at no
  refine ⟨lo,top,le,v,vo,dv,two,r,t,⟨b⟩,m,J,d,l,c,red,by omega,by omega,by omega,?_,?_,expand75 red⟩
  · intro h
    by_contra abs
    exact bad (excessSparse J T A hm mj ac ht part excess many (.inr ⟨h,abs⟩))
  exact fun _ s => bound75 red rfl s
end LKS.Round89

