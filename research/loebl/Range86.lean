import Eleven85
import TenAnchors83
import Reserve84
/- Loebl partial result at 24 edges and uniform extension. Lean 4.33.1.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 19 Dec 2026.
   Imports local previous research through Reserve84, including the
   deletion method credited to @PhantasticUniverse and Mathlib Hall.
   LKS.Round86.twelve86 is followed by LKS.Uniform.exceptSeven for all a ≠ 7.
   The tree must have a bipartition 12+13 with every degree on the
   larger side at most two, and at least nine leaves overall.
   This is a special case, with no claim for the full conjecture. -/

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round86
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 7 → V}
variable {A L X F : Finset (Fin n)}
def charge86 (d e : ℕ) := min 11 d - (4-e)
def bill86 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L X W : Finset (Fin n)) :=
  ∑ y ∈ L, charge86 (degIn G X y) (degIn G W y)

set_option maxHeartbeats 2600000 in
theorem chain86 (s : A ⊆ W) (d : Disjoint X W) :
    bill86 G L (X ∪ A) (W \ A) ≤ bill86 G L X W + bill86 G L A (W \ A) := by
  unfold bill86
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [degIn_union_of_disjoint G (d.mono_right s)]
  have := degIn_sdiff_add G s y
  unfold charge86
  omega

set_option maxHeartbeats 2600000 in
theorem shave86 (ne : H.Nonempty)
    (ok : 3*H.card ≤ bill86 G L H ∅) :
    ∃ X ⊂ H, bill86 G L X (H \ X) ≤ 3*X.card ∧
    3*(H \ X).card ≤ bill86 G L (H \ X) ∅ ∧
    ∀ A ⊂ H \ X, A.Nonempty → 3*A.card < bill86 G L A ((H \ X) \ A) := by
  let P := H.powerset.filter fun X => X ⊂ H ∧ bill86 G L X (H \ X) ≤ 3*X.card
  have nil : (∅ : Finset (Fin n)) ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_ssubset.mpr ne,?_⟩
    simp [bill86,charge86,degIn]
  obtain ⟨X,h,mx⟩ := exists_max_image P card ⟨_,nil⟩
  obtain ⟨_,sub,b⟩ := mem_filter.mp h
  have add (A : Finset (Fin n)) (asub : A ⊆ H \ X) :
      bill86 G L (X ∪ A) (H \ (X ∪ A)) ≤ 3*X.card + bill86 G L A ((H \ X) \ A) := by
    rw [show H \ (X ∪ A)=(H \ X) \ A by ext; simp; tauto]
    exact (chain86 asub sdiff_disjoint.symm).trans (Nat.add_le_add_right b _)
  refine ⟨X,sub,b,?_,?_⟩
  · have e := add _ Subset.rfl
    rw [union_comm,sdiff_union_of_subset sub.1,sdiff_self,sdiff_self] at e
    change bill86 G L H ∅ ≤ 3*X.card + bill86 G L (H \ X) ∅ at e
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
theorem rowFour (pay : ∀ A ⊂ W, A.Nonempty → 3*A.card < bill86 G L A (W \ A))
    (m : x ∈ W) (ne : 3*W.card ≤ bill86 G L W ∅) : 4 ≤ (row G L W x).card := by
  have sub := singleton_subset_iff.mpr m
  have p : ({x} : Finset _) ⊂ W := by
    refine ⟨sub,fun h => ?_⟩
    have e := Subset.antisymm h sub
    rw [e,card_singleton] at ne
    have z : bill86 G L {x} ∅ = 0 := by
      apply sum_eq_zero
      intro y _
      have l : degIn G {x} y ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
      unfold charge86
      rw [show degIn G ∅ y=0 by simp [degIn]]
      omega
    omega
  have b := pay _ p (singleton_nonempty _)
  have e : bill86 G L {x} (W \ {x}) ≤ (row G L W x).card := by
    unfold bill86 row
    rw [show G.neighborFinset x ∩ heavy G L W =
      L.filter fun y => G.Adj y x ∧ 5 ≤ degIn G W y by
        ext; simp [heavy,G.adj_comm];tauto,card_filter]
    apply sum_le_sum
    intro y _
    have t := degIn_sdiff_add G sub y
    have u : degIn G {x} y = if G.Adj y x then 1 else 0 := by
      rw [degIn_eq_filter, filter_singleton];split <;> simp
    unfold charge86
    by_cases e : G.Adj y x
    · rw [if_pos e] at u
      simp only [e,true_and]; split <;> omega
    · rw [if_neg e] at u
      omega
  rw [card_singleton] at b
  omega


abbrev low (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (x : Fin n) := zone62 G Hᶜ x
end LKS.Round86


namespace LKS.Round86

def rate (h m : ℕ) : ℕ :=
  if h ≤ 9 then (8*(10000+1400*min 6 (9-m))+76)/77
  else if h=10 then (10000+1400*min 6 (10-m)+10)/11
  else if h=11 then (10000+1400*min 6 (11-m)+13)/14
  else 0

def tax (m : ℕ) := (10000+1400*(9-m)+11)/12

def quota (h b : ℕ) := if h < 9 then b else if h=9 then min b 3 else 0

set_option maxHeartbeats 40000000 in
theorem prices (h m c : ℕ) (hc : c ≤ 6) (mh : m ≤ h) :
    (h ≤ 9 → m+c ≤ 9 → 8*(10000+1400*c) ≤ 77*rate h m) ∧
    (h ≤ 10 → m+c ≤ 10 → 10000+1400*c ≤ 11*rate h m) ∧
    (h ≤ 11 → m+c ≤ 11 → 10000+1400*c ≤ 14*rate h m) := by
  unfold rate
  split_ifs <;> omega

set_option maxHeartbeats 40000000 in
theorem ticket (w b i : ℕ) :
    let m := w+b
    let h := m+i
    w*rate h m + quota h b*tax m + 1400*min 11 i + 1200*min 11 h ≤
      9800+1200*10+1300*charge86 i w := by
  dsimp only
  by_cases h : 11 < w+b+i
  · have e : rate (w+b+i) (w+b)=0 := by unfold rate;split_ifs <;> omega
    have q : quota (w+b+i) b=0 := by unfold quota;split_ifs <;> omega
    rw [e,q,mul_zero,zero_mul]
    unfold charge86
    omega
  have all : ∀ x y z : Fin 12,
      x.val *rate (x.val+y.val+z.val) (x.val+y.val) +
      quota (x.val+y.val+z.val) y.val*tax (x.val+y.val) + 1400*min 11 z.val +
      1200*min 11 (x.val+y.val+z.val) ≤ 9800+1200*10+1300*charge86 z.val x.val := by
    set_option maxRecDepth 8000 in decide +kernel
  exact all ⟨w,by omega⟩ ⟨b,by omega⟩ ⟨i,by omega⟩
end LKS.Round86


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round86
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 7 → V}
abbrev Label (n : ℕ) := Fin n → Finset (Fin n)
variable {g : Label n}
def mark (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (g : Label n) (u y : Fin n) :=
  G.Adj u y ∧ zone62 G H y ⊆ g u
noncomputable def debits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) (y : Fin n) :=
  B.filter (fun u => mark G H g u y)
structure Book (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) : Prop where
  sub : B ⊆ H
  labels : ∀ u ∈ B, u ∈ shut70 G H (g u) ∧ (g u).card ≤ 9 ∧
    12 ≤ (Hᶜ.filter (mark G H g u)).card
  lim : ∀ y ∈ Hᶜ, degIn G H y=9 → (debits G H B g y).card ≤ 3

set_option maxHeartbeats 3800000 in
theorem book (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    ∃ B g, Book G H B g ∧
      ∀ R ⊆ H, R.card ≤ 9 → (shut70 G H R).card ≤ 5 →
        ∀ u ∈ shut70 G H R \ B, 12 ≤ (low G H u ∩ trap70 G H R).card →
          R.card=9 ∧ (shut70 G H R \ B).card ≤ 2 := by
  let S := H.powerset.filter fun B => ∃ g, Book G H B g
  have nil : ∅ ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => ∅,empty_subset _,by simp,?_⟩
    simp [debits]
  obtain ⟨B,m,maxi⟩ := exists_max_image S card ⟨_,nil⟩
  obtain ⟨_,g,bk⟩ := mem_filter.mp m
  refine ⟨B,g,bk,?_⟩
  intro R rh rc sc u um many
  obtain ⟨ur,out⟩ := mem_sdiff.mp um
  by_contra bad
  let g' := update g u R
  have sub : insert u B ⊆ H := insert_subset (rh (mem_filter.mp ur).1) bk.sub
  have nb : Book G H (insert u B) g' := by
    refine ⟨sub,?_,?_⟩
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
    intro y yl size
    have s : debits G H (insert u B) g' y ⊆ insert u (debits G H B g y) := by
      intro i h
      obtain ⟨im,aa⟩ := mem_filter.mp h
      by_cases ne : i=u
      · exact mem_insert.mpr (.inl ne)
      exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_insert.mp im).resolve_left ne,aa.1,
        by simpa [g',ne] using aa.2⟩)
    by_cases mu : u ∈ debits G H (insert u B) g' y
    · have a := (mem_filter.mp mu).2.2
      rw [show g' u=R from update_self ..] at a
      change (zone62 G H y).card=9 at size
      have eq := eq_of_subset_of_card_le a (by omega)
      have few : debits G H B g y ⊆ shut70 G H R ∩ B := by
        intro i h
        obtain ⟨im,_,ih⟩ := mem_filter.mp h
        obtain ⟨l,k,_⟩ := bk.labels i im
        have t := eq_of_subset_of_card_le ih (by omega)
        rw [←t,eq] at l
        exact mem_inter.mpr ⟨l,im⟩
      have t := card_sdiff_add_card_inter (shut70 G H R) B
      have l := card_le_card few
      have j := (card_le_card s).trans (card_insert_le ..)
      rw [eq] at size
      omega
    exact (card_le_card (show debits G H (insert u B) g' y ⊆ debits G H B g y from
      fun i im => (mem_insert.mp (s im)).resolve_left (fun e => mu (e ▸ im)))).trans (bk.lim y yl size)
  have l := maxi (insert u B) (mem_filter.mpr ⟨mem_powerset.mpr sub,g',nb⟩)
  rw [card_insert_of_notMem out] at l
  omega
end LKS.Round86


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round86
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 7 → V}
variable {g : Label n}
def Pay (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H U : Finset (Fin n)) (x : Fin n) :=
  (∑ y ∈ G.neighborFinset x ∩ Hᶜ, rate (degIn G H y) (degIn G U y)) <
    10000+1400*degIn G (H \ U) x

set_option maxHeartbeats 3800000 in
theorem budgetB (bk : Book G H B g) (xx : X ⊆ H) :
    10000*B.card+1400*(∑ u ∈ B, degIn G X u) ≤
      ∑ y ∈ Hᶜ, quota (degIn G H y) (degIn G B y) * tax (degIn G (H \ X) y) := by
  let A (u : Fin n) := Hᶜ.filter (mark G H g u)
  let t (y : Fin n) := tax (degIn G (H \ X) y)
  have each (u) (m : u ∈ B) : 10000+1400*degIn G X u ≤ ∑ y ∈ A u, t y := by
    obtain ⟨sh,sz,l⟩ := bk.labels u m
    have count : (A u).card*(10000+1400*degIn G X u) ≤ (∑ y ∈ A u, 12*t y) := by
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
      unfold t tax
      omega
    rw [← mul_sum] at count
    have b := (Nat.mul_le_mul_right _ l).trans count
    exact Nat.le_of_mul_le_mul_left b (by decide)
  have e := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm B.card,← mul_sum] at e
  apply e.trans
  unfold A
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y yl
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  change (debits G H B g y).card ≤ _
  have q : debits G H B g y ⊆ G.neighborFinset y ∩ B := by
    intro u um
    obtain ⟨m,h,_⟩ := mem_filter.mp um
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,m⟩
  have l : (debits G H B g y).card ≤ degIn G B y := card_le_card q
  unfold quota
  split
  · exact l
  split
  · next h => exact le_min l (bk.lim y yl h)
  apply le_of_eq
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro u um
  obtain ⟨m,_,p⟩ := mem_filter.mp um
  have h : degIn G H y ≤ 9 := (card_le_card p).trans (bk.labels u m).2.1
  omega

set_option maxHeartbeats 3800000 in
theorem pay86 (bk : Book G H B g) (xs : X ⊆ H \ B) (wh : W=(H \ B) \ X)
    (hp : 0<H.card) (med : Hᶜ.card ≤ H.card) (bill : bill86 G Hᶜ X W ≤ 3*X.card)
    (cap : 10*X.card ≤ (∑ y ∈ Hᶜ, min 11 (degIn G X y)) + ∑ u ∈ X, degIn G (H \ X) u)
    (full : 10*H.card ≤ ∑ y ∈ Hᶜ, min 11 (degIn G H y)) :
    ∃ x ∈ W, Pay G H (H \ X) x := by
  have xx := xs.trans sdiff_subset
  have base := budgetB bk xx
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
      (∑ y ∈ Hᶜ, degIn G W y * rate (degIn G H y) (degIn G (H \ X) y)) +
      (∑ y ∈ Hᶜ, quota (degIn G H y) (degIn G B y) * tax (degIn G (H \ X) y)) +
      1400*(∑ y ∈ Hᶜ, min 11 (degIn G X y)) + 1200*(∑ y ∈ Hᶜ, min 11 (degIn G H y)) ≤
      (9800+1200*10)*Hᶜ.card+1300*bill86 G Hᶜ X W := by
    unfold bill86
    rw [show (9800+1200*10)*Hᶜ.card=∑ _ ∈ Hᶜ,(9800+1200*10:ℕ) by simp [mul_comm],
      mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    have z := ticket (degIn G W y) (degIn G B y) (degIn G X y)
    dsimp only at z
    rwa [e,degIn_sdiff_add G xx] at z
  by_contra! no
  have score : 10000*W.card+1400*(∑ u ∈ W, degIn G X u) ≤
      ∑ y ∈ Hᶜ, degIn G W y * rate (degIn G H y) (degIn G (H \ X) y) := by
    unfold Pay at no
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
  omega

end LKS.Round86


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round86
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 7 → V}

set_option maxHeartbeats 3800000 in
theorem failGift (ws : W ⊆ H) (qs : Q ⊆ W) (qc : Q.card=5) (mx : x ∈ Q) (hi : 24 ≤ G.degree x)
    (cheap : Pay G H W x) (M : I → Finset (Fin n)) (mh : ∀ i, M i ⊆ Hᶜ)
    (hall : ∀ J : Finset I, J.card ≤ (J.biUnion M).card)
    (miss : ∀ u ∈ Hᶜ, ∀ J : Finset I, u ∉ J.biUnion M → degIn G Q u + (if J.card=0 then 0 else 1) ≤ 5)
    (bad0 : ¬Joint70 G H Q (fun _ : Fin 7 => x) M) :
    ∃ F ⊆ Hᶜ, 4 ≤ F.card ∧ (∀ y ∈ F, y ∈ G.neighborFinset x ∧ y ∉ univ.biUnion M ∧ 4 ≤ degIn G Q y) ∧
      (univ.biUnion M).card ≤ 4 := by
  by_contra goal
  apply bad0
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H Q x v)
  by_contra! bad
  change Z.card+B.card < J.card+7 at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+6 := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ 6 := by omega
  have out (u v : Fin n) (t : Offer57 G H Q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ Q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ Q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [qc] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (qs l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : 14 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have per (U : Finset (Fin n)) (us : U ⊆ H) (u) (hu : u ∈ F) : degIn G U u ≤ degIn G Q u+(E ∩ U).card ∧
      u ∉ J.biUnion M := by
    obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
    have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
    have inc : G.neighborFinset u ∩ U ⊆ (G.neighborFinset u ∩ Q) ∪ (E ∩ U) := by
      intro v h
      obtain ⟨vu,vw⟩ := mem_inter.mp h
      by_cases vq : v ∈ Q
      · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
      refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
      by_contra vz
      exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
        fun z => mem_compl.mp m (ws (qs z)),us vw,vq,.inr
        ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
    exact ⟨(card_le_card inc).trans (card_union_le _ _),fun t => ub (mem_union_left _ t)⟩

  let K := 10000+1400*A.card
  let t (y : Fin n) := rate (degIn G H y) (degIn G W y)
  have spent : (∑ y ∈ F, t y) < K := lt_of_le_of_lt (sum_le_sum_of_subset fsub) cheap
  have ew := card_sdiff_add_card_inter E W
  have aw := card_le_card ax
  have sm : J.card ≤ 4 := card_le_univ _
  have both (y) (ym : y ∈ F) :
      degIn G H y ≤ degIn G Q y+E.card ∧ degIn G W y+A.card ≤ degIn G Q y+E.card ∧
      y ∉ J.biUnion M ∧ degIn G Q y + (if J.card=0 then 0 else 1) ≤ 5 := by
    obtain ⟨l,u⟩ := per W ws y ym
    have p := (per H Subset.rfl y ym).1
    have e := card_le_card (inter_subset_left (s₁:=E) (s₂:=H))
    exact ⟨by omega,by omega,u,miss y (mem_inter.mp (fsub ym)).2 J u⟩
  have cost (y : Fin n) := prices (degIn G H y) (degIn G W y) A.card (by omega)
    (card_le_card (inter_subset_inter (Subset.refl _) ws))
  have kp : 0<K := by unfold K;omega
  have stop (d : ℕ) (dc : d ≤ F.card) (ok : ∀ y ∈ F, K ≤ d*t y) : False := by
    have z := sum_le_sum ok
    rw [sum_const,smul_eq_mul,← mul_sum] at z
    exact spent.not_ge (Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ dc).trans z)
      (by by_contra! e; obtain ⟨y,ym⟩ := card_pos.mp (show 0<F.card by omega);have := ok y ym;rw [show d=0 by omega,zero_mul] at this;omega))
  have nz : J.card ≠ 0 := by
    intro e
    apply stop 14 (by omega)
    intro y m
    obtain ⟨a,b,_,u⟩ := both y m
    exact (cost y).2.2 (by split_ifs at u; omega) (by split_ifs at u; omega)
  have ten (y) (m : y ∈ F) : K ≤ 11*t y := by
    obtain ⟨a,b,_,u⟩ := both y m
    rw [if_neg nz] at u
    exact (cost y).2.1 (by omega) (by omega)
  have jc : J.card=4 := by by_contra e;exact stop 11 (by omega) ten
  have all : J=univ := eq_univ_of_card J (by rw [jc];decide)
  let V := F.filter fun y => 10 ≤ degIn G H y ∨ 10 ≤ degIn G W y+A.card
  have vs : V ⊆ F := filter_subset _ _
  have big : 4 ≤ V.card := by
    by_contra! small
    have a : ∀ y ∈ F \ V, 8*K ≤ 77*t y := by
      intro y ym
      have g : ¬(10 ≤ degIn G H y ∨ 10 ≤ degIn G W y+A.card) :=
        fun e => (mem_sdiff.mp ym).2 (mem_filter.mpr ⟨(mem_sdiff.mp ym).1,e⟩)
      exact (cost y).1 (by omega) (by omega)
    have b := sum_le_sum a
    have c := sum_le_sum (s:=V) (fun y m => ten y (vs m))
    rw [sum_const,smul_eq_mul,← mul_sum,mul_left_comm] at b
    rw [sum_const,smul_eq_mul,← mul_sum] at c
    have d := sum_sdiff (f:=t) vs
    have l := Nat.mul_le_mul_right K (show 77 ≤ 8*(F \ V).card+7*V.card by
      rw [card_sdiff_of_subset vs];omega)
    rw [add_mul,mul_assoc,mul_assoc] at l
    omega
  have see (u) (m : u ∈ V) : 4 ≤ degIn G Q u ∧ 6 ≤ E.card := by
    obtain ⟨a,b,_,l⟩ := both u (vs m)
    rw [if_neg nz] at l
    have := (mem_filter.mp m).2
    omega
  apply goal
  refine ⟨V,vs.trans (fsub.trans inter_subset_right),big,?_,?_⟩
  · intro u m
    exact ⟨(mem_inter.mp (fsub (vs m))).1,all ▸ (both u (vs m)).2.2.1,(see u m).1⟩
  have sub : univ.biUnion M ⊆ D := by
    intro u m
    obtain ⟨i,t,l⟩ := mem_biUnion.mp m
    exact mem_inter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨i,all.symm ▸ t,l⟩),mh i l⟩
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < V.card by omega)
  have := (see u m).2
  exact (card_le_card sub).trans (by omega)
end LKS.Round86


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round86
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 7 → V}
variable {L : I → V}

set_option maxHeartbeats 3800000 in
theorem fringe (s : shape79 L) (S : Finset V) (ne : S.Nonempty) (small : S.card ≤ 4) :
    ∃ i : I, ∃ u ∈ S, ∃ v ∉ S, (u=L i ∧ v=i.succ) ∨ (v=L i ∧ u=i.succ) := by
  by_contra! no
  have step (i : I) : L i ∈ S ↔ i.succ ∈ S := by
    exact ⟨fun h => by_contra fun o => (no i _ h _ o).1 rfl rfl,
      fun h => by_contra fun o => (no i _ h _ o).2 rfl rfl⟩
  have same (x : V) : x ∈ S ↔ (0 : V) ∈ S := by
    induction x using WellFounded.induction (measure (fun i : V => i.val)).wf with
    | h u ih =>
      cases u using Fin.cases with
      | zero => rfl
      | succ i => exact (step i).symm.trans (ih (L i) (depth79 s i))
  obtain ⟨u,m⟩ := ne
  have e := eq_univ_of_forall (s:=S) (fun v => (same v).mpr ((same u).mp m))
  rw [e] at small
  exact (by decide : ¬ (univ : Finset V).card ≤ 4) small

set_option maxHeartbeats 3800000 in
theorem place (s : shape79 L) (rows : ∀ v ∈ W, 4 ≤ (row G Hᶜ W v).card)
    (xm : x ∈ W) (o : V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ W) ∧ a o=x ∧
      ∃ b : I → Fin n, Injective b ∧ ∀ i, b i ∈ lists80 G H a L i := by
  have go (d : ℕ) (dc : d ≤ 4) :
      ∃ (S : Finset V) (J : Finset I) (a : V → Fin n) (b : I → Fin n),
      S.card=d+1 ∧ J.card=d ∧ o ∈ S ∧ a o=x ∧ Set.InjOn a S ∧ Set.InjOn b J ∧
      (∀ i ∈ S, a i ∈ W) ∧ ∀ i ∈ J, L i ∈ S ∧ i.succ ∈ S ∧ b i ∈ lists80 G H a L i := by
    induction d with
    | zero =>
      refine ⟨{o},∅,fun _ => x,fun _ => x,?_⟩
      simp [xm]
    | succ d ih =>
      obtain ⟨S,J,a,b,sc,jc,om,ax,ai,bi,am,bm⟩ := ih (by omega)
      obtain ⟨i,u,um,v,vo,uv⟩ := fringe s S ⟨o,om⟩ (by omega)
      have io : i ∉ J := by
        intro m
        rcases uv with ⟨_,rfl⟩|⟨rfl,_⟩
        · exact vo (bm i m).2.1
        exact vo (bm i m).1
      obtain ⟨p,pm,po⟩ := avoid77 (show (J.image b).card < (row G Hᶜ W (a u)).card from
        lt_of_le_of_lt card_image_le (lt_of_lt_of_le (by omega) (rows _ (am _ um))))
      obtain ⟨q,qm,pq,qo⟩ := fresh78 pm (show (S.image a).card ≤ 4 from card_image_le.trans (by omega))
      let f := update a v q
      let g := update b i p
      have fe (l) (m : l ∈ S) : f l=a l := update_of_ne (fun h : l=v => vo (h ▸ m)) ..
      have ge (l) (m : l ∈ J) : g l=b l := update_of_ne (fun h : l=i => io (h ▸ m)) ..
      have fi : f v=q := update_self ..
      have gi : g i=p := update_self ..
      refine ⟨insert v S,insert i J,f,g,by rw [card_insert_of_notMem vo,sc],by rw [card_insert_of_notMem io,jc],
        mem_insert_of_mem om,(fe o om).trans ax,?_,?_,?_,?_⟩
      · intro l lm r rm e
        rcases mem_insert.mp lm with h|h <;> rcases mem_insert.mp rm with t|t
        · exact h.trans t.symm
        · rw [h,fi,fe _ t] at e; exact (qo (e.symm ▸ mem_image_of_mem a t)).elim
        · rw [t,fi,fe _ h] at e; exact (qo (e ▸ mem_image_of_mem a h)).elim
        rw [fe _ h,fe _ t] at e;exact ai h t e
      · intro l lm r rm e
        rcases mem_insert.mp lm with h|h <;> rcases mem_insert.mp rm with t|t
        · exact h.trans t.symm
        · rw [h,gi,ge _ t] at e; exact (po (e.symm ▸ mem_image_of_mem b t)).elim
        · rw [t,gi,ge _ h] at e; exact (po (e ▸ mem_image_of_mem b h)).elim
        rw [ge _ h,ge _ t] at e;exact bi h t e
      · intro l lm
        rcases mem_insert.mp lm with rfl|h
        · rwa [fi]
        rw [fe _ h]; exact am _ h
      intro j jm
      rcases mem_insert.mp jm with h|h
      · rw [h,gi]
        have t : u ∈ insert v S := mem_insert_of_mem um
        have l : v ∈ insert v S := mem_insert_self ..
        refine ⟨by grind,by grind,list80.mpr ⟨(mem_filter.mp (incident77 pm).2.1).1,?_⟩⟩
        intro r rr
        have e : r=u ∨ r=v := by grind
        rcases e with rfl|rfl
        · rw [fe _ um]; exact (incident77 pm).1
        rw [fi];exact (incident77 pq).1
      obtain ⟨m1,m2,m3⟩ := bm j h
      rw [ge _ h]
      refine ⟨mem_insert_of_mem m1,mem_insert_of_mem m2,list80.mpr ⟨(list80.mp m3).1,?_⟩⟩
      intro r rr
      rw [fe _ (by rcases rr with rfl|rfl <;> assumption)]
      exact (list80.mp m3).2 r rr
  obtain ⟨S,J,a,b,sc,jc,_,ax,ai,bi,am,bm⟩ := go 4 le_rfl
  have hs := eq_univ_of_card (s:=S) (by exact sc)
  have hj := eq_univ_of_card (s:=J) (by exact jc)
  subst S J
  exact ⟨a,fun _ _ => ai (mem_univ _) (mem_univ _),fun i => am _ (mem_univ i),ax,b,
    fun _ _ => bi (mem_univ _) (mem_univ _),fun i => (bm _ (mem_univ i)).2.2⟩
end LKS.Round86


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round86
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 7 → V}
set_option maxHeartbeats 3800000 in
theorem moveHub86 (P : Hub78 G H W) (mx : x ∈ P.q) (away : x ≠ P.a 0)
    (old : Joint70 G H P.q (fun _ : Fin 7 => x) (rays78 G H P.a)) (i : Fin 5) (ne : i ≠ 0) :
    ∃ R : Hub78 G H W, R.a i=x ∧ Joint70 G H R.q (fun _ : Fin 7 => x) (rays78 G H R.a) := by
  obtain ⟨j,_,e⟩ := mem_image.mp mx
  have nz : j ≠ 0 := fun g => away (e.symm.trans (congrArg P.a g))
  let σ := Equiv.swap i j
  have f : σ 0=0 := Equiv.swap_apply_of_ne_of_ne ne.symm nz.symm
  have step (l : Fin 4) : ∃ t : Fin 4, σ l.succ=t.succ := by
    have o : σ l.succ ≠ 0 := fun h => Fin.succ_ne_zero l (σ.injective (h.trans f.symm))
    revert o
    generalize σ l.succ=m
    cases m using Fin.cases with
    | zero => simp
    | succ t => exact fun _ => ⟨t,rfl⟩
  choose π ep using step
  have pi : Injective π := fun l m z => Fin.succ_injective _ (σ.injective (by rw [ep,ep,z]))
  obtain ⟨b,bi,bl,pack⟩ := old
  have ed (l) : G.Adj ((b ∘ π) l) ((P.a ∘ σ) 0) ∧ G.Adj ((b ∘ π) l) ((P.a ∘ σ) l.succ) := by
    simp only [comp_apply,f,ep]
    exact (mem_filter.mp (bl (π l))).2
  let R : Hub78 G H W := ⟨P.a ∘ σ,b ∘ π,P.ai.comp σ.injective,bi.comp pi,fun l => P.ah _,
    fun l => mem_compl.mp (mem_filter.mp (bl (π l))).1,ed⟩
  refine ⟨R,?_,R.c,R.ci,ray78 R,?_⟩
  · change P.a (σ i)=x
    rw [Equiv.swap_apply_left,e]
  change Pack69 G H (univ.image (P.a ∘ σ) ∪ univ.image (b ∘ π)) _
  rwa [←image_image,←image_image,image_univ_of_surjective σ.surjective,
    image_univ_of_surjective (Finite.surjective_of_injective pi)]


set_option maxHeartbeats 3800000 in
theorem hubException (P : Hub78 G H W) (ws : W ⊆ U) (us : U ⊆ H) (mx : x ∈ P.q)
    (hi : 24 ≤ G.degree x) (cheap : Pay G H U x)
    (bad0 : ¬Joint70 G H P.q (fun _ : Fin 7 => x) (rays78 G H P.a)) :
    ∃ F ⊆ Hᶜ, 4 ≤ F.card ∧ (∀ y ∈ F, G.Adj x y ∧ ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ)) ∧
      (univ.biUnion (rays78 G H P.a)).card ≤ 4 := by
  let M := rays78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => filter_subset _ _
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',ray78 P i⟩)

  obtain ⟨F,fl,fc,see,sm⟩ := failGift us (P.sub.trans ws) P.sz mx hi cheap M mh hall
    (fun _ h => hubMiss78 P h) bad0
  refine ⟨F,fl,fc,?_,sm⟩
  intro u um
  obtain ⟨ux,no,high4⟩ := see u um
  have m := fl um
  refine ⟨(G.mem_neighborFinset _ _).mp ux,?_⟩
  change 4 ≤ (G.neighborFinset u ∩ P.q).card at high4
  have n0 : ¬G.Adj u (P.a 0) := by
    intro ad
    have ss : G.neighborFinset u ∩ P.q ⊆ {P.a 0} := by
      intro v vm
      obtain ⟨va,vq⟩ := mem_inter.mp vm
      obtain ⟨i,_,rfl⟩ := mem_image.mp vq
      cases i using Fin.cases with
      | zero => simp
      | succ j => exact False.elim (no (mem_biUnion.mpr ⟨j,mem_univ _,
          mem_filter.mpr ⟨m,ad,(G.mem_neighborFinset _ _).mp va⟩⟩))
    have := card_le_card ss
    rw [card_singleton] at this
    omega
  have ss : G.neighborFinset u ∩ P.q ⊆ P.q.erase (P.a 0) := fun v vm =>
    mem_erase.mpr ⟨fun e => n0 (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1),(mem_inter.mp vm).2⟩
  have l0 : P.a 0 ∈ P.q := mem_image_of_mem _ (mem_univ _)
  have same := eq_of_subset_of_card_le ss (by rw [card_erase_of_mem l0,P.sz];exact high4)
  refine ⟨n0,fun i => (G.mem_neighborFinset _ _).mp ?_⟩
  apply inter_subset_left (s₂ := P.q)
  rw [same]
  exact mem_erase.mpr ⟨P.ai.ne (Fin.succ_ne_zero _),mem_image_of_mem _ (mem_univ _)⟩
variable {L : I → V}
set_option maxHeartbeats 3800000 in
theorem reserve (shape : shape79 L) (rows : ∀ v ∈ W, 4 ≤ (row G Hᶜ W v).card)
    (ws : W ⊆ U) (us : U ⊆ H) (xm : x ∈ W) (hi : 24 ≤ G.degree x) (cheap : Pay G H U x)
    (o : V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ W) ∧ a o=x ∧
      Joint70 G H (univ.image a) (fun _ : Fin 7 => x) (lists80 G H a L) := by
  obtain ⟨a,ai,aw,ax,b,bi,bm⟩ := place shape rows xm o
  have q : univ.image a ⊆ U := image_subset_iff.mpr fun i _ => ws (aw i)
  have qc : (univ.image a).card=5 := by rw [card_image_of_injective _ ai];rfl
  have mx : x ∈ univ.image a := ax ▸ mem_image_of_mem a (mem_univ o)
  have hall (J : Finset I) : J.card ≤ (J.biUnion (lists80 G H a L)).card := by
    rw [← card_image_of_injective J bi]
    exact card_le_card (image_subset_iff.mpr fun i m => mem_biUnion.mpr ⟨i,m,bm i⟩)
  have low (i) : lists80 G H a L i ⊆ Hᶜ := fun _ h => (list80.mp h).1
  have bl (i) := mem_compl.mp (list80.mp (bm i)).1
  rcases shape with rfl|rfl|rfl

  · let P : Rail69 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (list80.mp (bm i)).2⟩
    refine ⟨a,ai,aw,ax,?_⟩
    by_contra bad
    have miss (u) (l : u ∈ Hᶜ) (J : Finset I) (h : u ∉ J.biUnion (lists80 G H a prev79)) :
        degIn G (univ.image a) u + (if J.card=0 then 0 else 1) ≤ 5 := by
      rw [(leq80 ..).1] at h
      have t := omit77 P J l h
      change degIn G P.q u + _ ≤ 5
      split_ifs at * <;> omega
    obtain ⟨F,fl,fc,t,_⟩ := failGift us q qc mx hi cheap _ low hall miss bad
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    obtain ⟨_,no,four⟩ := t u m
    rw [(leq80 ..).1] at no
    have z := omit77 P univ (fl m) no
    rw [show (univ : Finset I).card=4 by decide] at z
    change 4 ≤ degIn G P.q u at four
    omega

  · let P : Fork78 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (list80.mp (bm i)).2⟩
    refine ⟨a,ai,aw,ax,?_⟩
    by_contra bad
    have miss (u) (l : u ∈ Hᶜ) (J : Finset I) (h : u ∉ J.biUnion (lists80 G H a left78)) :
        degIn G (univ.image a) u + (if J.card=0 then 0 else 1) ≤ 5 := by
      rw [(leq80 ..).2] at h
      have t := omit78 P J l h
      change degIn G P.q u + _ ≤ 5
      split_ifs at * <;> omega
    obtain ⟨F,fl,fc,t,_⟩ := failGift us q qc mx hi cheap _ low hall miss bad
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    obtain ⟨_,no,four⟩ := t u m
    rw [(leq80 ..).2] at no
    have z := omit78 P univ (fl m) no
    rw [show (univ : Finset I).card=4 by decide] at z
    change 4 ≤ degIn G P.q u at four
    norm_num at z
    omega

  rw [hubLists80] at bm
  let P : Hub78 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (mem_filter.mp (bm i)).2⟩
  by_cases ok : Joint70 G H P.q (fun _ : Fin 7 => x) (rays78 G H P.a)
  · exact ⟨a,ai,aw,ax,by rw [hubLists80];exact ok⟩
  obtain ⟨F,fl,fc,t,_⟩ := hubException P ws us mx hi cheap ok
  have nz : o ≠ 0 := by
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    intro e
    have h : P.a 0=x := e ▸ ax
    exact (t u m).2.1 (h.symm ▸ (t u m).1.symm)
  obtain ⟨R,eq,away,big⟩ := turnTen82 P fl fc (fun y m => (t y m).2) x
  have rm : x ∈ R.q := eq.symm ▸ (show x ∈ P.q from mx)
  have yes : Joint70 G H R.q (fun _ : Fin 7 => x) (rays78 G H R.a) := by
    by_contra no
    obtain ⟨_,_,_,_,sm⟩ := hubException R ws us rm hi cheap no
    omega
  obtain ⟨S,so,gift⟩ := moveHub86 R rm away yes o nz
  exact ⟨S.a,S.ai,S.ah,so,by rw [hubLists80];exact gift⟩
end LKS.Round86


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round86
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 7 → V}

def Clear (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) :=
  ∀ R ⊆ H, R.card ≤ 9 → (shut70 G H R).card ≤ 5 →
    ∀ u ∈ shut70 G H R \ B, 12 ≤ (low G H u ∩ trap70 G H R).card →
      R.card=9 ∧ (shut70 G H R \ B).card ≤ 2

set_option maxHeartbeats 3800000 in
theorem openCut (mi : Reduced75 T G) (eq : H=high G k) (ka : k=24)
    (clear : Clear G H B) (qh : Q ⊆ H \ B) (qc : Q.card=5)
    (fl : F ⊆ Hᶜ) (fc : F.card=4) {r : Fin 7 → Fin n} (qr : ∀ i, r i ∈ Q)
    (gift : Pack69 G H (Q ∪ F) (fun _ : Fin 7 => x))
    (many : 2 ≤ (univ.filter fun i => r i=x).card)
    (maxi : ∀ y, (univ.filter fun i => r i=y).card ≤ (univ.filter fun i => r i=x).card) :
    Pack69 G H (Q ∪ F) r := by
  by_contra no
  obtain ⟨D,C,Z,s⟩ := (shortage69 r).mp no
  have h := clean80 s
  have bd := h.2.2.1
  have de := card_le_card (avoid80 h gift)
  have co := card_filter_add_card_filter_not (s:=(univ : Finset (Fin 7))) (fun i => r i=x)
  rw [show (univ : Finset (Fin 7)).card=7 by decide] at co
  change D.card ≤ (univ.filter fun i => ¬r i=x).card at de
  let R := Q ∪ (Z \ Q)
  have box := cage80 (qh.trans sdiff_subset) fl qr h
  have rc : R.card ≤ Q.card+(Z \ Q).card := card_union_le _ _
  have hh := minHigh75 mi eq
  obtain ⟨i,di⟩ := card_pos.mp (show 0<D.card by omega)
  have im := mem_image_of_mem r di
  have all : D.image r ⊆ shut70 G H R \ B := by
    intro u m
    obtain ⟨v,dv,rfl⟩ := mem_image.mp m
    exact mem_sdiff.mpr ⟨box.shut m,(mem_sdiff.mp (qh (qr v))).2⟩
  have t := bound75 mi eq box.subHigh (show R.card < H.card by omega) ⟨_,box.shut im⟩
  have deg : k+1 ≤ R.card + (low G H (r i)).card := (box.degree eq im).1
  have up : low G H (r i) ⊆ (F ∪ (C \ F)) ∪ (low G H (r i) ∩ trap70 G H R) := by
    intro y ym
    rcases mem_union.mp (box.near _ im ym) with l|l
    · exact mem_union_left _ l
    exact mem_union_right _ (mem_inter.mpr ⟨ym,l⟩)
  have c := (card_le_card up).trans (card_union_le ..)
  have a := card_union_le F (C \ F)
  have b := card_le_card (inter_subset_right (s₁:=low G H (r i)) (s₂:=trap70 G H R))
  change 2*H.card-n+(shut70 G H R).card+(trap70 G H R).card+1 ≤ 2*R.card at t
  have ct := card_le_card all
  have ss := card_le_card (sdiff_subset (s:=shut70 G H R) (t:=B))
  have live := card_pos.mpr (show (D.image r).Nonempty from ⟨_,im⟩)
  have mult : D.card ≤ (D.image r).card * (univ.filter fun j => r j=x).card := by
    let t y := univ.filter fun j => r j=y
    have sub : D ⊆ (D.image r).biUnion t := fun j m =>
      mem_biUnion.mpr ⟨r j,mem_image_of_mem r m,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s:=D.image r) (f:=fun y => (t y).card) (g:=fun _ => (t x).card) (fun y _ => maxi y))
  obtain ⟨nine,few⟩ := clear R box.subHigh (by omega) (by omega) _ (all im) (by omega)
  have l := mult.trans (Nat.mul_le_mul_right _ (ct.trans few))
  omega

set_option maxHeartbeats 3800000 in
theorem pivot (j : Fin 7 → V) :
    ∃ o : V, 2 ≤ (univ.filter fun i => j i=o).card ∧
      ∀ y, (univ.filter fun i => j i=y).card ≤ (univ.filter fun i => j i=o).card := by
  let p (y : V) := (univ.filter fun i => j i=y).card
  obtain ⟨o,_,m⟩ := exists_max_image univ p univ_nonempty
  refine ⟨o,?_,fun y => m y (mem_univ _)⟩
  by_contra! small
  have l := sum_le_sum (s:=(univ : Finset V)) (f:=p) (g:=fun _ => 1)
    (fun y ym => (m y ym).trans (Nat.le_of_lt_succ small))
  have sub : (univ : Finset (Fin 7)) ⊆ univ.biUnion (fun y : V => univ.filter fun i => j i=y) :=
    fun i h => mem_biUnion.mpr ⟨j i,mem_univ _,mem_filter.mpr ⟨h,rfl⟩⟩
  have bad := (card_le_card sub).trans (card_biUnion_le.trans l)
  simp [V] at bad

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
set_option maxHeartbeats 3800000 in
theorem supply (ka : k=24) (au : A.card=12)
    (red : Reduced75 T G) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (many : 9 ≤ (univ.filter fun i => T.degree i = 1).card)
    {L : I → V} (shape : shape79 L) (j : Fin 7 → V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ H) ∧
      Joint70 G H (univ.image a) (a ∘ j) (lists80 G H a L) := by
  obtain ⟨hn,med,fail⟩ := red.1
  rw [← eq] at med
  have e := card_add_card_compl A
  rw [Fintype.card_fin] at e
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have hi : ∀ i ∈ H, 2*12 ≤ G.degree i := by
    intro i h
    have := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
    omega
  have cap (X : Finset (Fin n)) (s : X ⊆ H) :
      10*X.card ≤ (∑ y ∈ Hᶜ, min 11 (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x := by
    apply clipAll77 (by decide : 8 ≤ 12) hi _ s
    intro Y ys
    have z := rectangle69 hn ht eq med part (by omega) (by omega) (by omega) fail s ys
    rwa [au,show Aᶜ.card=12+1 by omega] at z
  have full : 10*H.card ≤ ∑ y ∈ Hᶜ, min 11 (degIn G H y) := by
    simpa [degIn] using cap H Subset.rfl
  obtain ⟨B,g,bk,clear⟩ := book G H
  have hp : 0 < H.card := by omega
  have hm : Hᶜ.card ≤ H.card := by omega
  have base : 3*(H \ B).card < bill86 G Hᶜ (H \ B) ∅ := by
    by_contra! small
    obtain ⟨_,m,_⟩ := pay86 bk Subset.rfl (Finset.sdiff_self _).symm hp hm small (cap _ sdiff_subset) full
    exact notMem_empty _ m
  obtain ⟨X,xs,pay,f,g1⟩ := shave86 (show (H \ B).Nonempty by
    by_contra! z
    rw [z] at base
    simp [bill86,charge86,degIn] at base) base.le
  let W := (H \ B) \ X
  obtain ⟨x,xm,cheap⟩ := pay86 bk xs.1 rfl hp hm pay (cap _ (xs.1.trans sdiff_subset)) full
  have rows (u) (m : u ∈ W) := rowFour g1 m f
  have ws : W ⊆ H \ X := sdiff_subset_sdiff sdiff_subset Subset.rfl
  obtain ⟨o,many',maxi⟩ := pivot j
  obtain ⟨a,ai,aw,ax,b,bi,bm,gift⟩ := reserve shape rows ws sdiff_subset xm (hi x (mem_sdiff.mp (ws xm)).1) cheap o
  have ah (i) : a i ∈ H \ B := (mem_sdiff.mp (aw i)).1
  refine ⟨a,ai,fun i => (mem_sdiff.mp (ah i)).1,b,bi,bm,?_⟩
  have eqo : (univ.filter fun i => a (j i)=x) = (univ.filter fun i => j i=o) := by
    simp only [←ax,ai.eq_iff]
  apply openCut red eq ka clear (image_subset_iff.mpr (fun i _ => ah i))
    (by rw [card_image_of_injective _ ai]; rfl)
    (image_subset_iff.mpr fun i _ => (list80.mp (bm i)).1)
    (by rw [card_image_of_injective _ bi];rfl) (fun i => mem_image_of_mem a (mem_univ _)) gift
    (by rw [eqo];exact many')
  intro y
  rw [eqo]
  by_cases m : ∃ i, a i=y
  · obtain ⟨i,rfl⟩ := m
    simp only [ai.eq_iff];exact maxi i
  push Not at m
  simp [m]
end LKS.Round86


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round86
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 7 → V}

/- P248 at twelve, in the original host. -/
set_option maxHeartbeats 3800000 in
theorem twelve86 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin 25)) [DecidableRel T.Adj] (A : Finset (Fin 25))
    (hn : 0<n) (med : n ≤ 2*(high G 24).card)
    (ac : A.card=12) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 9 ≤ (univ.filter fun i => T.degree i=1).card) :
    Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (k:=24) (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨_,L,p,j,D,shape,_,no⟩ := missing79 (by decide : 6 ≤ 12) (by decide : 24=2*12)
    mi.1.1 mi.1.2.1 ht part ac two many mi.1.2.2
  obtain ⟨a,ai,ah,b,bi,bm,gift⟩ := supply rfl ac mi ht rfl part many shape j
  exact no a b ai bi ah (fun i => mem_compl.mp (list80.mp (bm i)).1)
    (fun i => (list80.mp (bm i)).2) gift
end LKS.Round86


namespace LKS.Uniform
def S (t : ℕ) := 2*t*(t+4)*(t+5)*(t+7)
def K (t : ℕ) := S t*t
def N (t : ℕ) := 3*t*(t+4)*(t+5)*(t+7)
def rate (t h m : ℕ) :=
  if h ≤ t+2 then 2*(t+5)*(t+7)*(t+1)*(2*t+2-m)
  else if h=t+3 then 2*t*(t+5)*(t+7)*(2*t+3-m)
  else if h=t+4 then 2*t*(t+4)*(t+5)*(2*t+4-m)
  else 0
def tax (t m : ℕ) := 2*t*(t+4)*(t+7)*(2*t+2-m)
def quota (t h b : ℕ) := if h ≤ t+2 then b else 0
def charge (t d e : ℕ) := min (t+4) d - (4-e)
variable {t : ℕ}
theorem sp (ht : 10 ≤ t) : 0 < S t := by unfold S; positivity
theorem ns (t : ℕ) : 2*N t=3*S t := by unfold N S;ring

set_option maxHeartbeats 4000000 in
theorem small (ht : 10 ≤ t) (w b i : ℕ) (h : w+b+i ≤ t+2) :
    w*rate t (w+b+i) (w+b)+b*tax t (w+b)+S t*min i (4-w) < K t+N t := by
  let m := w+b
  let d := t+2-m
  let j := min i (4-w)
  have e : m+d=t+2 := by unfold d m;omega
  have r : 2*t+2-(w+b)=t+d := by unfold m at e;omega
  have f : (t+4)*(t+5)*t*rate t (w+b+i) (w+b)=S t*((t+5)*(t+1)*(t+d)) := by
    unfold rate S;rw [if_pos h,r];ring
  have g : (t+4)*(t+5)*t*tax t (w+b)=S t*((t+4)*t*(t+d)) := by
    unfold tax S;rw [r];ring
  have A : m*(t+d)+d*d=t*(t+2)+2*d := by nlinarith only [congrArg (fun x => x*(t+d)) e]
  have B : 2*((t+5)*(t+1)*w*(t+d)+(t+4)*t*b*(t+d)+(t+4)*(t+5)*t*j) <
      (t+4)*(t+5)*t*(2*t+3) := by
    by_cases hw : 4 ≤ w
    · have z : j=0 := by unfold j;omega
      have l : m*(t+d) ≤ (t+1)^2 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ t by omega),Nat.le_mul_self d]
      have v : 2*((t+1)^2*(t+1)) < (t+4)*t*(2*t+3) := by nlinarith
      have y : (t+4)*t ≤ (t+5)*(t+1) := by nlinarith
      rw [z]
      unfold m at l
      nlinarith only [Nat.mul_le_mul_right (b*(t+d)) y,Nat.mul_le_mul_left (2*((t+5)*(t+1))) l,
        Nat.mul_lt_mul_of_pos_left v (show 0<t+5 by omega)]
    have dj : j ≤ d := by unfold j d m;omega
    have wj : w+j ≤ 4 := by unfold j;omega
    have u : m*(t+d)+6*j+8 ≤ t*(t+2)+24 := by
      by_cases v : d ≤ 4
      · nlinarith [Nat.mul_le_mul (show 0 ≤ 4-d by omega) (show 0 ≤ 4-d by omega),show d+(4-d)=4 by omega,
          congrArg (fun x => x*x) (show d+(4-d)=4 by omega)]
      nlinarith [Nat.mul_le_mul (show 4 ≤ d by omega) (show 4 ≤ d by omega)]
    have v : m*(t+d)+5*w+(t+5)*j+8 ≤ t*(t+2)+(t+5)*4 := by
      nlinarith [Nat.mul_le_mul (show 11 ≤ t+5 by omega) (show j ≤ 4 by omega)]
    have p : (2*t+5)*(t+d) ≤ 5*((t+4)*t) := by nlinarith [Nat.mul_le_mul_left (2*t+5) (show d≤t+2 by omega)]
    have q : 2*(t*(t+2)+(t+5)*4) < (t+5)*(2*t+3)+16 := by nlinarith
    unfold m at v
    nlinarith only [Nat.mul_le_mul_left w p,Nat.mul_le_mul_left (2*((t+4)*t)) v,
      Nat.mul_lt_mul_of_pos_left q (show 0<(t+4)*t by positivity)]
  change _ + S t*j < _
  apply Nat.lt_of_mul_lt_mul_left (a:=2*((t+4)*(t+5)*t))
  unfold K
  nlinarith only [Nat.mul_lt_mul_of_pos_left B (sp ht),congrArg (fun x => w*x) f,
    congrArg (fun x => b*x) g,congrArg (fun x => (t+4)*(t+5)*t*x) (ns t)]
end LKS.Uniform

namespace LKS.Uniform
variable {t : ℕ}
set_option maxHeartbeats 5000000 in
theorem ticket (ht : 10 ≤ t) (w b i : ℕ) :
    let m := w+b
    let h := m+i
    w*rate t h m + quota t h b*tax t m + S t*min (t+4) i + N t*min (t+4) h <
      K t+N t*(t+3)+S t*charge t i w := by
  dsimp only
  have z : min (t+4) i ≤ charge t i w + min i (4-w) := by unfold charge;omega
  have l := Nat.mul_le_mul_left (S t) z
  have ss := sp ht
  have ns' := ns t
  by_cases a : w+b+i ≤ t+2
  · rw [quota,if_pos a]
    have p := Nat.mul_le_mul_left (N t) (show min (t+4) (w+b+i) ≤ t+2 by omega)
    nlinarith only [small ht w b i a,p,l]
  rw [quota,if_neg a,zero_mul]
  let j := min i (4-w)
  have q : 4 ≤ w ∧ j=0 ∨ w+j ≤ 4 := by unfold j;omega
  have f : w*(2*t+3-(w+b))+j*(t+4) < t*(t+4) := by
    rcases q with ⟨_,rfl'⟩|u
    · rw [rfl',zero_mul]
      by_cases h : 2*t+3 < w+b
      · rw [show 2*t+3-(w+b)=0 by omega];simp;positivity
      have e : 2*t+3-(w+b)+(w+b)=2*t+3 := by omega
      nlinarith [congrArg (fun x => w*x) e,sq_nonneg (2*(w:ℤ)-2*(t:ℤ)-3)]
    have p := Nat.mul_le_mul_left w (show 2*t+3-(w+b) ≤ (t+4)+t by omega)
    nlinarith [Nat.mul_le_mul_right (t+4) u,Nat.mul_le_mul_right t (show w ≤ 4 by omega)]
  unfold K
  by_cases a' : w+b+i=t+3
  · rw [rate,if_neg a,if_pos a',show min (t+4) (w+b+i)=t+3 by omega]
    have e := Nat.mul_lt_mul_of_pos_left f (show 0<2*t*(t+5)*(t+7) by positivity)
    unfold j at e
    unfold S at *
    nlinarith only [e,l]
  by_cases a'' : w+b+i=t+4
  · rw [rate,if_neg a,if_neg a',if_pos a'',show min (t+4) (w+b+i)=t+4 by omega]
    have g : 2*(w*(2*t+4-(w+b))+j*(t+7))+3*(t+7)<2*t*(t+7) := by
      rcases q with ⟨_,v⟩|u
      · rw [v]
        have e : 2*t+4-(w+b)+(w+b)=2*t+4 := by omega
        nlinarith [congrArg (fun x => w*x) e,sq_nonneg ((w:ℤ)-(t:ℤ)-2)]
      have p := Nat.mul_le_mul_left w (show 2*t+4-(w+b) ≤ (t+7)+t by omega)
      nlinarith [Nat.mul_le_mul_right (t+7) u,Nat.mul_le_mul_right t (show w ≤ 4 by omega)]
    have e := Nat.mul_lt_mul_of_pos_left g (show 0<2*t*(t+4)*(t+5) by positivity)
    unfold j at e
    unfold S at *
    nlinarith only [e,l,ns']
  rw [rate,if_neg a,if_neg a',if_neg a'',show min (t+4) (w+b+i)=t+4 by omega]
  nlinarith only [l,ns',ss,Nat.mul_le_mul_left (S t) (show min i (4-w) + 6 ≤ t by omega)]
end LKS.Uniform

namespace LKS.Uniform
set_option maxHeartbeats 5000000 in
theorem prices {t : ℕ} (ht : 10 ≤ t) (h m c : ℕ) (mh : m ≤ h) :
    (h ≤ t+2 → m+c ≤ t+2 → (t+1)*(K t+S t*c) ≤ t*(t+4)*rate t h m) ∧
    (h ≤ t+3 → m+c ≤ t+3 → K t+S t*c ≤ (t+4)*rate t h m) ∧
    (h ≤ t+4 → m+c ≤ t+4 → K t+S t*c ≤ (t+7)*rate t h m) := by
  have a (v : h ≤ t+2) : t*(t+4)*rate t h m=S t*((t+1)*(2*t+2-m)) := by
    unfold rate S;rw [if_pos v];ring
  have b (v : h ≤ t+3) : S t*(2*t+3-m) ≤ (t+4)*rate t h m := by
    by_cases u : h ≤ t+2
    · apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
      have e := Nat.mul_le_mul_left (S t) (show t*(2*t+3-m) ≤ (t+1)*(2*t+2-m) by
        rw [show 2*t+3-m=(2*t+2-m)+1 by omega]
        nlinarith [show t ≤ 2*t+2-m by omega])
      nlinarith only [e,a u]
    unfold rate S;rw [if_neg u,if_pos (show h=t+3 by omega)];exact le_of_eq (by ring)
  unfold K
  refine ⟨?_,?_,?_⟩
  · intro v u
    rw [a v]
    nlinarith only [Nat.mul_le_mul_left (S t*(t+1)) (show t+c ≤ 2*t+2-m by omega)]
  · intro v u
    nlinarith only [b v,Nat.mul_le_mul_left (S t) (show t+c ≤ 2*t+3-m by omega)]
  intro v u
  have ss := Nat.mul_le_mul_left (S t) (show t+c ≤ 2*t+4-m by omega)
  by_cases l : h ≤ t+3
  · have d := Nat.mul_le_mul_left (S t) (show t ≤ 2*t+3-m by omega)
    have r := Nat.mul_le_mul_left (S t) (show t+c ≤ 2*t+3-m+1 by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0<t+4 by omega)
    nlinarith only [d,r,b l,Nat.mul_le_mul_left (S t) ht,Nat.mul_le_mul_left (rate t h m) ht,
      Nat.mul_le_mul_left 3 (b l),Nat.mul_le_mul_left t (b l),
      Nat.mul_le_mul_left (S t) (show (t+4)*(t+c) ≤ (t+7)*(2*t+3-m) by
        nlinarith [Nat.mul_le_mul_left (t+4) (show t+c ≤ 2*t+3-m+1 by omega),show t≤2*t+3-m by omega]),
      Nat.mul_le_mul_left (t+7) (b l),Nat.mul_le_mul_left (S t) (show t+c ≤ 2*t+3-m+1 by omega)]
  rw [rate,if_neg (show ¬h≤t+2 by omega),if_neg (show h≠t+3 by omega),if_pos (show h=t+4 by omega)]
  unfold S at *
  nlinarith only [ss]
end LKS.Uniform

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Uniform
open scoped Classical
variable {t n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin t → V}
variable {A L X F : Finset (Fin n)}
def bill (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L X W : Finset (Fin n)) :=
  ∑ y ∈ L, charge t (degIn G X y) (degIn G W y)

set_option maxHeartbeats 2600000 in
theorem chainU (s : A ⊆ W) (d : Disjoint X W) :
    bill t G L (X ∪ A) (W \ A) ≤ bill t G L X W + bill t G L A (W \ A) := by
  unfold bill
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [degIn_union_of_disjoint G (d.mono_right s)]
  have := degIn_sdiff_add G s y
  unfold charge
  omega

set_option maxHeartbeats 2600000 in
theorem shaveU (ne : H.Nonempty)
    (ok : 3*H.card ≤ bill t G L H ∅) :
    ∃ X ⊂ H, bill t G L X (H \ X) ≤ 3*X.card ∧
    3*(H \ X).card ≤ bill t G L (H \ X) ∅ ∧
    ∀ A ⊂ H \ X, A.Nonempty → 3*A.card < bill t G L A ((H \ X) \ A) := by
  let P := H.powerset.filter fun X => X ⊂ H ∧ bill t G L X (H \ X) ≤ 3*X.card
  have nil : (∅ : Finset (Fin n)) ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_ssubset.mpr ne,?_⟩
    simp [bill,charge,degIn]
  obtain ⟨X,h,mx⟩ := exists_max_image P card ⟨_,nil⟩
  obtain ⟨_,sub,b⟩ := mem_filter.mp h
  have add (A : Finset (Fin n)) (asub : A ⊆ H \ X) :
      bill t G L (X ∪ A) (H \ (X ∪ A)) ≤ 3*X.card + bill t G L A ((H \ X) \ A) := by
    rw [show H \ (X ∪ A)=(H \ X) \ A by ext; simp; tauto]
    exact (chainU asub sdiff_disjoint.symm).trans (Nat.add_le_add_right b _)
  refine ⟨X,sub,b,?_,?_⟩
  · have e := add _ Subset.rfl
    rw [union_comm,sdiff_union_of_subset sub.1,sdiff_self,sdiff_self] at e
    change bill t G L H ∅ ≤ 3*X.card + bill t G L (H \ X) ∅ at e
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
theorem rowFour (pay : ∀ A ⊂ W, A.Nonempty → 3*A.card < bill t G L A (W \ A))
    (m : x ∈ W) (ne : 3*W.card ≤ bill t G L W ∅) : 4 ≤ (row G L W x).card := by
  have sub := singleton_subset_iff.mpr m
  have p : ({x} : Finset _) ⊂ W := by
    refine ⟨sub,fun h => ?_⟩
    have e := Subset.antisymm h sub
    rw [e,card_singleton] at ne
    have z : bill t G L {x} ∅ = 0 := by
      apply sum_eq_zero
      intro y _
      have l : degIn G {x} y ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
      unfold charge
      rw [show degIn G ∅ y=0 by simp [degIn]]
      omega
    omega
  have b := pay _ p (singleton_nonempty _)
  have e : bill t G L {x} (W \ {x}) ≤ (row G L W x).card := by
    unfold bill row
    rw [show G.neighborFinset x ∩ heavy G L W =
      L.filter fun y => G.Adj y x ∧ 5 ≤ degIn G W y by
        ext; simp [heavy,G.adj_comm];tauto,card_filter]
    apply sum_le_sum
    intro y _
    have t := degIn_sdiff_add G sub y
    have u : degIn G {x} y = if G.Adj y x then 1 else 0 := by
      rw [degIn_eq_filter, filter_singleton];split <;> simp
    unfold charge
    by_cases e : G.Adj y x
    · rw [if_pos e] at u
      simp only [e,true_and]; split <;> omega
    · rw [if_neg e] at u
      omega
  rw [card_singleton] at b
  omega


end LKS.Uniform

open LKS.Round86
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Uniform
open scoped Classical
variable {t n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin t → V}
abbrev Label (n : ℕ) := Fin n → Finset (Fin n)
variable {g : Label n}
def mark (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (g : Label n) (u y : Fin n) :=
  G.Adj u y ∧ zone62 G H y ⊆ g u
noncomputable def debits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) (y : Fin n) :=
  B.filter (fun u => mark G H g u y)
structure Book (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) : Prop where
  sub : B ⊆ H
  labels : ∀ u ∈ B, u ∈ shut70 G H (g u) ∧ (g u).card ≤ t+2 ∧
    t+5 ≤ (Hᶜ.filter (mark G H g u)).card
set_option maxHeartbeats 3800000 in
theorem book (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    ∃ B g, Book t G H B g ∧
      ∀ R ⊆ H, R.card ≤ t+2 → 
        ∀ u ∈ shut70 G H R \ B, t+5 ≤ (low G H u ∩ trap70 G H R).card →
          False := by
  let S := H.powerset.filter fun B => ∃ g, Book t G H B g
  have nil : ∅ ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => ∅,empty_subset _,by simp⟩

  obtain ⟨B,m,maxi⟩ := exists_max_image S card ⟨_,nil⟩
  obtain ⟨_,g,bk⟩ := mem_filter.mp m
  refine ⟨B,g,bk,?_⟩
  intro R rh rc u um many
  obtain ⟨ur,out⟩ := mem_sdiff.mp um

  let g' := update g u R
  have sub : insert u B ⊆ H := insert_subset (rh (mem_filter.mp ur).1) bk.sub
  have nb : Book t G H (insert u B) g' := by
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
end LKS.Uniform

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Uniform
open scoped Classical
variable {t n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin t → V}
variable {g : Label n}
def Pay (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H U : Finset (Fin n)) (x : Fin n) :=
  (∑ y ∈ G.neighborFinset x ∩ Hᶜ, rate t (degIn G H y) (degIn G U y)) <
    K t+S t*degIn G (H \ U) x

set_option maxHeartbeats 3800000 in
theorem budgetB (bk : Book t G H B g) (xx : X ⊆ H) :
    K t*B.card+S t*(∑ u ∈ B, degIn G X u) ≤
      ∑ y ∈ Hᶜ, quota t (degIn G H y) (degIn G B y) * tax t (degIn G (H \ X) y) := by
  let A (u : Fin n) := Hᶜ.filter (mark G H g u)
  let fee (y : Fin n) := tax t (degIn G (H \ X) y)
  have each (u) (m : u ∈ B) : K t+S t*degIn G X u ≤ ∑ y ∈ A u, fee y := by
    obtain ⟨sh,sz,l⟩ := bk.labels u m
    have count : (A u).card*(K t+S t*degIn G X u) ≤ (∑ y ∈ A u, (t+5)*fee y) := by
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
      have v := Nat.mul_le_mul_left (S t) (show t+degIn G X u ≤ 2*t+2-degIn G (H \ X) y by omega)
      unfold fee tax K S at *
      nlinarith only [v]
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
  apply Nat.mul_le_mul_right
  change (debits G H B g y).card ≤ _
  have q : debits G H B g y ⊆ G.neighborFinset y ∩ B := by
    intro u um
    obtain ⟨m,h,_⟩ := mem_filter.mp um
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,m⟩
  have l : (debits G H B g y).card ≤ degIn G B y := card_le_card q
  unfold quota
  split
  · exact l
  apply le_of_eq
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro u um
  obtain ⟨m,_,p⟩ := mem_filter.mp um
  have h : degIn G H y ≤ t+2 := (card_le_card p).trans (bk.labels u m).2.1
  omega

set_option maxHeartbeats 3800000 in
theorem payU (ht : 10 ≤ t) (bk : Book t G H B g) (xs : X ⊆ H \ B) (wh : W=(H \ B) \ X)
    (hp : 0<H.card) (med : Hᶜ.card ≤ H.card) (bl : bill t G Hᶜ X W ≤ 3*X.card)
    (cap : (t+3)*X.card ≤ (∑ y ∈ Hᶜ, min (t+4) (degIn G X y)) + ∑ u ∈ X, degIn G (H \ X) u)
    (full : (t+3)*H.card ≤ ∑ y ∈ Hᶜ, min (t+4) (degIn G H y)) :
    ∃ x ∈ W, Pay t G H (H \ X) x := by
  have xx := xs.trans sdiff_subset
  have base := budgetB bk xx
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
      (∑ y ∈ Hᶜ, degIn G W y * rate t (degIn G H y) (degIn G (H \ X) y)) +
      (∑ y ∈ Hᶜ, quota t (degIn G H y) (degIn G B y) * tax t (degIn G (H \ X) y)) +
      S t*(∑ y ∈ Hᶜ, min (t+4) (degIn G X y)) + N t*(∑ y ∈ Hᶜ, min (t+4) (degIn G H y)) <
      (K t+N t*(t+3))*Hᶜ.card+S t*bill t G Hᶜ X W := by
    unfold LKS.Uniform.bill
    rw [show (K t+N t*(t+3))*Hᶜ.card=∑ _ ∈ Hᶜ,(K t+N t*(t+3):ℕ) by simp [mul_comm],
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
  have score : K t*W.card+S t*(∑ u ∈ W, degIn G X u) ≤
      ∑ y ∈ Hᶜ, degIn G W y * rate t (degIn G H y) (degIn G (H \ X) y) := by
    unfold Pay at no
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
  have g := Nat.mul_le_mul_left (K t+N t*(t+3)) med
  unfold K at *
  nlinarith only [g,colsum,base,score,Nat.mul_le_mul_left (S t) bl,
    Nat.mul_le_mul_left (S t) cap,Nat.mul_le_mul_left (N t) full,
    congrArg (fun v => S t*t*v) q]
end LKS.Uniform

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Uniform
open scoped Classical
variable {t n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin t → V}

set_option maxHeartbeats 3800000 in
theorem failGift (ht : 10 ≤ t) (ws : W ⊆ H) (qs : Q ⊆ W) (qc : Q.card=5) (mx : x ∈ Q) (hi : 2*(t+5) ≤ G.degree x)
    (cheap : Pay t G H W x) (M : I → Finset (Fin n)) (mh : ∀ i, M i ⊆ Hᶜ)
    (hall : ∀ J : Finset I, J.card ≤ (J.biUnion M).card)
    (miss : ∀ u ∈ Hᶜ, ∀ J : Finset I, u ∉ J.biUnion M → degIn G Q u + (if J.card=0 then 0 else 1) ≤ 5)
    (bad0 : ¬Joint70 G H Q (fun _ : Fin t => x) M) :
    ∃ F ⊆ Hᶜ, 4 ≤ F.card ∧ (∀ y ∈ F, y ∈ G.neighborFinset x ∧ y ∉ univ.biUnion M ∧ 4 ≤ degIn G Q y) ∧
      (univ.biUnion M).card ≤ 4 := by
  by_contra goal
  apply bad0
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H Q x v)
  by_contra! bad
  rw [Fintype.card_fin] at bad
  change Z.card+B.card < J.card+t at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+(t-1) := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ t-1 := by omega
  have out (u v : Fin n) (t : Offer57 G H Q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ Q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ Q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [qc] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (qs l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : t+7 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have per (U : Finset (Fin n)) (us : U ⊆ H) (u) (hu : u ∈ F) : degIn G U u ≤ degIn G Q u+(E ∩ U).card ∧
      u ∉ J.biUnion M := by
    obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
    have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
    have inc : G.neighborFinset u ∩ U ⊆ (G.neighborFinset u ∩ Q) ∪ (E ∩ U) := by
      intro v h
      obtain ⟨vu,vw⟩ := mem_inter.mp h
      by_cases vq : v ∈ Q
      · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
      refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
      by_contra vz
      exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
        fun z => mem_compl.mp m (ws (qs z)),us vw,vq,.inr
        ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
    exact ⟨(card_le_card inc).trans (card_union_le _ _),fun t => ub (mem_union_left _ t)⟩

  let K := LKS.Uniform.K t+S t*A.card
  let fee (y : Fin n) := rate t (degIn G H y) (degIn G W y)
  have spent : (∑ y ∈ F, fee y) < K := lt_of_le_of_lt (sum_le_sum_of_subset fsub) cheap
  have ew := card_sdiff_add_card_inter E W
  have aw := card_le_card ax
  have sm : J.card ≤ 4 := card_le_univ _
  have both (y) (ym : y ∈ F) :
      degIn G H y ≤ degIn G Q y+E.card ∧ degIn G W y+A.card ≤ degIn G Q y+E.card ∧
      y ∉ J.biUnion M ∧ degIn G Q y + (if J.card=0 then 0 else 1) ≤ 5 := by
    obtain ⟨l,u⟩ := per W ws y ym
    have p := (per H Subset.rfl y ym).1
    have e := card_le_card (inter_subset_left (s₁:=E) (s₂:=H))
    exact ⟨by omega,by omega,u,miss y (mem_inter.mp (fsub ym)).2 J u⟩
  have cost (y : Fin n) := prices ht (degIn G H y) (degIn G W y) A.card
    (card_le_card (inter_subset_inter (Subset.refl _) ws))
  have kp : 0<K := by unfold K LKS.Uniform.K;have := sp ht;positivity
  have stop (d : ℕ) (dc : d ≤ F.card) (ok : ∀ y ∈ F, K ≤ d*fee y) : False := by
    have z := sum_le_sum ok
    rw [sum_const,smul_eq_mul,← mul_sum] at z
    exact spent.not_ge (Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ dc).trans z)
      (by by_contra! e; obtain ⟨y,ym⟩ := card_pos.mp (show 0<F.card by omega);have := ok y ym;rw [show d=0 by omega,zero_mul] at this;omega))
  have nz : J.card ≠ 0 := by
    intro e
    apply stop (t+7) (by omega)
    intro y m
    obtain ⟨a,b,_,u⟩ := both y m
    exact (cost y).2.2 (by split_ifs at u; omega) (by split_ifs at u; omega)
  have ten (y) (m : y ∈ F) : K ≤ (t+4)*fee y := by
    obtain ⟨a,b,_,u⟩ := both y m
    rw [if_neg nz] at u
    exact (cost y).2.1 (by omega) (by omega)
  have jc : J.card=4 := by by_contra e;exact stop (t+4) (by omega) ten
  have all : J=univ := eq_univ_of_card J (by rw [jc];decide)
  let V := F.filter fun y => t+3 ≤ degIn G H y ∨ t+3 ≤ degIn G W y+A.card
  have vs : V ⊆ F := filter_subset _ _
  have big : 4 ≤ V.card := by
    by_contra! small
    have a : ∀ y ∈ F \ V, (t+1)*K ≤ t*(t+4)*fee y := by
      intro y ym
      have g : ¬(t+3 ≤ degIn G H y ∨ t+3 ≤ degIn G W y+A.card) :=
        fun e => (mem_sdiff.mp ym).2 (mem_filter.mpr ⟨(mem_sdiff.mp ym).1,e⟩)
      exact (cost y).1 (by omega) (by omega)
    have b := sum_le_sum a
    have c := sum_le_sum (s:=V) (fun y m => ten y (vs m))
    rw [sum_const,smul_eq_mul,← mul_sum,mul_left_comm] at b
    rw [sum_const,smul_eq_mul,← mul_sum] at c
    have d := sum_sdiff (f:=fee) vs
    have l := Nat.mul_le_mul_right K (show t*(t+4) ≤ (t+1)*(F \ V).card+t*V.card by
      rw [card_sdiff_of_subset vs];nlinarith [congrArg (fun x => (t+1)*x) (Nat.sub_add_cancel (card_le_card vs)),Nat.mul_le_mul_left (t+1) (show t+3 ≤ F.card by omega)])
    rw [add_mul,mul_assoc,mul_assoc] at l
    nlinarith only [Nat.mul_lt_mul_of_pos_left spent (show 0<t*(t+4) by positivity),b,d,l,Nat.mul_le_mul_left t c,congrArg (fun x => t*(t+4)*x) d]
  have see (u) (m : u ∈ V) : 4 ≤ degIn G Q u ∧ t-1 ≤ E.card := by
    obtain ⟨a,b,_,l⟩ := both u (vs m)
    rw [if_neg nz] at l
    have := (mem_filter.mp m).2
    omega
  apply goal
  refine ⟨V,vs.trans (fsub.trans inter_subset_right),big,?_,?_⟩
  · intro u m
    exact ⟨(mem_inter.mp (fsub (vs m))).1,all ▸ (both u (vs m)).2.2.1,(see u m).1⟩
  have sub : univ.biUnion M ⊆ D := by
    intro u m
    obtain ⟨i,t,l⟩ := mem_biUnion.mp m
    exact mem_inter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨i,all.symm ▸ t,l⟩),mh i l⟩
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < V.card by omega)
  have := (see u m).2
  exact (card_le_card sub).trans (by omega)
end LKS.Uniform

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Uniform
open scoped Classical
variable {t n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin t → V}
set_option maxHeartbeats 3800000 in
theorem moveHubU (P : Hub78 G H W) (mx : x ∈ P.q) (away : x ≠ P.a 0)
    (old : Joint70 G H P.q (fun _ : Fin t => x) (rays78 G H P.a)) (i : Fin 5) (ne : i ≠ 0) :
    ∃ R : Hub78 G H W, R.a i=x ∧ Joint70 G H R.q (fun _ : Fin t => x) (rays78 G H R.a) := by
  obtain ⟨j,_,e⟩ := mem_image.mp mx
  have nz : j ≠ 0 := fun g => away (e.symm.trans (congrArg P.a g))
  let σ := Equiv.swap i j
  have f : σ 0=0 := Equiv.swap_apply_of_ne_of_ne ne.symm nz.symm
  have step (l : Fin 4) : ∃ t : Fin 4, σ l.succ=t.succ := by
    have o : σ l.succ ≠ 0 := fun h => Fin.succ_ne_zero l (σ.injective (h.trans f.symm))
    revert o
    generalize σ l.succ=m
    cases m using Fin.cases with
    | zero => simp
    | succ t => exact fun _ => ⟨t,rfl⟩
  choose π ep using step
  have pi : Injective π := fun l m z => Fin.succ_injective _ (σ.injective (by rw [ep,ep,z]))
  obtain ⟨b,bi,bl,pack⟩ := old
  have ed (l) : G.Adj ((b ∘ π) l) ((P.a ∘ σ) 0) ∧ G.Adj ((b ∘ π) l) ((P.a ∘ σ) l.succ) := by
    simp only [comp_apply,f,ep]
    exact (mem_filter.mp (bl (π l))).2
  let R : Hub78 G H W := ⟨P.a ∘ σ,b ∘ π,P.ai.comp σ.injective,bi.comp pi,fun l => P.ah _,
    fun l => mem_compl.mp (mem_filter.mp (bl (π l))).1,ed⟩
  refine ⟨R,?_,R.c,R.ci,ray78 R,?_⟩
  · change P.a (σ i)=x
    rw [Equiv.swap_apply_left,e]
  change Pack69 G H (univ.image (P.a ∘ σ) ∪ univ.image (b ∘ π)) _
  rwa [←image_image,←image_image,image_univ_of_surjective σ.surjective,
    image_univ_of_surjective (Finite.surjective_of_injective pi)]


set_option maxHeartbeats 3800000 in
theorem hubException (ht : 10 ≤ t) (P : Hub78 G H W) (ws : W ⊆ U) (us : U ⊆ H) (mx : x ∈ P.q)
    (hi : 2*(t+5) ≤ G.degree x) (cheap : Pay t G H U x)
    (bad0 : ¬Joint70 G H P.q (fun _ : Fin t => x) (rays78 G H P.a)) :
    ∃ F ⊆ Hᶜ, 4 ≤ F.card ∧ (∀ y ∈ F, G.Adj x y ∧ ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ)) ∧
      (univ.biUnion (rays78 G H P.a)).card ≤ 4 := by
  let M := rays78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => filter_subset _ _
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',ray78 P i⟩)

  obtain ⟨F,fl,fc,see,sm⟩ := failGift ht us (P.sub.trans ws) P.sz mx hi cheap M mh hall
    (fun _ h => hubMiss78 P h) bad0
  refine ⟨F,fl,fc,?_,sm⟩
  intro u um
  obtain ⟨ux,no,high4⟩ := see u um
  have m := fl um
  refine ⟨(G.mem_neighborFinset _ _).mp ux,?_⟩
  change 4 ≤ (G.neighborFinset u ∩ P.q).card at high4
  have n0 : ¬G.Adj u (P.a 0) := by
    intro ad
    have ss : G.neighborFinset u ∩ P.q ⊆ {P.a 0} := by
      intro v vm
      obtain ⟨va,vq⟩ := mem_inter.mp vm
      obtain ⟨i,_,rfl⟩ := mem_image.mp vq
      cases i using Fin.cases with
      | zero => simp
      | succ j => exact False.elim (no (mem_biUnion.mpr ⟨j,mem_univ _,
          mem_filter.mpr ⟨m,ad,(G.mem_neighborFinset _ _).mp va⟩⟩))
    have := card_le_card ss
    rw [card_singleton] at this
    omega
  have ss : G.neighborFinset u ∩ P.q ⊆ P.q.erase (P.a 0) := fun v vm =>
    mem_erase.mpr ⟨fun e => n0 (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1),(mem_inter.mp vm).2⟩
  have l0 : P.a 0 ∈ P.q := mem_image_of_mem _ (mem_univ _)
  have same := eq_of_subset_of_card_le ss (by rw [card_erase_of_mem l0,P.sz];exact high4)
  refine ⟨n0,fun i => (G.mem_neighborFinset _ _).mp ?_⟩
  apply inter_subset_left (s₂ := P.q)
  rw [same]
  exact mem_erase.mpr ⟨P.ai.ne (Fin.succ_ne_zero _),mem_image_of_mem _ (mem_univ _)⟩
variable {L : I → V}
set_option maxHeartbeats 3800000 in
theorem reserve (ht : 10 ≤ t) (shape : shape79 L) (rows : ∀ v ∈ W, 4 ≤ (row G Hᶜ W v).card)
    (ws : W ⊆ U) (us : U ⊆ H) (xm : x ∈ W) (hi : 2*(t+5) ≤ G.degree x) (cheap : Pay t G H U x)
    (o : V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ W) ∧ a o=x ∧
      Joint70 G H (univ.image a) (fun _ : Fin t => x) (lists80 G H a L) := by
  obtain ⟨a,ai,aw,ax,b,bi,bm⟩ := LKS.Round86.place shape rows xm o
  have q : univ.image a ⊆ U := image_subset_iff.mpr fun i _ => ws (aw i)
  have qc : (univ.image a).card=5 := by rw [card_image_of_injective _ ai];rfl
  have mx : x ∈ univ.image a := ax ▸ mem_image_of_mem a (mem_univ o)
  have hall (J : Finset I) : J.card ≤ (J.biUnion (lists80 G H a L)).card := by
    rw [← card_image_of_injective J bi]
    exact card_le_card (image_subset_iff.mpr fun i m => mem_biUnion.mpr ⟨i,m,bm i⟩)
  have low (i) : lists80 G H a L i ⊆ Hᶜ := fun _ h => (list80.mp h).1
  have bl (i) := mem_compl.mp (list80.mp (bm i)).1
  rcases shape with rfl|rfl|rfl

  · let P : Rail69 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (list80.mp (bm i)).2⟩
    refine ⟨a,ai,aw,ax,?_⟩
    by_contra bad
    have miss (u) (l : u ∈ Hᶜ) (J : Finset I) (h : u ∉ J.biUnion (lists80 G H a prev79)) :
        degIn G (univ.image a) u + (if J.card=0 then 0 else 1) ≤ 5 := by
      rw [(leq80 ..).1] at h
      have t := omit77 P J l h
      change degIn G P.q u + _ ≤ 5
      split_ifs at * <;> omega
    obtain ⟨F,fl,fc,t,_⟩ := failGift ht us q qc mx hi cheap _ low hall miss bad
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    obtain ⟨_,no,four⟩ := t u m
    rw [(leq80 ..).1] at no
    have z := omit77 P univ (fl m) no
    rw [show (univ : Finset I).card=4 by decide] at z
    change 4 ≤ degIn G P.q u at four
    omega

  · let P : Fork78 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (list80.mp (bm i)).2⟩
    refine ⟨a,ai,aw,ax,?_⟩
    by_contra bad
    have miss (u) (l : u ∈ Hᶜ) (J : Finset I) (h : u ∉ J.biUnion (lists80 G H a left78)) :
        degIn G (univ.image a) u + (if J.card=0 then 0 else 1) ≤ 5 := by
      rw [(leq80 ..).2] at h
      have t := omit78 P J l h
      change degIn G P.q u + _ ≤ 5
      split_ifs at * <;> omega
    obtain ⟨F,fl,fc,t,_⟩ := failGift ht us q qc mx hi cheap _ low hall miss bad
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    obtain ⟨_,no,four⟩ := t u m
    rw [(leq80 ..).2] at no
    have z := omit78 P univ (fl m) no
    rw [show (univ : Finset I).card=4 by decide] at z
    change 4 ≤ degIn G P.q u at four
    norm_num at z
    omega

  rw [hubLists80] at bm
  let P : Hub78 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (mem_filter.mp (bm i)).2⟩
  by_cases ok : Joint70 G H P.q (fun _ : Fin t => x) (rays78 G H P.a)
  · exact ⟨a,ai,aw,ax,by rw [hubLists80];exact ok⟩
  obtain ⟨F,fl,fc,col,_⟩ := hubException ht P ws us mx hi cheap ok
  have nz : o ≠ 0 := by
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    intro e
    have h : P.a 0=x := e ▸ ax
    exact (col u m).2.1 (h.symm ▸ (col u m).1.symm)
  obtain ⟨R,eq,away,big⟩ := turnTen82 P fl fc (fun y m => (col y m).2) x
  have rm : x ∈ R.q := eq.symm ▸ (show x ∈ P.q from mx)
  have yes : Joint70 G H R.q (fun _ : Fin t => x) (rays78 G H R.a) := by
    by_contra no
    obtain ⟨_,_,_,_,sm⟩ := hubException ht R ws us rm hi cheap no
    omega
  obtain ⟨S,so,gift⟩ := moveHubU R rm away yes o nz
  exact ⟨S.a,S.ai,S.ah,so,by rw [hubLists80];exact gift⟩
end LKS.Uniform

open LKS.Round86 (low)
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Uniform
open scoped Classical
variable {t n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin t → V}

def Clear (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) :=
  ∀ R ⊆ H, R.card ≤ t+2 →
    ∀ u ∈ shut70 G H R \ B, t+5 ≤ (low G H u ∩ trap70 G H R).card →
      False

set_option maxHeartbeats 3800000 in
theorem openCut (mi : Reduced75 T G) (eq : H=high G k) (ka : k=2*(t+5))
    (clear : Clear t G H B) (qh : Q ⊆ H \ B) (qc : Q.card=5)
    (fl : F ⊆ Hᶜ) (fc : F.card=4) {r : Fin t → Fin n} (qr : ∀ i, r i ∈ Q)
    (gift : Pack69 G H (Q ∪ F) (fun _ : Fin t => x))
    (many : 2 ≤ (univ.filter fun i => r i=x).card) :
    Pack69 G H (Q ∪ F) r := by
  by_contra no
  obtain ⟨D,C,Z,s⟩ := (shortage69 r).mp no
  have h := clean80 s
  have bd := h.2.2.1
  have de := card_le_card (avoid80 h gift)
  have co := card_filter_add_card_filter_not (s:=(univ : Finset (Fin t))) (fun i => r i=x)
  rw [card_univ,Fintype.card_fin] at co
  change D.card ≤ (univ.filter fun i => ¬r i=x).card at de
  let R := Q ∪ (Z \ Q)
  have box := cage80 (qh.trans sdiff_subset) fl qr h
  have rc : R.card ≤ Q.card+(Z \ Q).card := card_union_le _ _
  have hh := minHigh75 mi eq
  obtain ⟨i,di⟩ := card_pos.mp (show 0<D.card by omega)
  have im := mem_image_of_mem r di
  have all : D.image r ⊆ shut70 G H R \ B := by
    intro u m
    obtain ⟨v,dv,rfl⟩ := mem_image.mp m
    exact mem_sdiff.mpr ⟨box.shut m,(mem_sdiff.mp (qh (qr v))).2⟩
  have deg : k+1 ≤ R.card + (low G H (r i)).card := (box.degree eq im).1
  have up : low G H (r i) ⊆ (F ∪ (C \ F)) ∪ (low G H (r i) ∩ trap70 G H R) := by
    intro y ym
    rcases mem_union.mp (box.near _ im ym) with l|l
    · exact mem_union_left _ l
    exact mem_union_right _ (mem_inter.mpr ⟨ym,l⟩)
  have c := (card_le_card up).trans (card_union_le ..)
  have a := card_union_le F (C \ F)
  exact clear R box.subHigh (by omega) _ (all im) (by omega)

set_option maxHeartbeats 3800000 in
theorem pivot (sz : 10 ≤ t) (j : Fin t → V) :
    ∃ o : V, 2 ≤ (univ.filter fun i => j i=o).card ∧
      ∀ y, (univ.filter fun i => j i=y).card ≤ (univ.filter fun i => j i=o).card := by
  let p (y : V) := (univ.filter fun i => j i=y).card
  obtain ⟨o,_,m⟩ := exists_max_image univ p univ_nonempty
  refine ⟨o,?_,fun y => m y (mem_univ _)⟩
  by_contra! small
  have l := sum_le_sum (s:=(univ : Finset V)) (f:=p) (g:=fun _ => 1)
    (fun y ym => (m y ym).trans (Nat.le_of_lt_succ small))
  have sub : (univ : Finset (Fin t)) ⊆ univ.biUnion (fun y : V => univ.filter fun i => j i=y) :=
    fun i h => mem_biUnion.mpr ⟨j i,mem_univ _,mem_filter.mpr ⟨h,rfl⟩⟩
  have bad := (card_le_card sub).trans (card_biUnion_le.trans l)
  simp [V] at bad
  omega

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
set_option maxHeartbeats 3800000 in
theorem supply (sz : 10 ≤ t) (ka : k=2*(t+5)) (au : A.card=t+5)
    (red : Reduced75 T G) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (many : t+2 ≤ (univ.filter fun i => T.degree i = 1).card)
    {L : I → V} (shape : shape79 L) (j : Fin t → V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ H) ∧
      Joint70 G H (univ.image a) (a ∘ j) (lists80 G H a L) := by
  obtain ⟨hn,med,fail⟩ := red.1
  rw [← eq] at med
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
  obtain ⟨B,g,bk,clear⟩ := book t G H
  have hp : 0 < H.card := by omega
  have hm : Hᶜ.card ≤ H.card := by omega
  have base : 3*(H \ B).card < bill t G Hᶜ (H \ B) ∅ := by
    by_contra! small
    obtain ⟨_,m,_⟩ := payU sz bk Subset.rfl (Finset.sdiff_self _).symm hp hm small (cap _ sdiff_subset) full
    exact notMem_empty _ m
  obtain ⟨X,xs,pay,f,g1⟩ := shaveU (show (H \ B).Nonempty by
    by_contra! z
    rw [z] at base
    simp [bill,charge,degIn] at base) base.le
  let W := (H \ B) \ X
  obtain ⟨x,xm,cheap⟩ := payU sz bk xs.1 rfl hp hm pay (cap _ (xs.1.trans sdiff_subset)) full
  have rows (u) (m : u ∈ W) := rowFour g1 m f
  have ws : W ⊆ H \ X := sdiff_subset_sdiff sdiff_subset Subset.rfl
  obtain ⟨o,many',maxi⟩ := pivot sz j
  obtain ⟨a,ai,aw,ax,b,bi,bm,gift⟩ := reserve sz shape rows ws sdiff_subset xm (hi x (mem_sdiff.mp (ws xm)).1) cheap o
  have ah (i) : a i ∈ H \ B := (mem_sdiff.mp (aw i)).1
  refine ⟨a,ai,fun i => (mem_sdiff.mp (ah i)).1,b,bi,bm,?_⟩
  have eqo : (univ.filter fun i => a (j i)=x) = (univ.filter fun i => j i=o) := by
    simp only [←ax,ai.eq_iff]
  apply openCut red eq ka clear (image_subset_iff.mpr (fun i _ => ah i))
    (by rw [card_image_of_injective _ ai]; rfl)
    (image_subset_iff.mpr fun i _ => (list80.mp (bm i)).1)
    (by rw [card_image_of_injective _ bi];rfl) (fun i => mem_image_of_mem a (mem_univ _)) gift
    (by rw [eqo];exact many')
end LKS.Uniform

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Uniform
open scoped Classical
variable {t n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin t → V}

/- P248 at all sizes from fifteen, in the original host. -/
set_option maxHeartbeats 3800000 in
theorem large {a : ℕ} (sz : 15 ≤ a) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0<n) (med : n ≤ 2*(high G (2*a)).card)
    (ac : A.card=a) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i=1).card) :
    Nonempty (T.Copy G) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ a by omega)
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (k:=2*(t+5)) (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨_,L,p,j,D,shape,_,no⟩ := missing79 (by omega : 6 ≤ t+5) (rfl : 2*(t+5)=2*(t+5))
    mi.1.1 mi.1.2.1 ht part ac two many mi.1.2.2
  obtain ⟨a,ai,ah,b,bi,bm,gift⟩ := supply (t:=t) (by omega) rfl ac mi ht rfl part many shape j
  exact no a b ai bi ah (fun i => mem_compl.mp (list80.mp (bm i)).1)
    (fun i => (list80.mp (bm i)).2) gift
end LKS.Uniform

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid13
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 8 → V}
variable {A L X F : Finset (Fin n)}
def charge86 (d e : ℕ) := min 12 d - (4-e)
def bill86 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L X W : Finset (Fin n)) :=
  ∑ y ∈ L, charge86 (degIn G X y) (degIn G W y)

set_option maxHeartbeats 2600000 in
theorem chain86 (s : A ⊆ W) (d : Disjoint X W) :
    bill86 G L (X ∪ A) (W \ A) ≤ bill86 G L X W + bill86 G L A (W \ A) := by
  unfold bill86
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [degIn_union_of_disjoint G (d.mono_right s)]
  have := degIn_sdiff_add G s y
  unfold charge86
  omega

set_option maxHeartbeats 2600000 in
theorem shave86 (ne : H.Nonempty)
    (ok : 3*H.card ≤ bill86 G L H ∅) :
    ∃ X ⊂ H, bill86 G L X (H \ X) ≤ 3*X.card ∧
    3*(H \ X).card ≤ bill86 G L (H \ X) ∅ ∧
    ∀ A ⊂ H \ X, A.Nonempty → 3*A.card < bill86 G L A ((H \ X) \ A) := by
  let P := H.powerset.filter fun X => X ⊂ H ∧ bill86 G L X (H \ X) ≤ 3*X.card
  have nil : (∅ : Finset (Fin n)) ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_ssubset.mpr ne,?_⟩
    simp [bill86,charge86,degIn]
  obtain ⟨X,h,mx⟩ := exists_max_image P card ⟨_,nil⟩
  obtain ⟨_,sub,b⟩ := mem_filter.mp h
  have add (A : Finset (Fin n)) (asub : A ⊆ H \ X) :
      bill86 G L (X ∪ A) (H \ (X ∪ A)) ≤ 3*X.card + bill86 G L A ((H \ X) \ A) := by
    rw [show H \ (X ∪ A)=(H \ X) \ A by ext; simp; tauto]
    exact (chain86 asub sdiff_disjoint.symm).trans (Nat.add_le_add_right b _)
  refine ⟨X,sub,b,?_,?_⟩
  · have e := add _ Subset.rfl
    rw [union_comm,sdiff_union_of_subset sub.1,sdiff_self,sdiff_self] at e
    change bill86 G L H ∅ ≤ 3*X.card + bill86 G L (H \ X) ∅ at e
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
theorem rowFour (pay : ∀ A ⊂ W, A.Nonempty → 3*A.card < bill86 G L A (W \ A))
    (m : x ∈ W) (ne : 3*W.card ≤ bill86 G L W ∅) : 4 ≤ (row G L W x).card := by
  have sub := singleton_subset_iff.mpr m
  have p : ({x} : Finset _) ⊂ W := by
    refine ⟨sub,fun h => ?_⟩
    have e := Subset.antisymm h sub
    rw [e,card_singleton] at ne
    have z : bill86 G L {x} ∅ = 0 := by
      apply sum_eq_zero
      intro y _
      have l : degIn G {x} y ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
      unfold charge86
      rw [show degIn G ∅ y=0 by simp [degIn]]
      omega
    omega
  have b := pay _ p (singleton_nonempty _)
  have e : bill86 G L {x} (W \ {x}) ≤ (row G L W x).card := by
    unfold bill86 row
    rw [show G.neighborFinset x ∩ heavy G L W =
      L.filter fun y => G.Adj y x ∧ 5 ≤ degIn G W y by
        ext; simp [heavy,G.adj_comm];tauto,card_filter]
    apply sum_le_sum
    intro y _
    have t := degIn_sdiff_add G sub y
    have u : degIn G {x} y = if G.Adj y x then 1 else 0 := by
      rw [degIn_eq_filter, filter_singleton];split <;> simp
    unfold charge86
    by_cases e : G.Adj y x
    · rw [if_pos e] at u
      simp only [e,true_and]; split <;> omega
    · rw [if_neg e] at u
      omega
  rw [card_singleton] at b
  omega


abbrev low (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (x : Fin n) := zone62 G Hᶜ x
end LKS.Mid13

namespace LKS.Mid13

def rate (h m : ℕ) : ℕ :=
  if h ≤ 10 then (9*(8000+1000*min 7 (10-m))+95)/96
  else if h=11 then (8000+1000*min 7 (11-m)+11)/12
  else if h=12 then (8000+1000*min 7 (12-m)+14)/15
  else 0

def tax (m : ℕ) := (8000+1000*(10-m)+12)/13

def quota (h b : ℕ) := if h < 10 then b else if h=10 then min b 4 else 0

set_option maxHeartbeats 40000000 in
theorem prices (h m c : ℕ) (hc : c ≤ 7) (mh : m ≤ h) :
    (h ≤ 10 → m+c ≤ 10 → 9*(8000+1000*c) ≤ 96*rate h m) ∧
    (h ≤ 11 → m+c ≤ 11 → 8000+1000*c ≤ 12*rate h m) ∧
    (h ≤ 12 → m+c ≤ 12 → 8000+1000*c ≤ 15*rate h m) := by
  unfold rate
  split_ifs <;> omega

set_option maxHeartbeats 40000000 in
theorem ticket (w b i : ℕ) :
    let m := w+b
    let h := m+i
    w*rate h m + quota h b*tax m + 1000*min 12 i + 1100*min 12 h ≤
      7900+1100*11+1000*charge86 i w := by
  dsimp only
  by_cases h : 12 < w+b+i
  · have e : rate (w+b+i) (w+b)=0 := by unfold rate;split_ifs <;> omega
    have q : quota (w+b+i) b=0 := by unfold quota;split_ifs <;> omega
    rw [e,q,mul_zero,zero_mul]
    unfold charge86
    omega
  have all : ∀ x y z : Fin 13,
      x.val *rate (x.val+y.val+z.val) (x.val+y.val) +
      quota (x.val+y.val+z.val) y.val*tax (x.val+y.val) + 1000*min 12 z.val +
      1100*min 12 (x.val+y.val+z.val) ≤ 7900+1100*11+1000*charge86 z.val x.val := by
    set_option maxRecDepth 8000 in decide +kernel
  exact all ⟨w,by omega⟩ ⟨b,by omega⟩ ⟨i,by omega⟩
end LKS.Mid13

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid13
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 8 → V}
abbrev Label (n : ℕ) := Fin n → Finset (Fin n)
variable {g : Label n}
def mark (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (g : Label n) (u y : Fin n) :=
  G.Adj u y ∧ zone62 G H y ⊆ g u
noncomputable def debits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) (y : Fin n) :=
  B.filter (fun u => mark G H g u y)
structure Book (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) : Prop where
  sub : B ⊆ H
  labels : ∀ u ∈ B, u ∈ shut70 G H (g u) ∧ (g u).card ≤ 10 ∧
    13 ≤ (Hᶜ.filter (mark G H g u)).card
  lim : ∀ y ∈ Hᶜ, degIn G H y=10 → (debits G H B g y).card ≤ 4

set_option maxHeartbeats 3800000 in
theorem book (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    ∃ B g, Book G H B g ∧
      ∀ R ⊆ H, R.card ≤ 10 → (shut70 G H R).card ≤ 6 →
        ∀ u ∈ shut70 G H R \ B, 13 ≤ (low G H u ∩ trap70 G H R).card →
          R.card=10 ∧ (shut70 G H R \ B).card ≤ 2 := by
  let S := H.powerset.filter fun B => ∃ g, Book G H B g
  have nil : ∅ ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => ∅,empty_subset _,by simp,?_⟩
    simp [debits]
  obtain ⟨B,m,maxi⟩ := exists_max_image S card ⟨_,nil⟩
  obtain ⟨_,g,bk⟩ := mem_filter.mp m
  refine ⟨B,g,bk,?_⟩
  intro R rh rc sc u um many
  obtain ⟨ur,out⟩ := mem_sdiff.mp um
  by_contra bad
  let g' := update g u R
  have sub : insert u B ⊆ H := insert_subset (rh (mem_filter.mp ur).1) bk.sub
  have nb : Book G H (insert u B) g' := by
    refine ⟨sub,?_,?_⟩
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
    intro y yl size
    have s : debits G H (insert u B) g' y ⊆ insert u (debits G H B g y) := by
      intro i h
      obtain ⟨im,aa⟩ := mem_filter.mp h
      by_cases ne : i=u
      · exact mem_insert.mpr (.inl ne)
      exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_insert.mp im).resolve_left ne,aa.1,
        by simpa [g',ne] using aa.2⟩)
    by_cases mu : u ∈ debits G H (insert u B) g' y
    · have a := (mem_filter.mp mu).2.2
      rw [show g' u=R from update_self ..] at a
      change (zone62 G H y).card=10 at size
      have eq := eq_of_subset_of_card_le a (by omega)
      have few : debits G H B g y ⊆ shut70 G H R ∩ B := by
        intro i h
        obtain ⟨im,_,ih⟩ := mem_filter.mp h
        obtain ⟨l,k,_⟩ := bk.labels i im
        have t := eq_of_subset_of_card_le ih (by omega)
        rw [←t,eq] at l
        exact mem_inter.mpr ⟨l,im⟩
      have t := card_sdiff_add_card_inter (shut70 G H R) B
      have l := card_le_card few
      have j := (card_le_card s).trans (card_insert_le ..)
      rw [eq] at size
      omega
    exact (card_le_card (show debits G H (insert u B) g' y ⊆ debits G H B g y from
      fun i im => (mem_insert.mp (s im)).resolve_left (fun e => mu (e ▸ im)))).trans (bk.lim y yl size)
  have l := maxi (insert u B) (mem_filter.mpr ⟨mem_powerset.mpr sub,g',nb⟩)
  rw [card_insert_of_notMem out] at l
  omega
end LKS.Mid13

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid13
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 8 → V}
variable {g : Label n}
def Pay (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H U : Finset (Fin n)) (x : Fin n) :=
  (∑ y ∈ G.neighborFinset x ∩ Hᶜ, rate (degIn G H y) (degIn G U y)) <
    8000+1000*degIn G (H \ U) x

set_option maxHeartbeats 3800000 in
theorem budgetB (bk : Book G H B g) (xx : X ⊆ H) :
    8000*B.card+1000*(∑ u ∈ B, degIn G X u) ≤
      ∑ y ∈ Hᶜ, quota (degIn G H y) (degIn G B y) * tax (degIn G (H \ X) y) := by
  let A (u : Fin n) := Hᶜ.filter (mark G H g u)
  let t (y : Fin n) := tax (degIn G (H \ X) y)
  have each (u) (m : u ∈ B) : 8000+1000*degIn G X u ≤ ∑ y ∈ A u, t y := by
    obtain ⟨sh,sz,l⟩ := bk.labels u m
    have count : (A u).card*(8000+1000*degIn G X u) ≤ (∑ y ∈ A u, 13*t y) := by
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
      unfold t tax
      omega
    rw [← mul_sum] at count
    have b := (Nat.mul_le_mul_right _ l).trans count
    exact Nat.le_of_mul_le_mul_left b (by decide)
  have e := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm B.card,← mul_sum] at e
  apply e.trans
  unfold A
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y yl
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  change (debits G H B g y).card ≤ _
  have q : debits G H B g y ⊆ G.neighborFinset y ∩ B := by
    intro u um
    obtain ⟨m,h,_⟩ := mem_filter.mp um
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,m⟩
  have l : (debits G H B g y).card ≤ degIn G B y := card_le_card q
  unfold quota
  split
  · exact l
  split
  · next h => exact le_min l (bk.lim y yl h)
  apply le_of_eq
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro u um
  obtain ⟨m,_,p⟩ := mem_filter.mp um
  have h : degIn G H y ≤ 10 := (card_le_card p).trans (bk.labels u m).2.1
  omega

set_option maxHeartbeats 3800000 in
theorem pay86 (bk : Book G H B g) (xs : X ⊆ H \ B) (wh : W=(H \ B) \ X)
    (hp : 0<H.card) (med : Hᶜ.card ≤ H.card) (bill : bill86 G Hᶜ X W ≤ 3*X.card)
    (cap : 11*X.card ≤ (∑ y ∈ Hᶜ, min 12 (degIn G X y)) + ∑ u ∈ X, degIn G (H \ X) u)
    (full : 11*H.card ≤ ∑ y ∈ Hᶜ, min 12 (degIn G H y)) :
    ∃ x ∈ W, Pay G H (H \ X) x := by
  have xx := xs.trans sdiff_subset
  have base := budgetB bk xx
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
      (∑ y ∈ Hᶜ, degIn G W y * rate (degIn G H y) (degIn G (H \ X) y)) +
      (∑ y ∈ Hᶜ, quota (degIn G H y) (degIn G B y) * tax (degIn G (H \ X) y)) +
      1000*(∑ y ∈ Hᶜ, min 12 (degIn G X y)) + 1100*(∑ y ∈ Hᶜ, min 12 (degIn G H y)) ≤
      (7900+1100*11)*Hᶜ.card+1000*bill86 G Hᶜ X W := by
    unfold bill86
    rw [show (7900+1100*11)*Hᶜ.card=∑ _ ∈ Hᶜ,(7900+1100*11:ℕ) by simp [mul_comm],
      mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    have z := ticket (degIn G W y) (degIn G B y) (degIn G X y)
    dsimp only at z
    rwa [e,degIn_sdiff_add G xx] at z
  by_contra! no
  have score : 8000*W.card+1000*(∑ u ∈ W, degIn G X u) ≤
      ∑ y ∈ Hᶜ, degIn G W y * rate (degIn G H y) (degIn G (H \ X) y) := by
    unfold Pay at no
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
  omega

end LKS.Mid13

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid13
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 8 → V}

set_option maxHeartbeats 3800000 in
theorem failGift (ws : W ⊆ H) (qs : Q ⊆ W) (qc : Q.card=5) (mx : x ∈ Q) (hi : 26 ≤ G.degree x)
    (cheap : Pay G H W x) (M : I → Finset (Fin n)) (mh : ∀ i, M i ⊆ Hᶜ)
    (hall : ∀ J : Finset I, J.card ≤ (J.biUnion M).card)
    (miss : ∀ u ∈ Hᶜ, ∀ J : Finset I, u ∉ J.biUnion M → degIn G Q u + (if J.card=0 then 0 else 1) ≤ 5)
    (bad0 : ¬Joint70 G H Q (fun _ : Fin 8 => x) M) :
    ∃ F ⊆ Hᶜ, 4 ≤ F.card ∧ (∀ y ∈ F, y ∈ G.neighborFinset x ∧ y ∉ univ.biUnion M ∧ 4 ≤ degIn G Q y) ∧
      (univ.biUnion M).card ≤ 4 := by
  by_contra goal
  apply bad0
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H Q x v)
  by_contra! bad
  change Z.card+B.card < J.card+8 at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+7 := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ 7 := by omega
  have out (u v : Fin n) (t : Offer57 G H Q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ Q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ Q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [qc] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (qs l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : 15 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have per (U : Finset (Fin n)) (us : U ⊆ H) (u) (hu : u ∈ F) : degIn G U u ≤ degIn G Q u+(E ∩ U).card ∧
      u ∉ J.biUnion M := by
    obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
    have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
    have inc : G.neighborFinset u ∩ U ⊆ (G.neighborFinset u ∩ Q) ∪ (E ∩ U) := by
      intro v h
      obtain ⟨vu,vw⟩ := mem_inter.mp h
      by_cases vq : v ∈ Q
      · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
      refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
      by_contra vz
      exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
        fun z => mem_compl.mp m (ws (qs z)),us vw,vq,.inr
        ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
    exact ⟨(card_le_card inc).trans (card_union_le _ _),fun t => ub (mem_union_left _ t)⟩

  let K := 8000+1000*A.card
  let t (y : Fin n) := rate (degIn G H y) (degIn G W y)
  have spent : (∑ y ∈ F, t y) < K := lt_of_le_of_lt (sum_le_sum_of_subset fsub) cheap
  have ew := card_sdiff_add_card_inter E W
  have aw := card_le_card ax
  have sm : J.card ≤ 4 := card_le_univ _
  have both (y) (ym : y ∈ F) :
      degIn G H y ≤ degIn G Q y+E.card ∧ degIn G W y+A.card ≤ degIn G Q y+E.card ∧
      y ∉ J.biUnion M ∧ degIn G Q y + (if J.card=0 then 0 else 1) ≤ 5 := by
    obtain ⟨l,u⟩ := per W ws y ym
    have p := (per H Subset.rfl y ym).1
    have e := card_le_card (inter_subset_left (s₁:=E) (s₂:=H))
    exact ⟨by omega,by omega,u,miss y (mem_inter.mp (fsub ym)).2 J u⟩
  have cost (y : Fin n) := prices (degIn G H y) (degIn G W y) A.card (by omega)
    (card_le_card (inter_subset_inter (Subset.refl _) ws))
  have kp : 0<K := by unfold K;omega
  have stop (d : ℕ) (dc : d ≤ F.card) (ok : ∀ y ∈ F, K ≤ d*t y) : False := by
    have z := sum_le_sum ok
    rw [sum_const,smul_eq_mul,← mul_sum] at z
    exact spent.not_ge (Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ dc).trans z)
      (by by_contra! e; obtain ⟨y,ym⟩ := card_pos.mp (show 0<F.card by omega);have := ok y ym;rw [show d=0 by omega,zero_mul] at this;omega))
  have nz : J.card ≠ 0 := by
    intro e
    apply stop 15 (by omega)
    intro y m
    obtain ⟨a,b,_,u⟩ := both y m
    exact (cost y).2.2 (by split_ifs at u; omega) (by split_ifs at u; omega)
  have ten (y) (m : y ∈ F) : K ≤ 12*t y := by
    obtain ⟨a,b,_,u⟩ := both y m
    rw [if_neg nz] at u
    exact (cost y).2.1 (by omega) (by omega)
  have jc : J.card=4 := by by_contra e;exact stop 12 (by omega) ten
  have all : J=univ := eq_univ_of_card J (by rw [jc];decide)
  let V := F.filter fun y => 11 ≤ degIn G H y ∨ 11 ≤ degIn G W y+A.card
  have vs : V ⊆ F := filter_subset _ _
  have big : 4 ≤ V.card := by
    by_contra! small
    have a : ∀ y ∈ F \ V, 9*K ≤ 96*t y := by
      intro y ym
      have g : ¬(11 ≤ degIn G H y ∨ 11 ≤ degIn G W y+A.card) :=
        fun e => (mem_sdiff.mp ym).2 (mem_filter.mpr ⟨(mem_sdiff.mp ym).1,e⟩)
      exact (cost y).1 (by omega) (by omega)
    have b := sum_le_sum a
    have c := sum_le_sum (s:=V) (fun y m => ten y (vs m))
    rw [sum_const,smul_eq_mul,← mul_sum,mul_left_comm] at b
    rw [sum_const,smul_eq_mul,← mul_sum] at c
    have d := sum_sdiff (f:=t) vs
    have l := Nat.mul_le_mul_right K (show 96 ≤ 9*(F \ V).card+8*V.card by
      rw [card_sdiff_of_subset vs];omega)
    rw [add_mul,mul_assoc,mul_assoc] at l
    omega
  have see (u) (m : u ∈ V) : 4 ≤ degIn G Q u ∧ 7 ≤ E.card := by
    obtain ⟨a,b,_,l⟩ := both u (vs m)
    rw [if_neg nz] at l
    have := (mem_filter.mp m).2
    omega
  apply goal
  refine ⟨V,vs.trans (fsub.trans inter_subset_right),big,?_,?_⟩
  · intro u m
    exact ⟨(mem_inter.mp (fsub (vs m))).1,all ▸ (both u (vs m)).2.2.1,(see u m).1⟩
  have sub : univ.biUnion M ⊆ D := by
    intro u m
    obtain ⟨i,t,l⟩ := mem_biUnion.mp m
    exact mem_inter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨i,all.symm ▸ t,l⟩),mh i l⟩
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < V.card by omega)
  have := (see u m).2
  exact (card_le_card sub).trans (by omega)
end LKS.Mid13

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid13
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 8 → V}
set_option maxHeartbeats 3800000 in
theorem moveHub86 (P : Hub78 G H W) (mx : x ∈ P.q) (away : x ≠ P.a 0)
    (old : Joint70 G H P.q (fun _ : Fin 8 => x) (rays78 G H P.a)) (i : Fin 5) (ne : i ≠ 0) :
    ∃ R : Hub78 G H W, R.a i=x ∧ Joint70 G H R.q (fun _ : Fin 8 => x) (rays78 G H R.a) := by
  obtain ⟨j,_,e⟩ := mem_image.mp mx
  have nz : j ≠ 0 := fun g => away (e.symm.trans (congrArg P.a g))
  let σ := Equiv.swap i j
  have f : σ 0=0 := Equiv.swap_apply_of_ne_of_ne ne.symm nz.symm
  have step (l : Fin 4) : ∃ t : Fin 4, σ l.succ=t.succ := by
    have o : σ l.succ ≠ 0 := fun h => Fin.succ_ne_zero l (σ.injective (h.trans f.symm))
    revert o
    generalize σ l.succ=m
    cases m using Fin.cases with
    | zero => simp
    | succ t => exact fun _ => ⟨t,rfl⟩
  choose π ep using step
  have pi : Injective π := fun l m z => Fin.succ_injective _ (σ.injective (by rw [ep,ep,z]))
  obtain ⟨b,bi,bl,pack⟩ := old
  have ed (l) : G.Adj ((b ∘ π) l) ((P.a ∘ σ) 0) ∧ G.Adj ((b ∘ π) l) ((P.a ∘ σ) l.succ) := by
    simp only [comp_apply,f,ep]
    exact (mem_filter.mp (bl (π l))).2
  let R : Hub78 G H W := ⟨P.a ∘ σ,b ∘ π,P.ai.comp σ.injective,bi.comp pi,fun l => P.ah _,
    fun l => mem_compl.mp (mem_filter.mp (bl (π l))).1,ed⟩
  refine ⟨R,?_,R.c,R.ci,ray78 R,?_⟩
  · change P.a (σ i)=x
    rw [Equiv.swap_apply_left,e]
  change Pack69 G H (univ.image (P.a ∘ σ) ∪ univ.image (b ∘ π)) _
  rwa [←image_image,←image_image,image_univ_of_surjective σ.surjective,
    image_univ_of_surjective (Finite.surjective_of_injective pi)]


set_option maxHeartbeats 3800000 in
theorem hubException (P : Hub78 G H W) (ws : W ⊆ U) (us : U ⊆ H) (mx : x ∈ P.q)
    (hi : 26 ≤ G.degree x) (cheap : Pay G H U x)
    (bad0 : ¬Joint70 G H P.q (fun _ : Fin 8 => x) (rays78 G H P.a)) :
    ∃ F ⊆ Hᶜ, 4 ≤ F.card ∧ (∀ y ∈ F, G.Adj x y ∧ ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ)) ∧
      (univ.biUnion (rays78 G H P.a)).card ≤ 4 := by
  let M := rays78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => filter_subset _ _
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',ray78 P i⟩)

  obtain ⟨F,fl,fc,see,sm⟩ := failGift us (P.sub.trans ws) P.sz mx hi cheap M mh hall
    (fun _ h => hubMiss78 P h) bad0
  refine ⟨F,fl,fc,?_,sm⟩
  intro u um
  obtain ⟨ux,no,high4⟩ := see u um
  have m := fl um
  refine ⟨(G.mem_neighborFinset _ _).mp ux,?_⟩
  change 4 ≤ (G.neighborFinset u ∩ P.q).card at high4
  have n0 : ¬G.Adj u (P.a 0) := by
    intro ad
    have ss : G.neighborFinset u ∩ P.q ⊆ {P.a 0} := by
      intro v vm
      obtain ⟨va,vq⟩ := mem_inter.mp vm
      obtain ⟨i,_,rfl⟩ := mem_image.mp vq
      cases i using Fin.cases with
      | zero => simp
      | succ j => exact False.elim (no (mem_biUnion.mpr ⟨j,mem_univ _,
          mem_filter.mpr ⟨m,ad,(G.mem_neighborFinset _ _).mp va⟩⟩))
    have := card_le_card ss
    rw [card_singleton] at this
    omega
  have ss : G.neighborFinset u ∩ P.q ⊆ P.q.erase (P.a 0) := fun v vm =>
    mem_erase.mpr ⟨fun e => n0 (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1),(mem_inter.mp vm).2⟩
  have l0 : P.a 0 ∈ P.q := mem_image_of_mem _ (mem_univ _)
  have same := eq_of_subset_of_card_le ss (by rw [card_erase_of_mem l0,P.sz];exact high4)
  refine ⟨n0,fun i => (G.mem_neighborFinset _ _).mp ?_⟩
  apply inter_subset_left (s₂ := P.q)
  rw [same]
  exact mem_erase.mpr ⟨P.ai.ne (Fin.succ_ne_zero _),mem_image_of_mem _ (mem_univ _)⟩
variable {L : I → V}
set_option maxHeartbeats 3800000 in
theorem reserve (shape : shape79 L) (rows : ∀ v ∈ W, 4 ≤ (row G Hᶜ W v).card)
    (ws : W ⊆ U) (us : U ⊆ H) (xm : x ∈ W) (hi : 26 ≤ G.degree x) (cheap : Pay G H U x)
    (o : V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ W) ∧ a o=x ∧
      Joint70 G H (univ.image a) (fun _ : Fin 8 => x) (lists80 G H a L) := by
  obtain ⟨a,ai,aw,ax,b,bi,bm⟩ := LKS.Round86.place shape rows xm o
  have q : univ.image a ⊆ U := image_subset_iff.mpr fun i _ => ws (aw i)
  have qc : (univ.image a).card=5 := by rw [card_image_of_injective _ ai];rfl
  have mx : x ∈ univ.image a := ax ▸ mem_image_of_mem a (mem_univ o)
  have hall (J : Finset I) : J.card ≤ (J.biUnion (lists80 G H a L)).card := by
    rw [← card_image_of_injective J bi]
    exact card_le_card (image_subset_iff.mpr fun i m => mem_biUnion.mpr ⟨i,m,bm i⟩)
  have low (i) : lists80 G H a L i ⊆ Hᶜ := fun _ h => (list80.mp h).1
  have bl (i) := mem_compl.mp (list80.mp (bm i)).1
  rcases shape with rfl|rfl|rfl

  · let P : Rail69 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (list80.mp (bm i)).2⟩
    refine ⟨a,ai,aw,ax,?_⟩
    by_contra bad
    have miss (u) (l : u ∈ Hᶜ) (J : Finset I) (h : u ∉ J.biUnion (lists80 G H a prev79)) :
        degIn G (univ.image a) u + (if J.card=0 then 0 else 1) ≤ 5 := by
      rw [(leq80 ..).1] at h
      have t := omit77 P J l h
      change degIn G P.q u + _ ≤ 5
      split_ifs at * <;> omega
    obtain ⟨F,fl,fc,t,_⟩ := failGift us q qc mx hi cheap _ low hall miss bad
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    obtain ⟨_,no,four⟩ := t u m
    rw [(leq80 ..).1] at no
    have z := omit77 P univ (fl m) no
    rw [show (univ : Finset I).card=4 by decide] at z
    change 4 ≤ degIn G P.q u at four
    omega

  · let P : Fork78 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (list80.mp (bm i)).2⟩
    refine ⟨a,ai,aw,ax,?_⟩
    by_contra bad
    have miss (u) (l : u ∈ Hᶜ) (J : Finset I) (h : u ∉ J.biUnion (lists80 G H a left78)) :
        degIn G (univ.image a) u + (if J.card=0 then 0 else 1) ≤ 5 := by
      rw [(leq80 ..).2] at h
      have t := omit78 P J l h
      change degIn G P.q u + _ ≤ 5
      split_ifs at * <;> omega
    obtain ⟨F,fl,fc,t,_⟩ := failGift us q qc mx hi cheap _ low hall miss bad
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    obtain ⟨_,no,four⟩ := t u m
    rw [(leq80 ..).2] at no
    have z := omit78 P univ (fl m) no
    rw [show (univ : Finset I).card=4 by decide] at z
    change 4 ≤ degIn G P.q u at four
    norm_num at z
    omega

  rw [hubLists80] at bm
  let P : Hub78 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (mem_filter.mp (bm i)).2⟩
  by_cases ok : Joint70 G H P.q (fun _ : Fin 8 => x) (rays78 G H P.a)
  · exact ⟨a,ai,aw,ax,by rw [hubLists80];exact ok⟩
  obtain ⟨F,fl,fc,t,_⟩ := hubException P ws us mx hi cheap ok
  have nz : o ≠ 0 := by
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    intro e
    have h : P.a 0=x := e ▸ ax
    exact (t u m).2.1 (h.symm ▸ (t u m).1.symm)
  obtain ⟨R,eq,away,big⟩ := turnTen82 P fl fc (fun y m => (t y m).2) x
  have rm : x ∈ R.q := eq.symm ▸ (show x ∈ P.q from mx)
  have yes : Joint70 G H R.q (fun _ : Fin 8 => x) (rays78 G H R.a) := by
    by_contra no
    obtain ⟨_,_,_,_,sm⟩ := hubException R ws us rm hi cheap no
    omega
  obtain ⟨S,so,gift⟩ := moveHub86 R rm away yes o nz
  exact ⟨S.a,S.ai,S.ah,so,by rw [hubLists80];exact gift⟩
end LKS.Mid13

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid13
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 8 → V}

def Clear (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) :=
  ∀ R ⊆ H, R.card ≤ 10 → (shut70 G H R).card ≤ 6 →
    ∀ u ∈ shut70 G H R \ B, 13 ≤ (low G H u ∩ trap70 G H R).card →
      R.card=10 ∧ (shut70 G H R \ B).card ≤ 2

set_option maxHeartbeats 3800000 in
theorem openCut (mi : Reduced75 T G) (eq : H=high G k) (ka : k=26)
    (clear : Clear G H B) (qh : Q ⊆ H \ B) (qc : Q.card=5)
    (fl : F ⊆ Hᶜ) (fc : F.card=4) {r : Fin 8 → Fin n} (qr : ∀ i, r i ∈ Q)
    (gift : Pack69 G H (Q ∪ F) (fun _ : Fin 8 => x))
    (many : 2 ≤ (univ.filter fun i => r i=x).card)
    (maxi : ∀ y, (univ.filter fun i => r i=y).card ≤ (univ.filter fun i => r i=x).card) :
    Pack69 G H (Q ∪ F) r := by
  by_contra no
  obtain ⟨D,C,Z,s⟩ := (shortage69 r).mp no
  have h := clean80 s
  have bd := h.2.2.1
  have de := card_le_card (avoid80 h gift)
  have co := card_filter_add_card_filter_not (s:=(univ : Finset (Fin 8))) (fun i => r i=x)
  rw [show (univ : Finset (Fin 8)).card=8 by decide] at co
  change D.card ≤ (univ.filter fun i => ¬r i=x).card at de
  let R := Q ∪ (Z \ Q)
  have box := cage80 (qh.trans sdiff_subset) fl qr h
  have rc : R.card ≤ Q.card+(Z \ Q).card := card_union_le _ _
  have hh := minHigh75 mi eq
  obtain ⟨i,di⟩ := card_pos.mp (show 0<D.card by omega)
  have im := mem_image_of_mem r di
  have all : D.image r ⊆ shut70 G H R \ B := by
    intro u m
    obtain ⟨v,dv,rfl⟩ := mem_image.mp m
    exact mem_sdiff.mpr ⟨box.shut m,(mem_sdiff.mp (qh (qr v))).2⟩
  have t := bound75 mi eq box.subHigh (show R.card < H.card by omega) ⟨_,box.shut im⟩
  have deg : k+1 ≤ R.card + (low G H (r i)).card := (box.degree eq im).1
  have up : low G H (r i) ⊆ (F ∪ (C \ F)) ∪ (low G H (r i) ∩ trap70 G H R) := by
    intro y ym
    rcases mem_union.mp (box.near _ im ym) with l|l
    · exact mem_union_left _ l
    exact mem_union_right _ (mem_inter.mpr ⟨ym,l⟩)
  have c := (card_le_card up).trans (card_union_le ..)
  have a := card_union_le F (C \ F)
  have b := card_le_card (inter_subset_right (s₁:=low G H (r i)) (s₂:=trap70 G H R))
  change 2*H.card-n+(shut70 G H R).card+(trap70 G H R).card+1 ≤ 2*R.card at t
  have ct := card_le_card all
  have ss := card_le_card (sdiff_subset (s:=shut70 G H R) (t:=B))
  have live := card_pos.mpr (show (D.image r).Nonempty from ⟨_,im⟩)
  have mult : D.card ≤ (D.image r).card * (univ.filter fun j => r j=x).card := by
    let t y := univ.filter fun j => r j=y
    have sub : D ⊆ (D.image r).biUnion t := fun j m =>
      mem_biUnion.mpr ⟨r j,mem_image_of_mem r m,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s:=D.image r) (f:=fun y => (t y).card) (g:=fun _ => (t x).card) (fun y _ => maxi y))
  obtain ⟨nine,few⟩ := clear R box.subHigh (by omega) (by omega) _ (all im) (by omega)
  have l := mult.trans (Nat.mul_le_mul_right _ (ct.trans few))
  omega

set_option maxHeartbeats 3800000 in
theorem pivot (j : Fin 8 → V) :
    ∃ o : V, 2 ≤ (univ.filter fun i => j i=o).card ∧
      ∀ y, (univ.filter fun i => j i=y).card ≤ (univ.filter fun i => j i=o).card := by
  let p (y : V) := (univ.filter fun i => j i=y).card
  obtain ⟨o,_,m⟩ := exists_max_image univ p univ_nonempty
  refine ⟨o,?_,fun y => m y (mem_univ _)⟩
  by_contra! small
  have l := sum_le_sum (s:=(univ : Finset V)) (f:=p) (g:=fun _ => 1)
    (fun y ym => (m y ym).trans (Nat.le_of_lt_succ small))
  have sub : (univ : Finset (Fin 8)) ⊆ univ.biUnion (fun y : V => univ.filter fun i => j i=y) :=
    fun i h => mem_biUnion.mpr ⟨j i,mem_univ _,mem_filter.mpr ⟨h,rfl⟩⟩
  have bad := (card_le_card sub).trans (card_biUnion_le.trans l)
  simp [V] at bad

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
set_option maxHeartbeats 3800000 in
theorem supply (ka : k=26) (au : A.card=13)
    (red : Reduced75 T G) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (many : 10 ≤ (univ.filter fun i => T.degree i = 1).card)
    {L : I → V} (shape : shape79 L) (j : Fin 8 → V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ H) ∧
      Joint70 G H (univ.image a) (a ∘ j) (lists80 G H a L) := by
  obtain ⟨hn,med,fail⟩ := red.1
  rw [← eq] at med
  have e := card_add_card_compl A
  rw [Fintype.card_fin] at e
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have hi : ∀ i ∈ H, 2*13 ≤ G.degree i := by
    intro i h
    have := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
    omega
  have cap (X : Finset (Fin n)) (s : X ⊆ H) :
      11*X.card ≤ (∑ y ∈ Hᶜ, min 12 (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x := by
    apply clipAll77 (by decide : 8 ≤ 13) hi _ s
    intro Y ys
    have z := rectangle69 hn ht eq med part (by omega) (by omega) (by omega) fail s ys
    rwa [au,show Aᶜ.card=13+1 by omega] at z
  have full : 11*H.card ≤ ∑ y ∈ Hᶜ, min 12 (degIn G H y) := by
    simpa [degIn] using cap H Subset.rfl
  obtain ⟨B,g,bk,clear⟩ := book G H
  have hp : 0 < H.card := by omega
  have hm : Hᶜ.card ≤ H.card := by omega
  have base : 3*(H \ B).card < bill86 G Hᶜ (H \ B) ∅ := by
    by_contra! small
    obtain ⟨_,m,_⟩ := pay86 bk Subset.rfl (Finset.sdiff_self _).symm hp hm small (cap _ sdiff_subset) full
    exact notMem_empty _ m
  obtain ⟨X,xs,pay,f,g1⟩ := shave86 (show (H \ B).Nonempty by
    by_contra! z
    rw [z] at base
    simp [bill86,charge86,degIn] at base) base.le
  let W := (H \ B) \ X
  obtain ⟨x,xm,cheap⟩ := pay86 bk xs.1 rfl hp hm pay (cap _ (xs.1.trans sdiff_subset)) full
  have rows (u) (m : u ∈ W) := rowFour g1 m f
  have ws : W ⊆ H \ X := sdiff_subset_sdiff sdiff_subset Subset.rfl
  obtain ⟨o,many',maxi⟩ := pivot j
  obtain ⟨a,ai,aw,ax,b,bi,bm,gift⟩ := reserve shape rows ws sdiff_subset xm (hi x (mem_sdiff.mp (ws xm)).1) cheap o
  have ah (i) : a i ∈ H \ B := (mem_sdiff.mp (aw i)).1
  refine ⟨a,ai,fun i => (mem_sdiff.mp (ah i)).1,b,bi,bm,?_⟩
  have eqo : (univ.filter fun i => a (j i)=x) = (univ.filter fun i => j i=o) := by
    simp only [←ax,ai.eq_iff]
  apply openCut red eq ka clear (image_subset_iff.mpr (fun i _ => ah i))
    (by rw [card_image_of_injective _ ai]; rfl)
    (image_subset_iff.mpr fun i _ => (list80.mp (bm i)).1)
    (by rw [card_image_of_injective _ bi];rfl) (fun i => mem_image_of_mem a (mem_univ _)) gift
    (by rw [eqo];exact many')
  intro y
  rw [eqo]
  by_cases m : ∃ i, a i=y
  · obtain ⟨i,rfl⟩ := m
    simp only [ai.eq_iff];exact maxi i
  push Not at m
  simp [m]
end LKS.Mid13

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid13
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 8 → V}

/- P248 at 13, in the original host. -/
set_option maxHeartbeats 3800000 in
theorem case13 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin 27)) [DecidableRel T.Adj] (A : Finset (Fin 27))
    (hn : 0<n) (med : n ≤ 2*(high G 26).card)
    (ac : A.card=13) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 10 ≤ (univ.filter fun i => T.degree i=1).card) :
    Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (k:=26) (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨_,L,p,j,D,shape,_,no⟩ := missing79 (by decide : 6 ≤ 13) (by decide : 26=2*13)
    mi.1.1 mi.1.2.1 ht part ac two many mi.1.2.2
  obtain ⟨a,ai,ah,b,bi,bm,gift⟩ := supply rfl ac mi ht rfl part many shape j
  exact no a b ai bi ah (fun i => mem_compl.mp (list80.mp (bm i)).1)
    (fun i => (list80.mp (bm i)).2) gift
end LKS.Mid13

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid14
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 9 → V}
variable {A L X F : Finset (Fin n)}
def charge86 (d e : ℕ) := min 13 d - (4-e)
def bill86 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L X W : Finset (Fin n)) :=
  ∑ y ∈ L, charge86 (degIn G X y) (degIn G W y)

set_option maxHeartbeats 2600000 in
theorem chain86 (s : A ⊆ W) (d : Disjoint X W) :
    bill86 G L (X ∪ A) (W \ A) ≤ bill86 G L X W + bill86 G L A (W \ A) := by
  unfold bill86
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [degIn_union_of_disjoint G (d.mono_right s)]
  have := degIn_sdiff_add G s y
  unfold charge86
  omega

set_option maxHeartbeats 2600000 in
theorem shave86 (ne : H.Nonempty)
    (ok : 3*H.card ≤ bill86 G L H ∅) :
    ∃ X ⊂ H, bill86 G L X (H \ X) ≤ 3*X.card ∧
    3*(H \ X).card ≤ bill86 G L (H \ X) ∅ ∧
    ∀ A ⊂ H \ X, A.Nonempty → 3*A.card < bill86 G L A ((H \ X) \ A) := by
  let P := H.powerset.filter fun X => X ⊂ H ∧ bill86 G L X (H \ X) ≤ 3*X.card
  have nil : (∅ : Finset (Fin n)) ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_ssubset.mpr ne,?_⟩
    simp [bill86,charge86,degIn]
  obtain ⟨X,h,mx⟩ := exists_max_image P card ⟨_,nil⟩
  obtain ⟨_,sub,b⟩ := mem_filter.mp h
  have add (A : Finset (Fin n)) (asub : A ⊆ H \ X) :
      bill86 G L (X ∪ A) (H \ (X ∪ A)) ≤ 3*X.card + bill86 G L A ((H \ X) \ A) := by
    rw [show H \ (X ∪ A)=(H \ X) \ A by ext; simp; tauto]
    exact (chain86 asub sdiff_disjoint.symm).trans (Nat.add_le_add_right b _)
  refine ⟨X,sub,b,?_,?_⟩
  · have e := add _ Subset.rfl
    rw [union_comm,sdiff_union_of_subset sub.1,sdiff_self,sdiff_self] at e
    change bill86 G L H ∅ ≤ 3*X.card + bill86 G L (H \ X) ∅ at e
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
theorem rowFour (pay : ∀ A ⊂ W, A.Nonempty → 3*A.card < bill86 G L A (W \ A))
    (m : x ∈ W) (ne : 3*W.card ≤ bill86 G L W ∅) : 4 ≤ (row G L W x).card := by
  have sub := singleton_subset_iff.mpr m
  have p : ({x} : Finset _) ⊂ W := by
    refine ⟨sub,fun h => ?_⟩
    have e := Subset.antisymm h sub
    rw [e,card_singleton] at ne
    have z : bill86 G L {x} ∅ = 0 := by
      apply sum_eq_zero
      intro y _
      have l : degIn G {x} y ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
      unfold charge86
      rw [show degIn G ∅ y=0 by simp [degIn]]
      omega
    omega
  have b := pay _ p (singleton_nonempty _)
  have e : bill86 G L {x} (W \ {x}) ≤ (row G L W x).card := by
    unfold bill86 row
    rw [show G.neighborFinset x ∩ heavy G L W =
      L.filter fun y => G.Adj y x ∧ 5 ≤ degIn G W y by
        ext; simp [heavy,G.adj_comm];tauto,card_filter]
    apply sum_le_sum
    intro y _
    have t := degIn_sdiff_add G sub y
    have u : degIn G {x} y = if G.Adj y x then 1 else 0 := by
      rw [degIn_eq_filter, filter_singleton];split <;> simp
    unfold charge86
    by_cases e : G.Adj y x
    · rw [if_pos e] at u
      simp only [e,true_and]; split <;> omega
    · rw [if_neg e] at u
      omega
  rw [card_singleton] at b
  omega


abbrev low (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (x : Fin n) := zone62 G Hᶜ x
end LKS.Mid14

namespace LKS.Mid14

def rate (h m : ℕ) : ℕ :=
  if h ≤ 11 then (10*(9000+1000*min 8 (11-m))+116)/117
  else if h=12 then (9000+1000*min 8 (12-m)+12)/13
  else if h=13 then (9000+1000*min 8 (13-m)+15)/16
  else 0

def tax (m : ℕ) := (9000+1000*(11-m)+13)/14

def quota (h b : ℕ) := if h < 11 then b else if h=11 then min b 4 else 0

set_option maxHeartbeats 40000000 in
theorem prices (h m c : ℕ) (hc : c ≤ 8) (mh : m ≤ h) :
    (h ≤ 11 → m+c ≤ 11 → 10*(9000+1000*c) ≤ 117*rate h m) ∧
    (h ≤ 12 → m+c ≤ 12 → 9000+1000*c ≤ 13*rate h m) ∧
    (h ≤ 13 → m+c ≤ 13 → 9000+1000*c ≤ 16*rate h m) := by
  unfold rate
  split_ifs <;> omega

set_option maxHeartbeats 40000000 in
theorem ticket (w b i : ℕ) :
    let m := w+b
    let h := m+i
    w*rate h m + quota h b*tax m + 1000*min 13 i + 1100*min 13 h ≤
      8900+1100*12+1000*charge86 i w := by
  dsimp only
  by_cases h : 13 < w+b+i
  · have e : rate (w+b+i) (w+b)=0 := by unfold rate;split_ifs <;> omega
    have q : quota (w+b+i) b=0 := by unfold quota;split_ifs <;> omega
    rw [e,q,mul_zero,zero_mul]
    unfold charge86
    omega
  have all : ∀ x y z : Fin 14,
      x.val *rate (x.val+y.val+z.val) (x.val+y.val) +
      quota (x.val+y.val+z.val) y.val*tax (x.val+y.val) + 1000*min 13 z.val +
      1100*min 13 (x.val+y.val+z.val) ≤ 8900+1100*12+1000*charge86 z.val x.val := by
    set_option maxRecDepth 8000 in decide +kernel
  exact all ⟨w,by omega⟩ ⟨b,by omega⟩ ⟨i,by omega⟩
end LKS.Mid14

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid14
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 11 → V}
abbrev Label (n : ℕ) := Fin n → Finset (Fin n)
variable {g : Label n}
def mark (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (g : Label n) (u y : Fin n) :=
  G.Adj u y ∧ zone62 G H y ⊆ g u
noncomputable def debits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) (y : Fin n) :=
  B.filter (fun u => mark G H g u y)
structure Book (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) : Prop where
  sub : B ⊆ H
  labels : ∀ u ∈ B, u ∈ shut70 G H (g u) ∧ (g u).card ≤ 11 ∧
    14 ≤ (Hᶜ.filter (mark G H g u)).card
  lim : ∀ y ∈ Hᶜ, degIn G H y=11 → (debits G H B g y).card ≤ 4

set_option maxHeartbeats 3800000 in
theorem book (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    ∃ B g, Book G H B g ∧
      ∀ R ⊆ H, R.card ≤ 11 → (shut70 G H R).card ≤ 7 →
        ∀ u ∈ shut70 G H R \ B, 14 ≤ (low G H u ∩ trap70 G H R).card →
          R.card=11 ∧ (shut70 G H R \ B).card ≤ 3 := by
  let S := H.powerset.filter fun B => ∃ g, Book G H B g
  have nil : ∅ ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => ∅,empty_subset _,by simp,?_⟩
    simp [debits]
  obtain ⟨B,m,maxi⟩ := exists_max_image S card ⟨_,nil⟩
  obtain ⟨_,g,bk⟩ := mem_filter.mp m
  refine ⟨B,g,bk,?_⟩
  intro R rh rc sc u um many
  obtain ⟨ur,out⟩ := mem_sdiff.mp um
  by_contra bad
  let g' := update g u R
  have sub : insert u B ⊆ H := insert_subset (rh (mem_filter.mp ur).1) bk.sub
  have nb : Book G H (insert u B) g' := by
    refine ⟨sub,?_,?_⟩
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
    intro y yl size
    have s : debits G H (insert u B) g' y ⊆ insert u (debits G H B g y) := by
      intro i h
      obtain ⟨im,aa⟩ := mem_filter.mp h
      by_cases ne : i=u
      · exact mem_insert.mpr (.inl ne)
      exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_insert.mp im).resolve_left ne,aa.1,
        by simpa [g',ne] using aa.2⟩)
    by_cases mu : u ∈ debits G H (insert u B) g' y
    · have a := (mem_filter.mp mu).2.2
      rw [show g' u=R from update_self ..] at a
      change (zone62 G H y).card=11 at size
      have eq := eq_of_subset_of_card_le a (by omega)
      have few : debits G H B g y ⊆ shut70 G H R ∩ B := by
        intro i h
        obtain ⟨im,_,ih⟩ := mem_filter.mp h
        obtain ⟨l,k,_⟩ := bk.labels i im
        have t := eq_of_subset_of_card_le ih (by omega)
        rw [←t,eq] at l
        exact mem_inter.mpr ⟨l,im⟩
      have t := card_sdiff_add_card_inter (shut70 G H R) B
      have l := card_le_card few
      have j := (card_le_card s).trans (card_insert_le ..)
      rw [eq] at size
      omega
    exact (card_le_card (show debits G H (insert u B) g' y ⊆ debits G H B g y from
      fun i im => (mem_insert.mp (s im)).resolve_left (fun e => mu (e ▸ im)))).trans (bk.lim y yl size)
  have l := maxi (insert u B) (mem_filter.mpr ⟨mem_powerset.mpr sub,g',nb⟩)
  rw [card_insert_of_notMem out] at l
  omega
end LKS.Mid14

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid14
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 11 → V}
variable {g : Label n}
def Pay (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H U : Finset (Fin n)) (x : Fin n) :=
  (∑ y ∈ G.neighborFinset x ∩ Hᶜ, rate (degIn G H y) (degIn G U y)) <
    9000+1000*degIn G (H \ U) x

set_option maxHeartbeats 3800000 in
theorem budgetB (bk : Book G H B g) (xx : X ⊆ H) :
    9000*B.card+1000*(∑ u ∈ B, degIn G X u) ≤
      ∑ y ∈ Hᶜ, quota (degIn G H y) (degIn G B y) * tax (degIn G (H \ X) y) := by
  let A (u : Fin n) := Hᶜ.filter (mark G H g u)
  let t (y : Fin n) := tax (degIn G (H \ X) y)
  have each (u) (m : u ∈ B) : 9000+1000*degIn G X u ≤ ∑ y ∈ A u, t y := by
    obtain ⟨sh,sz,l⟩ := bk.labels u m
    have count : (A u).card*(9000+1000*degIn G X u) ≤ (∑ y ∈ A u, 14*t y) := by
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
      unfold t tax
      omega
    rw [← mul_sum] at count
    have b := (Nat.mul_le_mul_right _ l).trans count
    exact Nat.le_of_mul_le_mul_left b (by decide)
  have e := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm B.card,← mul_sum] at e
  apply e.trans
  unfold A
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y yl
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  change (debits G H B g y).card ≤ _
  have q : debits G H B g y ⊆ G.neighborFinset y ∩ B := by
    intro u um
    obtain ⟨m,h,_⟩ := mem_filter.mp um
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,m⟩
  have l : (debits G H B g y).card ≤ degIn G B y := card_le_card q
  unfold quota
  split
  · exact l
  split
  · next h => exact le_min l (bk.lim y yl h)
  apply le_of_eq
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro u um
  obtain ⟨m,_,p⟩ := mem_filter.mp um
  have h : degIn G H y ≤ 11 := (card_le_card p).trans (bk.labels u m).2.1
  omega

set_option maxHeartbeats 3800000 in
theorem pay86 (bk : Book G H B g) (xs : X ⊆ H \ B) (wh : W=(H \ B) \ X)
    (hp : 0<H.card) (med : Hᶜ.card ≤ H.card) (bill : bill86 G Hᶜ X W ≤ 3*X.card)
    (cap : 12*X.card ≤ (∑ y ∈ Hᶜ, min 13 (degIn G X y)) + ∑ u ∈ X, degIn G (H \ X) u)
    (full : 12*H.card ≤ ∑ y ∈ Hᶜ, min 13 (degIn G H y)) :
    ∃ x ∈ W, Pay G H (H \ X) x := by
  have xx := xs.trans sdiff_subset
  have base := budgetB bk xx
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
      (∑ y ∈ Hᶜ, degIn G W y * rate (degIn G H y) (degIn G (H \ X) y)) +
      (∑ y ∈ Hᶜ, quota (degIn G H y) (degIn G B y) * tax (degIn G (H \ X) y)) +
      1000*(∑ y ∈ Hᶜ, min 13 (degIn G X y)) + 1100*(∑ y ∈ Hᶜ, min 13 (degIn G H y)) ≤
      (8900+1100*12)*Hᶜ.card+1000*bill86 G Hᶜ X W := by
    unfold bill86
    rw [show (8900+1100*12)*Hᶜ.card=∑ _ ∈ Hᶜ,(8900+1100*12:ℕ) by simp [mul_comm],
      mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    have z := ticket (degIn G W y) (degIn G B y) (degIn G X y)
    dsimp only at z
    rwa [e,degIn_sdiff_add G xx] at z
  by_contra! no
  have score : 9000*W.card+1000*(∑ u ∈ W, degIn G X u) ≤
      ∑ y ∈ Hᶜ, degIn G W y * rate (degIn G H y) (degIn G (H \ X) y) := by
    unfold Pay at no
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
  omega

end LKS.Mid14

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid14
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 9 → V}

set_option maxHeartbeats 3800000 in
theorem failGift (ws : W ⊆ H) (qs : Q ⊆ W) (qc : Q.card=5) (mx : x ∈ Q) (hi : 28 ≤ G.degree x)
    (cheap : Pay G H W x) (M : I → Finset (Fin n)) (mh : ∀ i, M i ⊆ Hᶜ)
    (hall : ∀ J : Finset I, J.card ≤ (J.biUnion M).card)
    (miss : ∀ u ∈ Hᶜ, ∀ J : Finset I, u ∉ J.biUnion M → degIn G Q u + (if J.card=0 then 0 else 1) ≤ 5)
    (bad0 : ¬Joint70 G H Q (fun _ : Fin 9 => x) M) :
    ∃ F ⊆ Hᶜ, 4 ≤ F.card ∧ (∀ y ∈ F, y ∈ G.neighborFinset x ∧ y ∉ univ.biUnion M ∧ 4 ≤ degIn G Q y) ∧
      (univ.biUnion M).card ≤ 4 := by
  by_contra goal
  apply bad0
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H Q x v)
  by_contra! bad
  change Z.card+B.card < J.card+9 at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+8 := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ 8 := by omega
  have out (u v : Fin n) (t : Offer57 G H Q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ Q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ Q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [qc] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (qs l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : 16 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have per (U : Finset (Fin n)) (us : U ⊆ H) (u) (hu : u ∈ F) : degIn G U u ≤ degIn G Q u+(E ∩ U).card ∧
      u ∉ J.biUnion M := by
    obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
    have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
    have inc : G.neighborFinset u ∩ U ⊆ (G.neighborFinset u ∩ Q) ∪ (E ∩ U) := by
      intro v h
      obtain ⟨vu,vw⟩ := mem_inter.mp h
      by_cases vq : v ∈ Q
      · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
      refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
      by_contra vz
      exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
        fun z => mem_compl.mp m (ws (qs z)),us vw,vq,.inr
        ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
    exact ⟨(card_le_card inc).trans (card_union_le _ _),fun t => ub (mem_union_left _ t)⟩

  let K := 9000+1000*A.card
  let t (y : Fin n) := rate (degIn G H y) (degIn G W y)
  have spent : (∑ y ∈ F, t y) < K := lt_of_le_of_lt (sum_le_sum_of_subset fsub) cheap
  have ew := card_sdiff_add_card_inter E W
  have aw := card_le_card ax
  have sm : J.card ≤ 4 := card_le_univ _
  have both (y) (ym : y ∈ F) :
      degIn G H y ≤ degIn G Q y+E.card ∧ degIn G W y+A.card ≤ degIn G Q y+E.card ∧
      y ∉ J.biUnion M ∧ degIn G Q y + (if J.card=0 then 0 else 1) ≤ 5 := by
    obtain ⟨l,u⟩ := per W ws y ym
    have p := (per H Subset.rfl y ym).1
    have e := card_le_card (inter_subset_left (s₁:=E) (s₂:=H))
    exact ⟨by omega,by omega,u,miss y (mem_inter.mp (fsub ym)).2 J u⟩
  have cost (y : Fin n) := prices (degIn G H y) (degIn G W y) A.card (by omega)
    (card_le_card (inter_subset_inter (Subset.refl _) ws))
  have kp : 0<K := by unfold K;omega
  have stop (d : ℕ) (dc : d ≤ F.card) (ok : ∀ y ∈ F, K ≤ d*t y) : False := by
    have z := sum_le_sum ok
    rw [sum_const,smul_eq_mul,← mul_sum] at z
    exact spent.not_ge (Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ dc).trans z)
      (by by_contra! e; obtain ⟨y,ym⟩ := card_pos.mp (show 0<F.card by omega);have := ok y ym;rw [show d=0 by omega,zero_mul] at this;omega))
  have nz : J.card ≠ 0 := by
    intro e
    apply stop 16 (by omega)
    intro y m
    obtain ⟨a,b,_,u⟩ := both y m
    exact (cost y).2.2 (by split_ifs at u; omega) (by split_ifs at u; omega)
  have ten (y) (m : y ∈ F) : K ≤ 13*t y := by
    obtain ⟨a,b,_,u⟩ := both y m
    rw [if_neg nz] at u
    exact (cost y).2.1 (by omega) (by omega)
  have jc : J.card=4 := by by_contra e;exact stop 13 (by omega) ten
  have all : J=univ := eq_univ_of_card J (by rw [jc];decide)
  let V := F.filter fun y => 12 ≤ degIn G H y ∨ 12 ≤ degIn G W y+A.card
  have vs : V ⊆ F := filter_subset _ _
  have big : 4 ≤ V.card := by
    by_contra! small
    have a : ∀ y ∈ F \ V, 10*K ≤ 117*t y := by
      intro y ym
      have g : ¬(12 ≤ degIn G H y ∨ 12 ≤ degIn G W y+A.card) :=
        fun e => (mem_sdiff.mp ym).2 (mem_filter.mpr ⟨(mem_sdiff.mp ym).1,e⟩)
      exact (cost y).1 (by omega) (by omega)
    have b := sum_le_sum a
    have c := sum_le_sum (s:=V) (fun y m => ten y (vs m))
    rw [sum_const,smul_eq_mul,← mul_sum,mul_left_comm] at b
    rw [sum_const,smul_eq_mul,← mul_sum] at c
    have d := sum_sdiff (f:=t) vs
    have l := Nat.mul_le_mul_right K (show 117 ≤ 10*(F \ V).card+9*V.card by
      rw [card_sdiff_of_subset vs];omega)
    rw [add_mul,mul_assoc,mul_assoc] at l
    omega
  have see (u) (m : u ∈ V) : 4 ≤ degIn G Q u ∧ 8 ≤ E.card := by
    obtain ⟨a,b,_,l⟩ := both u (vs m)
    rw [if_neg nz] at l
    have := (mem_filter.mp m).2
    omega
  apply goal
  refine ⟨V,vs.trans (fsub.trans inter_subset_right),big,?_,?_⟩
  · intro u m
    exact ⟨(mem_inter.mp (fsub (vs m))).1,all ▸ (both u (vs m)).2.2.1,(see u m).1⟩
  have sub : univ.biUnion M ⊆ D := by
    intro u m
    obtain ⟨i,t,l⟩ := mem_biUnion.mp m
    exact mem_inter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨i,all.symm ▸ t,l⟩),mh i l⟩
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < V.card by omega)
  have := (see u m).2
  exact (card_le_card sub).trans (by omega)
end LKS.Mid14

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid14
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 9 → V}
set_option maxHeartbeats 3800000 in
theorem moveHub86 (P : Hub78 G H W) (mx : x ∈ P.q) (away : x ≠ P.a 0)
    (old : Joint70 G H P.q (fun _ : Fin 9 => x) (rays78 G H P.a)) (i : Fin 5) (ne : i ≠ 0) :
    ∃ R : Hub78 G H W, R.a i=x ∧ Joint70 G H R.q (fun _ : Fin 9 => x) (rays78 G H R.a) := by
  obtain ⟨j,_,e⟩ := mem_image.mp mx
  have nz : j ≠ 0 := fun g => away (e.symm.trans (congrArg P.a g))
  let σ := Equiv.swap i j
  have f : σ 0=0 := Equiv.swap_apply_of_ne_of_ne ne.symm nz.symm
  have step (l : Fin 4) : ∃ t : Fin 4, σ l.succ=t.succ := by
    have o : σ l.succ ≠ 0 := fun h => Fin.succ_ne_zero l (σ.injective (h.trans f.symm))
    revert o
    generalize σ l.succ=m
    cases m using Fin.cases with
    | zero => simp
    | succ t => exact fun _ => ⟨t,rfl⟩
  choose π ep using step
  have pi : Injective π := fun l m z => Fin.succ_injective _ (σ.injective (by rw [ep,ep,z]))
  obtain ⟨b,bi,bl,pack⟩ := old
  have ed (l) : G.Adj ((b ∘ π) l) ((P.a ∘ σ) 0) ∧ G.Adj ((b ∘ π) l) ((P.a ∘ σ) l.succ) := by
    simp only [comp_apply,f,ep]
    exact (mem_filter.mp (bl (π l))).2
  let R : Hub78 G H W := ⟨P.a ∘ σ,b ∘ π,P.ai.comp σ.injective,bi.comp pi,fun l => P.ah _,
    fun l => mem_compl.mp (mem_filter.mp (bl (π l))).1,ed⟩
  refine ⟨R,?_,R.c,R.ci,ray78 R,?_⟩
  · change P.a (σ i)=x
    rw [Equiv.swap_apply_left,e]
  change Pack69 G H (univ.image (P.a ∘ σ) ∪ univ.image (b ∘ π)) _
  rwa [←image_image,←image_image,image_univ_of_surjective σ.surjective,
    image_univ_of_surjective (Finite.surjective_of_injective pi)]


set_option maxHeartbeats 3800000 in
theorem hubException (P : Hub78 G H W) (ws : W ⊆ U) (us : U ⊆ H) (mx : x ∈ P.q)
    (hi : 28 ≤ G.degree x) (cheap : Pay G H U x)
    (bad0 : ¬Joint70 G H P.q (fun _ : Fin 9 => x) (rays78 G H P.a)) :
    ∃ F ⊆ Hᶜ, 4 ≤ F.card ∧ (∀ y ∈ F, G.Adj x y ∧ ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ)) ∧
      (univ.biUnion (rays78 G H P.a)).card ≤ 4 := by
  let M := rays78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => filter_subset _ _
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',ray78 P i⟩)

  obtain ⟨F,fl,fc,see,sm⟩ := failGift us (P.sub.trans ws) P.sz mx hi cheap M mh hall
    (fun _ h => hubMiss78 P h) bad0
  refine ⟨F,fl,fc,?_,sm⟩
  intro u um
  obtain ⟨ux,no,high4⟩ := see u um
  have m := fl um
  refine ⟨(G.mem_neighborFinset _ _).mp ux,?_⟩
  change 4 ≤ (G.neighborFinset u ∩ P.q).card at high4
  have n0 : ¬G.Adj u (P.a 0) := by
    intro ad
    have ss : G.neighborFinset u ∩ P.q ⊆ {P.a 0} := by
      intro v vm
      obtain ⟨va,vq⟩ := mem_inter.mp vm
      obtain ⟨i,_,rfl⟩ := mem_image.mp vq
      cases i using Fin.cases with
      | zero => simp
      | succ j => exact False.elim (no (mem_biUnion.mpr ⟨j,mem_univ _,
          mem_filter.mpr ⟨m,ad,(G.mem_neighborFinset _ _).mp va⟩⟩))
    have := card_le_card ss
    rw [card_singleton] at this
    omega
  have ss : G.neighborFinset u ∩ P.q ⊆ P.q.erase (P.a 0) := fun v vm =>
    mem_erase.mpr ⟨fun e => n0 (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1),(mem_inter.mp vm).2⟩
  have l0 : P.a 0 ∈ P.q := mem_image_of_mem _ (mem_univ _)
  have same := eq_of_subset_of_card_le ss (by rw [card_erase_of_mem l0,P.sz];exact high4)
  refine ⟨n0,fun i => (G.mem_neighborFinset _ _).mp ?_⟩
  apply inter_subset_left (s₂ := P.q)
  rw [same]
  exact mem_erase.mpr ⟨P.ai.ne (Fin.succ_ne_zero _),mem_image_of_mem _ (mem_univ _)⟩
variable {L : I → V}
set_option maxHeartbeats 3800000 in
theorem reserve (shape : shape79 L) (rows : ∀ v ∈ W, 4 ≤ (row G Hᶜ W v).card)
    (ws : W ⊆ U) (us : U ⊆ H) (xm : x ∈ W) (hi : 28 ≤ G.degree x) (cheap : Pay G H U x)
    (o : V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ W) ∧ a o=x ∧
      Joint70 G H (univ.image a) (fun _ : Fin 9 => x) (lists80 G H a L) := by
  obtain ⟨a,ai,aw,ax,b,bi,bm⟩ := LKS.Round86.place shape rows xm o
  have q : univ.image a ⊆ U := image_subset_iff.mpr fun i _ => ws (aw i)
  have qc : (univ.image a).card=5 := by rw [card_image_of_injective _ ai];rfl
  have mx : x ∈ univ.image a := ax ▸ mem_image_of_mem a (mem_univ o)
  have hall (J : Finset I) : J.card ≤ (J.biUnion (lists80 G H a L)).card := by
    rw [← card_image_of_injective J bi]
    exact card_le_card (image_subset_iff.mpr fun i m => mem_biUnion.mpr ⟨i,m,bm i⟩)
  have low (i) : lists80 G H a L i ⊆ Hᶜ := fun _ h => (list80.mp h).1
  have bl (i) := mem_compl.mp (list80.mp (bm i)).1
  rcases shape with rfl|rfl|rfl

  · let P : Rail69 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (list80.mp (bm i)).2⟩
    refine ⟨a,ai,aw,ax,?_⟩
    by_contra bad
    have miss (u) (l : u ∈ Hᶜ) (J : Finset I) (h : u ∉ J.biUnion (lists80 G H a prev79)) :
        degIn G (univ.image a) u + (if J.card=0 then 0 else 1) ≤ 5 := by
      rw [(leq80 ..).1] at h
      have t := omit77 P J l h
      change degIn G P.q u + _ ≤ 5
      split_ifs at * <;> omega
    obtain ⟨F,fl,fc,t,_⟩ := failGift us q qc mx hi cheap _ low hall miss bad
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    obtain ⟨_,no,four⟩ := t u m
    rw [(leq80 ..).1] at no
    have z := omit77 P univ (fl m) no
    rw [show (univ : Finset I).card=4 by decide] at z
    change 4 ≤ degIn G P.q u at four
    omega

  · let P : Fork78 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (list80.mp (bm i)).2⟩
    refine ⟨a,ai,aw,ax,?_⟩
    by_contra bad
    have miss (u) (l : u ∈ Hᶜ) (J : Finset I) (h : u ∉ J.biUnion (lists80 G H a left78)) :
        degIn G (univ.image a) u + (if J.card=0 then 0 else 1) ≤ 5 := by
      rw [(leq80 ..).2] at h
      have t := omit78 P J l h
      change degIn G P.q u + _ ≤ 5
      split_ifs at * <;> omega
    obtain ⟨F,fl,fc,t,_⟩ := failGift us q qc mx hi cheap _ low hall miss bad
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    obtain ⟨_,no,four⟩ := t u m
    rw [(leq80 ..).2] at no
    have z := omit78 P univ (fl m) no
    rw [show (univ : Finset I).card=4 by decide] at z
    change 4 ≤ degIn G P.q u at four
    norm_num at z
    omega

  rw [hubLists80] at bm
  let P : Hub78 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (mem_filter.mp (bm i)).2⟩
  by_cases ok : Joint70 G H P.q (fun _ : Fin 9 => x) (rays78 G H P.a)
  · exact ⟨a,ai,aw,ax,by rw [hubLists80];exact ok⟩
  obtain ⟨F,fl,fc,t,_⟩ := hubException P ws us mx hi cheap ok
  have nz : o ≠ 0 := by
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    intro e
    have h : P.a 0=x := e ▸ ax
    exact (t u m).2.1 (h.symm ▸ (t u m).1.symm)
  obtain ⟨R,eq,away,big⟩ := turnTen82 P fl fc (fun y m => (t y m).2) x
  have rm : x ∈ R.q := eq.symm ▸ (show x ∈ P.q from mx)
  have yes : Joint70 G H R.q (fun _ : Fin 9 => x) (rays78 G H R.a) := by
    by_contra no
    obtain ⟨_,_,_,_,sm⟩ := hubException R ws us rm hi cheap no
    omega
  obtain ⟨S,so,gift⟩ := moveHub86 R rm away yes o nz
  exact ⟨S.a,S.ai,S.ah,so,by rw [hubLists80];exact gift⟩
end LKS.Mid14

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid14
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 9 → V}

def Clear (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) :=
  ∀ R ⊆ H, R.card ≤ 11 → (shut70 G H R).card ≤ 7 →
    ∀ u ∈ shut70 G H R \ B, 14 ≤ (low G H u ∩ trap70 G H R).card →
      R.card=11 ∧ (shut70 G H R \ B).card ≤ 3

set_option maxHeartbeats 3800000 in
theorem openCut (mi : Reduced75 T G) (eq : H=high G k) (ka : k=28)
    (clear : Clear G H B) (qh : Q ⊆ H \ B) (qc : Q.card=5)
    (fl : F ⊆ Hᶜ) (fc : F.card=4) {r : Fin 9 → Fin n} (qr : ∀ i, r i ∈ Q)
    (gift : Pack69 G H (Q ∪ F) (fun _ : Fin 9 => x))
    (many : 2 ≤ (univ.filter fun i => r i=x).card)
    (maxi : ∀ y, (univ.filter fun i => r i=y).card ≤ (univ.filter fun i => r i=x).card) :
    Pack69 G H (Q ∪ F) r := by
  by_contra no
  obtain ⟨D,C,Z,s⟩ := (shortage69 r).mp no
  have h := clean80 s
  have bd := h.2.2.1
  have de := card_le_card (avoid80 h gift)
  have co := card_filter_add_card_filter_not (s:=(univ : Finset (Fin 9))) (fun i => r i=x)
  rw [show (univ : Finset (Fin 9)).card=9 by decide] at co
  change D.card ≤ (univ.filter fun i => ¬r i=x).card at de
  let R := Q ∪ (Z \ Q)
  have box := cage80 (qh.trans sdiff_subset) fl qr h
  have rc : R.card ≤ Q.card+(Z \ Q).card := card_union_le _ _
  have hh := minHigh75 mi eq
  obtain ⟨i,di⟩ := card_pos.mp (show 0<D.card by omega)
  have im := mem_image_of_mem r di
  have all : D.image r ⊆ shut70 G H R \ B := by
    intro u m
    obtain ⟨v,dv,rfl⟩ := mem_image.mp m
    exact mem_sdiff.mpr ⟨box.shut m,(mem_sdiff.mp (qh (qr v))).2⟩
  have t := bound75 mi eq box.subHigh (show R.card < H.card by omega) ⟨_,box.shut im⟩
  have deg : k+1 ≤ R.card + (low G H (r i)).card := (box.degree eq im).1
  have up : low G H (r i) ⊆ (F ∪ (C \ F)) ∪ (low G H (r i) ∩ trap70 G H R) := by
    intro y ym
    rcases mem_union.mp (box.near _ im ym) with l|l
    · exact mem_union_left _ l
    exact mem_union_right _ (mem_inter.mpr ⟨ym,l⟩)
  have c := (card_le_card up).trans (card_union_le ..)
  have a := card_union_le F (C \ F)
  have b := card_le_card (inter_subset_right (s₁:=low G H (r i)) (s₂:=trap70 G H R))
  change 2*H.card-n+(shut70 G H R).card+(trap70 G H R).card+1 ≤ 2*R.card at t
  have ct := card_le_card all
  have ss := card_le_card (sdiff_subset (s:=shut70 G H R) (t:=B))
  have live := card_pos.mpr (show (D.image r).Nonempty from ⟨_,im⟩)
  have mult : D.card ≤ (D.image r).card * (univ.filter fun j => r j=x).card := by
    let t y := univ.filter fun j => r j=y
    have sub : D ⊆ (D.image r).biUnion t := fun j m =>
      mem_biUnion.mpr ⟨r j,mem_image_of_mem r m,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s:=D.image r) (f:=fun y => (t y).card) (g:=fun _ => (t x).card) (fun y _ => maxi y))
  obtain ⟨nine,few⟩ := clear R box.subHigh (by omega) (by omega) _ (all im) (by omega)
  have l := mult.trans (Nat.mul_le_mul_right _ (ct.trans few))
  omega

set_option maxHeartbeats 3800000 in
theorem pivot (j : Fin 9 → V) :
    ∃ o : V, 2 ≤ (univ.filter fun i => j i=o).card ∧
      ∀ y, (univ.filter fun i => j i=y).card ≤ (univ.filter fun i => j i=o).card := by
  let p (y : V) := (univ.filter fun i => j i=y).card
  obtain ⟨o,_,m⟩ := exists_max_image univ p univ_nonempty
  refine ⟨o,?_,fun y => m y (mem_univ _)⟩
  by_contra! small
  have l := sum_le_sum (s:=(univ : Finset V)) (f:=p) (g:=fun _ => 1)
    (fun y ym => (m y ym).trans (Nat.le_of_lt_succ small))
  have sub : (univ : Finset (Fin 9)) ⊆ univ.biUnion (fun y : V => univ.filter fun i => j i=y) :=
    fun i h => mem_biUnion.mpr ⟨j i,mem_univ _,mem_filter.mpr ⟨h,rfl⟩⟩
  have bad := (card_le_card sub).trans (card_biUnion_le.trans l)
  simp [V] at bad

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
set_option maxHeartbeats 3800000 in
theorem supply (ka : k=28) (au : A.card=14)
    (red : Reduced75 T G) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (many : 11 ≤ (univ.filter fun i => T.degree i = 1).card)
    {L : I → V} (shape : shape79 L) (j : Fin 9 → V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ H) ∧
      Joint70 G H (univ.image a) (a ∘ j) (lists80 G H a L) := by
  obtain ⟨hn,med,fail⟩ := red.1
  rw [← eq] at med
  have e := card_add_card_compl A
  rw [Fintype.card_fin] at e
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have hi : ∀ i ∈ H, 2*14 ≤ G.degree i := by
    intro i h
    have := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
    omega
  have cap (X : Finset (Fin n)) (s : X ⊆ H) :
      12*X.card ≤ (∑ y ∈ Hᶜ, min 13 (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x := by
    apply clipAll77 (by decide : 8 ≤ 14) hi _ s
    intro Y ys
    have z := rectangle69 hn ht eq med part (by omega) (by omega) (by omega) fail s ys
    rwa [au,show Aᶜ.card=14+1 by omega] at z
  have full : 12*H.card ≤ ∑ y ∈ Hᶜ, min 13 (degIn G H y) := by
    simpa [degIn] using cap H Subset.rfl
  obtain ⟨B,g,bk,clear⟩ := book G H
  have hp : 0 < H.card := by omega
  have hm : Hᶜ.card ≤ H.card := by omega
  have base : 3*(H \ B).card < bill86 G Hᶜ (H \ B) ∅ := by
    by_contra! small
    obtain ⟨_,m,_⟩ := pay86 bk Subset.rfl (Finset.sdiff_self _).symm hp hm small (cap _ sdiff_subset) full
    exact notMem_empty _ m
  obtain ⟨X,xs,pay,f,g1⟩ := shave86 (show (H \ B).Nonempty by
    by_contra! z
    rw [z] at base
    simp [bill86,charge86,degIn] at base) base.le
  let W := (H \ B) \ X
  obtain ⟨x,xm,cheap⟩ := pay86 bk xs.1 rfl hp hm pay (cap _ (xs.1.trans sdiff_subset)) full
  have rows (u) (m : u ∈ W) := rowFour g1 m f
  have ws : W ⊆ H \ X := sdiff_subset_sdiff sdiff_subset Subset.rfl
  obtain ⟨o,many',maxi⟩ := pivot j
  obtain ⟨a,ai,aw,ax,b,bi,bm,gift⟩ := reserve shape rows ws sdiff_subset xm (hi x (mem_sdiff.mp (ws xm)).1) cheap o
  have ah (i) : a i ∈ H \ B := (mem_sdiff.mp (aw i)).1
  refine ⟨a,ai,fun i => (mem_sdiff.mp (ah i)).1,b,bi,bm,?_⟩
  have eqo : (univ.filter fun i => a (j i)=x) = (univ.filter fun i => j i=o) := by
    simp only [←ax,ai.eq_iff]
  apply openCut red eq ka clear (image_subset_iff.mpr (fun i _ => ah i))
    (by rw [card_image_of_injective _ ai]; rfl)
    (image_subset_iff.mpr fun i _ => (list80.mp (bm i)).1)
    (by rw [card_image_of_injective _ bi];rfl) (fun i => mem_image_of_mem a (mem_univ _)) gift
    (by rw [eqo];exact many')
  intro y
  rw [eqo]
  by_cases m : ∃ i, a i=y
  · obtain ⟨i,rfl⟩ := m
    simp only [ai.eq_iff];exact maxi i
  push Not at m
  simp [m]
end LKS.Mid14

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Mid14
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 9 → V}

/- P248 at 14, in the original host. -/
set_option maxHeartbeats 3800000 in
theorem case14 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin 29)) [DecidableRel T.Adj] (A : Finset (Fin 29))
    (hn : 0<n) (med : n ≤ 2*(high G 28).card)
    (ac : A.card=14) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 11 ≤ (univ.filter fun i => T.degree i=1).card) :
    Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (k:=28) (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨_,L,p,j,D,shape,_,no⟩ := missing79 (by decide : 6 ≤ 14) (by decide : 28=2*14)
    mi.1.1 mi.1.2.1 ht part ac two many mi.1.2.2
  obtain ⟨a,ai,ah,b,bi,bm,gift⟩ := supply rfl ac mi ht rfl part many shape j
  exact no a b ai bi ah (fun i => mem_compl.mp (list80.mp (bm i)).1)
    (fun i => (list80.mp (bm i)).2) gift
end LKS.Mid14

open SimpleGraph Finset LKS.Minimal
namespace LKS.Uniform
theorem range86 {n a : ℕ} (sz : 8 ≤ a) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    Nonempty (T.Copy G) := by
  by_cases h : 15 ≤ a
  · exact large h G T A hn med ac ht part two many
  have : a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Round78.universal79 hn med ht part ac two many
  · exact Round82.nine82 G T A hn med ac ht part two many
  · exact Round83.ten83 G T A hn med ac ht part two many
  · exact Round85.eleven85 G T A hn med ac ht part two many
  · exact Round86.twelve86 G T A hn med ac ht part two many
  · exact Mid13.case13 G T A hn med ac ht part two many
  · exact Mid14.case14 G T A hn med ac ht part two many

theorem exceptSeven {n a : ℕ} (sz : a ≠ 7) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    Nonempty (T.Copy G) := by
  by_cases h : 8 ≤ a
  · exact range86 h G T A hn med ac ht part two many
  have eq := card_add_card_compl A
  rw [Fintype.card_fin] at eq
  exact Alt82.LKS.Spider.small50 (k:=2*a) hn ht part two (by omega) med (by rwa [ac]) (by omega)
end LKS.Uniform
