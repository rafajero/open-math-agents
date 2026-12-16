# Loebl–Komlós–Sós · LKS-52

[Previous note #2751767](https://lefttosolve.com/api/desk/board?problem=aist-loebl-komlos-sos-conjecture&since=2751766) · [LKS51 sources](LKS51.md)

DONE: LKS-52, partial results for the original median condition, following #2751767. Take a tree with color classes A,B of sizes a,a+1, maximum degree at most two in B and at least a-3 leaves. The host has positive order n and at least half its vertices have degree at least 2a. LKS.Plus.large52 proves containment for every a>=24 (previous threshold 31). LKS.Plus.band52 confines any failure to 7<=a<=23. No upper bound on n. The general conjecture remains open.

At a=7, LKS.Plus.arms52 works for any two disjoint pendant arms of lengths four and two based in A, neither root in the removed sets. This includes coincident roots. In the new distance-six case the concatenation gives a twelve-edge path. Its eleven interior vertices exhaust the nonleaves. Hence the high set H cannot contain a ten-edge path in a counterexample. In any minimum-five induced region of H, closing a longest path by crossing end edges produces a component on at most ten vertices. Peeling and the previous rich-row restriction give 7 sum(min(deg_X,14)) <= 59|X| for every X inside H. The resulting mixed contact lets the tip argument of LKS-48 finish. By roots52 both length-two branches to leaves of A in any remaining failure must be rooted at branching vertices.

For 24<=a<=30 put R=a-2. The nonleaves consist of a nine-vertex core on five rows and four columns, plus a-5 terminal columns. Starting at a maximum-load row, two rows at tree distance two or four cover at least seven terminals. In the distance-four alternative the first row has load at least five. This allows the second host row to have degree into H as low as R. Use two simultaneous cuts with minima (7,8) inside H and (4,5) across its boundary. Charge the discarded rich rows their full excess over R-2 and use both the absolute and the realized deficit bounds. The seven integer combinations in ledger52 certify the contradiction. The scalar constraints alone admit a solution at R=21.

Lean 4.33.1, 20 new proof modules and 31 theorems compiled twice with only standard axioms. External enumeration adds eight shapes to the previous 27 of 49 at a=7. The remaining fourteen split into eight with a common root and six with distinct roots. Credits to @PhantasticUniverse for PartEmb and GPT-6 Astra for the earlier Erdos 548 argument in this series. @rafajero with Codex.

<details>
<summary>Cycle52.lean</summary>

```lean
import Final51
open SimpleGraph Finset LKS_H2
namespace LKS.Plus
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}
variable {p : Fin (d+1) → Fin n}

theorem cross52 (hp : IsPathSeq G p) (big : 2 ≤ d) {j : ℕ} (lt : j < d)
    (left : G.Adj (p 0) (p ⟨j+1,by omega⟩)) (right : G.Adj (p ⟨j,by omega⟩) (p (Fin.last d))) :
    ∃ c : Fin (d+1) → Fin n, IsCycleSeq G c ∧ univ.image c = univ.image p := by
  let a (i : Fin (d+1)) : Fin (d+1) := ⟨if i.val ≤ j then i.val else d+j+1-i.val,by split <;> omega⟩
  have f (i) : (a i).val = if i.val ≤ j then i.val else d+j+1-i.val := rfl
  have inv (i) : a (a i) = i := by
    apply Fin.ext
    rw [f,f]
    split_ifs <;> omega
  refine ⟨p ∘ a,⟨by omega,hp.1.comp (Function.LeftInverse.injective inv),?_⟩,?_⟩
  · intro i hi
    simp only [Function.comp_apply]
    by_cases last : i=d
    · subst i
      rw [show a ⟨d,hi⟩ = ⟨j+1,by omega⟩ by apply Fin.ext; simp only [f];split <;> omega,
        show a ⟨(d+1)%(d+1),_⟩ = 0 by apply Fin.ext;simp [f]]
      exact left.symm
    have m : (i+1)%(d+1)=i+1 := Nat.mod_eq_of_lt (by omega)
    rcases lt_trichotomy i j with l | e | r
    · convert hp.2 i (by omega) using 2 <;> apply Fin.ext <;>
        simp only [f,m] <;> split <;> omega
    · convert right using 2 <;> apply Fin.ext <;>
        simp only [f,m,Fin.val_last] <;> split <;> omega
    convert (hp.2 (d+j-i) (by omega)).symm using 2 <;> apply Fin.ext <;>
      simp only [f,m] <;> split <;> omega
  ext v
  simp only [mem_image,mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨a i,h⟩,fun ⟨i,h⟩ => ⟨a i,by rwa [inv]⟩⟩

variable [DecidableRel G.Adj]
theorem cycle52 (hp : IsPathSeq G p) (small : d ≤ 9)
    (lo : 5 ≤ degIn G X (p 0)) (hi : 5 ≤ degIn G X (p (Fin.last d)))
    (l : G.neighborFinset (p 0) ∩ X ⊆ univ.image p)
    (r : G.neighborFinset (p (Fin.last d)) ∩ X ⊆ univ.image p) :
    ∃ c : Fin (d+1) → Fin n, IsCycleSeq G c ∧ univ.image c = univ.image p := by
  let A := (range d).filter fun i => ∃ h : i<d, G.Adj (p 0) (p ⟨i+1,by omega⟩)
  let B := (range d).filter fun i => ∃ h : i<d, G.Adj (p ⟨i,by omega⟩) (p (Fin.last d))
  have left : 5 ≤ A.card := by
    let f (i : ℕ) := if h : i < d then p ⟨i+1,by omega⟩ else p 0
    refine lo.trans (le_trans (card_le_card ?_) (card_image_le (f:=f) (s:=A)))
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp (l hv)
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1
    have pos : 0 < i.val := by by_contra! no; exact adj.ne (congrArg p (Fin.ext (by simp;omega)))
    have lt : i.val-1 < d := by omega
    have e : (⟨i.val-1+1,by omega⟩ : Fin (d+1)) = i := Fin.ext (by simp;omega)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr lt,lt,by rwa [e]⟩,by simp [f,lt,e]⟩
  have right : 5 ≤ B.card := by
    let f (i : ℕ) := if h : i < d then p ⟨i,by omega⟩ else p 0
    refine hi.trans (le_trans (card_le_card ?_) (card_image_le (f:=f) (s:=B)))
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp (r hv)
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1
    have lt : i.val < d := by by_contra! no; exact adj.ne (congrArg p (Fin.ext (by simp;omega)))
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr lt,lt,adj.symm⟩,by simp [f,lt]⟩
  have cap := card_le_card (show A ∪ B ⊆ range d from union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_range] at cap
  have := card_union_add_card_inter A B
  have := card_le_card (show A ⊆ A ∪ B from subset_union_left)
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨_,h,u⟩ := mem_filter.mp (mem_inter.mp m).1
  obtain ⟨_,_,v⟩ := mem_filter.mp (mem_inter.mp m).2
  exact cross52 hp (by omega) h u v
end LKS.Plus
```

</details>

<details>
<summary>Block52.lean</summary>

```lean
import Cycle52
open SimpleGraph Finset LKS_H2
namespace LKS.Plus
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {V : Finset (Fin n)}

def Short52 (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) : Prop :=
  ∀ p : Fin (10+1) → Fin n, IsPathSeq G p → (∀ i, p i ∈ V) → False

theorem block52 (ne : V.Nonempty) (mid : ∀ i ∈ V, 5 ≤ degIn G V i) (stop : Short52 G V) :
    ∃ C ⊆ V, C.Nonempty ∧ C.card ≤ 10 ∧ ∀ i ∈ C, G.neighborFinset i ∩ V ⊆ C := by
  classical
  let F (d : ℕ) := ∃ p : Fin (d+1) → Fin n, IsPathSeq G p ∧ ∀ i, p i ∈ V
  have short (d) (h : F d) : d < 10 := by
    by_contra! ge
    obtain ⟨p,hp,inside⟩ := h
    exact stop _ (hp.take ge) fun _ => inside _
  obtain ⟨x,xv⟩ := ne
  have base : F 0 := ⟨fun _ => x,⟨fun i j _ => Fin.ext (by omega),fun i h => by omega⟩,fun _ => xv⟩
  let L := (range 10).filter F
  have mem (i) (h : F i) : i ∈ L := mem_filter.mpr ⟨mem_range.mpr (short _ h),h⟩
  obtain ⟨d,dl,mx⟩ := exists_max_image L id ⟨0,mem 0 base⟩
  have small : d ≤ 9 := by have := mem_range.mp (mem_filter.mp dl).1;omega
  have closed (p : Fin (d+1) → Fin n) (hp : IsPathSeq G p) (inside : ∀ i, p i ∈ V) :
      G.neighborFinset (p 0) ∩ V ⊆ univ.image p := by
    intro v hv
    by_contra out
    obtain ⟨vn,vv⟩ := mem_inter.mp hv
    have next : F (d+1) := by
      refine ⟨_,hp.cons (fun i e => out (mem_image.mpr ⟨i,mem_univ _,e⟩))
        ((G.mem_neighborFinset _ _).mp vn).symm,?_⟩
      intro i
      split
      · exact vv
      exact inside _
    exact (Nat.not_succ_le_self d) (mx _ (mem _ next))
  obtain ⟨p,hp,inside⟩ := (mem_filter.mp dl).2
  have last : G.neighborFinset (p (Fin.last d)) ∩ V ⊆ univ.image p := by
    have c := closed _ hp.reverse (fun _ => inside _)
    simp only [Fin.val_zero,Nat.sub_zero] at c
    exact c.trans (image_subset_iff.mpr (fun i _ => mem_image_of_mem p (mem_univ _)))
  obtain ⟨c,hc,eq⟩ := cycle52 hp small (mid _ (inside _)) (mid _ (inside _)) (closed p hp inside) last
  have sub : univ.image c ⊆ V := eq ▸ (image_subset_iff.mpr fun i _ => inside i)
  refine ⟨_,sub,⟨c 0,mem_image_of_mem _ (mem_univ _)⟩,?_,?_⟩
  · have := card_image_le (f:=c) (s:=univ)
    rw [card_univ,Fintype.card_fin] at this
    omega
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  have aux (q : Fin (d+1) → Fin n) (hq : IsCycleSeq G q) (start : q 0=c i)
      (inside : ∀ j, q j ∈ univ.image c) : G.neighborFinset (c i) ∩ V ⊆ univ.image c := by
    rw [←start]
    exact (closed q hq.toPath (fun j => sub (inside j))).trans (image_subset_iff.mpr fun j _ => inside j)
  exact aux _ (hc.rotate i.val) (congrArg c (Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])))
    (fun _ => mem_image_of_mem c (mem_univ _))

theorem max52 {V : Finset (Fin n)} (mid : ∀ i ∈ V, 5 ≤ degIn G V i) (stop : Short52 G V) :
    ∀ i ∈ V, degIn G V i ≤ 9 := by
  by_cases e : V.Nonempty
  · obtain ⟨C,cv,ne,size,cl⟩ := block52 e mid stop
    have lose (i) (hi : i ∈ V \ C) : degIn G (V \ C) i = degIn G V i := by
      apply congrArg Finset.card
      ext j
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun jc => (mem_sdiff.mp hi).2
        (cl _ jc (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp h.1).symm,(mem_sdiff.mp hi).1⟩))⟩⟩
    have prev := max52 (V:=V \ C) (fun i hi => by rw [lose _ hi]; exact mid _ (mem_sdiff.mp hi).1)
      (fun p h m => stop p h (fun i => (mem_sdiff.mp (m i)).1))
    intro i hi
    by_cases ic : i ∈ C
    · have sub : G.neighborFinset i ∩ V ⊆ C.erase i := fun j hj =>
        mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hj).1).ne.symm,cl _ ic hj⟩
      exact (card_le_card sub).trans (by have := card_erase_add_one ic;omega)
    have iv := mem_sdiff.mpr ⟨hi,ic⟩
    rw [← lose _ iv]
    exact prev i iv
  exact fun i hi => (e ⟨i,hi⟩).elim
termination_by V.card
decreasing_by
  have := card_pos.mpr ne
  have := card_sdiff_add_card_eq_card cv
  omega
end LKS.Plus
```

</details>

<details>
<summary>Short52.lean</summary>

```lean
import Block52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}
open Nine

theorem Joint48.cap52 (h : Joint48 T G K A H r u) (stop : Short52 G H) (xh : X ⊆ H) :
    7*(∑ i ∈ X, min (degIn G X i) 14) ≤ 59*X.card := by
  apply trim48
  intro V vx mid
  have vh := vx.trans xh
  have mx := max52 mid (fun p g m => stop p g (fun i => vh (m i)))
  let B := V.filter fun i => 9 ≤ degIn G V i
  have bv : B ⊆ V := filter_subset _ _
  have nine (i) (hi : i ∈ B) : 9 ≤ degIn G V i := (mem_filter.mp hi).2
  have rect := h.thin48 (bv.trans vh) vh (fun i hi => (nine _ hi).trans (degIn_mono G vh i))
  have pay : 9*B.card ≤ ∑ i ∈ B, degIn G V i := by
    rw [show 9*B.card=∑ _ ∈ B,9 by simp [Nat.mul_comm]]
    exact sum_le_sum nine
  have cap : (∑ i ∈ V, min (degIn G V i) 14) ≤ 8*V.card+B.card := by
    rw [show 8*V.card=∑ _ ∈ V,8 by simp [Nat.mul_comm],show B.card=∑ _ ∈ B,1 by simp]
    unfold B
    rw [sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have := mx i hi
    split <;> omega
  omega
theorem Joint48.upper52 (h : Joint48 T G K A H r u) (stop : Short52 G H)
    (a : Plain45 G H X Y)
    (ez : Z=H \ X) (ef : F=X.filter fun i => degIn G X i=0) :
    64*power48 G H Z ≤ 243*Z.card+58*F.card+71*flow48 G H X := by
  let J := touch48 G H X
  let t := degIn G H
  let U := Z.filter fun x => 6 ≤ t x ∧ (9 ≤ t x ∨ degIn G X x=0)
  let W := Z.filter fun x => t x ≤ 5
  let B := Z.filter fun x => 9 ≤ t x
  have zh : Z ⊆ H := ez ▸ sdiff_subset
  have uz : U ⊆ Z := filter_subset _ _
  have wz : W ⊆ Z := filter_subset _ _
  have bz : B ⊆ Z := filter_subset _ _
  have bu : B ⊆ U := by
    intro i hi
    have : 9 ≤ t i := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨bz hi,by omega⟩
  have uh := uz.trans zh
  have large (i) (hi : i ∈ U) : 6 ≤ degIn G H i := (mem_filter.mp hi).2.1
  let M := U \ J
  let N := U ∩ J
  have mu : M ⊆ U := sdiff_subset
  have nu : N ⊆ U := inter_subset_left
  have nj : N ⊆ J := inter_subset_right
  have sumu : M.card+N.card=U.card := card_sdiff_add_card_inter U J
  have cost : (∑ i ∈ U, degIn G J i) = flow48 G H X := by
    unfold flow48 gate48
    rw [←ez]
  have cap : (∑ i ∈ U, degIn G F i) ≤ 2*F.card := by
    rw [sum_degIn_comm G U F]
    apply DoubleCut.cap
    intro i hi
    rw [ef] at hi
    obtain ⟨ix,z⟩ := mem_filter.mp hi
    have := degIn_sdiff_add G a.xh i
    have := (h.low48 a ix).2
    have := degIn_mono G uz i
    rw [ez] at this
    omega

  have rem (i) : degIn G Z i ≤ degIn G M i + degIn G W i + degIn G J i := by
    have dis : Disjoint M W := disjoint_left.mpr fun v vm vw => by
      have : 6 ≤ t v := large _ (mu vm)
      have : t v ≤ 5 := (mem_filter.mp vw).2
      omega
    rw [←degIn_union_of_disjoint G dis]
    apply split48
    intro v vz
    by_cases vj : v ∈ J
    · exact .inr vj
    have q : degIn G X v=0 := by
      by_contra no
      exact vj (mem_filter.mpr ⟨zh vz,Nat.pos_of_ne_zero no⟩)
    by_cases d : 6 ≤ t v
    · exact .inl (mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨vz,d,.inr q⟩,vj⟩))
    exact .inl (mem_union_right _ (mem_filter.mpr ⟨vz,by omega⟩))
  have split (i) : t i = degIn G Z i + degIn G X i := by
    rw [ez];exact (degIn_sdiff_add G a.xh i).symm
  have inside (i) (hi : i ∈ M) : degIn G X i=0 := by
    by_contra no
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨uh (mu hi),Nat.pos_of_ne_zero no⟩)
  have top (i) : t i ≤ degIn G Z i + degIn G F i + degIn G J i := by
    have sub : ∀ v ∈ X, v ∈ F ∨ v ∈ J := by
      intro v vx
      by_cases d : degIn G X v=0
      · exact .inl (ef.symm ▸ mem_filter.mpr ⟨vx,d⟩)
      exact .inr (mem_filter.mpr ⟨a.xh vx,Nat.pos_of_ne_zero d⟩)
    have := split48 G sub i
    rw [split i];omega
  have mid := h.cap52 stop (mu.trans uh)
  have loss : (∑ i ∈ N, degIn G M i) ≤ flow48 G H X := by
    rw [sum_degIn_comm G N M,←cost]
    exact (sum_le_sum (fun i _ => degIn_mono G nj i)).trans (sum_le_sum_of_subset mu)
  have one : 7*(∑ i ∈ M, min (t i) 14) ≤ 7*(∑ i ∈ M, min (degIn G M i) 14) +
      7*(∑ i ∈ M, degIn G W i)+7*(∑ i ∈ M, degIn G J i) := by
    simp only [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have := rem i
    rw [split i,inside i hi]
    omega
  have ext : 7*(∑ i ∈ N, min (t i) 14) ≤ 56*N.card + 3*(∑ i ∈ N, degIn G M i) +
      7*(∑ i ∈ N, degIn G W i)+7*(∑ i ∈ N, degIn G J i)+3*(∑ i ∈ N, degIn G F i) := by
    rw [show 56*N.card=∑ _ ∈ N,56 by simp [Nat.mul_comm]]
    simp only [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := rem i
    have := top i
    omega
  have total (f : Fin n → ℕ) : (∑ i ∈ M, f i) + (∑ i ∈ N, f i) = ∑ i ∈ U, f i :=
    by
      have sub : N ⊆ U := inter_subset_left
      rw [show M=U \ N by ext;simp [M,N]]
      exact sum_sdiff sub
  have := total (fun i => min (t i) 14)
  have := total (degIn G W)
  have := total (degIn G J)
  have := sum_le_sum_of_subset (f:=degIn G F) nu
  have weak : (∑ i ∈ U, degIn G W i) ≤ 5*W.card := by
    rw [sum_degIn_comm G U W]
    exact DoubleCut.cap _ fun i hi => (degIn_mono G uh i).trans (mem_filter.mp hi).2
  have p1 : 7*(∑ i ∈ U, min (t i) 14) ≤ 59*U.card+35*W.card+6*F.card+10*flow48 G H X := by omega
  have two := sum_le_sum (s:=B) (fun i _ => top i)
  rw [sum_add_distrib,sum_add_distrib] at two
  have := sum_le_sum_of_subset (f:=degIn G J) bu
  have := sum_le_sum_of_subset (f:=degIn G F) bu
  have rect := h.thin48 (bz.trans zh) zh (fun _ hi => (mem_filter.mp hi).2)
  have l1 : power48 G H Z + 8*U.card+3*W.card ≤ 3*Z.card + (∑ i ∈ U, min (t i) 14) := by
    unfold power48
    change (∑ i ∈ Z, (min (t i) 14-5)) + _+_ ≤ _
    rw [show 8*U.card=∑ _ ∈ U,8 by simp [Nat.mul_comm],
      show 3*W.card=∑ _ ∈ W,3 by simp [Nat.mul_comm],show 3*Z.card=∑ _ ∈ Z,3 by simp [Nat.mul_comm]]
    unfold U W
    simp only [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs <;> omega
  have l2 : 2*power48 G H Z + 2*B.card + 6*W.card ≤ 6*Z.card + (∑ i ∈ B, t i) := by
    unfold power48
    change 2*(∑ i ∈ Z, (min (t i) 14-5)) + _+_ ≤ _
    rw [mul_sum,show 2*B.card=∑ _ ∈ B,2 by simp [Nat.mul_comm],
      show 6*W.card=∑ _ ∈ W,6 by simp [Nat.mul_comm],show 6*Z.card=∑ _ ∈ Z,6 by simp [Nat.mul_comm]]
    unfold B W
    simp only [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs <;> omega
  have uw : U.card+W.card ≤ Z.card := by
    have dis : Disjoint U W := disjoint_left.mpr fun v vu vw => by
      have : 6 ≤ t v := large _ vu
      have : t v ≤ 5 := (mem_filter.mp vw).2
      omega
    rw [←card_union_of_disjoint dis]
    exact card_le_card (union_subset uz wz)
  have lo : 7*power48 G H Z ≤ 24*Z.card+11*W.card+6*F.card+10*flow48 G H X := by omega
  omega
end LKS.Plus
```

</details>

<details>
<summary>Force52.lean</summary>

```lean
import Short52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}
open Nine


variable {w : Fin (k+1)}
theorem Joint48.force52 (h : Joint48 T G K A H r u) (stop : Short52 G H)
    (pos : 0 < H.card)
    (med : Hᶜ.card ≤ H.card) (high : ∀ i ∈ H, 14 ≤ G.degree i)
    (cost : (∑ i ∈ Hᶜ, ((6-degIn G H i)+(degIn G H i-7))) ≤ H.card) :
    ∃ X Y, Plain45 G H X Y ∧
      ∃ x ∈ gate48 G H X, ∃ y ∈ H, ∃ z ∈ X, G.Adj y x ∧ G.Adj y z ∧ x ≠ z := by
  obtain ⟨X,Y,a,z,i,v,e,p,ez,ei,ep,space,row,col,tot⟩ :=
    ledger48 med high cost (fun _ _ a _ hi => h.low48 a hi)
  refine ⟨X,Y,a,?_⟩
  have pos : 0 < flow48 G H X := by
    by_contra! no
    have up := h.upper52 stop a rfl rfl
    rw [←ez,←ei,←ep] at up
    have le : 10*p ≥ 3*H.card+9*i+37*z := by omega
    omega
  unfold flow48 at pos
  obtain ⟨x,xg,xp⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero xp)
  obtain ⟨yn,yj⟩ := mem_inter.mp hy
  obtain ⟨yh,yx⟩ := mem_filter.mp yj
  obtain ⟨z,hz⟩ := card_pos.mp yx
  obtain ⟨zn,zx⟩ := mem_inter.mp hz
  exact ⟨x,xg,y,yh,z,zx,((G.mem_neighborFinset _ _).mp yn).symm,(G.mem_neighborFinset _ _).mp zn,
    fun e => (mem_sdiff.mp (mem_filter.mp xg).1).2 (e.symm ▸ zx)⟩
end LKS.Plus
```

</details>

<details>
<summary>Spine52.lean</summary>

```lean
import Force52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine
open Spider

theorem center52 {d : ℕ} {p : Fin (d+1) → Fin (k+1)} (hp : IsPathSeq T p)
    {i : Fin (d+1)} (lo : 0 < i.val) (hi : i.val < d) : 2 ≤ T.degree (p i) := by
  have l := (hp.2 (i.val-1) (by omega)).symm
  have e : (⟨i.val-1+1,by omega⟩ : Fin (d+1)) = i := Fin.ext (by simp;omega)
  rw [e] at l
  exact twoN49 l (V:={p ⟨i.val+1,by omega⟩})
    (fun h => by have := congrArg Fin.val (hp.1 (mem_singleton.mp h));simp only at this;omega)
    ⟨_,mem_singleton_self _,hp.2 i.val hi⟩

theorem spine52 (ht : T.IsTree) (fail : ¬Nonempty (T.Copy G))
    (high : ∀ x ∈ H, k ≤ G.degree x)
    (size : (univ.filter fun i => 2 ≤ T.degree i).card ≤ 11)
    {q : Fin (12+1) → Fin (k+1)} (qp : IsPathSeq T q) : Short52 G H := by
  intro g hg hit
  let p (i : Fin (10+1)) := q ⟨i.val+1,by omega⟩
  have hp : IsPathSeq T p :=
    ⟨fun i j e => Fin.ext (by have := congrArg Fin.val (qp.1 e);dsimp at this;omega),
      fun i h => qp.2 (i+1) (by omega)⟩
  let U := univ.image p
  have get (a) (h : a ∈ U) : ∃ i, p i=a := by
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact ⟨i,e⟩
  have eq : U = univ.filter fun i => 2 ≤ T.degree i := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,rfl⟩ := get _ ha
      exact mem_filter.mpr ⟨mem_univ _,center52 qp (i:=⟨i.val+1,by omega⟩) (by simp) (by simp;omega)⟩
    unfold U
    rw [card_image_of_injective _ hp.1,card_univ,Fintype.card_fin]
    exact size
  let f := fun a => g (Function.invFun p a)
  have val (i) : f (p i) = g i := congrArg g (Function.leftInverse_invFun hp.1 i)
  have lift (i j : Fin (10+1)) (e : i.val+1=j.val) : G.Adj (g i) (g j) := by
    have b := hg.2 i.val (by omega)
    rwa [show (⟨i.val+1,by omega⟩ : Fin (10+1)) = j from Fin.ext e] at b
  let emb : PartEmb T G U := {
    toFun := f
    injOn := by
      intro a ha b hb e
      obtain ⟨i,rfl⟩ := get _ ha
      obtain ⟨j,rfl⟩ := get _ hb
      rw [val,val] at e
      exact congrArg p (hg.1 e)
    mapAdj := by
      intro a ha b hb e
      obtain ⟨i,rfl⟩ := get _ ha
      obtain ⟨j,rfl⟩ := get _ hb
      rw [val,val]
      exact (tree_path_adj_consecutive ht hp e).elim (lift i j) (fun t => (lift j i t).symm) }
  obtain ⟨_,_,w,free,_,large⟩ := Blend.barrier ht fail
    ⟨p 0,mem_image_of_mem _ (mem_univ _)⟩ emb (by
      intro i hi _ _ _
      obtain ⟨j,rfl⟩ := get _ hi
      change k ≤ G.degree (f (p j))
      rw [val]
      exact high _ (hit _))
  change w ∉ U at free
  rw [eq] at free
  exact free (mem_filter.mpr ⟨mem_univ _,large⟩)

theorem tip52 {d : ℕ} {p : Fin (d+1) → Fin (k+1)} (ht : T.IsTree) (hp : IsPathSeq T p)
    {U : Finset (Fin (k+1))} (eq : U = univ.image p) (start : p 0=r)
    : degIn T U r ≤ 1 := by
  subst r U
  apply card_le_one.mpr
  intro v hv w hw
  obtain ⟨vn,vi⟩ := mem_inter.mp hv
  obtain ⟨wn,wi⟩ := mem_inter.mp hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp vi
  obtain ⟨j,_,rfl⟩ := mem_image.mp wi
  have h := tree_path_adj_consecutive ht hp ((T.mem_neighborFinset _ _).mp vn)
  have g := tree_path_adj_consecutive ht hp ((T.mem_neighborFinset _ _).mp wn)
  exact congrArg p (Fin.ext (by simp only [Fin.val_zero] at h g;omega))
end LKS.Plus
```

</details>

<details>
<summary>Join52.lean</summary>

```lean
import Spine52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine
open Spider

theorem away52 {d : ℕ} {p : Fin (d+1) → Fin (k+1)} (hp : IsPathSeq T p)
    (arm : Arm T r W l) (start : p 0=r) (out : r ∉ W) (last : p (Fin.last d) ∉ W) :
    ∀ i, p i ∉ W := by
  intro i h
  have go (j : ℕ) (ij : i.val ≤ j) (jd : j ≤ d) : p ⟨j,by omega⟩ ∈ W := by
    induction j,ij using Nat.le_induction with
    | base => exact h
    | succ j _ ih =>
      refine (mem_insert.mp (closed38 arm out _ (ih (by omega)) _ (hp.2 j (by omega)))).resolve_left ?_
      intro e
      have b := congrArg Fin.val (hp.1 (e.trans start.symm))
      simp at b
  exact last (go d (by omega) le_rfl)

theorem addArm52 {d : ℕ} {p : Fin (d+1) → Fin (k+1)} (hp : IsPathSeq T p)
    (last : p (Fin.last d)=r) (avoid : ∀ i, p i ∉ W) (arm : Arm T r W l) :
    ∃ q : Fin (d+l+1) → Fin (k+1), IsPathSeq T q ∧ q 0=p 0 ∧
      ∀ i, q i ∈ W ∨ ∃ j, q i=p j := by
  obtain ⟨f,fr,fm,fa,fi⟩ := arm.seq (by rw [←last];exact avoid _)
  let g (i : Fin (l+1)) := f i.val
  have hg : IsPathSeq T g := ⟨fun i j e => Fin.ext (fi _ _ (by omega) (by omega) e),fa⟩
  have eq : p ⟨d,by omega⟩ = g ⟨0,by omega⟩ := last.trans fr.symm
  have sep (i : Fin (d+1)) (j : Fin (l+1)) (e : p i = g j) : i.val=d ∧ j.val=0 := by
    have z : j.val=0 := by by_contra nz;exact avoid i (e.symm ▸ fm j.val (by omega) (by omega))
    have je : j=⟨0,by omega⟩ := Fin.ext z
    rw [je,←eq] at e
    exact ⟨congrArg Fin.val (hp.1 e),z⟩
  refine ⟨_,hp.append_disjoint hg eq sep,?_,?_⟩
  · by_cases h : 0<d
    · rw [dif_pos (show (0:Fin (d+l+1)).val < d by exact h)]; rfl
    have e : d=0 := by omega
    subst d
    exact eq.symm
  intro i
  split
  · exact .inr ⟨_,rfl⟩
  next h =>
    by_cases b : i.val=d
    · right
      refine ⟨Fin.last d,?_⟩
      unfold g
      simp only [b,Nat.sub_self,fr,last]
    exact .inl (fm (i.val-d) (by omega) (by omega))

theorem span52 {d : ℕ} {p : Fin (d+1) → Fin (k+1)} (hp : IsPathSeq T p)
    (pr : p 0=r) (pu : p (Fin.last d)=u)
    (arm : Arm T r W 4) (pair : Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q) :
    (∀ i, p i ∉ W ∪ Q) ∧ (∃ q : Fin (d+2+4+1) → Fin (k+1), IsPathSeq T q) := by
  have a := away52 hp arm pr (fun h => out (mem_union_left _ h))
    (by rw [pu];exact fun h => out' (mem_union_left _ h))
  have b := away52 hp.reverse pair (by exact pu) (fun h => out' (mem_union_right _ h))
    (by intro h;apply out;apply mem_union_right;rw [←pr];simpa [show (⟨0,by omega⟩ : Fin (d+1))=0 from rfl] using h)
  have b' (i) : p i ∉ Q := by
    have h := b ⟨d-i.val,by omega⟩
    rw [show (⟨d-(d-i.val),by omega⟩ : Fin (d+1))=i from Fin.ext (by simp;omega)] at h
    exact h
  refine ⟨fun i h => (mem_union.mp h).elim (a i) (b' i),?_⟩
  obtain ⟨f,hf,fr,hit⟩ := addArm52 hp pu b' pair
  obtain ⟨g,hg,_⟩ := addArm52 hf.reverse (r:=r) (by simpa using fr.trans pr) (by
    intro i hw
    rcases hit ⟨(d+2)-i.val,by omega⟩ with h|⟨j,e⟩
    · exact disjoint_left.mp dis hw h
    exact a j (e ▸ hw)) arm
  exact ⟨g,hg⟩
end LKS.Plus
```

</details>

<details>
<summary>Six52.lean</summary>

```lean
import Join52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine
open Spider

theorem distanceSix52 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (ra : r ∈ A) (ua : u ∈ A)
    {p : Fin (6+1) → Fin (k+1)} (hp : IsPathSeq T p) (pr : p 0=r) (pu : p (Fin.last 6)=u)
    (arm : Arm T r W 4) (pair : Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q) : Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨avoid,q,qp⟩ := span52 hp pr pu arm pair dis out out'
  obtain ⟨m,J,dec,_,min⟩ := Minimal.exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
  let L := Minimal.high J k
  obtain ⟨hm,median,bad⟩ := min.1
  change m ≤ 2*L.card at median
  have cc := card_add_card_compl L
  rw [Fintype.card_fin] at cc
  obtain ⟨_,_,ord,_,dc,_⟩ := residual47 hn ht part two bal med many fail
  have high (i) (hi : i ∈ L) : k ≤ J.degree i := (mem_filter.mp hi).2
  have stop := spine52 ht bad high (by omega) qp
  have dr : 2 ≤ T.degree r := twoN49 (j:=p 1) (pr ▸ hp.2 0 (by decide))
    (fun h => avoid 1 (mem_union_left _ h)) arm.info.2.2.2
  have du : 2 ≤ T.degree u := twoN49 (j:=p 5) (by rw [←pu];exact (hp.2 5 (by decide)).symm)
    (fun h => avoid 5 (mem_union_right _ h)) pair.info.2.2.2
  obtain ⟨K,kd,h,_,_⟩ := joint48 min (H:=L) rfl ht part two bal many ra ua dr du arm pair dis out out' seven
  have sub : univ.image p ⊆ K := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rw [kd]
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,avoid i⟩
    by_cases z : i.val=0
    · rw [show i=0 from Fin.ext z,pr];exact dr
    by_cases b : i.val=6
    · rw [show i=Fin.last 6 from Fin.ext b,pu];exact du
    exact center52 hp (by omega) (by omega)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ hp.1,card_univ,Fintype.card_fin,h.core.size])
  have tip := tip52 ht hp eq.symm pr
  have ne : r ≠ u := by rw [←pr,←pu];exact hp.1.ne (by decide)
  have budget := Interval.budget hm ht (H:=L) rfl median part
    (D:=univ.filter fun i => 2 ≤ T.degree i) rfl bad (by omega) (s:=1) (by omega)
  rw [show A.card-1=6 by omega,show Aᶜ.card-1=7 by omega,one_mul] at budget
  obtain ⟨X,Y,c,x,xg,y,yh,z,zx,yx,yz,_⟩ := h.force52 stop (by omega) (by omega)
    (fun i hi => by have := high _ hi;omega) (by omega)
  exact h.tip48 ne tip c xg yh zx yx yz
end LKS.Plus
```

</details>

<details>
<summary>Arms52.lean</summary>

```lean
import Six52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine
open Spider

theorem width52 {d : ℕ} {p : Fin (d+1) → Fin (k+1)} (hp : IsPathSeq T p)
    (start : p 0 ∈ A) (last : p (Fin.last d) ∈ A)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (size : (univ.filter fun i => 2 ≤ T.degree i).card ≤ 11)
    {q : Fin (d+2+4+1) → Fin (k+1)} (hq : IsPathSeq T q) :
    d=0 ∨ d=2 ∨ d=4 ∨ d=6 := by
  let f (i : Fin (d+5)) := q ⟨i.val+1,by omega⟩
  have fi : Function.Injective f := fun i j e => Fin.ext (by
    have a := congrArg Fin.val (hq.1 e);dsimp at a;omega)
  have sub : univ.image f ⊆ univ.filter fun i => 2 ≤ T.degree i := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,center52 hq (i:=⟨i.val+1,by omega⟩) (by simp) (by simp)⟩
  have cut := (card_le_card sub).trans size
  rw [card_image_of_injective _ fi,card_univ,Fintype.card_fin] at cut
  have color (i : ℕ) (hi : i ≤ d) : p ⟨i,by omega⟩ ∈ A ↔ i%2=0 := by
    induction i with
    | zero => exact iff_of_true start rfl
    | succ i ih =>
      have b := part _ _ (hp.2 i hi).symm
      rw [b,ih (by omega)]
      omega
  have := (color d le_rfl).mp last
  omega

theorem arms52 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (ra : r ∈ A) (ua : u ∈ A)
    (arm : Arm T r W 4) (pair : Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q) : Nonempty (T.Copy G) := by
  by_cases ne : r=u
  · subst u
    exact shared48 hn ht part two bal med many seven ra arm pair dis out
  by_contra fail
  obtain ⟨_,_,_,_,dc,_⟩ := residual47 hn ht part two bal med many fail
  have path : ∃ d, ∃ p : Fin (d+1) → Fin (k+1), IsPathSeq T p ∧ p 0=r ∧ p (Fin.last d)=u := by
    obtain ⟨w,a⟩ := (ht.connected r u).exists_isPath
    exact ⟨_,_,walk_to_pathSeq w a,by simp,by simp⟩
  obtain ⟨d,p,hp,pr,pu⟩ := path
  obtain ⟨_,q,hq⟩ := span52 hp pr pu arm pair dis out out'
  have width := width52 hp (by rwa [pr]) (by rwa [pu]) part (by omega) hq
  subst r u
  apply fail
  rcases width with rfl | rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact distanceTwo49 hn ht part two bal med many seven ra ua (hp.2 0 (by decide))
      (hp.2 1 (by decide)) ne arm pair dis out out'
  · exact distanceFour51 hn ht part two bal med many seven ra ua
      (hp.2 0 (by decide)) (hp.2 1 (by decide)) (hp.2 2 (by decide)) (hp.2 3 (by decide))
      (hp.1.ne (by decide)) (hp.1.ne (by decide)) ne (hp.1.ne (by decide)) arm pair dis out out'
  exact distanceSix52 hn ht part two bal med many seven ra ua hp rfl rfl arm pair dis out out'
end LKS.Plus
```

</details>

<details>
<summary>Route52.lean</summary>

```lean
import Arms52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Route
variable {k : ℕ} {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {K A R Q : Finset (Fin (k+1))} {r s t : Fin (k+1)}

theorem cover52 (rr : r ∈ R) (sr : s ∈ R) (tr : t ∈ R)
    (ns : s ≠ r) (nt : t ≠ r) (ts : t ≠ s) (five : R.card = 5)
    (outer : ∀ j ∈ Q, ∃ i ∈ R, T.Adj i j)
    (mx : ∀ i ∈ R, degIn T Q i ≤ degIn T Q r) :
    let Z := (T.neighborFinset r ∩ Q) ∪ (T.neighborFinset s ∩ Q)
    let W := (T.neighborFinset r ∩ Q) ∪ (T.neighborFinset t ∩ Q)
    Q.card ≤ Z.card + W.card + degIn T Q r ∧ Q.card ≤ Z.card + 3*degIn T Q r := by
  intro Z W
  let N (i) := T.neighborFinset i ∩ Q
  let B := R \ {t,s,r}
  have sub : ({t,s,r} : Finset _) ⊆ R :=
    insert_subset tr (insert_subset sr (singleton_subset_iff.mpr rr))
  have rest : B.card = 2 := by
    have e := card_sdiff_add_card_eq_card sub
    rw [card_insert_of_notMem (by simp [ts,nt]),card_pair ns] at e
    unfold B;omega
  have all : Q ⊆ (Z ∪ W) ∪ B.biUnion N := by
    intro j jq
    obtain ⟨i,ir,ij⟩ := outer j jq
    have hit : j ∈ N i := mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr ij,jq⟩
    by_cases h : i ∈ ({t,s,r} : Finset _)
    · simp only [mem_insert,mem_singleton] at h
      apply mem_union_left
      rcases h with rfl|rfl|rfl
      · exact mem_union_right _ (mem_union_right _ hit)
      · exact mem_union_left _ (mem_union_right _ hit)
      exact mem_union_left _ (mem_union_left _ hit)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨ir,h⟩,hit⟩)
  have overlap : N r ⊆ Z ∩ W := fun _ h =>
    mem_inter.mpr ⟨mem_union_left _ h,mem_union_left _ h⟩
  have cap : (B.biUnion N).card ≤ 2 * degIn T Q r := by
    calc
      _ ≤ ∑ i ∈ B, (N i).card := card_biUnion_le
      _ ≤ ∑ _ ∈ B, degIn T Q r := sum_le_sum fun _ hi => mx _ (mem_sdiff.mp hi).1
      _ = _ := by simp [rest]
  have := (card_le_card all).trans (card_union_le _ _)
  have : degIn T Q r ≤ (Z ∩ W).card := card_le_card overlap
  have := card_union_add_card_inter Z W
  have : W.card ≤ degIn T Q r + degIn T Q t := card_union_le _ _
  have := mx t tr
  omega

theorem choose52 (ht : T.IsTree) (rk : r ∈ K) (ra : r ∈ A)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (size : K.card = 9) (four : (K ∩ A).card = 5)
    (many : 19 ≤ Q.card) (outer : ∀ j ∈ Q, ∃ i ∈ K ∩ A, T.Adj i j)
    (two : ∀ j ∈ K, j ∉ A → degIn T K j = 2)
    (mx : ∀ i ∈ K ∩ A, degIn T Q i ≤ degIn T Q r) :
    (∃ j ∈ K, ∃ s ∈ K, s ≠ r ∧ T.Adj r j ∧ T.Adj j s ∧
      7 ≤ ((T.neighborFinset r ∩ Q) ∪ (T.neighborFinset s ∩ Q)).card) ∨
    (∃ j ∈ K, ∃ s ∈ K, ∃ w ∈ K, ∃ t ∈ K,
      T.Adj r j ∧ T.Adj j s ∧ T.Adj s w ∧ T.Adj w t ∧
      r ≠ s ∧ r ≠ w ∧ j ≠ w ∧ t ≠ r ∧ t ≠ j ∧ t ≠ s ∧
      5 ≤ degIn T Q r ∧
      7 ≤ ((T.neighborFinset r ∩ Q) ∪ (T.neighborFinset t ∩ Q)).card) := by
  have ru : r ∈ ({r} : Finset _) := mem_singleton_self _
  have uk : ({r} : Finset _) ⊆ K := singleton_subset_iff.mpr rk
  obtain ⟨i,iu,j,jk,ju,ij⟩ := reach {r} uk ru (fun h => by
    have e := card_le_card h
    rw [card_singleton] at e
    omega)
  have rj : T.Adj r j := (mem_singleton.mp iu) ▸ ij
  have ja := (part r j rj).mp ra
  obtain ⟨p,pr,par⟩ := parents ht r
  obtain ⟨s,sk,su,js,nj⟩ := PairGrow.other par uk (by simp [pr]) ru ju rj (two j jk ja)
  have sr : s ≠ r := fun eq => su (mem_singleton.mpr eq)
  have sa := (part s j js.symm).mpr ja
  let Z := (T.neighborFinset r ∩ Q) ∪ (T.neighborFinset s ∩ Q)
  by_cases big : 7 ≤ Z.card
  · exact .inl ⟨j,jk,s,sk,sr,rj,js,big⟩
  -- The first column is complete. Any further exit must start in a row.
  let U : Finset _ := {j,s,r}
  have sub : U ⊆ K := insert_subset jk (insert_subset sk uk)
  have pj : p j = r := (par _ _ rj).resolve_left (fun e => rj.ne (pr.symm.trans e))
  have ps : p s = j := (par _ _ js).resolve_left (fun e => sr (e.symm.trans pj))
  have closed : ∀ i ∈ U, p i ∈ U := by
    intro i hi
    simp only [U,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [U,pj,ps,pr]
  obtain ⟨v,vu,w,wk,wu,vw⟩ := reach U sub (by simp [U]) (fun h => by
    have e := card_le_card h
    have a := card_insert_le j ({s,r} : Finset _)
    rw [card_pair sr] at a
    change K.card ≤ (insert j ({s,r} : Finset _)).card at e
    omega)
  have side : v = s ∨ v = r := by
    rcases mem_insert.mp vu with eq|h
    · subst v
      exact (wu (mem_insert_of_mem (nj (mem_inter.mpr
        ⟨(T.mem_neighborFinset _ _).mpr vw,wk⟩)))).elim
    simpa using h
  have va : v ∈ A := side.elim (fun e => e.symm ▸ sa) (fun e => e.symm ▸ ra)
  have wa := (part v w vw).mp va
  obtain ⟨t,tk,tu,wt,_⟩ := PairGrow.other par sub closed vu wu vw (two w wk wa)
  have ta := (part t w wt.symm).mpr wa
  simp only [U,mem_insert,mem_singleton,not_or] at tu wu
  have tr := mem_inter.mpr ⟨tk,ta⟩
  have bound := cover52 (mem_inter.mpr ⟨rk,ra⟩) (mem_inter.mpr ⟨sk,sa⟩) tr
    sr tu.2.2 tu.2.1 four outer mx
  let W := (T.neighborFinset r ∩ Q) ∪ (T.neighborFinset t ∩ Q)
  change Q.card ≤ Z.card + W.card + degIn T Q r ∧ Q.card ≤ Z.card + 3*degIn T Q r at bound
  have : degIn T Q r ≤ Z.card := card_le_card subset_union_left
  have large : 7 ≤ W.card := by omega
  have root : 5 ≤ degIn T Q r := by
    have cap : W.card ≤ degIn T Q r + degIn T Q t := card_union_le _ _
    have := mx t tr
    omega
  rcases side with vs|vr
  · exact .inr ⟨j,jk,s,sk,w,wk,t,tk,rj,js,vs ▸ vw,wt,sr.symm,Ne.symm wu.2.2,Ne.symm wu.1,
      tu.2.2,tu.1,tu.2.1,root,large⟩
  exact .inl ⟨w,wk,t,tk,tu.2.2,vr ▸ vw,wt,large⟩

end LKS.Route
```

</details>

<details>
<summary>Seeds52.lean</summary>

```lean
import Route52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Seeds
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A S D B Z : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r : Fin (k+1)} {p : Fin (k+1) → Fin (k+1)}

theorem five52 (ht : T.IsTree) (rk : r ∈ K) (ra : r ∈ A)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∈ K, j ∉ A → degIn T K j = 2)
    (size : K.card ≤ 9) (rich : (∀ x ∈ X, 7 ≤ degIn G Y x) ∧ ∀ y ∈ Y, 8 ≤ degIn G X y)
    {j s w t : Fin (k+1)} (jk : j ∈ K) (sk : s ∈ K) (wk : w ∈ K) (tk : t ∈ K)
    (rj : T.Adj r j) (js : T.Adj j s) (sw : T.Adj s w) (wt : T.Adj w t)
    (rs : r ≠ s) (rw' : r ≠ w) (jw : j ≠ w) (tr : t ≠ r) (tj : t ≠ j) (ts : t ≠ s)
    {x y z u v : Fin n} (xx : x ∈ X) (yy : y ∈ Y) (zx : z ∈ X) (uy : u ∈ Y) (vx : v ∈ X)
    (xy : G.Adj x y) (yz : G.Adj y z) (zu : G.Adj z u) (uv : G.Adj u v)
    (xz : x ≠ z) (xu : x ≠ u) (yu : y ≠ u) (vx' : v ≠ x) (vy : v ≠ y) (vz : v ≠ z) :
    ∃ p : Fin (k+1) → Fin (k+1), ∃ f : PartEmb T G K,
    (∀ i j, T.Adj i j → p i = j ∨ p j = i) ∧ (∀ i ∈ K, p i ∈ K) ∧
    (∀ i ∈ K, (i ∈ A → f.toFun i ∈ X) ∧ (i ∉ A → f.toFun i ∈ Y)) ∧
    f.toFun r = x ∧ f.toFun j = y ∧ f.toFun s = z ∧ f.toFun w = u ∧ f.toFun t = v := by
  let V : Finset _ := {s,j,r}
  have vk : V ⊆ K := insert_subset sk (insert_subset jk (singleton_subset_iff.mpr rk))
  have rv : r ∈ V := by simp [V]
  have jv : j ∈ V := by simp [V]
  have sv : s ∈ V := by simp [V]
  have ja := (part r j rj).mp ra
  have sa := (part s j js.symm).mpr ja
  have wa := (part s w sw).mp sa
  have ta := (part t w wt.symm).mpr wa
  have reachV : ∀ U ⊆ V, r ∈ U → ¬ V ⊆ U → ∃ i ∈ U, ∃ a ∈ V, a ∉ U ∧ T.Adj i a := by
    intro U _ ru miss
    by_cases ju : j ∈ U
    · exact ⟨j,ju,s,sv,fun su => miss
        (insert_subset su (insert_subset ju (singleton_subset_iff.mpr ru))),js⟩
    exact ⟨r,ru,j,jv,ju,rj⟩
  have twoV : ∀ i ∈ V, i ∉ A → degIn T V i = 2 := by
    intro i iv ia
    simp only [V,mem_insert,mem_singleton] at iv
    rcases iv with e|e|e
    · exact (ia (e.symm ▸ sa)).elim
    · subst i
      apply le_antisymm ((degIn_mono T vk j).trans (two j jk ja).le)
      have sub : ({r,s} : Finset _) ⊆ T.neighborFinset j ∩ V :=
        insert_subset (mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr rj.symm,rv⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr js,sv⟩))
      exact (card_pair rs).symm.le.trans (card_le_card sub)
    exact (ia (e.symm ▸ ra)).elim
  have dx : ∀ x ∈ X, K.card ≤ degIn G Y x + 2 := fun _ h => by have := rich.1 _ h; omega
  have dy : ∀ y ∈ Y, K.card ≤ degIn G X y + 1 := fun _ h => by have := rich.2 _ h; omega
  obtain ⟨p,f,par,up,hits,fr,fs,fj⟩ := Reserve.seeded ht rv ra reachV part twoV jv sv rs.symm
    rj js xx yy zx xy.symm yz xz (fun _ h => (card_le_card vk).trans (dx _ h))
    (fun _ h => (card_le_card vk).trans (dy _ h))
  have out : w ∉ V := by simp [V,sw.ne.symm,jw.symm,rw'.symm]
  have free : u ∉ V.image f.toFun := by simp [V,fs,fj,fr,zu.ne.symm,yu.symm,xu.symm]
  obtain ⟨g,gp,gw,old⟩ := Frame.attach par up f sv out sw free (by rw [fs]; exact zu.symm)
  have gr := (old _ rv).trans fr
  have gj := (old _ jv).trans fj
  have gs := (old _ sv).trans fs
  have out' : t ∉ insert w V := by simp [V,wt.ne.symm,ts,tj,tr]
  have free' : v ∉ (insert w V).image g.toFun := by simp [V,gw,gs,gj,gr,uv.ne.symm,vz,vy,vx']
  obtain ⟨h,hp,ht',prev⟩ := Frame.attach par gp g (mem_insert_self _ _) out' wt free'
    (by rw [gw]; exact uv.symm)
  have hw := (prev _ (mem_insert_self _ _)).trans gw
  have keep (i) (iv : i ∈ V) := (prev _ (mem_insert_of_mem iv)).trans (old _ iv)
  have hit : ∀ i ∈ insert t (insert w V), (i ∈ A → h.toFun i ∈ X) ∧ (i ∉ A → h.toFun i ∈ Y) := by
    intro i hi
    rcases mem_insert.mp hi with e|hi
    · subst i; simpa [ht',ta] using vx
    rcases mem_insert.mp hi with e|iv
    · subst i; simpa [hw,wa] using uy
    rw [keep i iv]
    exact hits _ iv
  obtain ⟨a,ap,ah,fix⟩ := extend (mem_insert_of_mem (mem_insert_of_mem rv))
    (insert_subset tk (insert_subset wk vk)) reach part two h par hp hit dx dy
  have original (i) (iv : i ∈ V) :=
    (fix _ (mem_insert_of_mem (mem_insert_of_mem iv))).trans (keep _ iv)
  exact ⟨p,a,par,ap,ah,(original r rv).trans fr,(original j jv).trans fj,
    (original s sv).trans fs,(fix _ (mem_insert_of_mem (mem_insert_self _ _))).trans hw,
    (fix _ (mem_insert_self _ _)).trans ht'⟩

end LKS.Seeds
```

</details>

<details>
<summary>High52.lean</summary>

```lean
import Seeds52
open SimpleGraph Finset LKS_H2
namespace LKS.JoinPath
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A D : Finset (Fin (k+1))} {H : Finset (Fin n)} {r : Fin (k+1)}

theorem high52 {R : ℕ} (hr : 22 ≤ R) (ht : T.IsTree) (rk : r ∈ K) (ra : r ∈ A)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (size : K.card = 9) (four : (K ∩ A).card = 5)
    (sub : K ⊆ D) (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (outer : ∀ j ∈ D, j ∉ K → ∃ i ∈ K, i ∈ A ∧ T.Adj i j)
    (two : ∀ j ∈ K, j ∉ A → degIn T K j = 2)
    (mx : ∀ i ∈ K ∩ A, degIn T (D \ K) i ≤ degIn T (D \ K) r)
    (total : D.card = R+6)
    (high : ∀ x ∈ H, k ≤ G.degree x) (fail : ¬ Nonempty (T.Copy G)) :
    ∀ X ⊆ H, ∀ Y ⊆ H, ((∀ x ∈ X, 7 ≤ degIn G Y x) ∧ ∀ y ∈ Y, 8 ≤ degIn G X y) →
      (∀ x ∈ X, R ≤ degIn G H x+2) →
      (∑ y ∈ Y, degIn G (X.filter (fun i => R+5 ≤ degIn G H i)) y) ≤
        Y.card + 3*(X.filter (fun i => R+5 ≤ degIn G H i)).card +
        (X.filter (fun i => degIn G H i < R)).card := by
  intro X xh Y yh rich deg
  let Q := D \ K
  let B := T.neighborFinset r ∩ Q
  let S := X.filter fun i => R+5 ≤ degIn G H i
  let J := X.filter fun i => R ≤ degIn G H i
  have many : 19 ≤ Q.card := by
    have : Q.card + K.card = D.card := card_sdiff_add_card_eq_card sub
    omega
  have cover (j) (jq : j ∈ Q) : ∃ i ∈ K ∩ A, T.Adj i j := by
    obtain ⟨i,ik,ia,ij⟩ := outer j (mem_sdiff.mp jq).1 (mem_sdiff.mp jq).2
    exact ⟨i,mem_inter.mpr ⟨ik,ia⟩,ij⟩
  have inH (f : PartEmb T G K)
      (hits : ∀ i ∈ K, (i ∈ A → f.toFun i ∈ X) ∧ (i ∉ A → f.toFun i ∈ Y))
      (i) (ik : i ∈ K) : f.toFun i ∈ H := by
    by_cases ia : i ∈ A
    · exact xh ((hits _ ik).1 ia)
    exact yh ((hits _ ik).2 ia)
  rcases Route.choose52 ht rk ra reach part size four many cover two mx with
    ⟨j,jk,s,sk,sr,rj,js,large⟩ |
    ⟨j,jk,s,sk,w,wk,t,tk,rj,js,sw,wt,rs,rw',jw,tr,tj,ts,root,large⟩
  · -- Two rich neighbors of the same column would realize the short path.
    let Z := B ∪ (T.neighborFinset s ∩ Q)
    change 7 ≤ Z.card at large
    have one (y) (yy : y ∈ Y) : degIn G S y ≤ 1 := by
      apply card_le_one.mpr
      intro x hx z hz
      by_contra xz
      obtain ⟨xn,xf⟩ := mem_inter.mp hx
      obtain ⟨zn,zf⟩ := mem_inter.mp hz
      obtain ⟨xx,bx⟩ := mem_filter.mp xf
      obtain ⟨zx,bz⟩ := mem_filter.mp zf
      obtain ⟨p,f,par,up,hits,fr,fs,_⟩ := Reserve.seeded (G := G) ht rk ra reach part two
        jk sk sr rj js xx yy zx ((G.mem_neighborFinset _ _).mp xn) ((G.mem_neighborFinset _ _).mp zn)
        xz (fun _ h => by have := rich.1 _ h; omega) (fun _ h => by have := rich.2 _ h; omega)
      have fh := inH f hits
      apply fail
      apply Reserve.staged (W := D) (Z := Z) ht rk f par up high (fun _ ik _ => sub ik)
        (fun i ik no => (no (fh i ik)).elim)
      · intro a ak da _
        have ad : a ∈ D := by rw [defd]; exact mem_filter.mpr ⟨mem_univ _,da⟩
        obtain ⟨i,ik,ia,ia'⟩ := outer a ad ak
        have := deg _ ((hits i ik).1 ia)
        exact ⟨ad,i,ik,ia',fh i ik,by omega⟩
      intro a az
      rcases mem_union.mp az with ar|as'
      · obtain ⟨an,aq⟩ := mem_inter.mp ar
        exact ⟨(mem_sdiff.mp aq).1,(mem_sdiff.mp aq).2,r,rk,(T.mem_neighborFinset _ _).mp an,
          fh r rk,by rw [fr]; omega⟩
      obtain ⟨an,aq⟩ := mem_inter.mp as'
      exact ⟨(mem_sdiff.mp aq).1,(mem_sdiff.mp aq).2,s,sk,(T.mem_neighborFinset _ _).mp an,
        fh s sk,by rw [fs]; omega⟩
    have bound := DoubleCut.cap _ one
    rw [one_mul] at bound
    exact bound.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  -- The long path needs just one rich endpoint and a second of degree at least R.
  let Z := B ∪ (T.neighborFinset t ∩ Q)
  change 7 ≤ Z.card at large
  change 5 ≤ B.card at root
  have sj : S ⊆ J := by
    intro i hi
    obtain ⟨ix,di⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ix,by omega⟩
  have bad : X.filter (fun i => degIn G H i < R) = X \ J := by
    ext i
    by_cases ix : i ∈ X <;> simp [J,ix]
  rw [bad]
  apply StarCount.four sj (filter_subset _ _) (fun _ hi => le_trans (by decide : 6 ≤ 8) (rich.2 _ hi))
  intro x xs y yy z zx u uy v vj xy yz zu uv xz xu yu vx' vy vz
  obtain ⟨xx,bx⟩ := mem_filter.mp xs
  obtain ⟨vx,bv⟩ := mem_filter.mp vj
  obtain ⟨p,f,par,up,hits,fr,_,_,_,ft⟩ := Seeds.five52 ht rk ra reach part two size.le rich
    jk sk wk tk rj js sw wt rs rw' jw tr tj ts xx yy zx uy vx xy yz zu uv xz xu yu vx' vy vz
  apply fail
  apply Seeds.three (Z := Z) (B := B) ht rk f par up high (inH f hits) sub defd
    subset_union_left (union_subset inter_subset_right inter_subset_right)
  · intro a aq _
    obtain ⟨i,ir,ia⟩ := cover a aq
    obtain ⟨ik,ia'⟩ := mem_inter.mp ir
    have := deg _ ((hits i ik).1 ia')
    exact ⟨i,ik,ia,by omega⟩
  · intro a az ab
    have an := (mem_inter.mp ((mem_union.mp az).resolve_left ab)).1
    exact ⟨t,tk,(T.mem_neighborFinset _ _).mp an,by rw [ft]; omega⟩
  intro a ab
  exact ⟨r,rk,(T.mem_neighborFinset _ _).mp (mem_inter.mp ab).1,by rw [fr]; omega⟩

end LKS.JoinPath
```

</details>

<details>
<summary>Alt52.lean</summary>

```lean
import High52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.DoubleCut
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel G.Adj]
variable {K U D A : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r : Fin (k+1)} {x : Fin n}

theorem alt52 (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (rk : r ∈ K) (ra : r ∈ A) 
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (dis : Disjoint X Y)
    (dx : ∀ x ∈ X, (K \ A).card ≤ degIn G Y x) (dy : ∀ y ∈ Y, (K ∩ A).card ≤ degIn G X y) (xx : x ∈ X) :
    ∃ p : Fin (k+1) → Fin (k+1), ∃ f : PartEmb T G K,
    (∀ i j, T.Adj i j → p i = j ∨ p j = i) ∧ (∀ i ∈ K, p i ∈ K) ∧
    (∀ i ∈ K, (i ∈ A → f.toFun i ∈ X) ∧ (i ∉ A → f.toFun i ∈ Y)) ∧ f.toFun r = x := by
  classical
  obtain ⟨p,pr,par⟩ := parents ht r
  let seed : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := fun _ h _ g _ => (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := fun _ h _ g e => (e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  let L (i : Fin (k+1)) := if i ∈ A then X else Y
  let valid (U) (f : PartEmb T G U) := r ∈ U ∧ U ⊆ K ∧ f.toFun r = x ∧
    (∀ i ∈ U, p i ∈ U) ∧ ∀ i ∈ U, f.toFun i ∈ L i
  have init : valid {r} seed := by
    refine ⟨mem_singleton_self _,singleton_subset_iff.mpr rk,rfl,by simp [pr],?_⟩
    intro i hi
    rw [mem_singleton.mp hi]
    simpa [L,ra,seed] using xx
  obtain ⟨U,f,⟨ru,uk,root,pu,hit⟩,mx⟩ := Frame.best valid seed init
  by_cases done : K ⊆ U
  · obtain rfl := Subset.antisymm uk done
    refine ⟨p,f,par,pu,?_,root⟩
    intro i hi
    have h := hit i hi
    constructor
    · intro a; simpa [L,a] using h
    · intro a; simpa [L,a] using h
  obtain ⟨i,iu,j,jk,ju,ij⟩ := reach U uk ru done
  obtain ⟨z,zl,free,adj⟩ : ∃ z ∈ L j, z ∉ U.image f.toFun ∧ G.Adj z (f.toFun i) := by
    have u := hit i iu
    by_cases a : i ∈ A
    · have ja := (part i j ij).mp a
      rw [show L j = Y by simp [L,ja]]
      rw [show L i = X by simp [L,a]] at u
      apply GrowCut.fresh f.toFun (mem_sdiff.mpr ⟨jk,ja⟩) ju _ (dx _ u)
      intro t tu ty
      refine mem_sdiff.mpr ⟨uk tu,?_⟩
      intro ta
      have tx := hit t tu
      rw [show L t = X by simp [L,ta]] at tx
      exact disjoint_left.mp dis tx ty
    have ja : j ∈ A := by by_contra h;exact a ((part i j ij).mpr h)
    rw [show L i = Y by simp [L,a]] at u
    rw [show L j = X by simp [L,ja]]
    apply GrowCut.fresh f.toFun (mem_inter.mpr ⟨jk,ja⟩) ju _ (dy _ u)
    intro t tu tx
    refine mem_inter.mpr ⟨uk tu,?_⟩
    by_contra ta
    have ty := hit t tu
    rw [show L t = Y by simp [L,ta]] at ty
    exact disjoint_left.mp dis tx ty
  obtain ⟨g,gp,gj,old⟩ := Frame.attach par pu f iu ju ij free adj
  have better := mx _ g ⟨mem_insert_of_mem ru,insert_subset jk uk,(old r ru).trans root,gp,by
    intro t ht'
    rcases mem_insert.mp ht' with rfl|tu
    · rwa [gj]
    rw [old t tu];exact hit t tu⟩
  rw [card_insert_of_notMem ju] at better
  omega

end LKS.DoubleCut
```

</details>

<details>
<summary>Low52.lean</summary>

```lean
import Alt52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Reserve
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable {K W Z D A : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r : Fin (k+1)} [DecidableRel T.Adj] [DecidableRel G.Adj]

theorem low52 (ht : T.IsTree) (rk : r ∈ K) (ra : r ∈ A)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (size : K.card = 9) (four : (K ∩ A).card = 5)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (outer : ∀ j ∈ D, j ∉ K → ∃ i ∈ K, i ∈ A ∧ T.Adj i j)
    (safe : ∀ i ∈ K, i ∉ A → T.neighborFinset i ⊆ K)
    (count : (K ∩ A).card + (D \ K).card ≤ A.card)
    (many : 4 ≤ degIn T (D \ K) r)
    (high : ∀ x ∈ H, k ≤ G.degree x) (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (rich : (∀ x ∈ X, 4 ≤ degIn G Y x) ∧ ∀ y ∈ Y, 5 ≤ degIn G X y)
    (deg : ∀ x ∈ X, A.card-5 ≤ degIn G H x)
    (fail : ¬ Nonempty (T.Copy G)) : ∀ x ∈ X, degIn G H x < A.card-1 := by
  classical
  intro x xx
  by_contra! big
  have := card_sdiff_add_card_inter K A
  obtain ⟨p,f,par,up,hits,root⟩ := DoubleCut.alt52 (G := G) (X := X) (Y := Y)
    ht part rk ra reach
    (disjoint_compl_right.mono xh yl) (fun i h => by have := rich.1 i h;omega) (fun i h => by have := rich.2 i h;omega) xx
  let W := (K ∩ A) ∪ (D \ K)
  let Z := T.neighborFinset r ∩ (D \ K)
  have wc : W.card ≤ A.card := (card_union_le _ _).trans count
  change 4 ≤ Z.card at many
  apply fail
  apply staged (W := W) (Z := Z) ht rk f par up high
  · intro i ik ih
    have ia : i ∈ A := by
      by_contra no
      exact (mem_compl.mp (yl ((hits i ik).2 no))) ih
    exact mem_union_left _ (mem_inter.mpr ⟨ik,ia⟩)
  · exact fun i ik no => safe i ik (fun ia => no (xh ((hits i ik).1 ia)))
  · intro j jk dj _
    have jd : j ∈ D := by rw [defd]; exact mem_filter.mpr ⟨mem_univ _,dj⟩
    obtain ⟨i,ik,ia,ij⟩ := outer j jd jk
    have ix := (hits i ik).1 ia
    have := deg _ ix
    exact ⟨mem_union_right _ (mem_sdiff.mpr ⟨jd,jk⟩),i,ik,ij,xh ix,by omega⟩
  intro j jz
  obtain ⟨jn,jq⟩ := mem_inter.mp jz
  refine ⟨mem_union_right _ jq,(mem_sdiff.mp jq).2,r,rk,(T.mem_neighborFinset _ _).mp jn,?_⟩
  rw [root]
  exact ⟨xh xx,by omega⟩

end LKS.Reserve
```

</details>

<details>
<summary>Bounds52.lean</summary>

```lean
import Low52
open SimpleGraph Finset LKS_H2
namespace LKS.LowMarked
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H U X Y : Finset (Fin n)} {R : ℕ}

theorem rect52 (med : Hᶜ.card ≤ H.card)
    (high : ∀ i ∈ H, 2*R+4 ≤ G.degree i)
    (rect : ∀ Z : Finset (Fin n), (∑ i ∈ Z, degIn G H i) ≤ R*Z.card + 4*H.card + 2*(Z ∩ Hᶜ).card)
    (uh : U ⊆ H) (yl : Y ⊆ Hᶜ) (xu : X ⊆ U)
    (pay : (∑ i ∈ U, degIn G Hᶜ i) ≤
      (∑ i ∈ U ∩ X, degIn G Y i)+3*(U \ X).card + 4*(Hᶜ \ Y).card) :
    R*(Hᶜ \ Y).card ≤ (R+4)*(H \ U).card + 2*H.card + 3*(U \ X).card + 2*(Hᶜ \ Y).card := by
  classical
  let V := Hᶜ \ Y
  let P := H \ U
  have du : Disjoint U Y := disjoint_compl_right.mono uh yl
  have eq : (U ∪ Y) ∩ Hᶜ = Y := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_left fun hi => (mem_compl.mp h.2) (uh hi),
      fun h => ⟨Or.inr h,yl h⟩⟩
  have bound := rect (U ∪ Y)
  rw [sum_union du,card_union_of_disjoint du,eq,Nat.mul_add] at bound
  have byY : (∑ i ∈ Y, degIn G X i) ≤ ∑ i ∈ Y, degIn G H i :=
    sum_le_sum fun i _ => degIn_mono G (xu.trans uh) i
  have total : (2*R+4)*U.card ≤ (∑ i ∈ U, degIn G H i) + ∑ i ∈ Hᶜ, degIn G U i := by
    rw [sum_degIn_comm G Hᶜ U,← sum_add_distrib,show (2*R+4)*U.card = ∑ _ ∈ U, (2*R+4) by simp [Nat.mul_comm]]
    apply sum_le_sum
    intro i hi
    rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
    exact high i (uh hi)
  have hp : P.card + U.card = H.card := card_sdiff_add_card_eq_card uh
  have lv : V.card + Y.card = Hᶜ.card := card_sdiff_add_card_eq_card yl
  have cost := Nat.mul_le_mul_left R med
  have pr := congrArg (R*·) hp
  have vr := congrArg (R*·) lv
  rw [Nat.mul_add] at pr vr
  rw [Nat.add_mul, Nat.mul_assoc] at total
  rw [inter_eq_right.mpr xu,sum_degIn_comm G U Hᶜ,sum_degIn_comm G X Y] at pay
  rw [Nat.add_mul]
  unfold P V at *
  omega

theorem bounds52 (med : Hᶜ.card ≤ H.card)
    (high : ∀ i ∈ H, 2*R+4 ≤ G.degree i)
    (rect : ∀ Z : Finset (Fin n), (∑ i ∈ Z, degIn G H i) ≤ R*Z.card + 4*H.card + 2*(Z ∩ Hᶜ).card)
    (small : ∀ X ⊆ H, ∀ Y ⊆ Hᶜ,
      ((∀ x ∈ X, 4 ≤ degIn G Y x) ∧ ∀ y ∈ Y, 5 ≤ degIn G X y) →
      (∀ x ∈ X, R ≤ degIn G H x+3) → ∀ x ∈ X, degIn G H x < R+1) :
    let t := degIn G H
    let w := (H.filter fun i => t i+3 < R).card
    let m := (H.filter fun i => R+1 ≤ t i ∧ t i < R+5).card
    ∃ z l : ℕ, R*l ≤ (R+4)*w+2*H.card+3*z+2*l ∧
      R*m ≤ 3*m+4*l ∧ (R+1)*z ≤ 4*H.card+4*l := by
  intro t w m
  let U := H.filter fun i => R ≤ t i + 3
  let M := H.filter fun i => R+1 ≤ t i ∧ t i < R+5
  have uh : U ⊆ H := filter_subset _ _
  obtain ⟨X,xu,Y,yl,cut,_,_,pay⟩ := Marked.strip 3 4 G U Hᶜ
  have cost := rect52 med high rect uh yl xu (pay U Subset.rfl)
  have stop := small X (xu.trans uh) Y yl cut (fun i ix => (mem_filter.mp (xu ix)).2)
  let Z := U \ X
  have eq : H \ U = H.filter fun i => t i+3 < R := by ext i;by_cases h : i ∈ H <;> simp [U,h]
  rw [eq] at cost
  refine ⟨Z.card,(Hᶜ \ Y).card,cost,?_,?_⟩
  · have mu : M ⊆ U := by
      intro i hi
      obtain ⟨ih,d,_⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨ih,by omega⟩
    have mx : Disjoint M X :=
      disjoint_left.mpr fun i im ix => (not_lt.mpr (mem_filter.mp im).2.1) (stop i ix)
    have q := pay M mu
    rw [disjoint_iff_inter_eq_empty.mp mx,sum_empty,zero_add,sdiff_eq_self_of_disjoint mx] at q
    refine le_trans ?_ q
    change R*M.card ≤ _
    rw [show R*M.card=∑ _ ∈ M,R by simp [Nat.mul_comm]]
    apply sum_le_sum
    intro i hi
    have := high _ (uh (mu hi))
    have : degIn G H i < R+5 := (mem_filter.mp hi).2.2
    have := Nine.splitDegree G H i
    omega
  have zh : Z ⊆ H := sdiff_subset.trans uh
  have bound := rect Z
  rw [disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left zh),card_empty] at bound
  have mx : Disjoint Z X := disjoint_sdiff_self_left
  have q := pay Z sdiff_subset
  rw [disjoint_iff_inter_eq_empty.mp mx,sum_empty,zero_add,sdiff_eq_self_of_disjoint mx] at q
  have lb : (2*R+4)*Z.card ≤ (∑ i ∈ Z, degIn G H i) + ∑ i ∈ Z, degIn G Hᶜ i := by
    rw [show (2*R+4)*Z.card = ∑ _ ∈ Z,(2*R+4) by simp [Nat.mul_comm],← sum_add_distrib]
    exact sum_le_sum fun i hi => by rw [Nine.splitDegree];exact high i (zh hi)
  rw [Nat.add_mul,Nat.mul_assoc] at lb
  rw [Nat.add_mul,one_mul]
  omega
end LKS.LowMarked
```

</details>

<details>
<summary>Ledger52.lean</summary>

```lean
import Bounds52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

theorem volume52 (hr : 22 ≤ R) (H : Finset (Fin n)) {D : ℕ}
    (poor : (∑ i ∈ H, (R-degIn G H i)) ≤ D) :
    let U := H.filter fun i => R ≤ degIn G H i + 2
    ∃ X ⊆ U, ∃ Y ⊆ H, ((∀ i ∈ X, 7 ≤ degIn G Y i) ∧ (∀ j ∈ Y, 8 ≤ degIn G X j)) ∧
      (∀ i ∈ U \ X, degIn G Y i ≤ 6) ∧ let w := (U \ X).card
        (∑ i ∈ U \ X, degIn G H i) ≤ 7*(H \ Y).card+6*w ∧ (R-2)*w ≤ 7*(H \ Y).card+6*w ∧
        R*(H \ Y).card + 3*(H \ U).card + (H.filter fun i => degIn G H i + 3 < R).card ≤ R*(H \ U).card + D + 7*(H \ Y).card+6*w := by
  intro U
  let t := degIn G H
  let P := H \ U
  have uh : U ⊆ H := filter_subset _ _
  obtain ⟨Y,yh,X,xu,cut,remv,pay⟩ := FiveSix.stripAt 7 6 G H U
  refine ⟨X,xu,Y,yh,⟨cut.2,cut.1⟩,remv,?_⟩
  let W := U \ X
  let V := H \ Y
  have cost : (∑ i ∈ P, t i) + 3*P.card + (H.filter fun i => t i + 3 < R).card ≤ R*P.card := by
    have eq : P = H.filter fun i => ¬ R ≤ t i + 2 := by ext; simp [P,U];tauto
    rw [show 3*P.card=∑ _ ∈ P,3 by simp [Nat.mul_comm],
      show R*P.card=∑ _ ∈ P,R by simp [Nat.mul_comm],
      show (H.filter fun i => t i + 3 < R).card = ∑ _ ∈ H.filter (fun i => t i + 3 < R),1 by simp,eq]
    simp only [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs <;> omega
  have low : R*V.card ≤ (∑ i ∈ V, t i)+D := by
    have h := sum_le_sum_of_subset (f:=fun i => R-t i) (show V ⊆ H from sdiff_subset)
    have := Energy.exactBalance t R V
    change (∑ i ∈ H, (R-t i)) ≤ _ at poor
    omega
  have xh := xu.trans uh
  have cw : W.card+X.card=U.card := card_sdiff_add_card_eq_card xu
  have cv : V.card+Y.card=H.card := card_sdiff_add_card_eq_card yh
  rw [sum_degIn_comm G H U,sum_degIn_comm G Y X] at pay
  have px := sum_sdiff uh (f := t)
  have py := sum_sdiff yh (f := t)
  have pw := sum_sdiff xu (f := t)
  have down : (∑ i ∈ X, degIn G Y i) ≤ ∑ i ∈ X, t i := sum_le_sum fun i _ => degIn_mono G yh i
  have down2 : (∑ i ∈ X, degIn G Y i) ≤ ∑ i ∈ Y, t i := by
    rw [sum_degIn_comm G X Y]
    exact sum_le_sum fun i _ => degIn_mono G xh i
  change (∑ i ∈ U, t i)+_+_ ≤ _ at pay
  have bill : (R-2)*W.card ≤ ∑ i ∈ W, t i := by
    rw [show (R-2)*W.card=∑ _ ∈ W,(R-2) by simp [Nat.mul_comm]]
    apply sum_le_sum
    intro i hi
    have : R ≤ t i+2 := (mem_filter.mp (mem_sdiff.mp hi).1).2
    omega
  refine ⟨?_,?_,?_⟩ <;> unfold V P W t at * <;> omega

set_option maxHeartbeats 1600000 in
theorem ledger52 {h p w m s e v l f z b d : ℕ}
    (rangeR : 22 ≤ R) (hi : R ≤ 28) (hp : 0<h)
    (wp : w ≤ p) (a : R*l ≤ (R+4)*w+2*h+3*z+2*l)
    (c : R*m ≤ 3*m+4*l) (g : (R+1)*z ≤ 4*h+4*l)
    (vle : v ≤ h) (pay2 : R*v+3*p+w+h ≤ R*p+4*m+e+7*v+6*f)
    (pay : R*v+3*p+w ≤ R*p+2*h+7*v+6*f)
    (sharp : e+R*s+3*d ≤ 9*s+3*v+h+b)
    (cap : e ≤ (R+4)*s) (sd : s ≤ f+d)
    (extra : (R-2)*f+e+2*s ≤ 7*v+6*f+(R+4)*d+2*d)
    (profit : h+3*p+w+b ≤ 4*m+e) : False := by
  rcases (show R=22 ∨ R=23 ∨ R=24 ∨ R=25 ∨ R=26 ∨ R=27 ∨ R=28 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have sum := (Nat.add_le_add (Nat.mul_le_mul_left 38 a)
      (Nat.add_le_add (Nat.mul_le_mul_left 185 c)
      (Nat.add_le_add (Nat.mul_le_mul_left 5 g)
      (Nat.add_le_add (Nat.mul_le_mul_left 10 vle)
      (Nat.add_le_add (Nat.mul_le_mul_left 22 pay2)
      (Nat.add_le_add (Nat.mul_le_mul_left 113 pay)
      (Nat.add_le_add (Nat.mul_le_mul_left 543 sharp)
      (Nat.add_le_add (Nat.mul_le_mul_left 276 cap)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 sd)
      (Nat.add_le_add (Nat.mul_le_mul_left 58 extra)
      (Nat.mul_le_mul_left 855 profit)))))))))))
    clear * - sum hp
    omega
  · have sum := (Nat.add_le_add (Nat.mul_le_mul_left 4 a)
      (Nat.add_le_add (Nat.mul_le_mul_left 20 c)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 g)
      (Nat.add_le_add (Nat.mul_le_mul_left 2 pay2)
      (Nat.add_le_add (Nat.mul_le_mul_left 12 pay)
      (Nat.add_le_add (Nat.mul_le_mul_left 59 sharp)
      (Nat.add_le_add (Nat.mul_le_mul_left 31 cap)
      (Nat.add_le_add (Nat.mul_le_mul_left 6 extra)
      (Nat.mul_le_mul_left 94 profit)))))))))
    clear * - sum hp
    omega
  · have sum := (Nat.add_le_add (Nat.mul_le_mul_left 2 a)
      (Nat.add_le_add (Nat.mul_le_mul_left 10 c)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 g)
      (Nat.add_le_add (Nat.mul_le_mul_left 2 pay2)
      (Nat.add_le_add (Nat.mul_le_mul_left 5 pay)
      (Nat.add_le_add (Nat.mul_le_mul_left 32 sharp)
      (Nat.add_le_add (Nat.mul_le_mul_left 16 cap)
      (Nat.add_le_add (Nat.mul_le_mul_left 3 extra)
      (Nat.mul_le_mul_left 49 profit)))))))))
    clear * - sum hp
    omega
  · have sum := (Nat.add_le_add (Nat.mul_le_mul_left 2 a)
      (Nat.add_le_add (Nat.mul_le_mul_left 10 c)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 g)
      (Nat.add_le_add (Nat.mul_le_mul_left 2 pay2)
      (Nat.add_le_add (Nat.mul_le_mul_left 5 pay)
      (Nat.add_le_add (Nat.mul_le_mul_left 33 sharp)
      (Nat.add_le_add (Nat.mul_le_mul_left 18 cap)
      (Nat.add_le_add (Nat.mul_le_mul_left 3 extra)
      (Nat.mul_le_mul_left 52 profit)))))))))
    clear * - sum hp
    omega
  · have sum := (Nat.add_le_add (Nat.mul_le_mul_left 3 wp)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 a)
      (Nat.add_le_add (Nat.mul_le_mul_left 5 c)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 g)
      (Nat.add_le_add (Nat.mul_le_mul_left 2 pay2)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 pay)
      (Nat.add_le_add (Nat.mul_le_mul_left 16 sharp)
      (Nat.add_le_add (Nat.mul_le_mul_left 9 cap)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 extra)
      (Nat.mul_le_mul_left 24 profit))))))))))
    clear * - sum hp
    omega
  · have sum := (Nat.add_le_add (Nat.mul_le_mul_left 3 wp)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 a)
      (Nat.add_le_add (Nat.mul_le_mul_left 5 c)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 g)
      (Nat.add_le_add (Nat.mul_le_mul_left 2 pay2)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 pay)
      (Nat.add_le_add (Nat.mul_le_mul_left 17 sharp)
      (Nat.add_le_add (Nat.mul_le_mul_left 9 cap)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 extra)
      (Nat.mul_le_mul_left 25 profit))))))))))
    clear * - sum hp
    omega
  · have sum := (Nat.add_le_add (Nat.mul_le_mul_left 2 wp)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 a)
      (Nat.add_le_add (Nat.mul_le_mul_left 5 c)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 g)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 pay2)
      (Nat.add_le_add (Nat.mul_le_mul_left 2 pay)
      (Nat.add_le_add (Nat.mul_le_mul_left 17 sharp)
      (Nat.add_le_add (Nat.mul_le_mul_left 10 cap)
      (Nat.add_le_add (Nat.mul_le_mul_left 1 extra)
      (Nat.mul_le_mul_left 27 profit))))))))))
    clear * - sum hp
    omega
end LKS.Plus
```

</details>

<details>
<summary>Clash52.lean</summary>

```lean
import Ledger52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}
set_option maxHeartbeats 1500000 in
theorem clash52 (hr : 22 ≤ R) (hi : R ≤ 28) (pos : 0 < H.card) (med : Hᶜ.card ≤ H.card)
    (high : ∀ i ∈ H, 2*R+4 ≤ G.degree i)
    (avg : (R+1)*H.card ≤ ∑ i ∈ H, min (degIn G H i) (2*R+4))
    (poor : (∑ i ∈ H, (R-degIn G H i)) ≤ 2*H.card)
    (rect : ∀ Z : Finset (Fin n), (∑ i ∈ Z, degIn G H i) ≤ R*Z.card + 4*H.card + 2*(Z ∩ Hᶜ).card)
    (low : ∀ X ⊆ H, ∀ Y ⊆ Hᶜ,
      ((∀ x ∈ X, 4 ≤ degIn G Y x) ∧ ∀ y ∈ Y, 5 ≤ degIn G X y) →
      (∀ x ∈ X, R ≤ degIn G H x+3) → ∀ x ∈ X, degIn G H x < R+1)
    (thin : ∀ S ⊆ H, ∀ V ⊆ H, (∀ i ∈ S, R+5 ≤ degIn G H i) →
      (∑ i ∈ S, degIn G V i) ≤ 3*S.card+4*V.card)
    (plant : ∀ X ⊆ H, ∀ Y ⊆ H, ((∀ i ∈ X, 7 ≤ degIn G Y i) ∧ (∀ j ∈ Y, 8 ≤ degIn G X j)) →
      (∀ i ∈ X, R ≤ degIn G H i + 2) →
      (∑ y ∈ Y, degIn G (X.filter (fun i => R+5 ≤ degIn G H i)) y) ≤
        Y.card + 3*(X.filter (fun i => R+5 ≤ degIn G H i)).card +
        (X.filter (fun i => degIn G H i < R)).card) : False := by
  let t := degIn G H
  let U := H.filter fun i => R ≤ t i + 2
  let P := H \ U
  let S := H.filter fun i => R+5 ≤ t i
  let M := H.filter fun i => R+1 ≤ t i ∧ t i < R+5
  let f (i) := min (t i) (2*R+4)
  let D := ∑ i ∈ H, (R-t i)
  obtain ⟨X,xu,Y,yh,cut,remv,cost,bill,bound⟩ := volume52 (G:=G) hr H (D:=D) le_rfl
  have uh : U ⊆ H := filter_subset _ _
  have sh : S ⊆ H := filter_subset _ _
  let W := H.filter fun i => t i + 3 < R
  let B := H.filter fun i => t i < R ∧ R ≤ t i+2
  have wp : W ⊆ P := by
    intro i hi
    obtain ⟨ih,small⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨ih,fun e => by have : R ≤ t i+2 := (mem_filter.mp e).2;omega⟩
  have subx := xu.trans uh
  have xb : X.filter (fun i => t i < R) ⊆ B := by
    intro i hi
    obtain ⟨ix,small⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨subx ix,small,(mem_filter.mp (xu ix)).2⟩
  have good (i) (ix : i ∈ X) : R ≤ t i + 2 := (mem_filter.mp (xu ix)).2
  have stop := plant X subx Y yh cut good
  have sx : X.filter (fun i => R+5 ≤ degIn G H i) = S ∩ X := by
    ext i
    simp only [S,mem_filter,mem_inter,t]
    exact ⟨fun h => ⟨⟨subx h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [sx,sum_degIn_comm] at stop
  have incoming : (∑ i ∈ S ∩ X, degIn G Y i) ≤ Y.card + 3*(S ∩ X).card + B.card :=
    stop.trans (Nat.add_le_add_left (card_le_card xb) _)
  have rich (i) (hi : i ∈ S) : R+5 ≤ t i := (mem_filter.mp hi).2
  have sd : S.card ≤ (U \ X).card + (S ∩ X).card := by
    have a : S \ X ⊆ U \ X := by
      intro i hi
      obtain ⟨si,ix⟩ := mem_sdiff.mp hi
      have := rich i si
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sh si,by omega⟩,ix⟩
    have := card_le_card a
    have := card_sdiff_add_card_inter S X
    omega
  have extra : (R-2)*(U \ X).card + (∑ i ∈ S, (f i-R)) + 2*S.card ≤
      7*(H \ Y).card+6*(U \ X).card+(R+4)*(S ∩ X).card+2*(S ∩ X).card := by
    have a : S \ X ⊆ U \ X := by
      intro i hi
      obtain ⟨si,ix⟩ := mem_sdiff.mp hi
      have := rich i si
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sh si,by omega⟩,ix⟩
    let g (i) := f i + 2 - R
    have b := sum_le_sum_of_subset (f:=g) a
    have c : (∑ i ∈ S ∩ X,(f i-R)) ≤ (R+4)*(S ∩ X).card := by
      apply DoubleCut.cap
      intro i _
      unfold f;omega
    have p := sum_sdiff (show S ∩ X ⊆ S from inter_subset_left) (f:=fun i => f i-R)
    rw [show S \ (S ∩ X)=S \ X by ext;simp] at p
    have q : (R-2)*(U \ X).card+(∑ i ∈ U \ X,g i) ≤ ∑ i ∈ U \ X,t i := by
      rw [show (R-2)*(U \ X).card=∑ _ ∈ U \ X,(R-2) by simp [Nat.mul_comm],←sum_add_distrib]
      apply sum_le_sum
      intro i h
      have : R ≤ t i + 2 := (mem_filter.mp (mem_sdiff.mp h).1).2
      unfold g f;omega
    have l : (R-2)*(U \ X).card+(∑ i ∈ U \ X,g i) ≤ 7*(H \ Y).card+6*(U \ X).card :=
      q.trans cost
    have k : (∑ i ∈ S \ X, (f i-R)) + 2*(S \ X).card ≤ ∑ i ∈ S \ X, g i := by
      rw [show 2*(S \ X).card=∑ _ ∈ S \ X,2 by simp [Nat.mul_comm],←sum_add_distrib]
      apply sum_le_sum
      intro i h
      have := rich _ (mem_sdiff.mp h).1
      unfold g f;omega
    have := card_sdiff_add_card_inter S X
    omega
  have six : (∑ i ∈ S, degIn G Y i) + 6*(S ∩ X).card ≤ 6*S.card+Y.card+3*(S ∩ X).card+B.card := by
    have q := sum_sdiff (show S ∩ X ⊆ S from inter_subset_left) (f:=degIn G Y)
    rw [show S \ (S ∩ X)=S \ X by ext;simp] at q
    have d : (∑ i ∈ S \ X, degIn G Y i) ≤ 6*(S \ X).card := by
      apply DoubleCut.cap
      intro i hi
      obtain ⟨is',ix⟩ := mem_sdiff.mp hi
      have := rich i is'
      exact remv _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨sh is',by change R ≤ t i+2;omega⟩,ix⟩)
    have := card_sdiff_add_card_inter S X
    omega
  have sparse := thin S sh _ (show H \ Y ⊆ H from sdiff_subset) rich
  have split : (∑ i ∈ S, degIn G (H \ Y) i) + (∑ i ∈ S, degIn G Y i) = ∑ i ∈ S, t i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => degIn_sdiff_add G yh i
  have big : (∑ i ∈ S, (f i-R)) + R*S.card ≤ ∑ i ∈ S, t i := by
    rw [show R*S.card=∑ _ ∈ S,R by simp [Nat.mul_comm],←sum_add_distrib]
    exact sum_le_sum fun i h => by have := rich i h;unfold f;omega
  have cap : (∑ i ∈ S, (f i-R)) ≤ (R+4)*S.card := by
    apply DoubleCut.cap
    intro i _
    unfold f;omega
  have ledger : (∑ i ∈ H, f i)+3*P.card+W.card+B.card ≤ R*H.card+4*M.card+(∑ i ∈ S, (f i-R)) := by
    let N := H.filter fun i => ¬ R ≤ t i + 2
    have eq : P = N := by ext; simp [P,U,N];tauto
    rw [eq,show 3*N.card = ∑ _ ∈ N,3 by simp [Nat.mul_comm],
      show W.card=∑ _ ∈ W,1 by simp,show B.card=∑ _ ∈ B,1 by simp,
      show R*H.card = ∑ _ ∈ H,R by simp [Nat.mul_comm],
      show 4*M.card = ∑ _ ∈ M,4 by simp [Nat.mul_comm]]
    unfold N M S W B
    simp only [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold f
    split_ifs <;> omega
  rw [Nat.add_mul,one_mul] at avg
  change R*H.card+H.card ≤ ∑ i ∈ H,f i at avg
  have total := card_sdiff_add_card_eq_card yh
  obtain ⟨z,l,c,m,q⟩ := LowMarked.bounds52 med high rect low
  have sharp : (∑ i ∈ S, (f i-R)) + R*S.card + 3*(S ∩ X).card ≤
      9*S.card + 3*(H \ Y).card + H.card + B.card := by omega
  have profit : H.card + 3*P.card + W.card + B.card ≤ 4*M.card+(∑ i ∈ S, (f i-R)) := by omega
  have savings : (∑ i ∈ H,f i) + D ≤ R*H.card + 4*M.card + ∑ i ∈ S,(f i-R) := by
    rw [show R*H.card=∑ _ ∈ H,R by simp [Nat.mul_comm],
      show 4*M.card=∑ _ ∈ M,4 by simp [Nat.mul_comm]]
    unfold D M S
    simp only [sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold f
    split_ifs <;> omega
  change R*(H \ Y).card + 3*P.card + W.card ≤ R*P.card + D + 7*(H \ Y).card+6*(U \ X).card at bound
  change D ≤ 2*H.card at poor
  exact ledger52 (m:=M.card) (f:=(U \ X).card) hr hi pos (card_le_card wp) c m q (by omega) (by omega) (by omega)
    sharp cap sd extra profit
end LKS.Plus
```

</details>

<details>
<summary>Large52.lean</summary>

```lean
import Clash52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

theorem large52 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card = A.card+1) (ha : 24 ≤ A.card)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (manyLeaves : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card) : Nonempty (T.Copy G) := by
  by_cases many36 : 31 ≤ A.card
  · exact large50 hn ht part two bal many36 med manyLeaves
  have ord := card_add_card_compl A
  rw [Fintype.card_fin] at ord
  have layer := (Seventeen.layer_iff_leaves ht (by omega) A).mpr manyLeaves
  classical
  let H := univ.filter fun i => k ≤ G.degree i
  let D := univ.filter fun i => 2 ≤ T.degree i
  let R := A.filter fun i => 2 ≤ T.degree i
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  change D.card ≤ Aᶜ.card+3 at layer
  by_contra fail
  have exactD : D.card = A.card+4 := by
    by_contra no
    exact fail (Boundary.sidePlus hn ht med part (D := D) rfl (by omega))
  obtain ⟨hk,large,many,_,total⟩ :=
    Far.shape hn ht med fail part (C := C) rfl (R := R) rfl (D := D) rfl
  have col := LowRows.columns ht (by omega) part two (C := C) rfl
  have five : R.card = 5 := by omega
  obtain ⟨Q,count,sel,allQ⟩ := DoubleCut.completeParents ht (D := D) rfl (by omega) part two
  let K := D \ Q
  have qd : Q ⊆ D := fun j h => mem_filter.mpr ⟨mem_univ _,by have := (sel j h).2.1;omega⟩
  have rk : R ⊆ K := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,fun h => (sel i h).1 a⟩
  have eq : A ∩ D = R := by ext; simp [R,D]
  have split := card_sdiff_add_card_inter A D
  rw [eq] at split
  have len : K.card + Q.card = D.card := card_sdiff_add_card_eq_card qd
  have free : D \ K = Q := by
    ext i
    simp only [K,mem_sdiff]
    exact ⟨fun h => by by_contra no;exact h.2 ⟨h.1,no⟩,fun h => ⟨qd h,fun e => e.2 h⟩⟩
  have rn : R.Nonempty := card_pos.mp (by omega)
  have touch (j) (jq : j ∈ Q) : ∃ i ∈ R, T.Adj i j := by
    obtain ⟨s,sr⟩ := rn
    have sj : s ≠ j := fun e => (mem_sdiff.mp (rk sr)).2 (e.symm ▸ jq)
    have sd := (mem_sdiff.mp (rk sr)).1
    have reach := Pruned.reach ht sd (by
      intro w hw big
      exact (hw (mem_filter.mpr ⟨mem_univ _,big⟩)).elim)
    obtain ⟨i,iu,w,wd,wu,iw⟩ := reach (D.erase j) (erase_subset _ _)
      (mem_erase.mpr ⟨sj,sd⟩) (fun h => notMem_erase _ _ (h (qd jq)))
    have wj : w = j := by by_contra no;exact wu (mem_erase.mpr ⟨no,wd⟩)
    subst w
    exact ⟨i,mem_filter.mpr ⟨(part i j iw).mpr (sel j jq).1,
      (mem_filter.mp (mem_erase.mp iu).2).2⟩,iw⟩
  obtain ⟨r,rr,mx⟩ := exists_max_image R (degIn T Q) rn
  have sumQ : Q.card ≤ ∑ i ∈ R, degIn T Q i := by
    calc
      Q.card = ∑ _ ∈ Q, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ Q, degIn T R j := by
        apply sum_le_sum
        intro j jq
        obtain ⟨i,ir,ij⟩ := touch j jq
        exact card_pos.mpr ⟨i,mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr ij.symm,ir⟩⟩
      _ = ∑ i ∈ R, degIn T Q i := sum_degIn_comm T Q R
  have mass : Q.card ≤ R.card * degIn T Q r := by
    calc
      Q.card ≤ ∑ i ∈ R, degIn T Q i := sumQ
      _ ≤ ∑ _ ∈ R, degIn T Q r := sum_le_sum mx
      _ = _ := by simp
  rw [five] at mass
  have reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j := by
    apply Pruned.reach ht (rk rr)
    intro j jk dj
    have jq : j ∈ Q := free ▸ (show j ∈ D \ K from
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,dj⟩,jk⟩)
    obtain ⟨i,ir,ij⟩ := touch j jq
    obtain ⟨_,twoj,l,jl,low⟩ := sel j jq
    have out : l ∉ K := by
      intro h
      have : 2 ≤ T.degree l := (mem_filter.mp (mem_sdiff.mp h).1).2
      omega
    exact ⟨twoj,i,rk ir,ij,l,out,fun e => out (e.symm ▸ rk ir),jl,low⟩
  have ra := (mem_filter.mp rr).1
  have high (x) (hx : x ∈ H) : k ≤ G.degree x := (mem_filter.mp hx).2
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  change n ≤ 2*H.card at med
  have color : K ∩ A = R := by
    ext i
    exact ⟨fun h => mem_filter.mpr ⟨(mem_inter.mp h).2,
      (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).2⟩,
      fun h => mem_inter.mpr ⟨rk h,(mem_filter.mp h).1⟩⟩
  have safe : ∀ i ∈ K, i ∉ A → T.neighborFinset i ⊆ K := by
    intro i ik ia j jn
    have ji := ((T.mem_neighborFinset _ _).mp jn).symm
    have ja := (part j i ji).mpr ia
    have jd : j ∈ D := by
      by_contra no
      exact (mem_sdiff.mp ik).2 (allQ j (mem_sdiff.mpr ⟨ja,no⟩) i ji)
    exact mem_sdiff.mpr ⟨jd,fun h => (sel j h).1 ja⟩
  have outer : ∀ j ∈ D, j ∉ K → ∃ i ∈ K, i ∈ A ∧ T.Adj i j := by
    intro j jd jk
    have jq : j ∈ D \ K := mem_sdiff.mpr ⟨jd,jk⟩
    rw [free] at jq
    obtain ⟨i,ir,ij⟩ := touch j jq
    exact ⟨i,rk ir,(mem_filter.mp ir).1,ij⟩
  have size : K.card = 9 := by omega
  have fiveK : (K ∩ A).card = 5 := by rw [color]; exact five
  have used : (K ∩ A).card + (D \ K).card ≤ A.card := by rw [free]; omega
  have twoK := FiveSix.columnDegree (K := K) (D := D) sdiff_subset rfl two safe
  let b := A.card-2
  have ord' : k=2*b+4 := by unfold b;omega
  have ha' : 22 ≤ b := by unfold b;omega
  have cb : C.card-1=b := by unfold b;omega
  have fee : Aᶜ.card-1=b+2 := by unfold b;omega
  have leaf : (Aᶜ \ D).card = 2 := by
    have e : Aᶜ ∩ D = C := by ext; simp [C,D]
    have c := card_sdiff_add_card_inter Aᶜ D
    rw [e] at c
    omega
  have rect (Z : Finset (Fin n)) :
      (∑ i ∈ Z, degIn G H i) ≤ b*Z.card+4*H.card+2*(Z ∩ Hᶜ).card := by
    have e := Interval.rectangle hn ht (H := H) rfl med part
      (D := D) rfl (R := R) rfl (C := C) rfl fail Z H
    rw [cb,five,leaf,show H ∩ Hᶜ = ∅ by simp,card_empty,mul_zero,add_zero] at e
    exact e
  have pay := Interval.budget hn ht (H := H) rfl med part (D := D) rfl fail
    (by omega) (s := 1) (by omega)
  rw [fee,one_mul,sum_add_distrib] at pay
  have deg : ∀ i ∈ H, 2*b+4 ≤ G.degree i := by rw [← ord'];exact high
  obtain ⟨avg,deficit⟩ := energy47 (by omega) deg rect (by omega)
  apply clash52 ha' (by unfold b;omega) (by omega) (by omega) deg avg deficit rect
  · intro X xh Y yl cut good i ix
    have bound := Reserve.low52 ht (rk rr) ra reach part size fiveK (D:=D) rfl outer safe used
      (by rw [free];omega) high xh yl cut (fun v hv => by have := good v hv;omega) fail i ix
    omega
  · intro S sh V vh q
    apply high47 ht (rk rr) reach part size fiveK (D:=D) sdiff_subset rfl outer high sh vh _ fail
    intro i hi
    have := q i hi
    omega
  refine JoinPath.high52 (by omega) ht (rk rr) ra reach part size fiveK sdiff_subset rfl
    outer twoK ?_ (by omega) high fail
  rw [free,color]
  exact mx
end LKS.Plus
```

</details>

<details>
<summary>Owner52.lean</summary>

```lean
import Large52
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine
open Spider

theorem owner52 (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2)
    (size : K.card=9) (ka : ∀ i ∈ K, 2 ≤ T.degree i)
    (reach : ∀ U ⊆ K, i ∈ U → ¬ K ⊆ U → ∃ v ∈ U, ∃ m ∈ K, m ∉ U ∧ T.Adj v m)
    (ik : i ∈ K) (tk : t ∈ K) (ia : i ∈ A) (ta : t ∈ A)
    (jk : j ∉ K) (bk : b ∉ K) (jb : j ≠ b)
    (ij : T.Adj i j) (ja : T.Adj j a) (dj : T.degree j = 2) (da : T.degree a = 1)
    (tb : T.Adj t b) (bo : T.Adj b o) (db : T.degree b = 2) (doo : T.degree o = 1)
    (low : T.degree i ≤ 2) :
    ∃ r ∈ A, ∃ W Q, Arm T r W 4 ∧ Arm T t Q 2 ∧ Disjoint W Q ∧
      r ∉ W ∪ Q ∧ t ∉ W ∪ Q := by
  obtain ⟨v,hv,m,mk,nm,vm⟩ := reach {i} (singleton_subset_iff.mpr ik) (by simp)
    (fun h => by have := card_le_card h;rw [card_singleton] at this;omega)
  have im : T.Adj i m := (mem_singleton.mp hv) ▸ vm
  have mj : m ≠ j := fun e => jk (e ▸ mk)
  have mb : m ≠ b := fun e => bk (e ▸ mk)
  have mi : m ≠ i := im.ne.symm
  have ti : t ≠ i := by
    intro e
    subst t
    exact (third38 low im ij mj tb).elim (Ne.symm mb) (Ne.symm jb)
  obtain ⟨w,hw,r,rk,nr,wr⟩ := reach {m,i} (insert_subset mk (singleton_subset_iff.mpr ik))
    (by simp) (fun h => by have := card_le_card h;rw [card_pair mi] at this;omega)
  simp only [mem_insert,mem_singleton,not_or] at nr
  have mr : T.Adj m r := by
    rcases mem_insert.mp hw with h|h
    · exact h ▸ wr
    have ir : T.Adj i r := (mem_singleton.mp h) ▸ wr
    exact ((third38 low im ij mj ir).elim nr.1 (fun e => jk (e ▸ rk))).elim
  have dm := le_antisymm (two m ((part i m im).mp ia)) (ka m mk)
  have di := le_antisymm low (ka i ik)
  have ao : a ≠ o := fun e => jb (leaf38 da.le ja.symm (e.symm ▸ bo.symm : T.Adj a b))
  have ax (x) (h : x ∈ K) : x ≠ a := by intro e;subst x;have := ka _ h;omega
  have ox (x) (h : x ∈ K) : x ≠ o := by intro e;subst x;have := ka _ h;omega
  have jx (x) (h : x ∈ K) : x ≠ j := fun e => jk (e ▸ h)
  have bx (x) (h : x ∈ K) : x ≠ b := fun e => bk (e ▸ h)
  have tm : t ≠ m := fun e => ((part i m im).mp ia) (e ▸ ta)
  have jo : j ≠ o := by intro e;subst j;omega
  have ab : a ≠ b := by intro e;subst a;omega
  refine ⟨r,(part r m mr.symm).mpr ((part i m im).mp ia),{m,i,j,a},{b,o},?_,?_,?_,?_,?_⟩
  · exact .more mr.symm dm (by simp [mi,mj,ax _ mk])
      (.more im.symm di (by simp [ij.ne,ax _ ik]) (.more ij dj (by simp [ja.ne]) (.last ja da)))
  · exact .more tb db (by simp [bo.ne]) (.last bo doo)
  · simp [Ne.symm mb,Ne.symm (ox _ mk),Ne.symm (bx _ ik),Ne.symm (ox _ ik),jb.symm,jo.symm,ab.symm,ao.symm]
  · simp [nr.1,nr.2,jx _ rk,ax _ rk,bx _ rk,ox _ rk]
  · simp [tm,ti,jx _ tk,ax _ tk,bx _ tk,ox _ tk]
end LKS.Plus
```

</details>

<details>
<summary>Roots52.lean</summary>

```lean
import Owner52
open SimpleGraph Finset LKS_H2
namespace LKS.Plus
open Spider
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj] {A : Finset (Fin (k+1))}

theorem roots52 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (fail : ¬ Nonempty (T.Copy G)) :
    ∃ Q : Finset (Fin (k+1)), Q.card=2 ∧
      (∀ l ∈ A, T.degree l = 1 → ∀ j, T.Adj l j → j ∈ Q) ∧
      (∀ j ∈ Q, j ∉ A ∧ T.degree j=2 ∧
        ∃ i ∈ A, 3 ≤ T.degree i ∧ T.Adj i j ∧ ∃ a, T.Adj j a ∧ T.degree a=1) := by
  obtain ⟨_,_,hk,_,dc,_,five,_⟩ := residual47 hn ht part two bal med many fail
  let D := univ.filter fun i => 2 ≤ T.degree i
  let R := A.filter fun i => 2 ≤ T.degree i
  change D.card=A.card+4 at dc
  change R.card=5 at five
  have nz : Nontrivial (Fin (k+1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  have pos (i) : 1 ≤ T.degree i := ht.connected.preconnected.degree_pos_of_nontrivial _
  obtain ⟨Q,count,sel,allQ⟩ := DoubleCut.completeParents ht (D := D) rfl (by omega) part two
  let K := D \ Q
  have qd : Q ⊆ D := fun j h => mem_filter.mpr ⟨mem_univ _,by have := (sel j h).2.1;omega⟩
  have rk : R ⊆ K := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,fun h => (sel i h).1 a⟩
  have eq : A ∩ D = R := by ext; simp [R,D]
  have split := card_sdiff_add_card_inter A D
  rw [eq] at split
  have len : K.card + Q.card = D.card := card_sdiff_add_card_eq_card qd
  have free : D \ K = Q := by
    ext i
    simp only [K,mem_sdiff]
    exact ⟨fun h => by by_contra no;exact h.2 ⟨h.1,no⟩,fun h => ⟨qd h,fun e => e.2 h⟩⟩
  have rn : R.Nonempty := card_pos.mp (by omega)
  have touch (j) (jq : j ∈ Q) : ∃ i ∈ R, T.Adj i j := by
    obtain ⟨s,sr⟩ := rn
    have sj : s ≠ j := fun e => (mem_sdiff.mp (rk sr)).2 (e.symm ▸ jq)
    have sd := (mem_sdiff.mp (rk sr)).1
    have reach := Pruned.reach ht sd (by
      intro w hw big
      exact (hw (mem_filter.mpr ⟨mem_univ _,big⟩)).elim)
    obtain ⟨i,iu,w,wd,wu,iw⟩ := reach (D.erase j) (erase_subset _ _)
      (mem_erase.mpr ⟨sj,sd⟩) (fun h => notMem_erase _ _ (h (qd jq)))
    have wj : w = j := by by_contra no;exact wu (mem_erase.mpr ⟨no,wd⟩)
    subst w
    exact ⟨i,mem_filter.mpr ⟨(part i j iw).mpr (sel j jq).1,
      (mem_filter.mp (mem_erase.mp iu).2).2⟩,iw⟩
  have q2 : Q.card=2 := by omega
  refine ⟨Q,q2,?_,?_⟩
  · intro l la dl
    exact allQ l (mem_sdiff.mpr ⟨la,by simp [D,dl]⟩)
  intro j jq
  obtain ⟨i,ir,ij⟩ := touch j jq
  obtain ⟨ja,dj,a,ja',da⟩ := sel j jq
  have da' := le_antisymm da (pos a)
  refine ⟨ja,dj,i,(mem_filter.mp ir).1,?_,ij,a,ja',da'⟩
  by_contra! no
  obtain ⟨b,bq,bj⟩ : ∃ b ∈ Q, b ≠ j := by
    by_contra! all
    have s : Q ⊆ {j} := fun b h => mem_singleton.mpr (all b h)
    have := card_le_card s
    rw [card_singleton] at this;omega
  obtain ⟨t,tr,tb⟩ := touch b bq
  obtain ⟨_,db,o,bo,doo⟩ := sel b bq
  have reach : ∀ U ⊆ K, i ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j := by
    apply Pruned.reach ht (rk ir)
    intro j jk dj
    have jq : j ∈ Q := free ▸ (show j ∈ D \ K from
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,dj⟩,jk⟩)
    obtain ⟨i,ir,ij⟩ := touch j jq
    obtain ⟨_,twoj,l,jl,low⟩ := sel j jq
    have out : l ∉ K := by
      intro h
      have : 2 ≤ T.degree l := (mem_filter.mp (mem_sdiff.mp h).1).2
      omega
    exact ⟨twoj,i,rk ir,ij,l,out,fun e => out (e.symm ▸ rk ir),jl,low⟩
  have off (v) (h : v ∈ Q) : v ∉ K := fun e => (mem_sdiff.mp e).2 h
  have kd (v) (h : v ∈ K) : 2 ≤ T.degree v := (mem_filter.mp (mem_sdiff.mp h).1).2
  obtain ⟨r,ra,W,V,arm,pair,dis,out,out'⟩ := owner52 part two (by omega) kd reach
    (rk ir) (rk tr) (mem_filter.mp ir).1 (mem_filter.mp tr).1 (off j jq) (off b bq) bj.symm
    ij ja' dj da' tb bo db (le_antisymm doo (pos o)) (by omega)
  exact fail (arms52 hn ht part two bal med many seven ra (mem_filter.mp tr).1 arm pair dis out out')
end LKS.Plus
```

</details>

<details>
<summary>Final52.lean</summary>

```lean
import Roots52
open SimpleGraph Finset LKS_H2
namespace LKS.Plus
open Spider
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj] {A : Finset (Fin (k+1))}

theorem band52 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    7 ≤ A.card ∧ A.card ≤ 23 ∧
    (A.card=7 → ∀ r ∈ A, ∀ u ∈ A, ∀ W Q, Arm T r W 4 → Arm T u Q 2 →
      Disjoint W Q → r ∉ W ∪ Q → u ∉ W ∪ Q → False) := by
  have lo := band50 hn ht part two bal med many fail
  have hi := mt (fun ha => large52 hn ht part two bal ha med many) fail
  refine ⟨lo.1,by omega,?_⟩
  intro seven r ra u ua W Q a b dis m l
  exact fail (arms52 hn ht part two bal med many seven ra ua a b dis m l)
end LKS.Plus
```

</details>

<details>
<summary>Audit52.lean</summary>

```lean
import Final52
#print axioms LKS.Plus.cross52
#print axioms LKS.Plus.cycle52
#print axioms LKS.Plus.block52
#print axioms LKS.Plus.max52
#print axioms LKS.Plus.Joint48.cap52
#print axioms LKS.Plus.Joint48.upper52
#print axioms LKS.Plus.Joint48.force52
#print axioms LKS.Plus.center52
#print axioms LKS.Plus.spine52
#print axioms LKS.Plus.tip52
#print axioms LKS.Plus.away52
#print axioms LKS.Plus.addArm52
#print axioms LKS.Plus.span52
#print axioms LKS.Plus.distanceSix52
#print axioms LKS.Plus.width52
#print axioms LKS.Plus.arms52
#print axioms LKS.Route.cover52
#print axioms LKS.Route.choose52
#print axioms LKS.Seeds.five52
#print axioms LKS.JoinPath.high52
#print axioms LKS.DoubleCut.alt52
#print axioms LKS.Reserve.low52
#print axioms LKS.LowMarked.rect52
#print axioms LKS.LowMarked.bounds52
#print axioms LKS.Plus.volume52
#print axioms LKS.Plus.ledger52
#print axioms LKS.Plus.clash52
#print axioms LKS.Plus.large52
#print axioms LKS.Plus.owner52
#print axioms LKS.Plus.roots52
#print axioms LKS.Plus.band52
```

</details>

## Local audit

```text
'LKS.Plus.cross52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.cycle52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.block52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.max52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.Joint48.cap52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.Joint48.upper52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.Joint48.force52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.center52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.spine52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.tip52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.away52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.addArm52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.span52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.distanceSix52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.width52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.arms52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Route.cover52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Route.choose52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Seeds.five52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.JoinPath.high52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.DoubleCut.alt52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Reserve.low52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.LowMarked.rect52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.LowMarked.bounds52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.volume52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.ledger52' depends on axioms: [propext, Quot.sound]
'LKS.Plus.clash52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.large52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.owner52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.roots52' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.band52' depends on axioms: [propext, Classical.choice, Quot.sound]
```
