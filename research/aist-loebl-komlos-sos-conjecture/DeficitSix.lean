import Mixed
/-!
# LKS-06. Arbitrary internal deficits, a reduction for six, and rigidity

@rafajero with Codex. Lean 4.33.1. Partial toward the general conjecture.

Window.arbitrary covers all k >= 3R-6 and at least R-2 leaves under
internal minimum k-R and the median condition. Six.remaining restricts
the exceptions for R=6. Reserve, Rigid and Spread formalize the
one-position shortfall argument. Transfer.block_or_mean gives a second
reduction with no bound on the number of required low placements.

The remaining short trees and the three-leaf case of the written
proof use additional arguments. No formal claim for those cases here.
Import Mixed.lean at 757ef040f2cbfb466716b19037f2f822951c0d9d in
rafajero/open-math-agents, research/aist-loebl-komlos-sos-conjecture.
See the headers of Mixed and FourSpare for dependencies and credits.
In particular the path and diameter lemmas are from R1.H2 by
@PhantasticUniverse with R1 by @Jakeybakeypants. Problem by @Rickxscz.
-/

section
/-!
# Deficit lemmas for arbitrary internal deficits. LKS-06 by @rafajero with Codex.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Blend LKS.Crown
namespace LKS.Deficit
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Pick one clean vertex when M>l or two siblings when M>2l,
where l counts leaves and M counts nonleaves. -/
lemma select_clean {D : Finset (Fin (k+1))}
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {s : ℕ} (small : s ≤ 2) (large : s * Dᶜ.card < D.card) :
    ∃ r ∈ D, ∃ S ⊆ T.neighborFinset r, S ⊆ D ∧ S.card = s ∧
      ∀ x ∈ S, T.neighborFinset x ⊆ D := by
  classical
  let J := D.filter fun i => T.neighborFinset i ⊆ D
  have jd : J ⊆ D := filter_subset _ _
  have two (i) (d : i ∈ D) : 2 ≤ T.degree i := by rw [defd] at d; exact (mem_filter.mp d).2
  have miss (i) (h : i ∈ D \ J) : 1 ≤ degIn T Dᶜ i := by
    have no : ¬ T.neighborFinset i ⊆ D :=
      fun v => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,v⟩)
    obtain ⟨x,n,e⟩ := not_subset.mp no
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨n,mem_compl.mpr e⟩⟩
  have m1 := Finset.sum_le_sum miss
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one,sum_degIn_comm] at m1
  have m2 : ∑ i ∈ Dᶜ, degIn T (D \ J) i ≤ ∑ _ ∈ Dᶜ, 1 := by
    apply Finset.sum_le_sum
    intro i h
    apply (degIn_le_degree T _ _).trans
    rw [defd] at h
    simp at h
    omega
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at m2
  have order := card_add_card_compl D
  rw [Fintype.card_fin] at order
  have num := card_sdiff_add_card_eq_card jd
  have mass : 2*J.card ≤ ∑ i ∈ D, degIn T J i := by
    rw [sum_degIn_comm]
    calc
      _ = ∑ _ ∈ J, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i h => by
        unfold degIn
        rw [inter_eq_left.mpr (mem_filter.mp h).2,card_neighborFinset_eq_degree]
        exact two _ (jd h)
  have good : ∃ r ∈ D, s ≤ degIn T J r := by
    by_contra! no
    have cap (r) (h : r ∈ D) : degIn T J r + 1 ≤ s := no r h
    have a := Finset.sum_le_sum cap
    rw [sum_add_distrib,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one,
      sum_const_nat (m := s) (fun _ _ => rfl)] at a
    have := card_le_card jd
    rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;>
      omega
  obtain ⟨r,rd,b⟩ := good
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show s ≤ (T.neighborFinset r ∩ J).card from b)
  exact ⟨r,rd,S,sub.trans inter_subset_left,sub.trans (inter_subset_right.trans jd),sz,
    fun i h => (mem_filter.mp (mem_inter.mp (sub h)).2).2⟩

/-- A set of clean siblings bridges an arbitrary deficit R in
internal degree. The deficit after leaf removal is the number of
siblings that need to be placed across the cut. -/
theorem siblings_copy (ht : T.IsTree) (pos : 1 ≤ k)
    {D : Finset (Fin (k+1))} (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {r : Fin (k+1)} (rd : r ∈ D) {S : Finset (Fin (k+1))}
    (sr : S ⊆ T.neighborFinset r) (sd : S ⊆ D)
    (clean : ∀ x ∈ S, T.neighborFinset x ⊆ D)
    {R : ℕ} (num : S.card + k + 1 = D.card + R)
    {X Y Z : Finset (Fin n)} (dis : Disjoint X Y) (zx : Z ⊆ X) (zn : Z.Nonempty)
    (high : ∀ x ∈ X, k ≤ G.degree x)
    (inner : ∀ x ∈ X, k ≤ degIn G X x + R)
    (dx : ∀ x ∈ Z, S.card ≤ degIn G Y x)
    (dy : ∀ y ∈ Y, R ≤ degIn G Z y + 1) :
    Nonempty (T.Copy G) := by
  have two (i) (h : i ∈ D) : 2 ≤ T.degree i := by rw [defd] at h; exact (mem_filter.mp h).2
  let N := fun i => (T.neighborFinset i).erase r
  let M := insert r (S.biUnion N)
  let K := S ∪ M
  obtain ⟨A,_,part⟩ := small_side ht
  have rel (i) (h : i ∈ S) : i ∈ A ↔ r ∉ A :=
    part i r ((T.mem_neighborFinset _ _).mp (sr h)).symm
  have via (j) (h : j ∈ M) : j = r ∨ ∃ i ∈ S, T.Adj i j := by
    rcases mem_insert.mp h with e|g
    · exact .inl e
    obtain ⟨i,a,b⟩ := mem_biUnion.mp g
    exact .inr ⟨i,a,(T.mem_neighborFinset _ _).mp (mem_erase.mp b).2⟩
  have rk : r ∈ K := mem_union_right _ (mem_insert_self _ _)
  have sk : S ⊆ K := subset_union_left
  have side (i) (h : i ∈ K) : i ∈ S ↔ (i ∈ A ↔ r ∉ A) := by
    refine ⟨rel i,fun e => ?_⟩
    rcases mem_union.mp h with g|g
    · exact g
    rcases via i g with f|⟨j,hj,a⟩
    · subst i; tauto
    have := rel j hj
    have := part j i a
    tauto
  have kd : K ⊆ D := by
    intro i h
    rcases mem_union.mp h with a|a
    · exact sd a
    rcases via i a with a|⟨j,hj,e⟩
    · exact a.symm ▸ rd
    exact clean _ hj ((T.mem_neighborFinset _ _).mpr e)
  have width' : M.card + D.card ≤ k + S.card := width ht (by omega) two sd sr
  apply Piece.local_block ht rk (fun h => ((T.mem_neighborFinset _ _).mp (sr h)).ne rfl)
    sk kd _ _ _ (fun i h => by rw [defd]; exact mem_filter.mpr ⟨mem_univ _,h⟩) dis zx zn high
  · intro x h
    have := dx _ h
    omega
  · intro y h
    have sub : K \ S ⊆ M := fun i a =>
      (mem_union.mp (mem_sdiff.mp a).1).resolve_left (mem_sdiff.mp a).2
    have := card_le_card sub
    have := dy _ h
    omega
  · intro x h
    have := inner _ h
    omega
  · intro U _ ru bad
    by_contra! locked
    have su (i) (h : i ∈ S) : i ∈ U := by
      by_contra no
      exact locked _ ru _ (sk h) no ((T.mem_neighborFinset _ _).mp (sr h))
    apply bad
    intro j h
    rcases mem_union.mp h with a|a
    · exact su _ a
    rcases via j a with e|⟨i,hi,a⟩
    · exact e.symm ▸ ru
    by_contra no
    exact locked _ (su _ hi) _ h no a
  · intro i h j g a
    rw [side i h,side j g,part i j a]
    tauto
  intro i h j a
  apply mem_union_right
  by_cases e : j = r
  · exact mem_insert.mpr (.inl e)
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,h,mem_erase.mpr ⟨e,a⟩⟩)

end LKS.Deficit
end

section
/-!
# Window lemmas for arbitrary internal deficits. LKS-06 by @rafajero with Codex.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Deficit
namespace LKS.Window
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- For a failure with at most two missing positions, neither the
average-degree branch nor the clean sibling branch can apply. -/
theorem obstruction (n k R : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card) (inner : ∀ x ∈ H, k ≤ degIn G H x + R)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (D : Finset (Fin (k+1))) (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (few : D.card + R ≤ k+3) (fail : ¬ Nonempty (T.Copy G)) :
    k+1 < D.card+R ∧ R+2 < k ∧
    (D.card+R = k+2 → R+3 < k ∧ k+1 < 2*R-1) ∧ (D.card+R = k+3 → k+6 < 3*R) ∧
    ¬ ∃ r ∈ D, ∃ S ⊆ T.neighborFinset r, S ⊆ D ∧
      S.card+k+1 = D.card+R ∧ ∀ x ∈ S, T.neighborFinset x ⊆ D := by
  classical
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defn ▸ med
  have pos : 1 ≤ k := by
    by_contra! z
    exact fail (lks_of_min_deg hn G (fun _ => by omega) T ht)
  have big : 6 ≤ R := by
    by_contra! a
    exact fail (Result.min_five n k hn G H defn med
      (fun i h => by have := inner i h; omega) T ht)
  have order := card_add_card_compl H
  rw [Fintype.card_fin] at order
  have high (x) (hx : x ∈ H) : k ≤ G.degree x := by rw [defn] at hx; exact (mem_filter.mp hx).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨_,⟨b,branch⟩,_⟩ := Bridge.necessary hn pos G orig T ht fail
  have dn : b ∈ D := by rw [defd]; exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have gap : k+1 < D.card + R := by
    by_contra! no
    exact fail (Anchor.one_extra ht defd ⟨b,dn⟩ high
      (fun i h => by have := inner _ h; omega) hx (by have := inner x hx; omega))
  obtain ⟨d,p,dp,_,path,mx⟩ := tree_longest_path pos T ht
  have long : 6 ≤ d := by
    by_contra! small
    obtain ⟨a,b,e,t⟩ := tree_central_edge_of_diam_le_five ht dp (by omega) path mx
    exact fail (lks_diam5_of_central_edge hn pos G orig T ht a b e t)
  have avg : ∑ x ∈ H, degIn G H x ≤ (D.card-2)*H.card := by
    by_contra! many
    exact fail (Result.average ht defd long path high
      (fun i h => by have := inner _ h; omega) many)
  have dk : 5 < D.card := by
    by_contra! no
    apply fail
    apply Sparse.average_three n k hn G H defn med _ T ht
    exact avg.trans (Nat.mul_le_mul_right H.card (by omega))
  have sum : k*H.card ≤ (∑ x ∈ H, degIn G H x) + ∑ x ∈ H, degIn G Hᶜ x := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ H, k := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x h => by
        rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
        exact high _ h
  have cut : (R-1)*H.card ≤ ∑ x ∈ H, degIn G Hᶜ x := by
    have lim := Nat.mul_le_mul_right H.card (show D.card-2+(R-1) ≤ k by omega)
    rw [Nat.add_mul] at lim
    omega
  have l : 1 ≤ Hᶜ.card := by
    have a := Peel.rectangle G H Hᶜ
    by_contra! no
    rw [show Hᶜ.card = 0 by omega,mul_zero] at a
    have := Nat.mul_pos (show 0 < R-1 by omega) (show 0 < H.card by omega)
    omega
  have px : R-2 ≤ H.card := by
    have a := Peel.rectangle G H Hᶜ
    have b := Nat.mul_le_mul_left H.card (show Hᶜ.card ≤ H.card by omega)
    have lt := Nat.le_of_mul_le_mul_right (cut.trans (a.trans b)) (show 0 < H.card by omega)
    omega
  have many : 1*H.card+(R-2)*Hᶜ.card < (∑ x ∈ H, degIn G Hᶜ x)+(R-2)*1 := by
    have a := Nat.mul_le_mul_left (R-2) (show Hᶜ.card ≤ H.card by omega)
    rw [show R-1=1+(R-2) by omega,Nat.add_mul] at cut
    omega
  obtain ⟨U,ux,V,vy,un,_,du,dv⟩ := Peel.core G (R-2) 1 H Hᶜ px l many
  have none : ¬ ∃ r ∈ D, ∃ S ⊆ T.neighborFinset r, S ⊆ D ∧
      S.card+k+1 = D.card+R ∧ ∀ x ∈ S, T.neighborFinset x ⊆ D := by
    rintro ⟨r,rd,S,sr,sd,num,cl⟩
    exact fail (siblings_copy ht pos defd rd sr sd cl num
      (Disjoint.mono_right vy disjoint_compl_right) ux un high inner
      (fun i h => by have := du _ h; omega) (fun i h => by have := dv _ h; omega))
  let s := D.card+R-(k+1)
  have bad : D.card ≤ s * Dᶜ.card := by
    by_contra! good
    obtain ⟨r,rd,S,sr,sd,eq,cl⟩ := select_clean defd (s := s) (by unfold s; omega) good
    exact none ⟨r,rd,S,sr,sd,by unfold s at eq; omega,cl⟩
  have := card_add_card_compl D
  rw [Fintype.card_fin] at this
  refine ⟨gap,by omega,?_,?_,none⟩
  · intro e
    rw [show s = 1 by unfold s; omega,one_mul] at bad
    constructor <;> omega
  intro e
  rw [show s = 2 by unfold s; omega] at bad
  omega

/-- Uniform transfer for unbounded deficits. If k is at least 3R-6,
all trees with at least R-2 leaves work. -/
theorem arbitrary (n k R : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card) (inner : ∀ x ∈ H, k ≤ degIn G H x + R)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (D : Finset (Fin (k+1))) (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (width : 3*R ≤ k+6) (leaves : D.card + R ≤ k+3) : Nonempty (T.Copy G) := by
  by_contra no
  obtain ⟨a,b,c,d,_⟩ := obstruction n k R hn G H defn med inner T ht D defd leaves no
  by_cases e : D.card+R = k+2
  · have := c e
    omega
  have := d (by omega)
  omega

end LKS.Window
end

section
/-!
# Reserve lemmas for arbitrary internal deficits. LKS-06 by @rafajero with Codex.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Blend
namespace LKS.Reserve
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- With one too few internal neighbors we may still fill all
nonleaves except a tip whose parent is already in the block. -/
theorem except_tip (ht : T.IsTree)
    {p : Fin (k+1) → Fin (k+1)} (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {K S D : Finset (Fin (k+1))} (sk : S ⊆ K) (kd : K ⊆ D)
    (closed : ∀ x ∈ K, p x ∈ K) (settled : ∀ x ∈ S, T.neighborFinset x ⊆ K)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {v a : Fin (k+1)} (ak : a ∈ K) (vd : v ∈ D) (vk : v ∉ K)
    (_va : T.Adj v a) (tip : ∀ i ∈ D, T.Adj v i → i = a)
    {X : Finset (Fin n)}
    (cap : ∀ x ∈ X, D.card ≤ degIn G X x + S.card + 2)
    (f : PartEmb T G K)
    (placed : ∀ i ∈ K, f.toFun i ∈ X ↔ i ∉ S) :
    ∃ (U : Finset (Fin (k+1))) (g : PartEmb T G U),
      K ⊆ U ∧ U ⊆ D ∧ v ∉ U ∧ (∀ i ∈ U, p i ∈ U) ∧
      (∀ i ∈ U, g.toFun i ∈ X ↔ i ∉ S) ∧ (∀ i ∈ K, g.toFun i = f.toFun i) ∧
      D ⊆ insert v U := by
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    K ⊆ U ∧ U ⊆ D ∧ v ∉ U ∧ (∀ i ∈ U, p i ∈ U) ∧
      (∀ i ∈ U, g.toFun i ∈ X ↔ i ∉ S) ∧ ∀ i ∈ K, g.toFun i = f.toFun i
  obtain ⟨U,g,⟨ku,ud,vu,up,ok,fixed⟩,mx⟩ :=
    best P f ⟨Subset.refl _,kd,vk,closed,placed,fun _ _ => rfl⟩
  have edge (u) (hu : u ∈ U) (w) (hw : w ∉ U) (uw : T.Adj u w) : g.toFun u ∈ X :=
    (ok u hu).mpr fun h => hw (ku (settled u h ((T.mem_neighborFinset _ _).mpr uw)))
  refine ⟨U,g,ku,ud,vu,up,ok,fixed,?_⟩
  by_contra no
  have small := card_lt_card (show insert v U ⊂ D from ⟨insert_subset vd ud,no⟩)
  rw [card_insert_of_notMem vu] at small
  have dk (i) (h : 2 ≤ T.degree i) : i ∈ D := by rw [defd]; exact mem_filter.mpr ⟨mem_univ _,h⟩
  have boundary : ∃ i ∈ insert v U, ∃ j, j ∉ insert v U ∧ T.Adj i j ∧ 2 ≤ T.degree j := by
    by_contra! b
    apply no
    intro j jd
    by_contra h
    obtain ⟨i,hi,ji⟩ := GrowCut.stop ht (insert_nonempty v U)
      (fun i g j a e => by have := b _ g _ a e; omega) j h
    rw [defd] at jd
    exact (b _ hi _ h ji.symm).not_ge (mem_filter.mp jd).2
  obtain ⟨u,hu,w,hw',uw,dw⟩ := boundary
  have wd := dk _ dw
  have hw : w ∉ U := fun b => hw' (mem_insert_of_mem b)
  have wv : w ≠ v := fun e => hw' (mem_insert.mpr (.inl e))
  have hu : u ∈ U := (mem_insert.mp hu).resolve_left fun e => by
    rw [e] at uw
    exact hw ((tip w wd uw).symm ▸ ku ak)
  have ux := edge _ hu _ hw uw
  have su := sk.trans ku
  have num : (U ∩ Sᶜ).card ≤ degIn G X (g.toFun u) := by
    have e : U ∩ Sᶜ = U \ S := by ext; simp
    rw [e]
    have := card_sdiff_add_card_eq_card su
    have := cap _ ux
    omega
  obtain ⟨z,zx,zu,az⟩ := internal g (fun i h a => mem_compl.mpr ((ok i h).mp a)) hu ux num
  obtain ⟨l,lp,lw,lu⟩ := attach par up g hu hw uw zu az
  have next : P (insert w U) l := by
    refine ⟨ku.trans (subset_insert _ _),insert_subset wd ud,fun e => wv ((mem_insert.mp e).resolve_right vu).symm,lp,?_,
      fun i h => (lu _ (ku h)).trans (fixed i h)⟩
    intro i h
    rcases mem_insert.mp h with e|a
    · rw [e,lw]
      exact iff_of_true zx (fun h => hw (su h))
    rw [lu _ a]
    exact ok _ a
  have h := mx _ l next
  rw [card_insert_of_notMem hw] at h
  omega

end LKS.Reserve
end

section
/-!
# Rigid lemmas for arbitrary internal deficits. LKS-06 by @rafajero with Codex.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Blend LKS.Reserve
namespace LKS.Rigid
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- At failure every old high image belongs to the closed
neighborhood of the anchor. An unused neighbor of the anchor
outside the high set cannot lead out of that neighborhood if
the omitted tip has exactly one leaf to restore. -/
theorem forced (ht : T.IsTree)
    {p : Fin (k+1) → Fin (k+1)} (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {K S D : Finset (Fin (k+1))} (sk : S ⊆ K) (kd : K ⊆ D)
    (closed : ∀ x ∈ K, p x ∈ K) (settled : ∀ x ∈ S, T.neighborFinset x ⊆ K)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {v a : Fin (k+1)} (ak : a ∈ K) (vd : v ∈ D) (vk : v ∉ K)
    (va : T.Adj v a) (tip : ∀ i ∈ D, T.Adj v i → i = a)
    {X : Finset (Fin n)}
    (cap : ∀ x ∈ X, D.card ≤ degIn G X x + S.card + 2)
    (f : PartEmb T G K)
    (placed : ∀ i ∈ K, f.toFun i ∈ X ↔ i ∉ S)
    (high : ∀ x ∈ X, k ≤ G.degree x) (fail : ¬ Nonempty (T.Copy G)) :
    D.card = degIn G X (f.toFun a) + S.card + 2 ∧
    (∀ i ∈ K, i ∉ S → i ≠ a → G.Adj (f.toFun a) (f.toFun i)) ∧
    (∀ l, T.Adj v l → l ∉ D → (∀ j, T.Adj v j → j = a ∨ j = l) →
      ∀ y, y ∉ X → y ∉ K.image f.toFun → G.Adj (f.toFun a) y →
      ∀ z ∈ X, G.Adj y z → z = f.toFun a ∨ G.Adj (f.toFun a) z) := by
  classical
  obtain ⟨U,g,ku,ud,vu,up,ok,fixed,full⟩ :=
    except_tip ht par sk kd closed settled defd ak vd vk va tip cap f placed
  have su := sk.trans ku
  have au := ku ak
  have as' : a ∉ S := fun h => vk (settled _ h ((T.mem_neighborFinset _ _).mpr va.symm))
  have ax := (ok a au).mpr as'
  have nd (j) (h : 2 ≤ T.degree j) : j ∈ D := by rw [defd]; exact mem_filter.mpr ⟨mem_univ _,h⟩
  have complete {W : Finset (Fin (k+1))} (dw : D ⊆ W) (b : PartEmb T G W)
      (legal : ∀ i ∈ W, ∀ j, j ∉ W → T.Adj i j → b.toFun i ∈ X) : False := by
    obtain ⟨_,_,j,h,_,d⟩ := barrier ht fail ⟨v,dw vd⟩ b
      (fun i hi j hj e => high _ (legal i hi j hj e))
    exact h (dw (nd _ d))
  have good (i) (h : i ∈ U) (j) (d : j ∉ D) (e : T.Adj i j) : g.toFun i ∈ X :=
    (ok i h).mpr fun w => d (kd (settled _ w ((T.mem_neighborFinset _ _).mpr e)))
  have used (z) (zx : z ∈ X) (adj : G.Adj (g.toFun a) z) : z ∈ U.image g.toFun := by
    by_contra fresh
    obtain ⟨b,_,bv,bu⟩ := attach par up g au vu va.symm fresh adj.symm
    apply complete full b
    intro i hi j hj e
    rcases mem_insert.mp hi with rfl|h
    · rw [bv]; exact zx
    rw [bu _ h]
    exact good _ h _ (fun b => hj (full b)) e
  let M := (U \ S).erase a
  have am : a ∈ U \ S := mem_sdiff.mpr ⟨au,as'⟩
  have total : D.card = M.card + S.card + 2 := by
    have := card_erase_add_one am
    have := card_sdiff_add_card_eq_card su
    have eq := full.antisymm (insert_subset vd ud)
    rw [eq,card_insert_of_notMem vu]
    unfold M
    omega
  have sub : G.neighborFinset (g.toFun a) ∩ X ⊆ M.image g.toFun := by
    intro z h
    obtain ⟨e,x⟩ := mem_inter.mp h
    have a' := (G.mem_neighborFinset _ _).mp e
    obtain ⟨i,b,rfl⟩ := mem_image.mp (used _ x a')
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun q => a'.ne (congrArg _ q.symm),
      mem_sdiff.mpr ⟨b,(ok _ b).mp x⟩⟩)
  have sz : M.card ≤ degIn G X (g.toFun a) := by have := cap _ ax; omega
  have same := eq_of_subset_of_card_le sub (card_image_le.trans sz)
  have linked (i) (h : i ∈ U) (ns : i ∉ S) (ne : i ≠ a) : G.Adj (g.toFun a) (g.toFun i) := by
    have t : g.toFun i ∈ M.image g.toFun :=
      mem_image_of_mem _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨h,ns⟩⟩)
    rw [← same] at t
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp t).1
  refine ⟨?_,?_,?_⟩
  · rw [← fixed _ ak]
    have c : degIn G X (g.toFun a) ≤ M.card := (card_le_card sub).trans card_image_le
    omega
  · intro i h ns ne
    rw [← fixed _ ak,← fixed _ h]
    exact linked _ (ku h) ns ne
  intro l vl ld only y yx yn ay z zx yz
  rw [← fixed _ ak] at ay ⊢
  by_contra! behind
  have yu : y ∉ U.image g.toFun := by
    intro h
    obtain ⟨i,t,rfl⟩ := mem_image.mp h
    have is : i ∈ S := by by_contra a'; exact yx ((ok _ t).mpr a')
    exact yn (mem_image.mpr ⟨i,sk is,(fixed _ (sk is)).symm⟩)
  obtain ⟨b,bp,bv,bu⟩ := attach par up g au vu va.symm yu ay.symm
  have fresh : z ∉ (insert v U).image b.toFun := by
    intro memz
    obtain ⟨i,t,e⟩ := mem_image.mp memz
    rcases mem_insert.mp t with rfl|h
    · exact yz.ne (bv.symm.trans e)
    rw [bu _ h] at e
    subst z
    exact behind.2 (linked _ h ((ok _ h).mp zx) (fun q => behind.1 (congrArg _ q)))
  have lu : l ∉ insert v U := fun h => ld (insert_subset vd ud h)
  obtain ⟨t,_,tl,tb⟩ := attach par bp b (mem_insert_self _ _) lu vl fresh
    (by rw [bv]; exact yz.symm)
  have incl := full.trans (subset_insert l _)
  apply complete incl t
  intro i hi j hj e
  rcases mem_insert.mp hi with rfl|h
  · rw [tl]; exact zx
  rw [tb _ h]
  rcases mem_insert.mp h with rfl|h
  · rcases only _ e with rfl|rfl
    · exact (hj (incl (kd ak))).elim
    exact (hj (mem_insert_self _ _)).elim
  rw [bu _ h]
  exact good _ h _ (fun w => hj (incl w)) e

end LKS.Rigid
end

section
/-!
# Six lemmas for arbitrary internal deficits. LKS-06 by @rafajero with Codex.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Window LKS.Deficit
namespace LKS.Six
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Six missing internal neighbors. Any hypothetical obstruction
has three leaves, or four leaves in the short range 9 through 11
with no clean siblings. -/
theorem remaining (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card) (inner : ∀ x ∈ H, k ≤ degIn G H x + 6)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (D : Finset (Fin (k+1))) (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (fail : ¬ Nonempty (T.Copy G)) :
    (D.card + 2 = k) ∨
    (D.card + 3 = k ∧ 9 ≤ k ∧ k ≤ 11 ∧
      ¬ ∃ r ∈ D, ∃ S ⊆ T.neighborFinset r, S ⊆ D ∧
        S.card = 2 ∧ ∀ x ∈ S, T.neighborFinset x ⊆ D) := by
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defn ▸ med
  have pos : 1 ≤ k := by
    by_contra! z
    exact fail (lks_of_min_deg hn G (fun _ => by omega) T ht)
  obtain ⟨_,⟨b,br⟩,_⟩ := Bridge.necessary hn pos G orig T ht fail
  have cardD := Anchor.size ht pos br
  rw [← defd] at cardD
  by_cases eq : D.card + 2 = k
  · exact .inl eq
  obtain ⟨g,lo,one,two,no⟩ := obstruction n k 6 hn G H defn med inner T ht D defd
    (by omega) fail
  have u : D.card + 3 = k := by
    by_contra neq
    have := one (by omega)
    omega
  refine .inr ⟨u,lo,by omega,?_⟩
  rintro ⟨r,rd,S,sr,sd,sz,cl⟩
  exact no ⟨r,rd,S,sr,sd,by omega,cl⟩

/-- At internal minimum k-6 all trees with five or more leaves
are covered without a lower bound on k. -/
theorem five_leaves (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card) (inner : ∀ x ∈ H, k ≤ degIn G H x + 6)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (D : Finset (Fin (k+1))) (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (leaves : D.card + 4 ≤ k) : Nonempty (T.Copy G) := by
  by_contra no
  have := remaining n k hn G H defn med inner T ht D defd no
  omega

/-- The only remaining tree size exceptions with four leaves are
small and have no pair of clean siblings. -/
theorem four_leaves (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card) (inner : ∀ x ∈ H, k ≤ degIn G H x + 6)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (D : Finset (Fin (k+1))) (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (leaves : D.card + 3 ≤ k)
    (cases : k ≤ 8 ∨ 12 ≤ k ∨
      ∃ r ∈ D, ∃ S ⊆ T.neighborFinset r, S ⊆ D ∧
        S.card = 2 ∧ ∀ x ∈ S, T.neighborFinset x ⊆ D) : Nonempty (T.Copy G) := by
  by_contra no
  rcases remaining n k hn G H defn med inner T ht D defd no with a|⟨_,b,c,d⟩
  · omega
  rcases cases with e|e|e
  · omega
  · omega
  exact d e

end LKS.Six
end

section
/-!
# Spread lemmas for arbitrary internal deficits. LKS-06 by @rafajero with Codex.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Rigid
namespace LKS.Spread
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Closed neighborhood within the specified set. -/
def zone (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Finset (Fin n)) (z : Fin n) :=
  insert z (G.neighborFinset z ∩ X)

lemma volume (X : Finset (Fin n)) (z : Fin n) :
    (zone G X z).card = degIn G X z + 1 := by
  unfold zone degIn
  rw [card_insert_of_notMem]
  intro h
  exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).ne rfl

/-- Any occupied high vertex with a further nonleaf available
has the very same closed neighborhood as the anchor. -/
theorem boundary (ht : T.IsTree)
    {p : Fin (k+1) → Fin (k+1)} (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {K S D : Finset (Fin (k+1))} (sk : S ⊆ K) (kd : K ⊆ D)
    (closed : ∀ x ∈ K, p x ∈ K) (settled : ∀ x ∈ S, T.neighborFinset x ⊆ K)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {v a : Fin (k+1)} (ak : a ∈ K) (vd : v ∈ D) (vk : v ∉ K)
    (va : T.Adj v a) (tip : ∀ i ∈ D, T.Adj v i → i = a)
    {X : Finset (Fin n)}
    (cap : ∀ x ∈ X, D.card ≤ degIn G X x + S.card + 2)
    (f : PartEmb T G K)
    (placed : ∀ i ∈ K, f.toFun i ∈ X ↔ i ∉ S)
    (high : ∀ x ∈ X, k ≤ G.degree x) (fail : ¬ Nonempty (T.Copy G))
    {u w : Fin (k+1)} (uk : u ∈ K) (uw : T.Adj u w)
    (wd : w ∈ D) (wk : w ∉ K) (wv : w ≠ v) :
    zone G X (f.toFun u) = zone G X (f.toFun a) := by
  obtain ⟨sz,seen,_⟩ := forced ht par sk kd closed settled defd ak vd vk va tip cap f placed high fail
  have ux : f.toFun u ∈ X := (placed _ uk).mpr fun h => wk
    (settled u h ((T.mem_neighborFinset _ _).mpr uw))
  have old (i) (h : i ∈ K) (x : f.toFun i ∈ X) : f.toFun i ∈ zone G X (f.toFun a) := by
    by_cases e : i = a
    · rw [e]; exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (seen _ h ((placed _ h).mp x) e),x⟩)
  refine eq_of_subset_of_card_le ?_ (by rw [volume,volume]; have := cap _ ux; omega)
  intro z h
  rcases mem_insert.mp h with rfl|h
  · exact old u uk ux
  obtain ⟨a',zx⟩ := mem_inter.mp h
  by_cases used : z ∈ K.image f.toFun
  · obtain ⟨i,b,rfl⟩ := mem_image.mp used
    exact old _ b zx
  obtain ⟨g,gp,gw,gk⟩ := attach par closed f uk wk uw used ((G.mem_neighborFinset _ _).mp a').symm
  have sub := subset_insert w K
  have ws : w ∉ S := fun h => wk (sk h)
  have place (i) (h : i ∈ insert w K) : g.toFun i ∈ X ↔ i ∉ S := by
    rcases mem_insert.mp h with rfl|e
    · rw [gw]; exact iff_of_true zx ws
    rw [gk _ e]; exact placed _ e
  have fresh := (forced ht par (sk.trans sub) (insert_subset wd kd) gp
    (fun i b => (settled _ b).trans sub) defd (sub ak) vd
    (fun h => vk ((mem_insert.mp h).resolve_left wv.symm)) va tip cap g place high fail).2.1
    _ (mem_insert_self w K) ws (fun e => wk (e.symm ▸ ak))
  rw [gw,gk _ ak] at fresh
  exact mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr fresh,zx⟩)

/-- A further edge allows propagation to every unoccupied high
vertex in the closed neighborhood, irrespective of the choice of
the previously occupied high vertices. -/
theorem second (ht : T.IsTree)
    {p : Fin (k+1) → Fin (k+1)} (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {K S D : Finset (Fin (k+1))} (sk : S ⊆ K) (kd : K ⊆ D)
    (closed : ∀ x ∈ K, p x ∈ K) (settled : ∀ x ∈ S, T.neighborFinset x ⊆ K)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {v a : Fin (k+1)} (ak : a ∈ K) (vd : v ∈ D) (vk : v ∉ K)
    (va : T.Adj v a) (tip : ∀ i ∈ D, T.Adj v i → i = a)
    {X : Finset (Fin n)}
    (cap : ∀ x ∈ X, D.card ≤ degIn G X x + S.card + 2)
    (f : PartEmb T G K)
    (placed : ∀ i ∈ K, f.toFun i ∈ X ↔ i ∉ S)
    (high : ∀ x ∈ X, k ≤ G.degree x) (fail : ¬ Nonempty (T.Copy G))
    {u w : Fin (k+1)} (uk : u ∈ K) (uw : T.Adj u w)
    (wd : w ∈ D) (wk : w ∉ K) (wv : w ≠ v)
    {j : Fin (k+1)} (wj : T.Adj w j) (jd : j ∈ D) (jk : j ∉ K) (jv : j ≠ v)
    {z : Fin n} (zx : z ∈ X) (zk : z ∉ K.image f.toFun) (za : z ∈ zone G X (f.toFun a)) :
    zone G X z = zone G X (f.toFun a) := by
  have eq := boundary ht par sk kd closed settled defd ak vd vk va tip cap f placed
    high fail uk uw wd wk wv
  rw [← eq] at za
  have ne : z ≠ f.toFun u := fun e => zk (mem_image.mpr ⟨u,uk,e.symm⟩)
  have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp ((mem_insert.mp za).resolve_left ne)).1
  obtain ⟨g,gp,gw,gk⟩ := attach par closed f uk wk uw zk adj.symm
  have sub := subset_insert w K
  have place (i) (h : i ∈ insert w K) : g.toFun i ∈ X ↔ i ∉ S := by
    rcases mem_insert.mp h with rfl|e
    · rw [gw]; exact iff_of_true zx (fun h => wk (sk h))
    rw [gk _ e]; exact placed _ e
  have fresh := boundary ht par (sk.trans sub) (insert_subset wd kd) gp
    (fun i b => (settled _ b).trans sub) defd (sub ak) vd
    (fun h => vk ((mem_insert.mp h).resolve_left wv.symm)) va tip cap g place high fail
    (mem_insert_self w K) wj jd (fun h => jk ((mem_insert.mp h).resolve_left wj.ne.symm)) jv
  rwa [gw,gk _ ak] at fresh

end LKS.Spread
end

section
/-!
# Transfer lemmas for arbitrary internal deficits. LKS-06 by @rafajero with Codex.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Transfer
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- A connected mixed block of order at most the number of leaves
plus three suffices unless the induced average exceeds M-2. Here
M counts nonleaves. The conclusion is a disjunction, so no external
extremal theorem is a dependency of the formal result. -/
theorem block_or_mean (n k R : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card) (inner : ∀ x ∈ H, k ≤ degIn G H x + R)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (D : Finset (Fin (k+1))) (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (large : 2 ≤ D.card)
    {K S : Finset (Fin (k+1))} {r : Fin (k+1)}
    (rk : r ∈ K) (rs : r ∉ S) (sk : S ⊆ K) (kd : K ⊆ D)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (settled : ∀ i ∈ S, T.neighborFinset i ⊆ K)
    (enough : D.card + R ≤ k+1+S.card)
    (budget : K.card ≤ Dᶜ.card + 3)
    (both : 2 ≤ S.card) (wide : 2 ≤ (K \ S).card) :
    Nonempty (T.Copy G) ∨ (D.card-2)*H.card < ∑ x ∈ H, degIn G H x := by
  classical
  by_cases more : (D.card-2)*H.card < ∑ x ∈ H, degIn G H x
  · exact .inr more
  left
  have high (x) (hx : x ∈ H) : k ≤ G.degree x := by rw [defn] at hx; exact (mem_filter.mp hx).2
  have ho := card_add_card_compl H
  have do' := card_add_card_compl D
  rw [Fintype.card_fin] at ho do'
  let p := (K \ S).card - 1
  let q := S.card - 1
  have pp : 1 ≤ p := by unfold p;omega
  have qp : 1 ≤ q := by unfold q;omega
  have cap : D.card-2+(p+q) ≤ k := by
    have := card_sdiff_add_card_eq_card sk
    unfold p q
    omega
  have sum : k*H.card ≤ (∑ x ∈ H, degIn G H x) + ∑ x ∈ H, degIn G Hᶜ x := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ H, k := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x h => by
        rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
        exact high _ h
  have lower : (p+q)*H.card ≤ ∑ x ∈ H, degIn G Hᶜ x := by
    have := Nat.mul_le_mul_right H.card cap
    rw [Nat.add_mul] at this
    omega
  have sz : p+q ≤ Hᶜ.card := by
    have b := lower.trans (Peel.rectangle G H Hᶜ)
    rw [Nat.mul_comm H.card] at b
    exact Nat.le_of_mul_le_mul_right b (by omega)
  have many : q*H.card+p*Hᶜ.card < (∑ x ∈ H, degIn G Hᶜ x)+p*q := by
    have := Nat.mul_le_mul_left p (show Hᶜ.card ≤ H.card by omega)
    have := Nat.mul_pos pp qp
    rw [Nat.add_mul] at lower
    omega
  obtain ⟨U,ux,V,vy,un,_,du,dv⟩ := Peel.core G p q H Hᶜ (by omega) (by omega) many
  apply Piece.local_block ht rk rs sk kd reach part settled
    (fun i h => by rw [defd]; exact mem_filter.mpr ⟨mem_univ _,h⟩)
    (Disjoint.mono_right vy disjoint_compl_right) ux un high
  · intro i h
    have := du i h
    unfold q at this
    omega
  · intro i h
    have := dv i h
    unfold p at this
    omega
  intro i h
  have := inner _ h
  omega

end LKS.Transfer
end
