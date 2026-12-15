import Triple
/-!
# Loebl–Komlós–Sós with three spare vertices

Research by @rafajero. Compile b6cc67b6 (PR 296436) as Submission.lean,
then 3600b6f4 as Triple.lean. We use none of the open hypotheses.
-/

open Finset SimpleGraph
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Triples

namespace LKS.Four

variable {W V : Type*} [DecidableEq W] [DecidableEq V]
variable [Fintype W] [Fintype V]
variable {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel T.Adj] [DecidableRel G.Adj]

def options (T : SimpleGraph W) (G : SimpleGraph V) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (U : Finset V) (f : W → V) (w : W) : Finset V :=
  Uᶜ \ (T.neighborFinset w).biUnion (fun t => Uᶜ \ G.neighborFinset (f t))

omit [DecidableEq W] in
lemma opt_iff {U : Finset V} {f : W → V} {w : W} {v : V} :
    v ∈ options T G U f w ↔ v ∉ U ∧ ∀ a ∈ T.neighborFinset w, G.Adj (f a) v := by
  simp only [options,mem_sdiff,mem_compl,mem_biUnion,mem_neighborFinset]
  grind

/-- A Hall obstruction on the free side, keeping the actual set of representatives. -/
theorem deficit {A : Finset W} (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (fail : ¬ Nonempty (T.Copy G)) {U : Finset V} {f : W → V}
    (inj : Set.InjOn f ↑A) (fu : A.image f = U) :
    ∃ J ⊆ Aᶜ, ∃ R : Finset V, R.card < J.card ∧ ∀ y ∈ J, options T G U f y ⊆ R := by
  let B := Aᶜ
  let F := options T G U f
  by_contra! bad
  have hall : ∀ S : Finset ↥B, S.card ≤ (S.biUnion fun t => F t.val).card := by
    intro S
    let J := S.image (fun t : ↥B => t.val)
    have eq : J.card = S.card := card_image_of_injective _ Subtype.val_injective
    have sub : J ⊆ B := by
      intro t ht
      obtain ⟨v,_,rfl⟩ := mem_image.mp ht
      exact v.property
    by_contra! low
    obtain ⟨y,hy,h⟩ := bad J sub (S.biUnion fun t => F t.val) (by omega)
    apply h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact fun _ hz => mem_biUnion.mpr ⟨t,ht,hz⟩
  obtain ⟨g,gi,ok⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' (fun y : ↥B => F y.val)).mp hall
  have edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y) :=
    fun x hx y hy e => ((part x y e).mp hx hy).elim
  have cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A :=
    fun x y e => or_iff_not_imp_right.mpr ((part x y e).mpr)
  have compat (w : ↥B) (a : W) (_ : a ∈ A) (h : T.Adj w.val a) : G.Adj (g w) (f a) :=
    ((opt_iff.mp (ok w)).2 a ((T.mem_neighborFinset _ _).mpr h)).symm
  have free (w : ↥B) : g w ∉ A.image f := fu ▸ (opt_iff.mp (ok w)).1
  obtain ⟨c,_⟩ := glue A f inj edge cov g gi free compat
  exact fail ⟨c⟩

omit [DecidableEq W] in
lemma opt_count (T : SimpleGraph W) (G : SimpleGraph V) [DecidableRel T.Adj]
    [DecidableRel G.Adj] (U : Finset V) (f : W → V) (w : W) :
    (options T G U f w).card +
      ((T.neighborFinset w).biUnion (fun t => Uᶜ \ G.neighborFinset (f t))).card = Uᶜ.card := by
  apply card_sdiff_add_card_eq_card
  intro t h
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp ha).1

omit [DecidableEq W] in
lemma opt_bound {U : Finset V} {f : W → V} {w : W} {d : ℕ}
    (cap : ∀ a ∈ T.neighborFinset w, (Uᶜ \ G.neighborFinset (f a)).card ≤ d) :
    Uᶜ.card ≤ (options T G U f w).card + T.degree w * d := by
  rw [← card_neighborFinset_eq_degree]
  exact (opt_count T G U f w).symm.le.trans (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ cap) _)

/-- Two vertices of a tree have at most one common neighbour. -/
lemma overlap (ht : T.IsTree) {y z : W} (yz : y ≠ z) :
    (T.neighborFinset y ∩ T.neighborFinset z).card ≤ 1 := by
  by_contra! many
  obtain ⟨x,hx,p,hp,xp⟩ := one_lt_card.mp many
  simp only [mem_inter,mem_neighborFinset] at hx hp
  obtain ⟨f,hf,par⟩ := parents ht x
  have fy := (par y x hx.1).resolve_right (fun h => hx.1.ne (h.symm.trans hf))
  have fz := (par z x hx.2).resolve_right (fun h => hx.2.ne (h.symm.trans hf))
  have py := (par y p hp.1).resolve_left (fun h => xp (fy.symm.trans h))
  have pz := (par z p hp.2).resolve_left (fun h => xp (fz.symm.trans h))
  exact yz (py.symm.trans pz)

omit [Fintype W] [Fintype V] in
/-- Rearrange one block while leaving the prescribed part K of a bijection intact. -/
lemma refit {A K S : Finset W} {U L : Finset V} (v : V)
    (ks : K ⊆ A) (ss : S ⊆ A) {f : W → V} (inj : Set.InjOn f ↑A)
    (fu : A.image f = U) (ls : L ⊆ (A \ K).image f) (en : (S \ K).card ≤ L.card) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      (∀ t ∈ K, g t = f t) ∧ ∀ t ∈ S \ K, g t ∈ L := by
  have sub : S \ K ⊆ A \ K := sdiff_subset_sdiff ss (Subset.refl _)
  have bi : Set.InjOn f ↑(A \ K) := inj.mono (fun _ h => (mem_sdiff.mp h).1)
  obtain ⟨h,hi,hh,hl⟩ := place_block v sub ls (card_image_of_injOn bi) en
  let g (x : W) := if x ∈ K then f x else h x
  have aux (x : W) (ax : x ∈ A) (nx : x ∉ K) : ∃ z ∈ A \ K, f z = h x :=
    mem_image.mp (show h x ∈ (A \ K).image f from hh ▸
      mem_image_of_mem h (mem_sdiff.mpr ⟨ax,nx⟩))
  have diff (x y : W) (kx : x ∈ K) (ay : y ∈ A) (ny : y ∉ K) : f x ≠ h y := by
    obtain ⟨z,hz,e⟩ := aux y ay ny
    intro he
    have xz := inj (ks kx) (mem_sdiff.mp hz).1 (he.trans e.symm)
    exact (mem_sdiff.mp hz).2 (xz ▸ kx)
  have gi : Set.InjOn g ↑A := by
    intro x ax y ay eq
    unfold g at eq
    split_ifs at eq with kx ky ky
    · exact inj ax ay eq
    · exact (diff x y kx ay ky eq).elim
    · exact (diff y x ky ax kx eq.symm).elim
    · exact hi (mem_sdiff.mpr ⟨ax,kx⟩) (mem_sdiff.mpr ⟨ay,ky⟩) eq
  refine ⟨g,gi,?_,fun t kt => if_pos kt,fun t ht => ?_⟩
  · rw [← fu]
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,ax,rfl⟩ := mem_image.mp hy
      unfold g
      split
      · exact mem_image_of_mem f ax
      next nx =>
        obtain ⟨z,hz,e⟩ := aux x ax nx
        exact mem_image.mpr ⟨z,(mem_sdiff.mp hz).1,e⟩
    rw [card_image_of_injOn inj,card_image_of_injOn gi]
  · simpa only [g,if_neg (mem_sdiff.mp ht).2] using hl t ht

private lemma pivot_count {b q t j x : ℕ} (size : 7 ≤ b)
    (small : 3*q ≤ b+2) (small' : 3*t ≤ b+2) (few : j ≤ 1)
    (lo : b+1 ≤ x+3*j) (pos : 2 ≤ t) :
    x*(t-j-1) < (b-q)*(x-3) := by
  by_cases hx : 6 ≤ x
  · by_cases hj : j = 0
    · have h1 : 2*(t-j-1) ≤ b-q := by omega
      have h2 := Nat.mul_le_mul_right (x-3) h1
      rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm (t-j-1)] at h2
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) h2
    · have h1 : 2*(t-j-1) < b-q := by omega
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (show 0 < x-3 by omega)
      rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm (t-j-1)] at h2
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h2
  rw [show x = 5 by omega]
  omega

omit [Fintype W] in
/-- A third pivot. Keep K fixed, avoid two already allocated columns, and
secure a common neighbour for S. The bound allows one shared entry. -/
theorem third_pivot {A K S : Finset W} {U : Finset V} {f : W → V}
    (ks : K ⊆ A) (ss : S ⊆ A) (inj : Set.InjOn f ↑A) (fu : A.image f = U)
    (v p : V) (size : 7 ≤ A.card) (cv : Uᶜ.card = A.card+3)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ 3)
    (small : 3*K.card ≤ A.card+2) (small' : 3*S.card ≤ A.card+2)
    (pos : 2 ≤ S.card) (few : (S ∩ K).card ≤ 1) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ (∀ t ∈ K, g t = f t) ∧
      ∃ w ∉ U, w ≠ v ∧ w ≠ p ∧ ∀ t ∈ S, G.Adj (g t) w := by
  let M := (S ∩ K).biUnion (fun t => Uᶜ \ G.neighborFinset (f t))
  let X := ((Uᶜ \ M).erase v).erase p
  let Y := (A \ K).image f
  have cy : Y.card = A.card-K.card :=
    (card_image_of_injOn (inj.mono (fun _ h => (mem_sdiff.mp h).1))).trans
      (card_sdiff_of_subset ks)
  have yu : Y ⊆ U := by
    rw [← fu]
    exact image_mono f sdiff_subset
  have cx : A.card+1 ≤ X.card+3*(S ∩ K).card := by
    have h : M.card ≤ (S ∩ K).card*3 := by
      apply card_biUnion_le_card_mul
      intro t h
      exact cap _ (fu ▸ mem_image_of_mem f (ks (mem_inter.mp h).2))
    have h1 := card_le_card_sdiff_add_card (s := Uᶜ) (t := M)
    have h2 := pred_card_le_card_erase (s := Uᶜ \ M) (a := v)
    have h3 := pred_card_le_card_erase (s := (Uᶜ \ M).erase v) (a := p)
    unfold X
    omega
  have col : ∃ w ∈ X, (S \ K).card ≤ (Y.filter fun u => G.Adj u w).card := by
    by_contra! bad
    have cnt : Y.card * (X.card-3) ≤ X.card * ((S \ K).card-1) := by
      apply card_mul_le_card_mul G.Adj
      · intro u hu
        have sub : X ⊆ Uᶜ :=
          (erase_subset _ _).trans ((erase_subset _ _).trans sdiff_subset)
        have me : X \ G.neighborFinset u ⊆ Uᶜ \ G.neighborFinset u :=
          sdiff_subset_sdiff sub (Subset.refl _)
        have co := (card_le_card me).trans (cap u (yu hu))
        have e : bipartiteAbove G.Adj X u = X ∩ G.neighborFinset u := by
          ext z
          simp [mem_bipartiteAbove]
        rw [e]
        have := card_sdiff_add_card_inter X (G.neighborFinset u)
        omega
      intro w hw
      exact Nat.le_sub_one_of_lt (bad w hw)
    have sk : (S \ K).card = S.card-(S ∩ K).card := by
      have := card_sdiff_add_card_inter S K
      omega
    rw [cy,sk] at cnt
    exact (pivot_count size small small' few cx pos).not_ge cnt
  obtain ⟨w,hw,en⟩ := col
  obtain ⟨g,gi,gu,gk,gw⟩ := refit v ks ss inj fu (filter_subset _ Y) en
  obtain ⟨wp,hw⟩ := mem_erase.mp hw
  obtain ⟨wv,hw⟩ := mem_erase.mp hw
  obtain ⟨wo,wm⟩ := mem_sdiff.mp hw
  refine ⟨g,gi,gu,gk,w,mem_compl.mp wo,wv,wp,?_⟩
  intro t ht
  by_cases h : t ∈ K
  · rw [gk t h]
    by_contra he
    exact wm (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨ht,h⟩,
      mem_sdiff.mpr ⟨wo,fun e => he ((G.mem_neighborFinset _ _).mp e)⟩⟩)
  exact (mem_filter.mp (gw t (mem_sdiff.mpr ⟨ht,h⟩))).2

omit [DecidableEq W] [Fintype W] in
private lemma budget {B J : Finset W} {e : W → ℕ} (tot : ∑ y ∈ B, e y = B.card-1)
    (sub : J ⊆ B) (q : ℕ) (lo : ∀ y ∈ J, q ≤ e y) : J.card*q ≤ B.card-1 := by
  calc
    _ = ∑ _y ∈ J, q := (sum_const_nat (m := q) (fun _ _ => rfl)).symm
    _ ≤ ∑ y ∈ J, e y := sum_le_sum lo
    _ ≤ ∑ y ∈ B, e y := sum_le_sum_of_subset sub
    _ = _ := tot

omit [Fintype W] in
/-- If at least three leaves remain, only sets of size at most three can
fail, apart from the equality case b=9, s=4 with all excesses ≤ 2. -/
theorem small_set {B J : Finset W} {e : W → ℕ} (tot : ∑ y ∈ B, e y = B.card-1)
    (sub : J ⊆ B) (leaves : J.card+3 ≤ B.card)
    (cost : ∀ y ∈ J, B.card+1-J.card ≤ e y*3)
    (extra : J.card*(B.card+1-J.card) < (B.card-1)*3 ∨
      ∃ w ∈ B, B.card-2 ≤ e w*3) : J.card ≤ 3 := by
  by_contra! many
  have ge (y) (hy : y ∈ J) : 2 ≤ e y := by have := cost y hy; omega
  have h := budget tot sub 2 ge
  have b : 9 ≤ B.card := by omega
  have prod : 4*(B.card-3) ≤ J.card*(B.card+1-J.card) := by
    have u := Nat.mul_le_mul_right (B.card-3-J.card) (show 4 ≤ J.card by omega)
    rw [show B.card+1-J.card = B.card-3-J.card+4 by omega, Nat.mul_add]
    omega
  have ma : J.card*(B.card+1-J.card) ≤ (B.card-1)*3 := by
    calc
      _ = ∑ _y ∈ J, (B.card+1-J.card) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ y ∈ J, e y*3 := sum_le_sum cost
      _ ≤ ∑ y ∈ B, e y*3 := sum_le_sum_of_subset sub
      _ = _ := by rw [← sum_mul,tot]
  rcases extra with lt|⟨w,hw,big⟩
  · omega
  have key : J.card*2 < ∑ y ∈ B, e y := by
    by_cases wj : w ∈ J
    · have low : (∑ _y ∈ J, 2) < ∑ y ∈ J, e y :=
        sum_lt_sum ge ⟨w,wj,by omega⟩
      rw [sum_const_nat (m := 2) (fun _ _ => rfl)] at low
      exact low.trans_le (sum_le_sum_of_subset sub)
    have s : J ⊆ B.erase w := fun t ht => mem_erase.mpr
      ⟨fun he => wj (he ▸ ht),sub ht⟩
    have u : (∑ _y ∈ J, 2) ≤ ∑ y ∈ B.erase w, e y :=
      (sum_le_sum ge).trans (sum_le_sum_of_subset s)
    rw [sum_const_nat (m := 2) (fun _ _ => rfl)] at u
    have := sum_erase_add B e hw
    omega
  omega

/-- With three leaves, two or three expensive lists can be secured
simultaneously. All other lists still have the original common pivot. -/
theorem secure {A B C : Finset W} (ht : T.IsTree) (bal : A.card = B.card)
    (tot : ∑ y ∈ B, (T.degree y-1) = B.card-1)
    (sub : ∀ y ∈ B, T.neighborFinset y ⊆ A) (cs : C ⊆ B)
    (large : ∀ y ∈ C, 2 ≤ T.degree y-1 ∧ B.card-2 ≤ (T.degree y-1)*3)
    (two : 2 ≤ C.card) {U : Finset V} (eq : U.card = A.card)
    (v : V) (nv : v ∉ U) (cv : Uᶜ.card = B.card+3)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ 3)
    (common : ∀ u ∈ U, G.Adj u v) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      ∀ J ⊆ C, ∀ R : Finset V, 2 ≤ J.card → (∀ t ∈ J, options T G U g t ⊆ R) →
        J.card ≤ R.card := by
  have many := budget tot cs 2 (fun t h => (large t h).1)
  have big : 5 ≤ B.card := by omega
  obtain ⟨z,hz,mz⟩ := exists_min_image C (fun r => T.degree r) (card_pos.mp (by omega))
  have cz := budget tot cs (T.degree z-1) (fun t h => Nat.sub_le_sub_right (mz t h) 1)
  obtain ⟨pz,lz⟩ := large z hz
  have few : C.card ≤ 3 := by
    by_contra! bad
    have h := (Nat.mul_le_mul_right (T.degree z-1) (show 4 ≤ C.card by omega)).trans cz
    omega
  have base (f : W → V) (fu : A.image f = U) (t : W) (hc : t ∈ C) :
      v ∈ options T G U f t :=
    opt_iff.mpr ⟨nv,fun a ha => common _ (fu ▸ mem_image_of_mem f (sub t (cs hc) ha))⟩
  have second (y : W) (hy : y ∈ C) (size : 2*T.degree y ≤ B.card+1) :
      ∃ f : W → V, Set.InjOn f ↑A ∧ A.image f = U ∧
        2 ≤ (options T G U f y).card := by
    have h := (large y hy).1
    obtain ⟨f,fi,fu,hf⟩ := second_pivot (G := G) A (T.neighborFinset y) (sub _ (cs hy))
      (by rw [card_neighborFinset_eq_degree]; omega) (by rw [card_neighborFinset_eq_degree]; omega)
      U eq v nv B.card 3 (by omega) (by omega) cv cap common
    have := opt_count T G U f y
    exact ⟨f,fi,fu,by omega⟩
  by_cases ct : C.card = 2
  · rw [ct] at cz
    obtain ⟨f,fi,fu,hf⟩ := second z hz (by omega)
    refine ⟨f,fi,fu,?_⟩
    intro J sj R tj rj
    have je : J = C := eq_of_subset_of_card_le sj (by omega)
    subst J
    exact ct.le.trans (hf.trans (card_le_card (rj z hz)))
  have c3 : C.card = 3 := by omega
  have ne : (C.erase z).card = 2 := by rw [card_erase_of_mem hz,c3]
  obtain ⟨y,hy,my⟩ := exists_min_image (C.erase z) (fun r => T.degree r) (card_pos.mp (by omega))
  obtain ⟨yz,cy⟩ := mem_erase.mp hy
  have sy : 3*T.degree y ≤ B.card+2 := by
    have h : (∑ _t ∈ C.erase z, (T.degree y-1)) ≤ ∑ t ∈ C.erase z, (T.degree t-1) :=
      sum_le_sum (fun t ht => Nat.sub_le_sub_right (my t ht) 1)
    rw [sum_const_nat (m := T.degree y-1) (fun _ _ => rfl),ne] at h
    have he := sum_erase_add C (fun t => T.degree t-1) hz
    have hi : (∑ t ∈ C, (T.degree t-1)) ≤ ∑ t ∈ B, (T.degree t-1) :=
      sum_le_sum_of_subset cs
    omega
  obtain ⟨f,fi,fu,hf⟩ := second y cy (by omega)
  obtain ⟨p,hp⟩ : ∃ p ∈ options T G U f y, p ≠ v := by
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp hf
    by_cases e : a = v
    · exact ⟨b,hb,by exact fun h => ab (e.trans h.symm)⟩
    exact ⟨a,ha,e⟩
  obtain ⟨pf,pv⟩ := hp
  obtain ⟨g,gi,gu,keep,w,nw,wv,wp,gw⟩ := third_pivot (G := G)
    (sub y (cs cy)) (sub z (cs hz)) fi fu v p (by omega) (by omega) cap
    (by rw [card_neighborFinset_eq_degree]; omega)
    (by rw [card_neighborFinset_eq_degree]; have := mz y cy; omega)
    (by rw [card_neighborFinset_eq_degree]; omega) (overlap ht yz.symm)
  have pg : p ∈ options T G U g y := by
    obtain ⟨np,ph⟩ := opt_iff.mp pf
    exact opt_iff.mpr ⟨np,fun a ha => by rw [keep a ha]; exact ph a ha⟩
  have wg : w ∈ options T G U g z := opt_iff.mpr ⟨nw,gw⟩
  refine ⟨g,gi,gu,?_⟩
  intro J sj R tj rj
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < J.card by omega)
  have vr := rj _ ht (base g gu _ (sj ht))
  have vs : 0 < R.card := card_pos.mpr ⟨_,vr⟩
  by_cases jy : y ∈ J
  · have pr := rj _ jy pg
    have h := card_erase_add_one vr
    have pe : p ∈ R.erase v := mem_erase.mpr ⟨pv,pr⟩
    have h' := card_erase_add_one pe
    by_cases jz : z ∈ J
    · have u := card_le_card sj
      have we : w ∈ (R.erase v).erase p := mem_erase.mpr ⟨wp,mem_erase.mpr ⟨wv,rj _ jz wg⟩⟩
      have := card_pos.mpr (show ((R.erase v).erase p).Nonempty from ⟨w,we⟩)
      omega
    have u := card_le_card (show J ⊆ C.erase z from fun a ha =>
      mem_erase.mpr ⟨fun e => jz (e ▸ ha),sj ha⟩)
    omega
  have je : J = C.erase y := eq_of_subset_of_card_le (fun a ha =>
    mem_erase.mpr ⟨fun e => jy (e ▸ ha),sj ha⟩) (by rw [card_erase_of_mem cy]; omega)
  have jz : z ∈ J := je.symm ▸ mem_erase.mpr ⟨yz.symm,hz⟩
  have h := one_lt_card.mpr ⟨w,rj _ jz wg,v,vr,wv⟩
  rw [je,card_erase_of_mem cy]
  omega

/-- In a balanced bipartition, one vertex of degree at least three
on the free side suffices, without an order or diameter restriction. -/
theorem branched (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (bal : A.card = Aᶜ.card) (branch : ∃ w ∈ Aᶜ, 3 ≤ T.degree w)
    (hs : Fintype.card V = Fintype.card W + 3)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  let B := Aᶜ
  let e (t : W) := T.degree t-1
  let M := B.filter fun t => 1 ≤ e t
  change A.card = B.card at bal
  have order : A.card + B.card = Fintype.card W := card_add_card_compl A
  have initial : ∃ J ⊆ B, 2 ≤ J.card ∧ J.card < B.card ∧
      J.card*(B.card+1-J.card) < (B.card-1)*3 ∧
      ∀ t ∈ J, B.card+1-J.card ≤ e t*3 := by
    by_contra no
    apply fail
    apply of_no_profile ht A part bal.le (by omega) med
    rw [show Fintype.card V - Fintype.card W = 3 by omega]
    intro J sub two lt prod cost _ _
    exact no ⟨J,sub,two,lt,bal ▸ prod,cost⟩
  obtain ⟨I,ib,ti,li,prod,cost⟩ := initial
  have im : I ⊆ M := fun t h => mem_filter.mpr ⟨ib h,by have := cost t h; omega⟩
  have m2 := ti.trans (card_le_card im)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have bi : T.IsBipartiteWith ↑B ↑A := by
    constructor
    · exact Set.disjoint_left.mpr (fun _ h1 h2 => mem_compl.mp h1 h2)
    intro x y h
    by_cases hx : x ∈ A
    · exact .inr ⟨hx,mem_compl.mpr ((part x y h).mp hx)⟩
    exact .inl ⟨mem_compl.mpr hx,(part y x h.symm).mpr hx⟩
  have sub : ∀ w ∈ B, T.neighborFinset w ⊆ A :=
    fun _ hw => isBipartiteWith_neighborFinset_subset bi hw
  have sum : (∑ y ∈ B, T.degree y) + 1 = A.card + B.card := by
    rw [isBipartiteWith_sum_degrees_eq_card_edges bi,ht.card_edgeFinset,order]
  have one (y : W) (_ : y ∈ B) : 1 ≤ T.degree y := by
    obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨u,(T.mem_neighborFinset _ _).mpr hu⟩
  have tot : ∑ y ∈ B, e y = B.card-1 := by
    unfold e
    rw [sum_tsub_distrib B one,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one]
    omega
  let H := univ.filter fun x => Fintype.card W ≤ G.degree x + 1
  have hi : ∀ x ∈ H, Fintype.card W - 1 ≤ G.degree x := by
    intro x hx
    have h : Fintype.card W ≤ G.degree x + 1 := (mem_filter.mp hx).2
    omega
  obtain ⟨v,hv⟩ := common_pivot H A.card _ (by omega) med hi (by omega)
  obtain ⟨U,haveK,cU⟩ := exists_subset_card_eq hv
  have cV : Uᶜ.card = B.card + 3 := by have := card_add_card_compl U; omega
  let D (u : V) := Uᶜ \ G.neighborFinset u
  have cap (u : V) (hu : u ∈ U) : (D u).card ≤ 3 := by
    have h : Fintype.card W ≤ G.degree u + 1 :=
      (mem_filter.mp (mem_filter.mp (haveK hu)).1).2
    have d := outside_bound (G := G) U u hu B.card (by omega)
    unfold D
    omega
  have common (u : V) (hu : u ∈ U) : G.Adj u v := (mem_filter.mp (haveK hu)).2
  have nv : v ∉ U := fun h => (common v h).ne rfl
  have bad (g : W → V) (gi : Set.InjOn g ↑A) (gu : A.image g = U) :
      ∃ J ⊆ M, ∃ R : Finset V, 2 ≤ J.card ∧ R.card < J.card ∧
        (∀ t ∈ J, B.card+1-J.card ≤ e t*3) ∧ ∀ t ∈ J, options T G U g t ⊆ R := by
    obtain ⟨J,sj,R,low,le⟩ := deficit part fail gi gu
    change J ⊆ B at sj
    have mem (a) (ha : a ∈ A) : g a ∈ U := gu ▸ mem_image_of_mem g ha
    have jle := card_le_card sj
    have loss (t) (h : t ∈ J) : B.card+1-J.card ≤ e t*3 := by
      have h1 := opt_bound (T := T) (G := G) (U := U) (f := g) (w := t) (d := 3)
        (fun a ha => cap _ (mem a (sub t (sj h) ha)))
      have h2 := card_le_card (le t h)
      unfold e
      omega
    have jm : J ⊆ M :=
      fun t h => mem_filter.mpr ⟨sj h,by have := loss t h; omega⟩
    obtain ⟨t,h⟩ := card_pos.mp (show 0 < J.card by omega)
    have vr : v ∈ R := le t h (opt_iff.mpr ⟨nv,fun a ha => common _ (mem a (sub t (sj h) ha))⟩)
    have := card_pos.mpr (show R.Nonempty from ⟨_,vr⟩)
    exact ⟨J,jm,R,by omega,low,loss,le⟩
  have ms : M ⊆ B := filter_subset _ _
  by_cases sh : M.card+3 ≤ B.card
  · let C := B.filter fun t => 2 ≤ e t ∧ B.card-2 ≤ e t*3
    have short := small_set tot ib (by have := card_le_card im; omega) cost (.inl prod)
    have lift (J : Finset W) (jm : J ⊆ M) (tiny : J.card ≤ 3)
        (c : ∀ t ∈ J, B.card+1-J.card ≤ e t*3) : J ⊆ C := by
      have := card_le_card jm
      intro t h
      have := c t h
      exact mem_filter.mpr ⟨ms (jm h),by omega,by omega⟩
    have ic := lift I im short cost
    have two := ti.trans (card_le_card ic)
    obtain ⟨g,gi,gu,cg⟩ := secure ht bal tot sub (show C ⊆ B from filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2) two cU v nv cV cap common
    obtain ⟨J,jm,R,tj,low,cj,le⟩ := bad g gi gu
    obtain ⟨t,h⟩ := card_pos.mp (show 0 < C.card by omega)
    obtain ⟨tb,_,heavy⟩ := mem_filter.mp h
    have tiny := small_set tot (jm.trans ms) (by have := card_le_card jm; omega) cj
      (.inr ⟨t,tb,heavy⟩)
    exact low.not_ge (cg J (lift J jm tiny cj) R tj le)
  obtain ⟨w,wb,hw⟩ := branch
  have ew : 2 ≤ e w := by unfold e; omega
  have wm : w ∈ M := mem_filter.mpr ⟨wb,by omega⟩
  have rem := card_erase_add_one wm
  have rest : ∀ y ∈ M.erase w, T.degree y = 2 := by
    intro y hy
    have a := (mem_filter.mp (mem_erase.mp hy).2).2
    have b : e y ≤ 1 := by
      by_contra! high
      have lower : (∑ _t ∈ M.erase w, 1) < ∑ t ∈ M.erase w, e t :=
        sum_lt_sum (fun t h => (mem_filter.mp (mem_erase.mp h).2).2) ⟨y,hy,high⟩
      rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at lower
      have h := sum_erase_add M e wm
      have le : (∑ t ∈ M, e t) ≤ ∑ t ∈ B, e t := sum_le_sum_of_subset ms
      omega
    unfold e at a b
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (M.erase w).card by omega)
  have ym := (mem_erase.mp hy).2
  have ny : (T.neighborFinset y).card = 2 := (card_neighborFinset_eq_degree _ _).trans (rest y hy)
  obtain ⟨f,fi,fu,_⟩ := place_block (A := A) (C := A) (U := U) (L := U)
    v (Subset.refl _) (Subset.refl _) cU cU.ge
  have saved : (A.biUnion fun a => D (f a)).card < A.card*3 := by
    have s : (A.biUnion fun a => D (f a)) ⊆ Uᶜ := by
      intro t h
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
      exact (mem_sdiff.mp ha).1
    have := card_le_card s
    omega
  obtain ⟨g,gi,gu,hg⟩ := align (sub y (ms ym)) (by omega) f fi D 3
    (fun a ha => cap _ (fu ▸ mem_image_of_mem f ha)) saved
  rw [fu] at gu
  obtain ⟨J,jm,R,tj,low,cj,le⟩ := bad g gi gu
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (J.erase w).card by
    have := pred_card_le_card_erase (s := J) (a := w)
    omega)
  have zj := (mem_erase.mp hz).2
  have zr := rest z (mem_erase.mpr ⟨(mem_erase.mp hz).1,jm zj⟩)
  have loss := cj z zj
  unfold e at loss
  have bnd : M.card+2 ≤ B.card := by
    have lower : (∑ _t ∈ M.erase w, 1) ≤ ∑ t ∈ M.erase w, e t :=
      sum_le_sum (fun t h => (mem_filter.mp (mem_erase.mp h).2).2)
    rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at lower
    have h := sum_erase_add M e wm
    have h' : (∑ t ∈ M, e t) ≤ ∑ t ∈ B, e t := sum_le_sum_of_subset ms
    omega
  have eq : J = M := eq_of_subset_of_card_le jm (by omega)
  have le' := card_le_card (le y (eq.symm ▸ ym))
  have fc := opt_count T G U g y
  unfold D at hg
  have js := card_le_card jm
  omega

private lemma pair_save {b : ℕ} {U : Finset V} (cv : Uᶜ.card = b+3)
    {i j : V} (hi : i ∈ U) (hj : j ∈ U) (ij : i ≠ j) (non : ¬G.Adj i j)
    (deg : U.card+b ≤ G.degree i+1) : (Uᶜ \ G.neighborFinset i).card ≤ 2 := by
  have s : insert j (Uᶜ \ G.neighborFinset i) ⊆ (U.erase j)ᶜ \ G.neighborFinset i := by
    intro t h
    rcases mem_insert.mp h with rfl|h
    · exact mem_sdiff.mpr ⟨mem_compl.mpr (notMem_erase _ _),fun a => non ((G.mem_neighborFinset _ _).mp a)⟩
    exact mem_sdiff.mpr ⟨mem_compl.mpr (fun a =>
      mem_compl.mp (mem_sdiff.mp h).1 (mem_erase.mp a).2),(mem_sdiff.mp h).2⟩
  have cj := card_erase_add_one hj
  have h := outside_bound (G := G) (U.erase j) i (mem_erase.mpr ⟨ij,hi⟩) (b+1) (by omega)
  have h' := card_le_card s
  rw [card_insert_of_notMem (fun a => mem_compl.mp (mem_sdiff.mp a).1 hj)] at h'
  have := card_add_card_compl U
  have := card_add_card_compl (U.erase j)
  omega

/-- The small balanced cases. Two selected rows lose at most four columns
together, and the first with any other row loses at most five. -/
theorem short_rows {b : ℕ} (lo : 3 ≤ b) (hi : b ≤ 4)
    (size : Fintype.card V = b+b+3) {H : Finset V} (many : b+2 ≤ H.card)
    (deg : ∀ i ∈ H, b+b ≤ G.degree i+1) :
    ∃ U ⊆ H, U.card = b ∧ ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧
      ((Uᶜ \ G.neighborFinset i) ∪ (Uᶜ \ G.neighborFinset j)).card ≤ 4 ∧
      ∀ k ∈ U, ((Uᶜ \ G.neighborFinset i) ∪ (Uᶜ \ G.neighborFinset k)).card ≤ 5 := by
  have pick (i j : V) (ih : i ∈ H) (jh : j ∈ H) (ij : i ≠ j) :
      ∃ U ⊆ H, U.card = b ∧ i ∈ U ∧ j ∈ U := by
    have sub : ({i,j} : Finset V) ⊆ H := by simp [insert_subset_iff,ih,jh]
    have c : ({i,j} : Finset V).card = 2 := card_eq_two.mpr ⟨i,j,ij,rfl⟩
    obtain ⟨U,su,uh,cu⟩ := exists_subsuperset_card_eq sub (by omega : ({i,j} : Finset V).card ≤ b) (by omega)
    exact ⟨U,uh,cu,su (by simp),su (by simp)⟩
  by_cases cl : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → G.Adj i j
  · have h := card_add_card_compl H
    have pair : ∃ i ∈ H, ∃ j ∈ H, i ≠ j ∧
        (Hᶜ.card ≤ 4 ∨ ∃ w ∈ Hᶜ, G.Adj i w ∧ G.Adj j w) := by
      by_cases ok : Hᶜ.card ≤ 4
      · obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < H.card by omega)
        exact ⟨i,hi,j,hj,ij,.inl ok⟩
      have share : ∃ w ∈ Hᶜ, 1 < (H.filter fun i => G.Adj i w).card := by
        by_contra! bad
        have cnt : H.card*2 ≤ Hᶜ.card*1 := by
          apply card_mul_le_card_mul G.Adj
          · intro i ih
            have e : bipartiteAbove G.Adj Hᶜ i = Hᶜ ∩ G.neighborFinset i := by
              ext t
              simp [mem_bipartiteAbove]
            rw [e]
            have := deg i ih
            have := outside_bound (G := G) H i ih 2 (by omega)
            have := card_sdiff_add_card_inter Hᶜ (G.neighborFinset i)
            omega
          exact bad
        omega
      obtain ⟨w,hw,ww⟩ := share
      obtain ⟨i,di,j,dj,ij⟩ := one_lt_card.mp ww
      exact ⟨i,(mem_filter.mp di).1,j,(mem_filter.mp dj).1,ij,
        .inr ⟨w,hw,(mem_filter.mp di).2,(mem_filter.mp dj).2⟩⟩
    obtain ⟨i,ih,j,jh,ij,extra⟩ := pair
    obtain ⟨U,uh,cu,iu,ju⟩ := pick i j ih jh ij
    have sub (k : V) (ku : k ∈ U) : Uᶜ \ G.neighborFinset k ⊆ Hᶜ := by
      intro t ht
      obtain ⟨ho,n⟩ := mem_sdiff.mp ht
      exact mem_compl.mpr (fun hh => n ((G.mem_neighborFinset _ _).mpr
        (cl k (uh ku) t hh (fun e => mem_compl.mp ho (e ▸ ku)))))
    refine ⟨U,uh,cu,i,iu,j,ju,ij,?_,fun k hk =>
      (card_le_card (union_subset (sub i iu) (sub k hk))).trans (by omega)⟩
    have st := union_subset (sub i iu) (sub j ju)
    rcases extra with ok|⟨w,hw,iw,jw⟩
    · exact (card_le_card st).trans ok
    have s : (Uᶜ \ G.neighborFinset i) ∪ (Uᶜ \ G.neighborFinset j) ⊆ Hᶜ.erase w := by
      intro t ht
      refine mem_erase.mpr ⟨?_,st ht⟩
      rintro rfl
      rcases mem_union.mp ht with a|a
      · exact (mem_sdiff.mp a).2 ((G.mem_neighborFinset _ _).mpr iw)
      exact (mem_sdiff.mp a).2 ((G.mem_neighborFinset _ _).mpr jw)
    have := card_erase_add_one hw
    exact (card_le_card s).trans (by omega)
  push Not at cl
  obtain ⟨i,ih,j,jh,ij,no⟩ := cl
  obtain ⟨U,uh,cu,iu,ju⟩ := pick i j ih jh ij
  have cv : Uᶜ.card = b+3 := by have := card_add_card_compl U; omega
  have si := pair_save cv iu ju ij no (by rw [cu]; exact deg i ih)
  have sj := pair_save cv ju iu ij.symm (fun h => no h.symm : ¬G.Adj j i)
    (by rw [cu]; exact deg j jh)
  refine ⟨U,uh,cu,i,iu,j,ju,ij,(card_union_le _ _).trans (by omega),?_⟩
  intro k hk
  have := outside_bound (G := G) U k hk b (by rw [cu]; exact deg k (uh hk))
  exact (card_union_le _ _).trans (by omega)

/-- Balanced bipartition of order six or eight with free degrees at most two. -/
theorem short_balanced {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel T.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (bal : A.card = Aᶜ.card) (size : 3 ≤ A.card) (small : A.card ≤ 4)
    (deg : ∀ t ∈ Aᶜ, T.degree t ≤ 2)
    (hs : Fintype.card V = Fintype.card W + 3)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  let H := univ.filter fun x => Fintype.card W ≤ G.degree x + 1
  let B := Aᶜ
  change A.card = B.card at bal
  have order : A.card + B.card = Fintype.card W := card_add_card_compl A
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have dhi : ∀ i ∈ H, A.card+A.card ≤ G.degree i+1 := by
    intro i ih
    have a : Fintype.card W ≤ G.degree i+1 := (mem_filter.mp ih).2
    omega
  obtain ⟨U,uh,cU,i,ui,j,uj,ij,dim,dim'⟩ :=
    short_rows size small (by omega) (show A.card+2 ≤ H.card by change Fintype.card V ≤ 2*H.card at med; omega) dhi
  have cV : Uᶜ.card = B.card+3 := by have := card_add_card_compl U; omega
  let D (u : V) := Uᶜ \ G.neighborFinset u
  have cap (u : V) (hu : u ∈ U) : (D u).card ≤ 3 := by
    have := dhi u (uh hu)
    have := outside_bound (G := G) U u hu B.card (by omega)
    unfold D
    omega
  have ji : j ∈ U.erase i := mem_erase.mpr ⟨ij.symm,uj⟩
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((U.erase i).erase j).card by
    have := card_erase_add_one ui
    have := card_erase_add_one ji
    omega)
  obtain ⟨kj,ki,uk⟩ := (show k ≠ j ∧ k ≠ i ∧ k ∈ U from
    ⟨(mem_erase.mp hk).1,mem_erase.mp (mem_erase.mp hk).2⟩)
  have ik := ki.symm
  have jk := kj.symm
  have met1 : (D i ∪ D j).card ≤ 4 := dim
  have met2 : (D i ∪ D k).card ≤ 5 := dim' k uk
  have bi : T.IsBipartiteWith ↑B ↑A := by
    constructor
    · exact Set.disjoint_left.mpr (fun _ h1 h2 => mem_compl.mp h1 h2)
    intro x y e
    by_cases hx : x ∈ A
    · exact .inr ⟨hx,mem_compl.mpr ((part x y e).mp hx)⟩
    exact .inl ⟨mem_compl.mpr hx,(part y x e.symm).mpr hx⟩
  have sum : (∑ y ∈ B, T.degree y) + 1 = A.card + B.card := by
    rw [isBipartiteWith_sum_degrees_eq_card_edges bi,ht.card_edgeFinset,order]
  have leaf : ∃ y ∈ B, T.degree y = 1 := by
    by_contra! bad
    have e : (∑ _y ∈ B, 2) ≤ ∑ y ∈ B, T.degree y := by
      apply sum_le_sum
      intro y hy
      obtain ⟨t,ht⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
      have pos := card_pos.mpr (show (T.neighborFinset y).Nonempty from
        ⟨t,(T.mem_neighborFinset _ _).mpr ht⟩)
      rw [card_neighborFinset_eq_degree] at pos
      have := bad y hy
      omega
    rw [sum_const_nat (m := 2) (fun _ _ => rfl)] at e
    omega
  obtain ⟨u,hu,lf⟩ := leaf
  have subset : ∀ w ∈ B, T.neighborFinset w ⊆ A :=
    fun _ hw => isBipartiteWith_neighborFinset_subset bi hw
  obtain ⟨y,hy,z,hz,uy,uz,yz,x,hx,p,hp,q,hq,xp,xq,pq,ny,nz⟩ :=
    adjacent_pairs ht A B bal (by omega) deg subset sum hu lf
  obtain ⟨f,inj,fu,fx,fp,fq⟩ := fit_three cU hx hp hq xp xq pq ui uj uk ij ik jk
  let M (w : W) := (T.neighborFinset w).biUnion (fun t => D (f t))
  let F (w : W) := Uᶜ \ M w
  have subM (w) : M w ⊆ Uᶜ := by
    intro t h
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp ha).1
  have fc (w) : (F w).card + (M w).card = B.card + 3 :=
    (card_sdiff_add_card_eq_card (subM w)).trans cV
  have mc (w) (hw : w ∈ B) : (M w).card ≤ T.degree w * 3 := by
    rw [← card_neighborFinset_eq_degree]
    apply card_biUnion_le_card_mul
    intro a ha
    exact cap _ (fu ▸ mem_image_of_mem f (subset w hw ha))
  have all (w) (hw : w ∈ B) : B.card ≤ (F w).card + 3 := by
    have := mc w hw
    have := fc w
    have := deg w hw
    omega
  have full : B.card ≤ (F u).card := by
    have := mc u hu
    have := fc u
    omega
  have sy : M y = D i ∪ D j := by simp [M,ny,fx,fp]
  have sz : M z = D i ∪ D k := by simp [M,nz,fx,fq]
  have fy : B.card ≤ (F y).card + 2 := by
    have e := fc y
    rw [sy] at e
    omega
  have fz : B.card ≤ (F z).card + 2 := by
    have e := fc z
    rw [sz] at e
    omega
  have join : B.card ≤ (F y ∪ F z).card + 1 := by
    have e := fc y
    rw [sy] at e
    have := card_le_card (show F y ⊆ F y ∪ F z from subset_union_left)
    omega
  obtain ⟨g,gi,ok⟩ := match_three B F hu hy hz uy uz yz all full fy fz join
  have edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y) :=
    fun x hx y hy e => ((part x y e).mp hx hy).elim
  have cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A :=
    fun x y e => or_iff_not_imp_right.mpr ((part x y e).mpr)
  have compat (w : ↥B) (a : W) (_ : a ∈ A) (h : T.Adj w.val a) : G.Adj (g w) (f a) := by
    obtain ⟨hu,hnot⟩ := mem_sdiff.mp (ok w)
    by_contra hn
    apply hnot
    exact mem_biUnion.mpr ⟨a,(T.mem_neighborFinset _ _).mpr h,
      mem_sdiff.mpr ⟨hu,fun t => hn ((G.mem_neighborFinset _ _).mp t).symm⟩⟩
  have free (w : ↥B) : g w ∉ A.image f := by
    rw [fu]
    exact mem_compl.mp (mem_sdiff.mp (ok w)).1
  obtain ⟨c,_⟩ := glue A f inj edge cov g gi free compat
  exact ⟨c⟩

/-- Three spare host vertices for every tree and every diameter. -/
theorem balanced (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (bal : A.card = Aᶜ.card)
    (hs : Fintype.card V = Fintype.card W + 3)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_cases d : ∀ t ∈ Aᶜ, T.degree t ≤ 2
  · by_cases big : 5 ≤ A.card
    · exact balanced_three ht A part bal big d hs med
    by_cases mid : 3 ≤ A.card
    · exact short_balanced ht A part bal mid (by omega) d hs med
    apply of_no_profile ht A part bal.le (by omega) med
    intro J _ a b _ _ _ _
    omega
  push Not at d
  exact branched ht A part bal d hs med

/-- Original median condition and conclusion, restricted only by n ≤ k+4. -/
theorem up_to_four (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k + 4)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  by_cases earlier : n ≤ k + 3
  · exact two_spare n k hn earlier G med T ht
  obtain ⟨A,sm,part⟩ := small_side ht
  have h : Fintype.card (Fin n) = Fintype.card (Fin (k+1)) + 3 := by
    simp only [Fintype.card_fin]
    omega
  have m : Fintype.card (Fin n) ≤
      2*(univ.filter fun x => Fintype.card (Fin (k+1)) ≤ G.degree x + 1).card := by
    simpa only [Fintype.card_fin,Nat.succ_le_succ_iff] using med
  rcases sm.eq_or_lt with e|lt
  · exact balanced ht A part e h m
  exact three_spare ht A part lt h m

end LKS.Four
