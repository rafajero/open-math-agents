import FourSpare
/-!
# Loebl–Komlós–Sós under a cut condition, no size restriction

Research by @rafajero · LKS-04. Compile FourSpare.lean from 4ce14b36
and the dependencies listed there first. Main statements:
* LKS.Across.cut for a fixed orientation, disjoint host sets and a tree
  with side A of size a and c nonleaves on the other side.
* LKS.Across.all_trees under the median condition, for h high and l low
  vertices joined by more than qh+pl-pq edges, p=floor((k-1)/2),
  q=max(0,floor(k/2)-2).
* LKS.Sparse.average_three for average degree at most 3 within H.

Related work: Piguet and Stein, EJC 15 (2008), R106 (leaf extension).
The reference implementation for PartEmb and degree counts is the accepted
R1.H2 by @PhantasticUniverse, PR 219990. See also the complementary
high-density approach at https://itsdavis.com/solved-conjectures/results/loebl-komlos-sos-high-degree-cores/proof/
for leaf absorption inside H. Here the nonleaf vertices of the two classes
use opposite sides of a cut. No use is made of the Erdős–Sós theorem.
-/

section
/-!
# A two-sided degree condition after removing vertices

LKS-04 by @rafajero. degIn and sum_degIn_comm from @PhantasticUniverse.
-/
open SimpleGraph Finset LKS_H2
namespace LKS.Peel
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma rectangle (X Y : Finset (Fin n)) :
    ∑ x ∈ X, degIn G Y x ≤ X.card*Y.card := by
  calc
    _ ≤ ∑ _ ∈ X, Y.card := Finset.sum_le_sum fun _ _ => card_le_card inter_subset_right
    _ = _ := by simp

/-- A bipartite graph with more than q|X|+p|Y|-pq edges contains
a subgraph of minimum degrees q+1 and p+1, if |X|≥p and |Y|≥q. -/
theorem core (p q : ℕ) (X Y : Finset (Fin n)) (px : p ≤ X.card) (qy : q ≤ Y.card)
    (many : q*X.card+p*Y.card < (∑ x ∈ X, degIn G Y x)+p*q) :
    ∃ U ⊆ X, ∃ V ⊆ Y, U.Nonempty ∧ V.Nonempty ∧
      (∀ x ∈ U, q < degIn G V x) ∧ ∀ y ∈ V, p < degIn G U y := by
  have rect := rectangle G X Y
  have sx : p < X.card := by
    by_contra! e
    rw [px.antisymm e,Nat.mul_comm X.card q] at many
    omega
  have sy : q < Y.card := by
    by_contra! e
    rw [qy.antisymm e,Nat.mul_comm Y.card X.card] at many
    omega
  by_cases a : ∀ x ∈ X, q < degIn G Y x
  · by_cases b : ∀ y ∈ Y, p < degIn G X y
    · exact ⟨X,Subset.refl _,Y,Subset.refl _,card_pos.mp (by omega),card_pos.mp (by omega),a,b⟩
    push Not at b
    obtain ⟨y,hy,small⟩ := b
    have cy := card_erase_add_one hy
    have keep : q*X.card+p*(Y.erase y).card < (∑ x ∈ X, degIn G (Y.erase y) x)+p*q := by
      rw [sum_degIn_comm G X (Y.erase y)]
      rw [sum_degIn_comm G X Y,← sum_erase_add Y _ hy,← cy,Nat.mul_add,mul_one] at many
      omega
    obtain ⟨U,h,V,g,r⟩ := core p q X (Y.erase y) px (by omega) keep
    exact ⟨U,h,V,g.trans (erase_subset _ _),r⟩
  push Not at a
  obtain ⟨x,hx,small⟩ := a
  have cx := card_erase_add_one hx
  have keep : q*(X.erase x).card+p*Y.card < (∑ i ∈ X.erase x, degIn G Y i)+p*q := by
    rw [← sum_erase_add X _ hx,← cx,Nat.mul_add,mul_one] at many
    omega
  obtain ⟨U,h,V,g,r⟩ := core p q (X.erase x) Y (by omega) qy keep
  exact ⟨U,h.trans (erase_subset _ _),V,g,r⟩
termination_by X.card + Y.card
decreasing_by all_goals omega

end LKS.Peel
end

section
/-!
# Grow a tree on the two sides of a cut, delaying leaves

LKS-04 by @rafajero. The PartEmb interface is from @PhantasticUniverse,
including the Piguet–Stein leaf extension. The orientation by a parent
map avoids connected-component bookkeeping during greedy extensions.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.GrowCut

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
  [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- When all eligible boundary vertices have been used, the remaining
vertices are leaves adjacent to the partial copy. -/
lemma stop (ht : T.IsTree) {U : Finset (Fin (k+1))}
    (ne : U.Nonempty)
    (closed : ∀ u ∈ U, ∀ w, w ∉ U → T.Adj u w → T.degree w ≤ 1) :
    ∀ w, w ∉ U → ∃ u ∈ U, T.Adj w u := by
  obtain ⟨r,hr⟩ := ne
  let D (x) := x ∈ U ∨ (∃ u ∈ U, T.Adj x u) ∧ ∀ y, T.Adj x y → y ∈ U
  have next (x y) (xy : T.Adj x y) (h : D x) : D y := by
    rcases h with a|a
    · by_cases b : y ∈ U
      · exact Or.inl b
      right
      refine ⟨⟨x,a,xy.symm⟩,fun v yv => ?_⟩
      have l : (T.neighborFinset y).card ≤ 1 := by
        rw [card_neighborFinset_eq_degree]; exact closed x a y b xy
      have e : v = x := card_le_one.mp l _ ((T.mem_neighborFinset _ _).mpr yv)
        _ ((T.mem_neighborFinset _ _).mpr xy.symm)
      exact e.symm ▸ a
    exact Or.inl (a.2 _ xy)
  have walk {x y} (p : T.Walk x y) (h : D x) : D y := by
    induction p with
    | nil => exact h
    | cons a _ ih => exact ih (next _ _ a h)
  intro w hw
  obtain ⟨p⟩ := ht.connected r w
  exact ((walk p (.inl hr)).resolve_left hw).1

omit [DecidableRel T.Adj] in
lemma fresh {A U : Finset (Fin (k+1))} {u w : Fin (k+1)}
    {X : Finset (Fin n)} (f : Fin (k+1) → Fin n)
    (wa : w ∈ A) (wu : w ∉ U) (mem : ∀ t ∈ U, f t ∈ X → t ∈ A)
    (deg : A.card ≤ degIn G X (f u)) :
    ∃ v ∈ X, v ∉ U.image f ∧ G.Adj v (f u) := by
  by_contra! bad
  have cover : G.neighborFinset (f u) ∩ X ⊆ (A.erase w).image f := by
    intro v h
    obtain ⟨a,b⟩ := mem_inter.mp h
    have vin : v ∈ U.image f := by
      by_contra no
      exact bad _ b no ((G.mem_neighborFinset _ _).mp a).symm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp vin
    exact mem_image_of_mem f (mem_erase.mpr ⟨fun e => wu (e ▸ ht),mem _ ht b⟩)
  have := (card_le_card cover).trans card_image_le
  have := card_erase_add_one wa
  unfold degIn at deg
  omega

/-- The class A goes to high vertices X. Only the nonleaves C of
the other class require neighbors in Y. Leaves outside A are free. -/
theorem grow (ht : T.IsTree) {A C : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x)
    (an : A.Nonempty) {X Y : Finset (Fin n)} (dis : Disjoint X Y)
    (xn : X.Nonempty) (high : ∀ x ∈ X, k ≤ G.degree x)
    (dx : ∀ x ∈ X, C.card ≤ degIn G Y x)
    (dy : ∀ y ∈ Y, A.card ≤ degIn G X y) : Nonempty (T.Copy G) := by
  classical
  obtain ⟨r,ra⟩ := an
  obtain ⟨p,pr,par⟩ := parents ht r
  have cb (x) : x ∈ C ↔ x ∉ A ∧ 2 ≤ T.degree x := by
    simp [cdef]
  have go (s : ℕ) : ∀ (U : Finset (Fin (k+1))) (f : PartEmb T G U),
      U.card+s = k+1 → r ∈ U → (∀ t ∈ U, p t ∈ U) →
      (∀ t ∈ U, (t ∈ A ∧ f.toFun t ∈ X) ∨ (t ∈ C ∧ f.toFun t ∈ Y)) →
      Nonempty (T.Copy G) := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro U f size ru parent colors
      have uniq (u) (hu : u ∈ U) (w) (hw : w ∉ U) (adj : T.Adj w u) : p w = u :=
        (par _ _ adj).resolve_right (fun e => hw (e ▸ parent u hu))
      have xa (u) (hu : u ∈ U) (ux : f.toFun u ∈ X) : u ∈ A := by
        rcases colors u hu with a|a
        · exact a.1
        exact (disjoint_left.mp dis ux a.2).elim
      have yc (u) (hu : u ∈ U) (uy : f.toFun u ∈ Y) : u ∈ C := by
        rcases colors u hu with a|a
        · exact (disjoint_left.mp dis a.2 uy).elim
        exact a.1
      by_cases done : ∀ u ∈ U, ∀ w, w ∉ U → T.Adj u w → w ∉ A ∧ T.degree w ≤ 1
      · have left (w) (hw : w ∉ U) : p w ∈ U ∧ f.toFun (p w) ∈ X ∧ T.degree w ≤ 1 := by
          obtain ⟨u,hu,adj⟩ := stop ht ⟨r,ru⟩ (fun i h j g a => (done _ h _ g a).2) w hw
          rw [uniq _ hu _ hw adj]
          obtain ⟨out,leaf⟩ := done _ hu _ hw adj.symm
          have ua := (part _ _ adj.symm).mpr out
          exact ⟨hu,((colors _ hu).resolve_right (fun c => ((cb _).mp c.1).1 ua)).2,leaf⟩
        refine f.extendLeaves p (fun w h => (left w h).1) ?_ (fun w h => high _ (left w h).2.1)
        intro w h y a
        obtain ⟨u,hu,wu⟩ := stop ht ⟨r,ru⟩ (fun i z j g b => (done _ z _ g b).2) w h
        rw [uniq _ hu _ h wu]
        have l := (left _ h).2.2
        rw [← card_neighborFinset_eq_degree] at l
        exact card_le_one.mp l _ ((T.mem_neighborFinset _ _).mpr a) _ ((T.mem_neighborFinset _ _).mpr wu)
      obtain ⟨u,hu,w,hw,a,more⟩ : ∃ u ∈ U, ∃ w, w ∉ U ∧ T.Adj u w ∧ ¬(w ∉ A ∧ T.degree w ≤ 1) := by
        by_contra! no
        exact done no
      have pw := uniq _ hu _ hw a.symm
      have pick : ∃ z, z ∉ U.image f.toFun ∧ G.Adj z (f.toFun u) ∧
          ((w ∈ A ∧ z ∈ X) ∨ (w ∈ C ∧ z ∈ Y)) := by
        rcases colors _ hu with c|c
        · have out := (part _ _ a).mp c.1
          have g : w ∈ C := (cb _).mpr ⟨out,by by_contra! e; exact more ⟨out,by omega⟩⟩
          obtain ⟨z,zy,zu,e⟩ := fresh f.toFun g hw yc (dx _ c.2)
          exact ⟨z,zu,e,.inr ⟨g,zy⟩⟩
        have wa := (part _ _ a.symm).mpr ((cb _).mp c.1).1
        obtain ⟨z,zx,zu,e⟩ := fresh f.toFun wa hw xa (dy _ c.2)
        exact ⟨z,zu,e,.inl ⟨wa,zx⟩⟩
      obtain ⟨z,zu,adj,zok⟩ := pick
      let g := f.extendOne hw zu (fun t h wt => by rw [← uniq _ h _ hw wt,pw]; exact adj)
      have b := card_le_univ (insert w U)
      rw [Fintype.card_fin,card_insert_of_notMem hw] at b
      apply ih (s-1) (by omega) (insert w U) g (by rw [card_insert_of_notMem hw]; omega)
        (mem_insert_of_mem ru)
      · intro t h
        rcases mem_insert.mp h with rfl|a'
        · exact mem_insert_of_mem (pw ▸ hu : p t ∈ U)
        exact mem_insert_of_mem (parent t a')
      intro t h
      have z' : g.toFun t = if t = w then z else f.toFun t := rfl
      rw [z']
      rcases mem_insert.mp h with rfl|a'
      · rw [if_pos rfl]; exact zok
      rw [if_neg (show t ≠ w from fun e => hw (e ▸ a'))]
      exact colors t a'
  obtain ⟨x,hx⟩ := xn
  let f : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := by
      intro a h b g _
      exact (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := by
      intro a h b g ab
      exact (ab.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  refine go k {r} f (by rw [card_singleton]; omega) (mem_singleton_self _) ?_ ?_
  · intro t h
    rw [mem_singleton.mp h,pr]
    exact mem_singleton_self _
  intro t h
  rw [mem_singleton.mp h]
  exact .inl ⟨ra,hx⟩

end LKS.GrowCut
end

section
/-!
# A host condition with no upper bound on n

LKS-04 by @rafajero. H consists of the high vertices, L is its complement.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Five
namespace LKS.Across

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
  [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- A cut criterion for a prescribed tree, with a free choice of its
orientation and of the two disjoint vertex sets. -/
theorem cut (ht : T.IsTree) {A C : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x) (an : A.Nonempty)
    {X Y : Finset (Fin n)} (dis : Disjoint X Y) (high : ∀ x ∈ X, k ≤ G.degree x)
    {p q : ℕ} (pa : A.card ≤ p+1) (qc : C.card ≤ q+1) (px : p ≤ X.card)
    (many : q*X.card+p*Y.card < (∑ x ∈ X, degIn G Y x)+p*q) : Nonempty (T.Copy G) := by
  have qy : q ≤ Y.card := by
    by_contra! e
    have r := Peel.rectangle G X Y
    have l := Nat.mul_le_mul_left (X.card-p) e.le
    rw [Nat.sub_mul,Nat.sub_mul] at l
    have := Nat.mul_le_mul_right Y.card px
    have := Nat.mul_le_mul_right q px
    rw [Nat.mul_comm q X.card] at many
    omega
  obtain ⟨U,ux,V,vy,un,_,du,dv⟩ := Peel.core G p q X Y px qy many
  exact GrowCut.grow ht part cdef an (Disjoint.mono ux vy dis) un (fun _ h => high _ (ux h))
    (fun _ h => qc.trans (du _ h)) (fun _ h => pa.trans (dv _ h))

/-- Choosing the orientation is the main tree-specific point.
With a branching vertex on the larger side in case of a tie, at most
floor(k/2)-1 vertices on that side are not leaves. -/
lemma counts {A : Finset (Fin (k+1))}
    (small : A.card ≤ Aᶜ.card)
    (orient : A.card = Aᶜ.card → ∃ t ∈ Aᶜ, 3 ≤ T.degree t)
    (large : 8 ≤ k)
    (sum : (∑ t ∈ Aᶜ, (T.degree t-1))+1 = A.card) :
    A.Nonempty ∧ A.card ≤ (k-1)/2+1 ∧
      (Aᶜ.filter fun x => 2 ≤ T.degree x).card ≤ (k/2-2)+1 := by
  let M := Aᶜ.filter fun t => 2 ≤ T.degree t
  let C := Aᶜ.filter fun t => 3 ≤ T.degree t
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  have cost := charge (filter_subset _ _ : M ⊆ Aᶜ) (filter_subset _ _ : C ⊆ Aᶜ)
    (q := 1) (r := 1) (e := fun t => T.degree t-1)
    (fun t h => by have : 2 ≤ T.degree t := (mem_filter.mp h).2; omega)
    (fun t h => by have : 3 ≤ T.degree t := (mem_filter.mp h).2; omega)
  change M.card*1+C.card*1 ≤ ∑ t ∈ Aᶜ, (T.degree t-1) at cost
  have eq : A.card = Aᶜ.card → 0 < C.card := by
    intro h
    obtain ⟨t,a,b⟩ := orient h
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨a,b⟩⟩
  refine ⟨card_pos.mp (by omega),by omega,?_⟩
  change M.card ≤ _
  by_cases h : A.card = Aᶜ.card
  · have := eq h
    omega
  omega

/-- If p=floor((k-1)/2), q=floor(k/2)-2 and H is the high set, a
strictly larger cut than q|H|+p|L|-pq works for ALL k-edge trees.
The condition is additional to the original median hypothesis. -/
theorem all_trees (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card)
    (many : (k/2-2)*H.card+((k-1)/2)*Hᶜ.card <
      (∑ x ∈ H, degIn G Hᶜ x)+((k-1)/2)*(k/2-2))
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defn ▸ med
  by_cases near : n ≤ k+5
  · exact Finish.up_to_five n k hn near G orig T ht
  by_contra fail
  by_cases zero : k = 0
  · subst k
    exact fail (lks_of_min_deg hn G (fun _ => Nat.zero_le _) T ht)
  obtain ⟨big,⟨t,branch⟩,_⟩ := Bridge.necessary hn (by omega : 1 ≤ k) G orig T ht fail
  have high (x) (hx : x ∈ H) : k ≤ G.degree x := by rw [defn] at hx; exact (mem_filter.mp hx).2
  have solve (A : Finset (Fin (k+1))) (small : A.card ≤ Aᶜ.card)
      (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
      (orient : A.card = Aᶜ.card → ∃ t ∈ Aᶜ, 3 ≤ T.degree t) : Nonempty (T.Copy G) := by
    have order := card_add_card_compl A
    rw [Fintype.card_fin] at order
    have hs : Fintype.card (Fin n) = Fintype.card (Fin (k+1))+(n-(k+1)) := by
      simp only [Fintype.card_fin]; omega
    have md : Fintype.card (Fin n) ≤ 2*(univ.filter fun x =>
        Fintype.card (Fin (k+1)) ≤ G.degree x + 1).card := by
      simpa only [Fintype.card_fin,Nat.succ_le_succ_iff] using orig
    obtain ⟨_,sum,_⟩ := setup ht part small (by omega) hs md
    obtain ⟨an,pa,qc⟩ := counts small orient big sum
    exact cut ht part rfl an disjoint_compl_right high pa qc (by omega) many
  obtain ⟨A,sm,part⟩ := small_side ht
  apply fail
  by_cases good : A.card = Aᶜ.card ∧ t ∈ A
  · apply solve Aᶜ
    · rw [compl_compl,good.1]
    · intro x y xy
      simp only [mem_compl,part x y xy]
    intro _
    rw [compl_compl]
    exact ⟨t,good.2,branch⟩
  exact solve A sm part (fun e => ⟨t,mem_compl.mpr (fun x => good ⟨e,x⟩),branch⟩)

end LKS.Across
end

section
/-!
# Few internal high-high edges

LKS-04 by @rafajero. Averages in this file concern the graph induced
by the high vertices. They do not bound the degrees in the host.
-/
open SimpleGraph Finset LKS_H2
namespace LKS.Sparse

/-- A consequence of the cut bound. Under the median hypothesis, the
induced subgraph on the high vertices can have average degree up to
three, inclusive. There is no restriction on n relative to k. -/
theorem average_three (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card)
    (few : ∑ x ∈ H, degIn G H x ≤ 3*H.card)
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defn ▸ med
  by_contra fail
  by_cases zero : k = 0
  · subst k
    exact fail (lks_of_min_deg hn G (fun _ => Nat.zero_le _) T ht)
  have big := (Bridge.necessary hn (by omega : 1 ≤ k) G orig T ht fail).1
  apply fail
  apply Across.all_trees n k hn G H defn med _ T ht
  have order := card_add_card_compl H
  rw [Fintype.card_fin] at order
  have sum : k*H.card ≤ (∑ x ∈ H, degIn G H x) + ∑ x ∈ H, degIn G Hᶜ x := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ H, k := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x h => by
        rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
        rw [defn] at h
        exact (mem_filter.mp h).2
  have l := Nat.mul_le_mul_left ((k-1)/2) (show Hᶜ.card ≤ H.card by omega)
  have e : (k/2-2)*H.card+((k-1)/2)*H.card+3*H.card = k*H.card := by
    rw [← Nat.add_mul,← Nat.add_mul,show (k/2-2)+(k-1)/2+3 = k by omega]
  have p := Nat.mul_pos (show 0 < (k-1)/2 by omega) (show 0 < k/2-2 by omega)
  omega

end LKS.Sparse
end
