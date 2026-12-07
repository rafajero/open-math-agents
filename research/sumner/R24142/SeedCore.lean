import GrowSafe
open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Short
open private adj_or_rev_tourn not_adj_rev_tourn from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Seven.Repair
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]

theorem packPins (ht : T.Connected) (M : Finset W) (r : ℕ) (hm : 2 ≤ M.card)
    (hw : Fintype.card W < M.card*(r+1)) : ∃ i ∈ M, ∃ j ∈ M, i ≠ j ∧ T.dist i j ≤ 2*r := by
  classical
  by_contra! far
  let ball (i : W) := univ.filter fun w => T.dist i w ≤ r
  have other (i : W) : ∃ j ∈ M, j ≠ i := by
    obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp (show 1<M.card by omega)
    by_cases h : x=i
    · exact ⟨y,hy,h ▸ hxy.symm⟩
    · exact ⟨x,hx,h⟩
  have small (i) (hi : i ∈ M) : r+1 ≤ (ball i).card := by
    obtain ⟨j,hj,ne⟩ := other i
    obtain ⟨p,_,len⟩ := ht.exists_path_of_dist i j
    have big := far i hi j hj ne.symm
    let f (k : Fin (r+1)) := p.getVert k.val
    have rad (k : Fin (r+1)) : T.dist i (f k) = k.val := radial ht p len (by have := k.isLt; omega)
    have inj : Function.Injective f := fun k l e => Fin.ext ((rad k).symm.trans (e ▸ rad l))
    have sub : univ.image f ⊆ ball i := by
      intro x hx; obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,by rw [rad]; have := k.isLt; omega⟩
    simpa [card_image_of_injective _ inj] using card_le_card sub
  have dis : (M : Set W).PairwiseDisjoint ball := by
    intro i hi j hj ne
    refine disjoint_left.mpr fun z hz hz' => ?_
    have ai := (mem_filter.mp hz).2
    have aj := (mem_filter.mp hz').2
    change T.dist i z ≤ r at ai
    change T.dist j z ≤ r at aj
    rw [dist_comm] at aj
    have tr := ht.dist_triangle (u:=i) (v:=z) (w:=j)
    have := far i hi j hj ne
    omega
  have lower := sum_le_sum (fun i hi => small i hi)
  rw [sum_const,smul_eq_mul,←card_biUnion dis] at lower
  have upper := card_le_univ (M.biUnion ball)
  omega

omit [Fintype V] [DecidableEq V] in
private theorem supply5 (t : G.IsTournament) (H : Finset V) (sz : 10≤H.card) (bits : ℕ → Bool) :
    ∃ f : ℕ → V, (∀ k<5, f k∈H) ∧ (∀ i<5, ∀ j<5, f i=f j → i=j) ∧
      (∀ k<4, Sumner.Short.step G (bits k) (f k) (f (k+1))) ∧ ¬Bad G.Adj (f 1) (f 2) (f 3) := by
  classical
  let R (x y : V) := decide (G.Adj x y)
  have irr (x) : R x x=false := by simp [R,t.1 x]
  have opp (x y : V) (ne : x≠y) : R x y = !(R y x) := by by_cases h : G.Adj y x <;> simp [R,t.2 x y ne,h]
  obtain ⟨a,b,c,d,e,nd,mem,e0,e1,e2,e3,safe⟩ := safeFiveOfTen R irr opp H.toList H.nodup_toList (by simpa using sz) (bits 0) (bits 1) (bits 2) (bits 3)
  let L := [a,b,c,d,e]
  let f (k : ℕ) := L[k]?.getD a
  have imem (i) (hi : i<5) : f i∈H := by
    have h : i<L.length := hi
    exact Finset.mem_toList.mp (mem _ (by change f i ∈ L; simp only [f,List.getElem?_eq_getElem h,Option.getD_some]; exact List.getElem_mem h))
  have inj (i) (hi : i<5) (j) (hj : j<5) (eq : f i=f j) : i=j := by
    have si : i<L.length := hi
    have sj : j<L.length := hj
    simp only [f,List.getElem?_eq_getElem si,List.getElem?_eq_getElem sj,Option.getD_some] at eq
    exact (List.Nodup.getElem_inj_iff nd).mp eq
  have trans (bit : Bool) (x y) : Step (fun x y => R x y=true) bit x y → Sumner.Short.step G bit x y := by cases bit <;> exact of_decide_eq_true
  refine ⟨f,imem,inj,?_,?_⟩
  · intro k hk
    have cs : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases cs with rfl|rfl|rfl|rfl <;> first | exact trans _ _ _ e0 | exact trans _ _ _ e1 | exact trans _ _ _ e2 | exact trans _ _ _ e3
  · change ¬Bad G.Adj b c d; simpa only [R,decide_eq_true_eq] using safe
omit [Fintype V] [DecidableEq V] in
private theorem supply7 (t : G.IsTournament) (H : Finset V) (sz : 16≤H.card) (bits : ℕ → Bool) :
    ∃ f : ℕ → V, (∀ k<7, f k∈H) ∧ (∀ i<7, ∀ j<7, f i=f j → i=j) ∧
      (∀ k<6, Sumner.Short.step G (bits k) (f k) (f (k+1))) := by
  classical
  let R (x y : V) := decide (G.Adj x y)
  have irr (x) : R x x=false := by simp [R,t.1 x]
  have opp (x y : V) (ne : x≠y) : R x y = !(R y x) := by by_cases h : G.Adj y x <;> simp [R,t.2 x y ne,h]
  obtain ⟨a,b,c,d,e,f,g,nd,mem,e0,e1,e2,e3,e4,e5⟩ := sevenOfSixteen R irr opp H.toList H.nodup_toList (by simpa using sz) (bits 0) (bits 1) (bits 2) (bits 3) (bits 4) (bits 5)
  let L := [a,b,c,d,e,f,g]
  let f (k : ℕ) := L[k]?.getD a
  have imem (i) (hi : i<7) : f i∈H := by
    have h : i<L.length := hi
    exact Finset.mem_toList.mp (mem _ (by change f i ∈ L; simp only [f,List.getElem?_eq_getElem h,Option.getD_some]; exact List.getElem_mem h))
  have inj (i) (hi : i<7) (j) (hj : j<7) (eq : f i=f j) : i=j := by
    have si : i<L.length := hi
    have sj : j<L.length := hj
    simp only [f,List.getElem?_eq_getElem si,List.getElem?_eq_getElem sj,Option.getD_some] at eq
    exact (List.Nodup.getElem_inj_iff nd).mp eq
  have trans (bit : Bool) (x y) : direction R bit x y=true → Sumner.Short.step G bit x y := by cases bit <;> exact of_decide_eq_true
  refine ⟨f,imem,inj,?_⟩
  · intro k hk
    have cs : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases cs with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact trans _ _ _ e0 | exact trans _ _ _ e1 | exact trans _ _ _ e2 | exact trans _ _ _ e3 | exact trans _ _ _ e4 | exact trans _ _ _ e5
theorem seedCore (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (M : Finset W) (fast : Bool) (hm : (if fast then 4 else 3) ≤ M.card) (hw : Fintype.card W≤10)
    (a b c : W) (ab : a≠b) (ac : a≠c) (bc : b≠c) (away : a∉M ∧ b∉M ∧ c∉M)
    (H : Finset V) (sz : (if fast then 10 else 16) ≤ H.card) (hs : semi G (Fintype.card W+1)) :
    ∃ i ∈ M, ∃ j ∈ M, i≠j ∧ ∃ f : D →g G, Function.Injective f ∧ f i ∈ H ∧ f j ∈ H ∧
      (fast=true → ¬Bad G.Adj (f a) (f b) (f c)) := by
  classical
  let rad : ℕ := if fast then 2 else 3
  have hrad : Fintype.card W < M.card*(rad+1) := by cases fast <;> simp [rad] at * <;> omega
  obtain ⟨i,hi,j,hj,ij,d⟩ := packPins ht.connected M rad (by cases fast <;> simp_all <;> omega) hrad
  obtain ⟨p,_,len⟩ := ht.connected.exists_path_of_dist i j
  let bits (k : ℕ) := decide (D.Adj (p.getVert k) (p.getVert (k+1)))
  let cap := 2*rad+1
  obtain ⟨f,finH,fi,fe,guard⟩ : ∃ f : ℕ → V, (∀ k<cap, f k∈H) ∧
      (∀ i<cap, ∀ j<cap, f i=f j → i=j) ∧ (∀ k<2*rad, Sumner.Short.step G (bits k) (f k) (f (k+1))) ∧
      (fast=true → ¬Bad G.Adj (f 1) (f 2) (f 3)) := by
    cases fast
    · obtain ⟨f,h,i,e⟩ := supply7 t H sz bits; exact ⟨f,h,i,e,by intro impossible; contradiction⟩
    · obtain ⟨f,h,i,e,z⟩ := supply5 t H sz bits; exact ⟨f,h,i,e,fun _ => z⟩
  let S := p.support.toFinset
  let g (w : W) := f (T.dist i w)
  have recov (w : W) (hw : w ∈ S) : p.getVert (T.dist i w) = w ∧ T.dist i w ≤ p.length := by
    obtain ⟨k,eq,bnd⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hw)
    subst w; rw [radial ht.connected p len bnd]; exact ⟨rfl,bnd⟩
  have inj : Set.InjOn g (↑S : Set W) := by
    intro x hx y hy h
    obtain ⟨rx,bx⟩ := recov x hx
    obtain ⟨ry,by'⟩ := recov y hy
    rw [←rx,←ry,fi _ (by dsimp [cap]; omega) _ (by dsimp [cap]; omega) h]
  have edges : ∀ x ∈ S, ∀ y ∈ S, D.Adj x y → G.Adj (g x) (g y) := by
    intro x hx y hy arc
    obtain ⟨rx,bx⟩ := recov x hx
    obtain ⟨ry,by'⟩ := recov y hy
    rcases ht.dist_eq_dist_add_one_of_adj i (ho.1 _ _ arc) with h|h
    · have na := (ho.2 _ _ (ho.1 _ _ arc)).mp arc
      have dirs : bits (T.dist i y) = false := by simp [bits,←h,rx,ry,na]
      have edge := fe (T.dist i y) (by omega)
      rw [dirs,←h] at edge; exact edge
    · have dirs : bits (T.dist i x) = true := by simp [bits,←h,rx,ry,arc]
      have edge := fe (T.dist i x) (by omega)
      rw [dirs,←h] at edge; exact edge
  have si : i ∈ S := List.mem_toFinset.mpr p.start_mem_support
  have sj : j ∈ S := List.mem_toFinset.mpr p.end_mem_support
  have conn : ∀ w ∈ S, ∃ q : T.Walk i w, ∀ z∈q.support, z∈S :=
    fun w h => ⟨p.takeUntil w (List.mem_toFinset.mp h),fun _ hz => List.mem_toFinset.mpr (p.support_takeUntil_subset_support _ hz)⟩
  have pins (F : D →g G) (ext : ∀ w∈S, F w=g w) : F i∈H ∧ F j∈H := by
    rw [ext i si,ext j sj]
    exact ⟨finH _ (by have := (recov i si).2; dsimp [cap]; omega),finH _ (by dsimp [cap]; omega)⟩
  by_cases yes : fast=true
  · have dl : p.length≤4 := by simpa [rad,yes,←len] using d
    have interior (w) (nw : w∉M) (hw : w∈S) :
        T.dist i w=1 ∨ T.dist i w=2 ∨ T.dist i w=3 := by
      obtain ⟨rr,lb⟩ := recov w hw
      have z : T.dist i w ≠ 0 := by intro zz; rw [zz,Walk.getVert_zero] at rr; exact nw (rr ▸ hi)
      have en : T.dist i w ≠ p.length := by intro zz; rw [zz,Walk.getVert_length] at rr; exact nw (rr ▸ hj)
      omega
    have clean : a∈S → b∈S → c∈S → ¬Bad G.Adj (g a) (g b) (g c) := by
      intro ha hb hc bad
      exact guard yes (badPerm (f:=f) (interior a away.1 ha) (interior b away.2.1 hb) (interior c away.2.2 hc) bad)
    obtain ⟨F,inj,ext,good⟩ := growSafe ht ho hs (fun _ _ => not_adj_rev_tourn t) a b c ab ac bc i S si conn g inj clean edges
    exact ⟨i,hi,j,hj,ij,F,inj,(pins F ext).1,(pins F ext).2,fun _ => good⟩
  · obtain ⟨F,inj,ext⟩ := regrow ht ho (fun v => ⟨Nat.le_trans (by omega) (hs v).1,Nat.le_trans (by omega) (hs v).2⟩)
      i S si conn g inj edges
    exact ⟨i,hi,j,hj,ij,F,inj,(pins F ext).1,(pins F ext).2,fun e => False.elim (yes e)⟩
end Sumner.Seven.Repair
#print axioms Sumner.Seven.Repair.seedCore
