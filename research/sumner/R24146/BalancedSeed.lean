import SeedCore
open private supply5 from SeedCore
open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Short
open private adj_or_rev_tourn not_adj_rev_tourn from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Seven.Repair
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]

theorem seedBalancedSix (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (M : Finset W) (hm : 3 ≤ M.card) (hw : Fintype.card W≤8)
    (a b c : W) (ab : a≠b) (ac : a≠c) (bc : b≠c) (away : a∉M ∧ b∉M ∧ c∉M)
    (H : Finset V) (sz : 10 ≤ H.card) (hs : semi G (Fintype.card W+1)) :
    ∃ i ∈ M, ∃ j ∈ M, i≠j ∧ ∃ f : D →g G, Function.Injective f ∧ f i ∈ H ∧ f j ∈ H ∧
      ¬Bad G.Adj (f a) (f b) (f c) := by
  classical
  let rad : ℕ := 2
  let cap : ℕ := 5
  obtain ⟨i,hi,j,hj,ij,d⟩ := packPins ht.connected M rad (by omega) (by dsimp [rad]; omega)
  obtain ⟨p,_,len⟩ := ht.connected.exists_path_of_dist i j
  let bits (k : ℕ) := decide (D.Adj (p.getVert k) (p.getVert (k+1)))
  obtain ⟨f,finH,fi,fe,guard⟩ := supply5 t H sz bits
  let S := p.support.toFinset
  let g (w : W) := f (T.dist i w)
  have recov (w : W) (hw : w ∈ S) : p.getVert (T.dist i w) = w ∧ T.dist i w ≤ p.length := by
    obtain ⟨k,eq,bnd⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hw)
    subst w; rw [radial ht.connected p len bnd]; exact ⟨rfl,bnd⟩
  have inj : Set.InjOn g (↑S : Set W) := by
    intro x hx y hy h
    obtain ⟨rx,bx⟩ := recov x hx
    obtain ⟨ry,by'⟩ := recov y hy
    rw [←rx,←ry,fi _ (by omega) _ (by omega) h]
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
    exact ⟨finH _ (by have := (recov i si).2; omega),finH _ (by omega)⟩
  have dl : p.length≤4 := by simpa [rad,←len] using d
  have interior (w) (nw : w∉M) (hw : w∈S) :
      T.dist i w=1 ∨ T.dist i w=2 ∨ T.dist i w=3 := by
    obtain ⟨rr,lb⟩ := recov w hw
    have z : T.dist i w ≠ 0 := by intro zz; rw [zz,Walk.getVert_zero] at rr; exact nw (rr ▸ hi)
    have en : T.dist i w ≠ p.length := by intro zz; rw [zz,Walk.getVert_length] at rr; exact nw (rr ▸ hj)
    omega
  have clean : a∈S → b∈S → c∈S → ¬Bad G.Adj (g a) (g b) (g c) := by
    intro ha hb hc bad
    exact guard (badPerm (f:=f) (interior a away.1 ha) (interior b away.2.1 hb) (interior c away.2.2 hc) bad)
  obtain ⟨F,inj,ext,good⟩ := growSafe ht ho hs (fun _ _ => not_adj_rev_tourn t) a b c ab ac bc i S si conn g inj clean edges
  exact ⟨i,hi,j,hj,ij,F,inj,(pins F ext).1,(pins F ext).2,good⟩
end Sumner.Seven.Repair
