import FiveBridge
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open Sumner.Repeated Sumner.Short Sumner.Round49 Sumner.Eight
namespace Sumner.Round53
variable {P L V W : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {n : ℕ}
theorem growPath (ht : T.IsTree) (ho : D.IsOrientation T) (hs : semi G (Fintype.card W))
    (i j : W) (p : T.Walk i j) (len : p.length=T.dist i j)
    (f : ℕ → V) (fi : ∀ k≤p.length, ∀ l≤p.length, f k=f l → k=l)
    (fe : ∀ k<p.length, step G (decide (D.Adj (p.getVert k) (p.getVert (k+1)))) (f k) (f (k+1))) :
    ∃ F : D →g G, Function.Injective F ∧ ∀ w∈p.support, F w=f (T.dist i w) := by
  classical
  let b (k : ℕ) := decide (D.Adj (p.getVert k) (p.getVert (k+1)))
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
      have dirs : b (T.dist i y) = false := by simp [b,←h,rx,ry,na]
      have edge := fe (T.dist i y) (by omega)
      change step G (b _) _ _ at edge
      rw [dirs,←h] at edge; exact edge
    · have dirs : b (T.dist i x) = true := by simp [b,←h,rx,ry,arc]
      have edge := fe (T.dist i x) (by omega)
      change step G (b _) _ _ at edge
      rw [dirs,←h] at edge; exact edge
  have si : i ∈ S := List.mem_toFinset.mpr p.start_mem_support
  have sj : j ∈ S := List.mem_toFinset.mpr p.end_mem_support
  obtain ⟨F,FI,ext⟩ := regrow ht ho hs i S si (fun w hw => ⟨p.takeUntil w (List.mem_toFinset.mp hw),
    fun _ hz => List.mem_toFinset.mpr (p.support_takeUntil_subset_support _ hz)⟩) g inj edges
  exact ⟨F,FI,fun w hw => ext w (List.mem_toFinset.mpr hw)⟩

theorem pathHigh (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (hc : Fintype.card W+5=n) (hn : n≤11) (hs : semi G (n-5)) (b : Bool)
    (large : 6≤(highSet G n b).card) {i j : W} (p : T.Walk i j)
    (ip : p.IsPath) (len : p.length=T.dist i j) :
    ∃ f : Copy D G, ∀ w∈p.support, f.val w∈highSet G n b := by
  classical
  let bits (k : ℕ) := decide (D.Adj (p.getVert k) (p.getVert (k+1)))
  have sz := ip.length_lt
  obtain ⟨g,mem,inj,edges⟩ := tailSix (fun A _ ta bs => Routes.finiteRoute A ta bs) t _ large bits
  have semiCore : semi G (Fintype.card W) := by simpa [show n-5=Fintype.card W by omega] using hs
  obtain ⟨f,fi,ext⟩ := growPath ht ho semiCore i j p len g
    (fun k hk l hl e => inj k (by omega) l (by omega) e) (fun k hk => edges k (by omega))
  refine ⟨⟨f,fi⟩,fun w hw => ?_⟩
  obtain ⟨k,e,bound⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  change f w∈_
  rw [ext w hw,←e,radial ht.connected p len bound]
  exact mem k (by omega)

theorem wholeHigh (tree : IsOrientedTree C) (t : G.IsTournament)
    (hc : Fintype.card P+5=n) (hn : 10≤n) (cap : n≤11) (host : Fintype.card V=2*n-2)
    (b : Bool) (small : (highSet G n (!b)).card≤5) :
    ∃ f : Copy C G, ∀ w, f.val w∈highSet G n b := by
  classical
  let H := highSet G n b
  have cov := highCover host (by omega) t b
  have enough : 3*Fintype.card P-3≤Fintype.card ↥H := by rw [Fintype.card_coe]; change _≤(highSet G n b).card; omega
  let A : Digraph ↥H := ⟨fun x y => G.Adj x.val y.val⟩
  let _ : DecidableRel A.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
  have atour : A.IsTournament := ⟨fun x => t.1 _,fun x y ne => t.2 _ _ (fun h => ne (Subtype.ext h))⟩
  obtain ⟨T,ht,ho⟩ := tree
  obtain ⟨g,gi⟩ := OMAPort_Sumner.SumnerFC.q31 C ht ho (by omega) A enough atour
  exact ⟨⟨⟨fun x => (g x).val,fun {_ _} e => g.map_adj' e⟩,fun _ _ eq => gi (Subtype.ext eq)⟩,fun w => (g w).property⟩

theorem hallOnHigh (key : L → P × Bool) (t : G.IsTournament) (hc : Fintype.card P+5=n)
    (host : Fintype.card V=2*n-2) (hk : Fintype.card L=5) (hs : semi G (n-5))
    (f : Copy C G) (b : Bool) (mark : Finset P) (root : P) (hr : root∈mark)
    (high : ∀ p∈mark, f.val p∈highSet G n b)
    (cover : ∀ S, Witness C key (root,b) S → ∃ p∈mark, (p,b)∈S.image key) :
    score C G key f=0 := by
  apply (zero_iff_hall _).mpr
  intro S
  by_contra! fail
  obtain ⟨p,hp,hit⟩ := cover S (readFive key f hc host hk t hs (root,b) (mem_filter.mp (high _ hr)).2 S fail)
  exact (readFive key f hc host hk t hs (p,b) (mem_filter.mp (high _ hp)).2 S fail).1.omitted hit
end Sumner.Round53
