import CrossStar
import MajorSeed
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Short
open private adj_or_rev_tourn from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open private tour from CopyHall
namespace Sumner.Round49
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Digraph V} [DecidableRel G.Adj] {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj]
theorem tailFive (t : G.IsTournament) (H : Finset V) (sz : 6≤H.card) (bits : ℕ → Bool) :
    ∃ f : ℕ → V, (∀ k<5, f k∈H) ∧ (∀ k<5, ∀ l<5, f k=f l → k=l) ∧
      ∀ k<4, step G (bits k) (f k) (f (k+1)) := by
  classical
  let take : Fin 6 ↪ V := (Fin.castLEEmb (show 6≤Fintype.card ↥H by simpa using sz)).trans
      ((Fintype.equivFin ↥H).symm.toEmbedding.trans (Function.Embedding.subtype _))
  have inH (i : Fin 6) : take i∈H := ((Fintype.equivFin ↥H).symm (Fin.castLE (by simpa using sz) i)).property
  let A : Digraph (Fin 6) := ⟨fun x y => G.Adj (take x) (take y)⟩
  let _ : DecidableRel A.Adj := fun x y => inferInstanceAs (Decidable (G.Adj _ _))
  have atour : A.IsTournament := ⟨fun x => t.1 _,fun x y h => t.2 _ _ (take.injective.ne h)⟩
  obtain ⟨route,steps⟩ := Sumner.Six.Paths.finiteRoute A atour bits
  let f (k : ℕ) := take (route ⟨k%5,Nat.mod_lt _ (by decide)⟩)
  have finH (k) (_ : k<5) : f k∈H := inH _
  have fi (k) (hk : k<5) (l) (hl : l<5) (e : f k=f l) : k=l := by
    have q := congrArg Fin.val (route.injective (take.injective e))
    simpa [Nat.mod_eq_of_lt,hk,hl] using q
  have fe (k) (hk : k<4) : Sumner.Short.step G (bits k) (f k) (f (k+1)) := by
    have v := steps ⟨k,hk⟩
    have e1 : (⟨k%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)=(⟨k,hk⟩ : Fin 4).castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(k+1)%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)=(⟨k,hk⟩ : Fin 4).succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    cases eq : bits k <;> simpa [Sumner.Short.step,f,e1,e2,A,eq] using v
  exact ⟨f,finH,fi,fe⟩
theorem growRoute (ht : T.IsTree) (ho : D.IsOrientation T) (hs : semi G (Fintype.card W))
    (i j : W) (p : T.Walk i j) (len : p.length=T.dist i j)
    (f : ℕ → V) (fi : ∀ k≤p.length, ∀ l≤p.length, f k=f l → k=l)
    (fe : ∀ k<p.length, step G (decide (D.Adj (p.getVert k) (p.getVert (k+1)))) (f k) (f (k+1))) :
    ∃ F : D →g G, Function.Injective F ∧ F i=f 0 ∧ F j=f p.length := by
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
  exact ⟨F,FI,by simpa [ext i si,g] using ext i si,by simpa [g,len] using ext j sj⟩

theorem growFan (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (hs : semi G (Fintype.card W)) (i j : W) (ij : i≠j) (close : T.dist i j≤5)
    (b : Bool) (aligned : ∀ q, T.Adj i q → (signed D b).Adj i q)
    (x : V) (H : Finset V) (sz : 6≤H.card) (fans : ∀ y∈H, (signed G b).Adj x y) :
    ∃ F : D →g G, Function.Injective F ∧ F i=x ∧ F j∈H := by
  classical
  obtain ⟨p,_,len⟩ := ht.connected.exists_path_of_dist i j
  have pos : 0<p.length := by
    by_contra! h
    have zero : p.length=0 := by omega
    exact ij (SimpleGraph.Walk.eq_of_length_eq_zero zero)
  let bits (k : ℕ) := decide (D.Adj (p.getVert k) (p.getVert (k+1)))
  obtain ⟨q,mem,inj,edges⟩ := tailFive t H sz (fun k => bits (k+1))
  let f : ℕ → V := fun k => match k with | 0 => x | j+1 => q j
  have out (k) (h : k<5) : x≠q k := by
    intro eq
    exact (tour t b).1 _ (eq ▸ fans _ (mem k h))
  have fi (k) (hk : k≤p.length) (l) (hl : l≤p.length) (eq : f k=f l) : k=l := by
    cases k with
    | zero => cases l with
      | zero => rfl
      | succ l => exact (out l (by omega) eq).elim
    | succ k => cases l with
      | zero => exact (out k (by omega) eq.symm).elim
      | succ l => exact congrArg Nat.succ (inj k (by omega) l (by omega) eq)
  have fe (k) (hk : k<p.length) : step G (bits k) (f k) (f (k+1)) := by
    cases k with
    | succ k => exact edges k (by omega)
    | zero =>
      have adj : T.Adj i (p.getVert 1) := by simpa using p.adj_getVert_succ pos
      have a := aligned _ adj
      have e := fans _ (mem 0 (by decide))
      cases b
      · have na : ¬D.Adj i (p.getVert 1) := fun h => (ho.2 _ _ adj).mp h a
        simpa [bits,step,f,na] using e
      · simpa [bits,step,f,show D.Adj i (p.getVert 1) from a] using e
  obtain ⟨F,injF,root,last⟩ := growRoute ht ho hs i j p len f fi fe
  refine ⟨F,injF,root,?_⟩
  rw [last]
  cases z : p.length with
  | zero => omega
  | succ k => exact mem k (by omega)
end Sumner.Round49
