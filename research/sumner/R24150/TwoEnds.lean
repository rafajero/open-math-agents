import DegreeCount
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open Sumner.Repeated Sumner.Round49 Sumner.Short
open private tour from CopyHall
namespace Sumner.Round50
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Digraph V} [DecidableRel G.Adj] {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj]
theorem growTwoEnds (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (hs : semi G (Fintype.card W)) (cw : Fintype.card W≤8) (i j : W) (ij : i≠j)
    (b : Bool) (ai : ∀ q, T.Adj i q → (signed D b).Adj i q)
    (aj : ∀ q, T.Adj j q → (signed D b).Adj j q)
    (R H : Finset V) (dis : Disjoint R H) (sz : 6≤H.card)
    (supply : ∀ y∈H, 2≤(R.filter (fun x => (signed G b).Adj x y)).card) :
    ∃ F : D →g G, Function.Injective F ∧ F i∈R ∧ F j∈R := by
  classical
  obtain ⟨p,path,len⟩ := ht.connected.exists_path_of_dist i j
  have upper := path.length_lt
  have pos : 0<p.length := by
    by_contra! h
    exact ij (SimpleGraph.Walk.eq_of_length_eq_zero (by omega : p.length=0))
  have first : T.Adj i (p.getVert 1) := by simpa using p.adj_getVert_succ pos
  have two : 2≤p.length := by
    by_contra! h
    have one : 1=p.length := by omega
    have aij : T.Adj i j := by simpa [one] using first
    have a := ai j aij
    have z := aj i aij.symm
    cases b
    · exact (ho.2 _ _ aij).mp z a
    · exact (ho.2 _ _ aij).mp a z
  have lastidx : p.length-1+1=p.length := by omega
  have last : T.Adj (p.getVert (p.length-1)) j := by
    simpa [lastidx] using p.adj_getVert_succ (show p.length-1<p.length by omega)
  let bits (k : ℕ) := decide (D.Adj (p.getVert k) (p.getVert (k+1)))
  obtain ⟨g,mem,inj,edges⟩ := tailSix (fun A _ t bs => Routes.finiteRoute A t bs) t H sz (fun k => bits (k+1))
  let B (v : V) := R.filter (fun x => (signed G b).Adj x v)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(B (g 0)).card by exact Nat.lt_of_lt_of_le (by decide : 0<2) (supply _ (mem 0 (by decide))))
  let u := g (p.length-2)
  have hu : u∈H := mem _ (by omega)
  have sc : 2≤(B u).card := supply u hu
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<((B u).erase x).card by
    by_cases hh : x∈B u
    · rw [card_erase_of_mem hh]; omega
    · rw [erase_eq_of_notMem hh]; omega)
  obtain ⟨yx,hy⟩ := mem_erase.mp hy
  obtain ⟨xr,ex⟩ := mem_filter.mp hx
  obtain ⟨yr,ey⟩ := mem_filter.mp hy
  let f (k : ℕ) := if k=0 then x else if k=p.length then y else g (k-1)
  have neq {z : V} (hz : z∈R) (k : ℕ) (hk : k<6) : z≠g k :=
    fun eq => disjoint_left.mp dis hz (eq ▸ mem k hk)
  have fi (k) (hk : k≤p.length) (l) (hl : l≤p.length) (e : f k=f l) : k=l := by
    dsimp only [f] at e
    split_ifs at e with a b c d <;> first
      | omega
      | exact (yx e).elim
      | exact (yx e.symm).elim
      | exact (neq xr _ (by omega) e).elim
      | exact (neq yr _ (by omega) e).elim
      | exact (neq xr _ (by omega) e.symm).elim
      | exact (neq yr _ (by omega) e.symm).elim
      | have eq := inj (k-1) (by omega) (l-1) (by omega) e; omega
  have fe (k) (hk : k<p.length) : step G (bits k) (f k) (f (k+1)) := by
    by_cases zero : k=0
    · subst k
      have a := ai _ first
      have h1 : 1≠p.length := by omega
      cases b
      · have no : ¬D.Adj i (p.getVert 1) := fun h => (ho.2 _ _ first).mp h a
        simpa [bits,step,f,h1,no] using ex
      · simpa [bits,step,f,h1,show D.Adj i (p.getVert 1) from a] using ex
    by_cases endpt : k+1=p.length
    · have kk : k=p.length-1 := by omega
      have a := aj _ last.symm
      have nk : k≠p.length := by omega
      have prev : k-1=p.length-2 := by omega
      have hbits : bits k= !b := by
        cases b
        · simp [bits,kk,lastidx,show D.Adj (p.getVert (p.length-1)) j from a]
        · have no : ¬D.Adj (p.getVert (p.length-1)) j := fun h => (ho.2 _ _ last).mp h a
          simp [bits,kk,lastidx,no]
      rw [hbits]; cases b <;> simpa [step,f,zero,nk,endpt,prev,u,show p.length≠0 by omega] using ey
    · have eq : k-1+1=k := by omega
      have z := edges (k-1) (by omega)
      simpa [eq,f,zero,show k≠p.length by omega,endpt] using z
  obtain ⟨F,ii,root,finish⟩ := growRoute ht ho hs i j p len f fi fe
  exact ⟨F,ii,by simpa [root,f] using xr,by simpa [finish,f,show p.length≠0 by omega] using yr⟩
end Sumner.Round50
