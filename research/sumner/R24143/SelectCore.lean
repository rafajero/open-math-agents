import CopyHall
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open Sumner.Seven.Repair
open private exists_outDeg_ge_n_sub_one exists_inDeg_ge_n_sub_one embeds_rooted_of_minDeg_ge
  from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Repeated
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V]
abbrev Copy (C : Digraph P) (G : Digraph V) := {f : C →g G // Function.Injective f}
abbrev score (C : Digraph P) (G : Digraph V) [DecidableRel G.Adj] (key : L → P × Bool)
    (f : Copy C G) := deficit (choices G key (fun p => f.val p))

variable {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

private theorem highExists (hn : 2≤n) (host : Fintype.card V=2*n-2) (t : G.IsTournament) (b : Bool) :
    ∃ v, n-1≤(univ.filter ((signed G b).Adj v)).card := by
  cases b
  · exact exists_inDeg_ge_n_sub_one hn G host t
  · exact exists_outDeg_ge_n_sub_one hn G host t

/-- Initial copy of any nonempty oriented core, with a prescribed root image.
Here k is the number of deleted leaves. -/
theorem rootedCore (tree : IsOrientedTree C) {k : ℕ} (order : Fintype.card P+k=n)
    (hk : 5≤k) (t : G.IsTournament) (hs : semi G (n-5)) (r : P) (v : V) :
    ∃ f : Copy C G, f.val r=v := by
  have mp : 0<Fintype.card P := Fintype.card_pos_iff.mpr ⟨r⟩
  obtain ⟨g,gi,gr⟩ := embeds_rooted_of_minDeg_ge _ mp C rfl tree r G t.1 (n-5)
    (by omega) hs v
  exact ⟨⟨g,gi⟩,gr⟩

omit [DecidableRel C.Adj] in
private theorem markCore (tree : IsOrientedTree C) {k : ℕ} (order : Fintype.card P+k=n)
    (hk : 6≤k) (t : G.IsTournament) (hs : semi G (n-5)) (r : P) (v : V)
    (i j z : P) (ij : i≠j) (iz : i≠z) (jz : j≠z) :
    ∃ f : Copy C G, f.val r=v ∧ ¬Bad G.Adj (f.val i) (f.val j) (f.val z) := by
  classical
  obtain ⟨T,ht,ho⟩ := tree
  have supply : semi G (Fintype.card P+1) := fun w => ⟨(by omega : Fintype.card P+1≤n-5).trans (hs w).1,
    (by omega : Fintype.card P+1≤n-5).trans (hs w).2⟩
  have asym (x y) (h : G.Adj x y) : ¬G.Adj y x := by
    by_cases xy : x=y
    · subst y; exact t.1 _
    · exact (t.2 _ _ xy).mp h
  obtain ⟨g,gi,root,safe⟩ := growSafe ht ho supply asym i j z ij iz jz r {r} (by simp)
    (by intro x hx; obtain rfl := mem_singleton.mp hx; exact ⟨.nil,by simp⟩)
    (fun _ => v) (by intro x hx y hy _; exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
    (by intro hr hj _; exact False.elim (ij ((mem_singleton.mp hr).trans (mem_singleton.mp hj).symm)))
    (by intro x hx y hy e; have eq := (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
        exact False.elim ((ho.1 _ _ e).ne eq))
  exact ⟨⟨g,gi⟩,root r (by simp),safe⟩

/-- A global minimum has deficit zero for nine or more leaves with repeated
parents. Both endpoints of the comparison are genuine embeddings of the core. -/
theorem minimum_zero (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : 9≤Fintype.card L) (t : G.IsTournament) (hs : semi G (n-5))
    (rep : ¬Function.Injective (fun l => (key l).1))
    (f : Copy C G) (minimal : ∀ g, score C G key f≤score C G key g) : score C G key f=0 := by
  classical
  by_contra nonzero
  have read (p : P × Bool) (g : Copy C G)
      (high : n-1≤(univ.filter ((signed G p.2).Adj (g.val p.1))).card) :
      ∃ S, Obstruction key p S ∧ (Fintype.card L-S.card=2 →
        ∀ b i j z, i≠j → i≠z → j≠z → (i,b)∈S.image key → (j,b)∈S.image key → (z,b)∈S.image key →
        Bad G.Adj (g.val i) (g.val j) (g.val z)) := by
    have pos := minimal g
    have lack : ¬∀ S : Finset L, S.card ≤ (S.biUnion (choices G key (fun p => g.val p))).card := by
      intro hall
      have ze : score C G key g=0 := (zero_iff_hall _).mpr hall
      omega
    push Not at lack
    obtain ⟨S,bad⟩ := lack
    exact ⟨S,readObstruction G key _ g.property order host (by omega) t hs p high S bad⟩
  apply forceRepeated key hk rep
  · intro p _
    obtain ⟨v,vh⟩ := highExists (by omega) host t p.2
    obtain ⟨g,atRoot⟩ := rootedCore tree order (by omega) t hs p.1 v
    obtain ⟨S,o,_⟩ := read p g (atRoot ▸ vh)
    exact ⟨S,o⟩
  · intro p _ b i j z ij iz jz
    obtain ⟨v,vh⟩ := highExists (by omega) host t p.2
    obtain ⟨g,atRoot,safe⟩ := markCore tree order (by omega) t hs p.1 v i j z ij iz jz
    obtain ⟨S,o,tri⟩ := read p g (atRoot ▸ vh)
    exact ⟨S,o,fun dd h => safe (tri dd b i j z ij iz jz h.1 h.2.1 h.2.2)⟩

theorem selectCore (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : 9≤Fintype.card L) (t : G.IsTournament) (hs : semi G (n-5))
    (rep : ¬Function.Injective (fun l => (key l).1)) :
    ∃ f : Copy C G, score C G key f=0 := by
  classical
  obtain ⟨l⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card L by omega)
  obtain ⟨v,_⟩ := highExists (by omega) host t true
  obtain ⟨g,_⟩ := rootedCore tree order (by omega) t hs (key l).1 v
  obtain ⟨f,m⟩ := minimum_exists ⟨g⟩ (score C G key)
  exact ⟨f,minimum_zero tree key order host hk t hs rep f m⟩

theorem improveCore (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : 9≤Fintype.card L) (t : G.IsTournament) (hs : semi G (n-5))
    (rep : ¬Function.Injective (fun l => (key l).1)) (f : Copy C G) (pos : 0<score C G key f) :
    ∃ g : Copy C G, score C G key g < score C G key f := by
  obtain ⟨g,h⟩ := selectCore tree key order host hk t hs rep
  exact ⟨g,h ▸ pos⟩
omit [DecidableRel C.Adj] in
/-- In particular this applies with eight leaves. Remove the protected signed
double first. Three distinct parents of a common sign in its complement suffice. -/
theorem select_double_triple (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : 8≤Fintype.card L) (t : G.IsTournament) (hs : semi G (n-5))
    (bound : ∀ e, (fiber key e).card≤2) (pin : P × Bool) (weight : (fiber key pin).card=2)
    (b : Bool) (i j z : P) (ij : i≠j) (iz : i≠z) (jz : j≠z)
    (marks : ∀ p ∈ ({i,j,z} : Finset P), (p,b) ∈ (univ \ fiber key pin).image key) :
    ∃ f : Copy C G, score C G key f=0 := by
  classical
  obtain ⟨v,vh⟩ := highExists (by omega) host t pin.2
  obtain ⟨f,atRoot,safe⟩ := markCore tree order (by omega) t hs pin.1 v i j z ij iz jz
  refine ⟨f,(zero_iff_hall _).mpr ?_⟩
  intro S
  by_contra! bad
  obtain ⟨o,tri⟩ := readObstruction G key _ f.property order host (by omega) t hs pin (atRoot ▸ vh) S bad
  obtain ⟨d,fix⟩ := two_fixed key hk bound weight o
  exact safe (tri d b i j z ij iz jz (fix ▸ marks i (by simp)) (fix ▸ marks j (by simp))
    (fix ▸ marks z (by simp)))

end Sumner.Repeated
