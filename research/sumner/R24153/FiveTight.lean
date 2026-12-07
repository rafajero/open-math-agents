import SixH2
import AfterSix
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49
open private degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open private tour splitCount from CopyHall
open private highExists from SelectCore
namespace Sumner.Round53
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

def TightPair (G : Digraph V) [DecidableRel G.Adj] (m : ℕ) (x y : V) : Prop :=
  Mate G x y ∧ ((degreeS G true x=m ∧ degreeS G false y=m ∧ G.Adj x y) ∨
                (degreeS G false x=m ∧ degreeS G true y=m ∧ G.Adj y x))

theorem tightSym (t : G.IsTournament) {x y : V} {m : ℕ} (h : TightPair G m x y) : TightPair G m y x := by
  refine ⟨mate_symm t h.1,?_⟩
  rcases h.2 with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact Or.inr ⟨b,a,c⟩
  · exact Or.inl ⟨b,a,c⟩

open Classical in
theorem tightOne (t : G.IsTournament) (host : Fintype.card V=2*n-2) (hn : 5≤n) (x : V) :
    (univ.filter (TightPair G (n-5) x)).card≤1 := by
  apply card_le_one.mpr
  intro y hy z hz
  by_contra ne
  obtain ⟨a,ay⟩ := (mem_filter.mp hy).2
  obtain ⟨c,az⟩ := (mem_filter.mp hz).2
  have u := a.2 z c.1.symm (Ne.symm ne)
  have v := c.2 y a.1.symm ne
  have opp := t.2 y z ne
  have deg := degree_sum_finset t univ x (mem_univ _)
  rw [card_univ,host] at deg
  change degreeS G true x + degreeS G false x = _ at deg
  have unequal : ¬(degreeS G true x=n-5 ∧ degreeS G false x=n-5) := by omega
  have oy := t.2 x y a.1
  have oz := t.2 x z c.1
  rcases ay with ⟨d,_,e⟩|⟨d,_,e⟩ <;> rcases az with ⟨h,_,f⟩|⟨h,_,f⟩ <;> tauto
theorem fiveNeighbors (K U : Finset V) (p : V) (hp : p ∈ K)
    (R : V → Prop) [DecidablePred R] (irr : ¬ R p)
    (ext : ∀ z, z ∉ K → R z → z ∈ U) (small : U.card ≤ 1)
    (degree : K.card ≤ (univ.filter R).card) :
    univ.filter R = K.erase p ∪ U := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    have r := (mem_filter.mp hz).2
    by_cases k : z∈K
    · exact mem_union_left _ (mem_erase.mpr ⟨fun e => irr (e ▸ r),k⟩)
    · exact mem_union_right _ (ext z k r)
  · have a := card_union_le (K.erase p) U
    rw [card_erase_of_mem hp] at a
    have nz := card_pos.mpr ⟨p,hp⟩
    omega

theorem fiveTight (K U : Finset V) {x y : V} (ne : x≠y) (hx : x∈K) (hy : y∈K)
    (t : G.IsTournament) (small : U.card≤1) (m : K.card+5=n) (hs : semi G (n-5))
    (a : ∀ z, z∉K → G.Adj x z → z∈U) (b : ∀ z, z∉K → G.Adj z y → z∈U) :
    TightPair G (n-5) x y := by
  classical
  have dx := (hs x).1
  have dy := (hs y).2
  have ex := fiveNeighbors K U x hx (G.Adj x) (t.1 x) a small (by omega)
  have ey := fiveNeighbors K U y hy (fun z => G.Adj z y) (t.1 y) b small (by omega)
  have bounds (p : V) (hp : p∈K) : ((K.erase p) ∪ U).card ≤ n-5 := by
    have pos := card_pos.mpr ⟨p,hp⟩
    have h := card_union_le (K.erase p) U
    rw [card_erase_of_mem hp] at h
    omega
  have hi := bounds x hx
  have hj := bounds y hy
  rw [←ex] at hi
  rw [←ey] at hj
  have hxy : y ∈ univ.filter (G.Adj x) := ex ▸ mem_union_left _ (mem_erase.mpr ⟨ne.symm,hy⟩)
  refine ⟨⟨ne,fun z zx zy => ?_⟩,Or.inl ⟨le_antisymm hi dx,le_antisymm hj dy,(mem_filter.mp hxy).2⟩⟩
  have X := Finset.ext_iff.mp ex z
  have Y := Finset.ext_iff.mp ey z
  simp [zx,zy] at X Y
  exact X.trans Y.symm

open Classical in
theorem rootedFiveTight (tree : IsOrientedTree C) (order : Fintype.card P+5=n)
    (host : Fintype.card V=2*n-2) (t : G.IsTournament) (hs : semi G (n-5)) (r i j : P) (ij : i≠j) (v : V) :
    ∃ f : Copy C G, f.val r=v ∧ ¬ TightPair G (n-5) (f.val i) (f.val j) := by
  classical
  let link (x y : P) := (x=i ∧ y=j) ∨ (x=j ∧ y=i)
  obtain ⟨f,fi,root,safe⟩ := Sumner.Eight.rootedAvoidBudget 1 _ (Fintype.card_pos_iff.mpr ⟨r⟩)
    C rfl tree r G t.1 (n-5) (by omega) hs v link
    (by intro x h; rcases h with ⟨a,b⟩|⟨a,b⟩ <;> grind)
    (by intro x y; dsimp [link]; tauto)
    (by intro x y z a b; rcases a with ⟨_,_⟩|⟨_,_⟩ <;> rcases b with ⟨_,_⟩|⟨_,_⟩ <;> grind)
    (fun x => univ.filter (TightPair G (n-5) x)) (fun x => tightOne t host (by omega) x)
    (by intro x y h; exact mem_filter.mpr ⟨mem_univ _,tightSym t (mem_filter.mp h).2⟩)
  exact ⟨⟨f,fi⟩,root,fun h => safe j i (Or.inr ⟨rfl,rfl⟩) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end Sumner.Round53
