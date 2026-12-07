import Polar20
import Certificate
open Digraph Finset SumnerUniversalTournamentConjecture Sumner.Repeated Sumner.Eight.Helpers Sumner.Round49 Sumner.Round55 Sumner.Round56
open private degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round58
def cap (high out : Bool) := if high=out then 14 else 4
def center {V : Type} (x y : V) (high : Bool) := if high then y else x
def link {V : Type} (G : Digraph V) (out : Bool) (v u : V) := if out then G.Adj v u else G.Adj u v
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {x y : V}
theorem pool (sz : Fintype.card V=20) (t : G.IsTournament) (dx : degreeS G true x=5)
    (dy : degreeS G true y=14) (edge : G.Adj x y) (high out : Bool) :
    ∃ N : Finset V, cap high out≤N.card ∧ ∀ u∈N, u≠x ∧ u≠y ∧ link G out (center x y high) u := by
  classical
  have ne : x≠y := by intro eq; exact t.1 _ (eq ▸ edge)
  have back : ¬G.Adj y x := (t.2 x y ne).mp edge
  have total (v : V) := degree_sum_finset t univ v (mem_univ _)
  simp only [card_univ,sz] at total
  have ax := total x; have ay := total y
  change degreeS G true x+degreeS G false x=19 at ax
  change degreeS G true y+degreeS G false y=19 at ay
  cases high <;> cases out
  · refine ⟨univ.filter (fun u => G.Adj u x),?_,?_⟩
    · change 14≤degreeS G false x; omega
    · intro u hu; have e := (mem_filter.mp hu).2
      exact ⟨fun h => t.1 _ (h ▸ e),fun h => back (h ▸ e),e⟩
  · let S := univ.filter (G.Adj x)
    refine ⟨S.erase y,?_,?_⟩
    · rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,edge⟩)]
      change 4≤degreeS G true x-1; omega
    · intro u hu; obtain ⟨ny,mem⟩ := mem_erase.mp hu
      have e := (mem_filter.mp mem).2
      exact ⟨fun h => t.1 _ (h ▸ e),ny,e⟩
  · let S := univ.filter (fun u => G.Adj u y)
    refine ⟨S.erase x,?_,?_⟩
    · rw [card_erase_of_mem (show x∈S from mem_filter.mpr ⟨mem_univ _,edge⟩)]
      change 4≤degreeS G false y-1; omega
    · intro u hu; obtain ⟨nx,mem⟩ := mem_erase.mp hu
      have e := (mem_filter.mp mem).2
      exact ⟨nx,fun h => t.1 _ (h ▸ e),e⟩
  · refine ⟨univ.filter (G.Adj y),?_,?_⟩
    · change 14≤degreeS G true y; omega
    · intro u hu; have e := (mem_filter.mp hu).2
      exact ⟨fun h => back (h ▸ e),fun h => t.1 _ (h ▸ e),e⟩

def rootGraph : Digraph Bool := ⟨fun i j => i=false ∧ j=true⟩
instance : DecidableRel rootGraph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
def attach {U W : Type} (D : Digraph U) (F : Digraph W) (r : U) (out : Bool) : Digraph (U ⊕ W) where
  Adj
    | .inl a,.inl b => D.Adj a b
    | .inr a,.inr b => F.Adj a b
    | .inl a,.inr _ => a=r ∧ out=true
    | .inr _,.inl a => a=r ∧ out=false
instance {U W} [DecidableEq U] (D : Digraph U) [DecidableRel D.Adj] (F : Digraph W)
    [DecidableRel F.Adj] (r : U) (out : Bool) : DecidableRel (attach D F r out).Adj := by
  rintro (a|a) (b|b) <;> first | exact (inferInstanceAs (Decidable (D.Adj _ _))) | exact (inferInstanceAs (Decidable (F.Adj _ _))) | exact (inferInstanceAs (Decidable (_ ∧ _)))

structure Placed {U : Type} (D : Digraph U) (G : Digraph V) (x y : V) (low high : U) (n : Nat) where
  f : D →g G
  inj : Function.Injective f
  low_eq : f low=x
  high_eq : f high=y
  used : Finset V
  count : used.card≤n
  covers : ∀ i,f i=x ∨ f i=y ∨ f i∈used

def base (edge : G.Adj x y) (ne : x≠y) : Placed rootGraph G x y false true 0 where
  f := ⟨center x y,by rintro i j ⟨rfl,rfl⟩; exact edge⟩
  inj := by rintro (_|_) (_|_) eq <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim
  low_eq := rfl
  high_eq := rfl
  used := ∅
  count := by simp
  covers := by rintro (_|_) <;> simp [center]

theorem extend {U : Type} {D : Digraph U} {l r : U} {n k bits h : Nat}
    (p : Placed D G x y l r n) (sz : Fintype.card V=20) (t : G.IsTournament)
    (dx : degreeS G true x=5) (dy : degreeS G true y=14) (e : G.Adj x y)
    (b out : Bool) (bd : Bound (graph k bits) h) (room : n+h≤cap b out) :
    Nonempty (Placed (attach D (graph k bits) (center l r b) out) G x y (.inl l) (.inl r) (n+k)) := by
  classical
  obtain ⟨N,large,mem⟩ := pool sz t dx dy e b out
  obtain ⟨g,gi,whereG⟩ := inside bd G t (N\p.used) (by have := le_card_sdiff p.used N; have := p.count; omega)
  have separated (i : U) (j : Fin k) : p.f i≠g j := by
    obtain ⟨hn,hu⟩ := mem_sdiff.mp (whereG j)
    obtain ⟨nx,ny,_⟩ := mem _ hn
    intro eq; rcases p.covers i with q|q|q
    · exact nx (eq.symm.trans q)
    · exact ny (eq.symm.trans q)
    · exact hu (eq ▸ q)
  have root : p.f (center l r b)=center x y b := by cases b <;> first | exact p.low_eq | exact p.high_eq
  have linked (j : Fin k) := (mem _ (mem_sdiff.mp (whereG j)).1).2.2
  let f : attach D (graph k bits) (center l r b) out →g G := ⟨Sum.elim p.f g,by
    rintro (i|i) (j|j) a
    · exact p.f.map_adj' a
    · obtain ⟨rfl,q⟩ := a
      simpa [root,link,q] using linked j
    · obtain ⟨rfl,q⟩ := a
      simpa [root,link,q] using linked i
    · exact g.map_adj' a⟩
  refine ⟨⟨f,?_,p.low_eq,p.high_eq,p.used ∪ univ.image g,?_,?_⟩⟩
  · rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (p.inj eq)
    · exact (separated i j eq).elim
    · exact (separated j i eq.symm).elim
    · exact congrArg Sum.inr (gi eq)
  · have := card_union_le p.used (univ.image g)
    have szG : (univ.image g).card=k := by rw [card_image_of_injective _ gi,card_univ,Fintype.card_fin]
    have := p.count; omega
  · rintro (i|j)
    · rcases p.covers i with q|q|q
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · exact Or.inr (Or.inr (mem_union_left _ q))
    · exact Or.inr (Or.inr (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))
end Sumner.Round58
