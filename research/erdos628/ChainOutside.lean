import ExactParts
import TightPalette
namespace E628.Tight77
open Finset E628.Global E628.Block E628.Partners E628.Cross E628.Sync
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C Q T U : Finset V} {g : V → ℕ} {x y r h : V}
variable {J I : Finset (Finset V)}
open E628.Plateau E628.Mixed
theorem outerCover (w : Witness G W Q B g) (m : r ∈ B)
    (s : ∀ T ∈ J, T ⊆ W) (l : ∀ T ∈ J, G.IsClique (T : Set V))
    (eq : ∀ T ∈ J, (T \ Q).card = (B \ common G W T).card)
    (i : I ⊆ J) (sp : ∀ T ∈ J, r ∈ common G W T ↔ T ∈ I) :
    ∃ Y ⊆ (J.biUnion id) \ (I.biUnion id), Stable G (insert r Y) ∧
      ∀ T ∈ J \ I, ∃! x, x ∈ T ∧ x ∈ Y := by
  refine ⟨Tight77.part J Q g r,?_,partStable G w s m,?_⟩
  · intro z a
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr (inPart.mp a).1,?_⟩
    intro h
    obtain ⟨T,t,x⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (partZero G w (s T (i t)) m ((sp T (i t)).mpr t)) x a
  intro T t
  obtain ⟨j,n⟩ := mem_sdiff.mp t
  exact partOne G w j (s T j) (l T j) (eq T j) m (fun a => n ((sp T j).mp a))

theorem forcePair (rank : rk G W = 8)
    (cap : ∀ R ⊆ W, G.IsClique (R : Set V) → R.card ≤ 4)
    (q : Target G W 3 Q) (hc : h ∈ common G W Q)
    (s : T ⊆ W) (l : G.IsClique (T : Set V)) (a : r ∉ common G W T)
    (lock : ∀ B ∈ pins G W Q h, r ∈ B ∧ (T \ Q).card = (B \ common G W T).card)
    (only : ∀ y ∈ T \ Q, ¬ G.Adj r y → y = x) (p : Paint G W Q g) : g r = g x := by
  obtain ⟨B,w,b,f⟩ := repin G rank cap q hc p.1 p.2
  obtain ⟨m,e⟩ := lock B (mem_filter.mpr ⟨f,b⟩)
  obtain ⟨y,⟨u,c⟩,_⟩ := partner G w s l e (mem_sdiff.mpr ⟨m,a⟩)
  have z := only y u (pairMiss G w m (mem_sdiff.mpr ⟨s (mem_sdiff.mp u).1,(mem_sdiff.mp u).2⟩) c.symm)
  exact z ▸ c.symm

omit [Fintype V] in
theorem chainOutside (p : Paint G W Q g) (xd : x ∈ W \ Q) (rd : r ∈ W \ Q)
    (ne : x ≠ r) (same : ∀ v, Paint G W Q v → v r = v x)
    (hh : h ∈ W \ Q) (diff : g r ≠ g h) (silent : ∀ y ∈ U, ¬ G.Adj r y ∨ G.Adj h y) :
    ∃ y ∈ (W \ Q) \ U, G.Adj r y ∧ g y = g h := by
  have path := together G p rd xd same (mem_image_of_mem g hh) diff
  rcases Relation.ReflTransGen.cases_head path with e|⟨y,d,_⟩
  · exact (ne e.symm).elim
  have edge := d.2.2.2.2
  have col := d.2.2.2.1.resolve_left (Ne.symm (p.1 r rd y d.2.1 edge))
  exact ⟨y,mem_sdiff.mpr ⟨d.2.1,fun u => (silent y u).elim (fun z => z edge)
    (fun a => p.1 h hh y d.2.1 a col.symm)⟩,edge,col⟩

#print axioms outerCover
#print axioms forcePair
#print axioms chainOutside
end E628.Tight77
