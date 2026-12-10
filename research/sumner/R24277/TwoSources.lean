import ThreeLeafPin
import TriplePin
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.TwoSources
open Degrees HallCut
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

private theorem pin (P : LeafPlan D L) (s i j : L)
    (cover : ∀ l : L, l=s ∨ l=i ∨ l=j)
    (si : s ≠ i) (sj : s ≠ j) (ij : i ≠ j)
    (hs : P.sink s=true) (hi : P.sink i=false) (hj : P.sink j=false)
    (f : ThreeLeafPin.Copy D L G) (fi : Function.Injective f) (v x y : V)
    (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
    (vf : v ∉ coreImage (fun a => f a)) (xf : x ∉ coreImage (fun a => f a))
    (yf : y ∉ coreImage (fun a => f a))
    (sv : G.Adj (f (P.parent s)) v) (xi : G.Adj x (f (P.parent i)))
    (yj : G.Adj y (f (P.parent j))) : HasPinnedSink D G v := by
  classical
  let put (l : L) := if l=s then v else if l=i then x else y
  have one : put s=v := by simp [put]
  have two : put i=x := by simp [put,si.symm]
  have three : put j=y := by simp [put,sj.symm,ij.symm]
  have inj : Function.Injective put := by
    intro a b same
    rcases cover a with rfl|rfl|rfl <;> rcases cover b with rfl|rfl|rfl <;>
      simp_all
  obtain ⟨F,hF,exactAt⟩ := tracks_core_matching P f fi put inj (by
    intro l
    rcases cover l with rfl|rfl|rfl
    · simpa [slots,label,hs,one,out] using And.intro vf sv
    · simpa [slots,label,hi,two,inc] using And.intro xf xi
    · simpa [slots,label,hj,three,inc] using And.intro yf yj)
  exact ⟨s.val,(sink_of_plan P s hs).1,(sink_of_plan P s hs).2,F,hF,(exactAt s).trans one⟩

/-- In an ordinary copy of the triple pruning, two source leaves without
a transversal have the same unique free predecessor when each has a color. -/
theorem common_missing_color (tour : G.IsTournament) (P : LeafPlan D L) (s i j : L)
    (cover : ∀ l : L, l=s ∨ l=i ∨ l=j)
    (si : s ≠ i) (sj : s ≠ j) (ij : i ≠ j)
    (hs : P.sink s=true) (hi : P.sink i=false) (hj : P.sink j=false)
    (f : ThreeLeafPin.Copy D L G) (fi : Function.Injective f) (v : V)
    (inside : ∀ a, G.Adj (f a) v)
    (incoming : ∀ y, G.Adj y v → ∃ q, G.Adj v q ∧ G.Adj q y)
    (bad : ¬ HasPinnedSink D G v) :
    ∃ q, G.Adj v q ∧ inc G.Adj (coreImage (fun a => f a))ᶜ (f (P.parent i))={q} ∧
      inc G.Adj (coreImage (fun a => f a))ᶜ (f (P.parent j))={q} := by
  classical
  let F := coreImage (fun a => f a)
  have vf : v ∉ F := by
    rintro h
    obtain ⟨a,_,av⟩ := mem_image.mp h
    exact tour.1 v (av ▸ inside a)
  have qfree (q : V) (vq : G.Adj v q) : q ∉ F := by
    intro h
    obtain ⟨a,_,eq⟩ := mem_image.mp h
    have ne : v ≠ q := fun e => tour.1 q (e ▸ vq)
    exact (tour.2 _ _ ne).mp vq (eq ▸ inside a)
  let X := inc G.Adj Fᶜ (f (P.parent i))
  let Y := inc G.Adj Fᶜ (f (P.parent j))
  have agree (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ Y) : x = y := by
    obtain ⟨xf,xi⟩ := mem_filter.mp hx
    obtain ⟨yf,yj⟩ := mem_filter.mp hy
    have nv (a : ↥(Lᶜ)) : ¬G.Adj v (f a) :=
      (tour.2 _ _ (fun (e : f a = v) => tour.1 v (e ▸ inside a))).mp (inside a)
    by_contra ne
    exact bad (pin P s i j cover si sj ij hs hi hj f fi v x y
      (fun e => nv _ (e ▸ xi)) (fun e => nv _ (e ▸ yj)) ne vf (mem_compl.mp xf)
      (mem_compl.mp yf) (inside _) xi yj)
  obtain ⟨q,vq,qi⟩ := incoming _ (inside (P.parent i))
  obtain ⟨r,vr,rj⟩ := incoming _ (inside (P.parent j))
  have qX : q∈X := mem_filter.mpr ⟨mem_compl.mpr (qfree q vq),qi⟩
  have rY : r∈Y := mem_filter.mpr ⟨mem_compl.mpr (qfree r vr),rj⟩
  have eq := agree q qX r rY
  subst r
  exact ⟨q,vq,Subset.antisymm (fun x hx => mem_singleton.mpr (agree x hx q rY))
    (singleton_subset_iff.mpr qX),Subset.antisymm (fun y hy => mem_singleton.mpr (agree q qX y hy).symm)
    (singleton_subset_iff.mpr rY)⟩

#print axioms common_missing_color
end SumnerLowDegree.TwoSources
