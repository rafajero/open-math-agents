import TreeRows
open Digraph SimpleGraph SumnerUniversalTournamentConjecture
open private adj_or_rev_orient unique_neighbor no_adjacent_leaves from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round55
def rowGraph (m : ℕ) (E : Edges) (raw : ℕ) : Digraph (Fin m ⊕ Fin 5) where
  Adj
    | .inl x,.inl y => (x.val,y.val)∈E
    | .inl x,.inr l => (unpackKeys raw)[l.val]?.getD 0=2*x.val+1
    | .inr l,.inl x => (unpackKeys raw)[l.val]?.getD 0=2*x.val
    | .inr _,.inr _ => False

variable {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W} [DecidableRel T.Adj]
def leafTag {D : Digraph W} [DecidableRel D.Adj] {m E}
    (s : Label (coreGraph T D) m E) (parent : Leaf T → Interior T) (l : Leaf T) :=
  2*s.num (parent l)+(decide (D.Adj (parent l).val l.val)).toNat

theorem realize {D : Digraph W} [DecidableRel D.Adj] (ht : T.IsTree) (ho : D.IsOrientation T)
    {m E raw} (s : Label (coreGraph T D) m E) (parent : Leaf T → Interior T)
    (adj : ∀ l,T.Adj l.val (parent l).val) (e : Fin 5 ≃ Leaf T)
    (eq : List.ofFn (fun i => leafTag s parent (e i))=unpackKeys raw)
    (alive : Nonempty (Interior T)) :
    ∃ f : W ≃ (Fin m ⊕ Fin 5), ∀ x y,D.Adj x y ↔ (rowGraph m E raw).Adj (f x) (f y) := by
  classical
  let core (x : Interior T) : Fin m := ⟨s.num x,s.lt x⟩
  let f (x : W) : Fin m ⊕ Fin 5 := if hx : T.degree x=1 then .inr (e.symm ⟨x,hx⟩) else .inl (core ⟨x,hx⟩)
  have fc (x : Interior T) : f x.val=.inl (core x) := by simp [f,x.property]
  have fl (l : Leaf T) : f l.val=.inr (e.symm l) := by simp [f,l.property]
  have fi : Function.Injective f := by
    intro x y h
    by_cases hx : T.degree x=1 <;> by_cases hy : T.degree y=1 <;> simp [f,hx,hy] at h
    · exact h
    · exact congrArg Subtype.val (s.inj (congrArg Fin.val h))
  have fs : Function.Surjective f := by
    rintro (i|l)
    · obtain ⟨x,hx⟩ := s.onto i.val i.isLt
      exact ⟨x.val,(fc x).trans (congrArg Sum.inl (Fin.ext hx))⟩
    · exact ⟨(e l).val,by simp [fl]⟩
  have tag (l : Leaf T) : (unpackKeys raw)[(e.symm l).val]?.getD 0=leafTag s parent l := by
    rw [←eq]
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using (e.symm l).isLt)]
    simp only [Option.getD_some,List.getElem_ofFn,Fin.eta,Equiv.apply_symm_apply]
  have inEdge (p : Interior T) (l : Leaf T) :
      D.Adj p.val l.val ↔ leafTag s parent l=2*s.num p+1 := by
    have a := adj l
    have same (h : T.Adj p.val l.val) : parent l=p := Subtype.ext (unique_neighbor T l.property a h.symm)
    by_cases dir : D.Adj (parent l).val l.val <;> simp [leafTag,dir]
    · exact ⟨fun h => congrArg s.num (same (ho.1 _ _ h)),fun h => s.inj h ▸ dir⟩
    · exact ⟨fun h => (dir ((same (ho.1 _ _ h)).symm ▸ h)).elim,fun h => by omega⟩
  have outEdge (l : Leaf T) (p : Interior T) :
      D.Adj l.val p.val ↔ leafTag s parent l=2*s.num p := by
    have a := adj l
    have same (h : T.Adj l.val p.val) : parent l=p := Subtype.ext (unique_neighbor T l.property a h)
    by_cases dir : D.Adj (parent l).val l.val <;> simp [leafTag,dir]
    · exact ⟨fun h => (((ho.2 _ _ a).mp ((same (ho.1 _ _ h)).symm ▸ h)) dir).elim,fun h => by omega⟩
    · have rev := (ho.2 _ _ a).mpr dir
      exact ⟨fun h => congrArg s.num (same (ho.1 _ _ h)),fun h => s.inj h ▸ rev⟩
  refine ⟨Equiv.ofBijective f ⟨fi,fs⟩,?_⟩
  intro x y
  change D.Adj x y ↔ (rowGraph m E raw).Adj (f x) (f y)
  by_cases hx : T.degree x=1 <;> by_cases hy : T.degree y=1
  · have no : ¬D.Adj x y := fun a => no_adjacent_leaves T ht alive (a:=⟨x,hx⟩) (b:=⟨y,hy⟩) (ho.1 _ _ a)
    simp [f,hx,hy,rowGraph,no]
  · simpa only [f,hx,hy,↓reduceDIte,rowGraph,core,tag] using outEdge ⟨x,hx⟩ ⟨y,hy⟩
  · simpa only [f,hx,hy,↓reduceDIte,rowGraph,core,tag] using inEdge ⟨x,hx⟩ ⟨y,hy⟩
  · exact (by simpa [f,hx,hy,core,rowGraph,coreGraph] using s.edges (⟨x,hx⟩ : Interior T) ⟨y,hy⟩)
end Sumner.Round55
