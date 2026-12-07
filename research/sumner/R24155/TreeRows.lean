import ReadMove
import Mathlib.Data.Fin.Tuple.Sort
open Digraph SimpleGraph Finset SumnerUniversalTournamentConjecture
open private adj_or_rev_orient unique_neighbor from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round55
abbrev Interior {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj] := {x : W // T.degree x≠1}
abbrev Leaf {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj] := {x : W // T.degree x=1}
def coreGraph {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj] (D : Digraph W) :
    Digraph (Interior T) := ⟨fun x y => D.Adj x.val y.val⟩
variable {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W} [DecidableRel T.Adj]
theorem orientRev {D : Digraph W} (ho : D.IsOrientation T) (b : Bool) : (reverseIf b D).IsOrientation T := by
  cases b
  · exact ho
  · exact ⟨fun _ _ e => (ho.1 _ _ e).symm,fun _ _ e => ho.2 _ _ e.symm⟩

private theorem relTip {E : Edges} {i : ℕ} (one : (E.filter fun e => e.1==i || e.2==i).length=1)
    {a b : ℕ} (e : (i,a)∈E ∨ (a,i)∈E) (f : (i,b)∈E ∨ (b,i)∈E) : a=b := by
  let F := E.filter fun e => e.1==i || e.2==i
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp one
  have uniq {p : ℕ × ℕ} (mp : p∈E) (ep : p.1=i ∨ p.2=i) : p=z := by
    have h : p∈F := List.mem_filter.mpr ⟨mp,by simpa using ep⟩
    simpa [F,hz] using h
  rcases e with e|e <;> rcases f with f|f
  · exact congrArg Prod.snd ((uniq e (Or.inl rfl)).trans (uniq f (Or.inl rfl)).symm)
  · have eq := (uniq e (Or.inl rfl)).trans (uniq f (Or.inr rfl)).symm
    exact (congrArg Prod.snd eq).trans (congrArg Prod.fst eq)
  · have eq := (uniq e (Or.inr rfl)).trans (uniq f (Or.inl rfl)).symm
    exact (congrArg Prod.fst eq).trans (congrArg Prod.snd eq)
  · exact congrArg Prod.fst ((uniq e (Or.inr rfl)).trans (uniq f (Or.inr rfl)).symm)

theorem tipParent [Nontrivial W] {D : Digraph W} (tree : T.IsTree) (ho : D.IsOrientation T)
    (parent : Leaf T → Interior T) (adj : ∀ l,T.Adj l.val (parent l).val)
    {m E} (s : Label (coreGraph T D) m E) {i} (hi : i∈tips m E) :
    ∃ l,s.num (parent l)=i := by
  classical
  obtain ⟨cap,one⟩ := List.mem_filter.mp hi
  obtain ⟨v,ev⟩ := s.onto i (List.mem_range.mp cap)
  have one' : (E.filter fun e => e.1==i || e.2==i).length=1 := by simpa using one
  by_contra! missing
  have intern {w} (a : T.Adj v.val w) : T.degree w≠1 := by
    intro leaf
    let l : Leaf T := ⟨w,leaf⟩
    have eq : parent l=v := Subtype.ext (unique_neighbor T leaf (adj l) a.symm)
    exact missing l (eq ▸ ev)
  have hit {w} (a : T.Adj v.val w) : let z : Interior T := ⟨w,intern a⟩
      (i,s.num z)∈E ∨ (s.num z,i)∈E := by
    let z : Interior T := ⟨w,intern a⟩
    rcases adj_or_rev_orient ho a with h|h
    · exact Or.inl (ev ▸ (s.edges v z).mp h)
    · exact Or.inr (ev ▸ (s.edges z v).mp h)
  obtain ⟨z,hz⟩ := tree.connected.preconnected.exists_adj_of_nontrivial v.val
  apply v.property
  apply degree_eq_one_iff_existsUnique_adj.mpr
  exact ⟨z,hz,fun w hw => congrArg Subtype.val (s.inj (relTip one' (hit hw) (hit hz)))⟩

private theorem sortEnum {L : Type} (k : L → ℕ) (e : Fin 5 ≃ L) :
    ∃ f : Fin 5 ≃ L,List.ofFn (k ∘ f)=sorted (List.ofFn (k ∘ e)) := by
  let q := Tuple.sort (k ∘ e)
  refine ⟨q.trans e,?_⟩
  apply List.Perm.eq_of_pairwise' (r:=(·≤·))
  · exact (Tuple.monotone_sort (k ∘ e)).sortedLE_ofFn.pairwise
  · exact List.pairwise_insertionSort _ _
  · exact (q.ofFn_comp_perm (k ∘ e)).trans (List.perm_insertionSort (·≤·) _).symm

theorem leafRows {L : Type} (e : Fin 5 ≃ L) (k : L → ℕ) {m : ℕ} {bk : Book}
    (cert : bk.covers m=true) (cap : ∀ l,k l<2*m)
    (parents : ∀ i∈tips m bk.arcs,∃ l,k l/2=i) :
    ∃ p : Move, p.valid m bk.arcs bk.arcs=true ∧ ∃ v, bk.rows.find v=some v ∧
      ∃ f : Fin 5 ≃ L, List.ofFn (fun j => p.key (k (f j)))=unpackKeys v := by
  classical
  obtain ⟨g,hg⟩ := sortEnum k e
  let keys := List.ofFn (k ∘ g)
  have ord : keys.Pairwise (·≤·) := by change (List.ofFn (k ∘ g)).Pairwise _; rw [hg];exact List.pairwise_insertionSort _ _
  have filled' : filled (tips m bk.arcs) keys=true := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨l,h⟩ := parents i hi
    obtain ⟨j,rfl⟩ := g.surjective l
    exact List.any_eq_true.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,by simpa using h⟩
  obtain ⟨p,hp,v,mv,eq⟩ := readRows cert keys (by simp [keys]) ord (by
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact cap _) filled'
  obtain ⟨f,ef⟩ := sortEnum (p.key ∘ k) g
  refine ⟨p,hp,v,mv,f,?_⟩
  rw [eq]
  simpa [keys,List.map_ofFn,Function.comp_def] using ef
end Sumner.Round55
