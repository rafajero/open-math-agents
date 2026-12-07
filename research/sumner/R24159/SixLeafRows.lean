import SixOrbit
import Mathlib.Data.Fin.Tuple.Sort
open Digraph SimpleGraph Finset SumnerUniversalTournamentConjecture
open private adj_or_rev_orient unique_neighbor from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open Sumner.Round55
namespace Sumner.Round59
private theorem sortEnum {L : Type} (k : L → ℕ) (e : Fin 6 ≃ L) :
    ∃ f : Fin 6 ≃ L,List.ofFn (k ∘ f)=sorted (List.ofFn (k ∘ e)) := by
  let q := Tuple.sort (k ∘ e)
  refine ⟨q.trans e,?_⟩
  apply List.Perm.eq_of_pairwise' (r:=(·≤·))
  · exact (Tuple.monotone_sort (k ∘ e)).sortedLE_ofFn.pairwise
  · exact List.pairwise_insertionSort _ _
  · exact (q.ofFn_comp_perm (k ∘ e)).trans (List.perm_insertionSort (·≤·) _).symm

theorem leafRows {L : Type} (e : Fin 6 ≃ L) (k : L → ℕ) {m : ℕ} {bk : Book}
    (cert : covers6 bk m=true) (cap : ∀ l,k l<2*m)
    (parents : ∀ i∈tips m bk.arcs,∃ l,k l/2=i) :
    ∃ p : Move, p.valid m bk.arcs bk.arcs=true ∧ ∃ v, bk.rows.find v=some v ∧
      ∃ f : Fin 6 ≃ L, List.ofFn (fun j => p.key (k (f j)))=unpack6 v := by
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
end Sumner.Round59
