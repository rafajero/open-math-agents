import Endpoints
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Short
namespace Sumner.Round54
/-- The first m vertices form the spine. The three pendant edges at the start
point out, and the two at the end point in. -/
def broom (m : ℕ) (b : ℕ → Bool) : Digraph (Fin m ⊕ (Fin 3 ⊕ Fin 2)) where
  Adj
    | .inl i,.inl j => (i.val+1=j.val ∧ b i.val=true) ∨ (j.val+1=i.val ∧ b j.val=false)
    | .inl i,.inr (.inl _) => i.val=0
    | .inr (.inr _),.inl i => i.val+1=m
    | _,_ => False

variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
private noncomputable def take (F : Finset V) {k : ℕ} (h : k≤F.card) : Fin k ↪ ↥F :=
  (Fin.castLEEmb (show k≤Fintype.card ↥F by simpa using h)).trans (Fintype.equivFin ↥F).symm.toEmbedding

theorem embeds_double_broom (m : ℕ) (lo : 5≤m) (hi : m≤6)
    (host : Fintype.card V=2*(m+5)-2) (t : G.IsTournament) (hs : semi G m) (b : ℕ → Bool) :
    Embeds (broom m b) G := by
  classical
  obtain ⟨x,g,ne,inj,start,edges,ha,hb⟩ := endpointHall t m lo hi host hs b
  let K := coreSet x g m
  let A := (univ\K).filter (G.Adj x)
  let B := (univ\K).filter (fun z => G.Adj z (g (m-2)))
  let q := take B hb
  let Q := univ.image (fun i : Fin 2 => (q i).val)
  have count : Q.card≤2 := by simpa [Q] using (card_image_le (s:=(univ : Finset (Fin 2))) (f:=fun i => (q i).val))
  have room := le_card_sdiff Q A
  change 5≤A.card at ha
  let p := take (A\Q) (show 3≤(A\Q).card by omega)
  let f (i : ℕ) := if i=0 then x else g (i-1)
  have inK (i : Fin m) : f i.val∈K := by
    by_cases h : i.val=0
    · simp [f,h,K,coreSet]
    · simp only [f,h,if_false]; exact mem_insert_of_mem (mem_image_of_mem g (mem_range.mpr (by have := i.isLt; omega)))
  have pi (i : Fin 3) : (p i).val∈A := (mem_sdiff.mp (p i).property).1
  have qi (i : Fin 2) : (q i).val∈B := (q i).property
  have pout (i : Fin 3) := (mem_sdiff.mp (mem_filter.mp (pi i)).1).2
  have qout (i : Fin 2) := (mem_sdiff.mp (mem_filter.mp (qi i)).1).2
  have pq (i : Fin 3) (j : Fin 2) : (p i).val≠(q j).val := by
    intro eq
    exact (mem_sdiff.mp (p i).property).2 (eq ▸ mem_image_of_mem _ (mem_univ j))
  have path (i : ℕ) (h : i+1<m) : step G (b i) (f i) (f (i+1)) := by
    cases i with
    | zero => simpa [f] using start
    | succ j => simpa [f] using edges j (by omega)
  let F : Fin m ⊕ (Fin 3 ⊕ Fin 2) → V := Sum.elim (fun i => f i.val) (Sum.elim (fun i => (p i).val) (fun i => (q i).val))
  refine ⟨⟨F,?_⟩,?_⟩
  · rintro (i|i) (j|j) e
    · rcases e with ⟨d,h⟩|⟨d,h⟩
      · simpa [F,step,h,d] using path i.val (d ▸ j.isLt)
      · simpa [F,step,h,d] using path j.val (d ▸ i.isLt)
    · rcases j with j|j
      · change i.val=0 at e
        simpa [F,f,e] using (mem_filter.mp (pi j)).2
      · contradiction
    · rcases i with i|i
      · contradiction
      · change j.val+1=m at e
        simpa [F,f,show j.val≠0 by omega,show j.val-1=m-2 by omega] using (mem_filter.mp (qi i)).2
    · rcases i with i|i <;> rcases j with j|j <;> contradiction
  · rintro (i|i) (j|j) eq
    · change f i.val=f j.val at eq
      apply congrArg Sum.inl
      apply Fin.ext
      have bi := i.isLt
      have bj := j.isLt
      by_cases a : i.val=0 <;> by_cases c : j.val=0 <;> simp [f,a,c] at eq
      · omega
      · exact (ne _ (by omega) eq).elim
      · exact (ne _ (by omega) eq.symm).elim
      · have := inj _ (by omega : i.val-1<m-1) _ (by omega : j.val-1<m-1) eq
        omega
    · rcases j with j|j
      · change f i.val=(p j).val at eq
        exact (pout j (eq ▸ inK i)).elim
      · change f i.val=(q j).val at eq
        exact (qout j (eq ▸ inK i)).elim
    · rcases i with i|i
      · change (p i).val=f j.val at eq
        exact (pout i (eq.symm ▸ inK j)).elim
      · change (q i).val=f j.val at eq
        exact (qout i (eq.symm ▸ inK j)).elim
    · rcases i with i|i <;> rcases j with j|j
      · exact congrArg _ (congrArg Sum.inl (p.injective (Subtype.ext eq)))
      · exact (pq i j eq).elim
      · exact (pq j i eq.symm).elim
      · exact congrArg _ (congrArg Sum.inr (q.injective (Subtype.ext eq)))
end Sumner.Round54
