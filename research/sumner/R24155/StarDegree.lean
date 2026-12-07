import Bounds
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Repeated Sumner.Round49 Sumner.Round54
open private two_mul_sum_outDeg_finset degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open private tour from CopyHall
namespace Sumner.Round55
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
private theorem fewLow {G : Digraph V} [DecidableRel G.Adj] (t : G.IsTournament) (a : ℕ) :
    (univ.filter (fun v => (univ.filter (G.Adj v)).card<a)).card ≤ 2*a-1 := by
  classical
  let A := univ.filter (fun v => (univ.filter (G.Adj v)).card<a)
  by_cases empty : A=∅
  · change A.card≤_; simp [empty]
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr empty
  have ha := (mem_filter.mp hv).2
  have bound := sum_le_sum (s:=A) (f:=fun x => (A.filter (G.Adj x)).card) (g:=fun _ => a-1)
    (fun x hx => by
      have le := card_le_card (filter_subset_filter (G.Adj x) (subset_univ A))
      have lt := (mem_filter.mp hx).2
      omega)
  simp only [sum_const,nsmul_eq_mul] at bound
  have eq := two_mul_sum_outDeg_finset t A
  change A.card≤_
  by_contra! bad
  have strict : A.card*(2*(a-1))<A.card*(A.card-1) := Nat.mul_lt_mul_of_pos_left (by omega) pos
  change (∑ x∈A,(A.filter (G.Adj x)).card) ≤ A.card*(a-1) at bound
  have le := Nat.mul_le_mul_left 2 bound
  rw [Nat.mul_left_comm A.card 2] at strict
  exact (not_lt_of_ge (eq ▸ le)) strict

def star (a b : ℕ) : Digraph (Option (Fin a ⊕ Fin b)) where
  Adj
    | none,some (.inl _) => True
    | some (.inr _),none => True
    | _,_ => False

private noncomputable def take (S : Finset V) {k : ℕ} (cap : k≤S.card) : Fin k ↪ ↥S :=
  (Fin.castLEEmb (show k≤Fintype.card ↥S by simpa using cap)).trans (Fintype.equivFin ↥S).symm.toEmbedding

theorem starRule (a b h : ℕ) (pos : 0<a+b) (room : 2*(a+b)≤h) : Bound (star a b) h := by
  intro V _ _ G _ t size
  classical
  let H (s : Bool) (v : V) := univ.filter ((signed G s).Adj v)
  let A := univ.filter fun v => (H true v).card<a
  let B := univ.filter fun v => (H false v).card<b
  have ca : A.card≤2*a-1 := fewLow (tour t true) a
  have cb : B.card≤2*b-1 := fewLow (tour t false) b
  have gap := card_union_le A B
  have ne : A∪B≠univ := by intro eq; rw [eq,card_univ,size] at gap; omega
  have ex : ∃ x, x∉A∪B := by by_contra! all; exact ne (eq_univ_of_forall all)
  obtain ⟨x,hx⟩ := ex
  have ax : a≤(H true x).card := by by_contra! lt; exact hx (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lt⟩))
  have bx : b≤(H false x).card := by by_contra! lt; exact hx (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt⟩))
  let f := take _ ax
  let g := take _ bx
  have ef (i) : G.Adj x (f i).val := (mem_filter.mp (f i).property).2
  have eg (j) : G.Adj (g j).val x := (mem_filter.mp (g j).property).2
  have fx (i) : (f i).val≠x := fun e => t.1 x (by simpa only [e] using ef i)
  have gx (j) : (g j).val≠x := fun e => t.1 x (by simpa only [e] using eg j)
  have fg (i j) : (f i).val≠(g j).val := fun e => ((t.2 x _ (fx i).symm).mp (ef i)) (e ▸ eg j)
  let F : Option (Fin a ⊕ Fin b) → V := fun v => v.elim x (Sum.elim (fun i => (f i).val) (fun j => (g j).val))
  refine ⟨⟨F,?_⟩,?_⟩
  · rintro (_|i|i) (_|j|j) e <;> first | exact ef j | exact eg i | contradiction
  · rintro (_|i|i) (_|j|j) e
    · rfl
    · exact (fx j e.symm).elim
    · exact (gx j e.symm).elim
    · exact (fx i e).elim
    · exact congrArg some (congrArg Sum.inl (f.injective (Subtype.ext e)))
    · exact (fg i j e).elim
    · exact (gx i e).elim
    · exact (fg j i e.symm).elim
    · exact congrArg some (congrArg Sum.inr (g.injective (Subtype.ext e)))

def possible (bad : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => (possible bad n).biUnion fun s => bad.image (s+·)

private theorem memPossible (bad : Finset ℕ) (s : Finset V) (f : V → ℕ) (incl : ∀ x∈s,f x∈bad) :
    (∑ x∈s,f x)∈possible bad s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [possible]
  | insert a s ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,possible]
    exact mem_biUnion.mpr ⟨_,ih (fun x hx => incl x (mem_insert_of_mem hx)),
      mem_image.mpr ⟨_,incl a (mem_insert_self a s),Nat.add_comm _ _⟩⟩

theorem degreeRule {D : Digraph W} (h : ℕ) (bad : Finset ℕ)
    (reject : h*(h-1)/2∉possible bad h)
    (supply : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
      G.IsTournament → Fintype.card V=h → ∀ x, (univ.filter (G.Adj x)).card∉bad → Embeds D G) : Bound D h := by
  intro V _ _ G _ t sz
  classical
  by_contra no
  have allBad (x : V) : (univ.filter (G.Adj x)).card∈bad := by
    by_contra b
    exact no (supply G t sz x b)
  have hit := memPossible bad univ _ (fun x _ => allBad x)
  have eq := two_mul_sum_outDeg_finset t (univ : Finset V)
  rw [card_univ,sz] at eq hit
  apply reject
  have val : h*(h-1)/2 = ∑ x : V,(univ.filter (G.Adj x)).card := by omega
  simpa [val] using hit
end Sumner.Round55
