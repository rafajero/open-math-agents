import CrossPaint
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

variable [Fintype V] {f : V → Fin 5} {i : Fin 5}
variable {P : Fin 5 → Fin 5 → Finset (Set (V × V))}

theorem line (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (cov : ∀ j ≠ i, Covers G (W \ region G W K u f i j) 5 (P i j)) :
    (∑ x ∈ band ((W \ K).erase u) f i, (aligned G K (far G W K) x).card) +
      4 * (band ((W \ K).erase u) f i ∩ common G W K).card ≤
        ∑ j ∈ univ.erase i, (P i j).card := by
  have h := sum_le_sum (s:=univ.erase i) (fun j hj =>
    perPair G rank ns kw ck two ur hf (mem_erase.mp hj).1 (cov j (mem_erase.mp hj).1))
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,sum_comm] at h
  rw [sum_congr rfl (fun _ i' => across G ur hf i')] at h
  exact h

omit [Fintype V] in
theorem addRows (J R : Finset V) (g : V → Fin 5) (w : V → ℕ) :
    ∑ i, ((∑ x ∈ band J g i, w x) + 4 * (band J g i ∩ R).card) =
      (∑ x ∈ J, w x) + 4 * (J ∩ R).card := by
  have eq (i) : band J g i ∩ R = (J ∩ R).filter fun x => g x = i := by
    ext y; simp only [band,mem_filter,mem_inter];tauto
  have four (n : ℕ) : 4 * n = (n+n)+(n+n) := by omega
  simp only [four,sum_add_distrib]
  simp_rw [eq]
  simp only [sum_card_fiberwise_eq_card_filter,mem_univ,filter_true]
  simp only [band,sum_filter]
  rw [sum_comm]
  simp

/-- Twenty comparison domains per deleted vertex. The second term on
the left counts exterior edges sharing a base endpoint, in both directions. -/
theorem mass (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (cov : ∀ i j, j ≠ i → Covers G (W \ region G W K u f i j) 5 (P i j)) :
    16 * ((common G W K).card - 1) +
      (∑ y ∈ far G W K, (aligned G K (far G W K) y).card) ≤
        ∑ i, ∑ j ∈ univ.erase i, (P i j).card := by
  have h := sum_le_sum (s:=univ) (fun i _ => line G rank ns kw ck two ur hf (P:=P) (cov i))
  rw [addRows] at h
  let R := common G W K
  let Y := far G W K
  let J := (W \ K).erase u
  let w := fun y => (aligned G K Y y).card
  have sub : R ⊆ W \ K := fun _ i => ((commonMem G).mp i).1
  have eq : J ∩ R = R.erase u := by
    ext x
    simp only [J,mem_inter,mem_erase]
    exact ⟨fun i => ⟨i.1.1,i.2⟩,fun i => ⟨⟨i.1,sub i.2⟩,i.2⟩⟩
  have dy : J \ R = Y := by
    ext x
    exact ⟨fun i => mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp i).1).2,(mem_sdiff.mp i).2⟩,
      fun i => mem_sdiff.mpr ⟨farSub G ur i,(mem_sdiff.mp i).2⟩⟩
  have split : ∑ x ∈ J, w x = (∑ x ∈ R.erase u, w x) + ∑ y ∈ Y, w y := by
    rw [← eq,← dy,← sum_union]
    · congr 1; ext v; simp only [mem_union,mem_inter,mem_sdiff];tauto
    exact disjoint_left.mpr (fun _ i j => (mem_sdiff.mp j).2 (mem_inter.mp i).2)
  have l : ∑ _ ∈ R.erase u, 12 ≤ ∑ x ∈ R.erase u, w x :=
    sum_le_sum (fun _ i => twelve G rank ns cap kw ck two (mem_erase.mp i).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem ur] at l
  change (∑ x ∈ J, w x) + 4 * (J ∩ R).card ≤ _ at h
  rw [eq,card_erase_of_mem ur,split] at h
  change 16 * ((common G W K).card - 1) + (∑ y ∈ Y, w y) ≤ _
  omega

#print axioms line
#print axioms addRows
#print axioms mass
end E628.Cross
