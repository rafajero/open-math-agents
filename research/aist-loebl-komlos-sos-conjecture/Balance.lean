import Tight
import Saturate

/-!
# Boundary with a tip in the smaller class or with equal classes
LKS-18, @rafajero with Codex.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving LKS.Demand
namespace LKS.Tight
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- A tip in the smaller color gives a sharp contradiction by summing
all neighborhood bounds over the host, including the low heads. -/
theorem tip (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (sm : A.card ≤ Aᶜ.card) (bound : D.card ≤ Aᶜ.card+2)
    (endpt : ∃ r ∈ D, r ∈ A ∧ ∃ s ∈ D, T.Adj r s ∧ ∀ z ∈ D, T.Adj r z → z=s) :
    Nonempty (T.Copy G) := by
  classical
  by_cases easy : D.card ≤ Aᶜ.card+1
  · exact side hn ht med part defd easy
  have atBound : D.card = Aᶜ.card+2 := by omega
  let H := univ.filter fun v => k ≤ G.degree v
  let U := (D : Set (Fin (k+1)))
  let B : Finset U := univ.filter fun i => i.val ∈ A
  have memB (i : U) : i ∈ B ↔ i.val ∈ A := by simp [B]
  have colors (x y : U) (e : (T.induce U).Adj x y) : x ∈ B ↔ y ∉ B := by
    rw [memB,memB]; exact part _ _ e
  have cs : Fintype.card U = D.card := by simp [U]
  by_contra fail
  obtain ⟨dm,rc,cc,tree,bal,reg,large,t,zero,pos,miss,eq⟩ :=
    equality hn ht (H := H) rfl med part defd atBound memB fail
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  obtain ⟨r,rd,ra,s,sd,adj,leaf⟩ := endpt
  have all := Saturate.allHeads (T.induce U) tree B colors (by omega)
    rc ⟨r,rd⟩ ⟨s,sd⟩ ((memB _).mpr ra) adj
    (fun z e => Subtype.ext (leaf z.val z.property e)) G H t zero miss eq
  exact tooMany hn bal reg (b := Fintype.card U-2) (by omega) all
/-- In the balanced case either color may be designated the first one. -/
theorem balanced (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (bal : A.card = Aᶜ.card) (bound : D.card ≤ Aᶜ.card+2) :
    Nonempty (T.Copy G) := by
  by_cases easy : D.card ≤ Aᶜ.card+1
  · exact side hn ht med part defd easy
  obtain ⟨r,rd,s,sd,adj,leaf⟩ := tipExists ht defd (by omega)
  by_cases h : r ∈ A
  · exact tip hn ht med part defd bal.le bound ⟨r,rd,h,s,sd,adj,leaf⟩
  have flip (x y) (e : T.Adj x y) : x ∈ Aᶜ ↔ y ∉ Aᶜ := by
    simp only [mem_compl,not_not]; exact (part _ _ e.symm).symm
  exact tip hn ht med flip defd (by rw [compl_compl]; omega) (by rw [compl_compl]; omega)
    ⟨r,rd,mem_compl.mpr h,s,sd,adj,leaf⟩

/-- Uniform improvement over LKS-17. -/
theorem oneMore (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (few : 2*(univ.filter fun x => 2 ≤ T.degree x).card ≤ k+5) :
    Nonempty (T.Copy G) := by
  obtain ⟨A,sm,part⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.small_side ht
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  by_cases bal : A.card = Aᶜ.card
  · exact balanced hn ht med part rfl bal (by omega)
  exact side hn ht med part rfl (by omega)

end LKS.Tight


