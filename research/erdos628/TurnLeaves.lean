import TurnRotate
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

/- A point lost between two distinct members of a book belongs
to no third member. -/
omit [Fintype V] in
theorem leaf (fix : FixedEdge K M) (sz : ∀ T ∈ M, T.card = 3)
    (i : T ∈ M) (j : U ∈ M) (k : A ∈ M)
    (m : x ∈ T \ U) (n : A ≠ T) : x ∉ A := by
  obtain ⟨v,vk,w,wk,f⟩ := fix
  have vw : v ≠ w := fun e => wk (e ▸ vk)
  obtain ⟨xt,xu⟩ := mem_sdiff.mp m
  have xv : x ≠ v := fun e => xu (e.symm ▸ (f U j).1)
  have xw : x ≠ w := fun e => xu (e.symm ▸ (f U j).2)
  have full (Q) (l : Q ∈ M) (q : x ∈ Q) : ({x,v,w} : Finset V) = Q :=
    eq_of_subset_of_card_le (insert_subset q
      (insert_subset (f Q l).1 (singleton_subset_iff.mpr (f Q l).2))) (by simp [sz Q l,xv,xw,vw])
  exact fun xa => n ((full A k xa).symm.trans (full T i xt))

theorem stableLeaves (sys : System G W 5 3 P B₀)
    (big : 3 ≤ M.card) (fix : FixedEdge K M)
    (all : ∀ T ∈ M, Target G W 3 T ∧ D ⊆ W \ T ∧ (B₀ T \ D).card ≤ 1)
    (same : ∀ T ∈ M, trace D (P T) = trace D g)
    (pal : ∀ T ∈ M, ∀ U ∈ M, (B₀ T ∩ D).image g = (B₀ U ∩ D).image g)
    (i : T ∈ M) (j : U ∈ M) (m : x ∈ T \ U) (l : y ∈ U \ T) : ¬ G.Adj x y := by
  have sz : ∀ T ∈ M, T.card = 3 := fun _ p => (all _ p).1.2.2
  obtain ⟨A,k⟩ := sdiff_nonempty_of_card_lt_card
    (show ({T,U} : Finset (Finset V)).card < M.card by
      have e := card_insert_le T ({U} : Finset (Finset V))
      rw [card_singleton] at e
      omega)
  obtain ⟨p,n⟩ := mem_sdiff.mp k
  have at' : A ≠ T := fun e => n (mem_insert.mpr (Or.inl e))
  have au : A ≠ U := fun e => n (mem_insert_of_mem (mem_singleton.mpr e))
  have xa : x ∈ T \ A := mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,leaf fix sz i j p m at'⟩
  have ya : y ∈ U \ A := mem_sdiff.mpr ⟨(mem_sdiff.mp l).1,leaf fix sz j i p l au⟩
  have hit := fourExact G sys (all A p).1 (all T i).1 (all A p).2.2 (all T i).2.1
    ((same A p).trans (same T i).symm) (same A p) at'
  obtain ⟨z,zh⟩ := card_pos.mp (show 0 < (B₀ A \ D).card by rw [hit.1];decide)
  have cx := forced G sys (all A p).1 (all T i).1 (all A p).2.2 (all A p).2.1
    (same A p) (pal A p T i) zh xa
  have cy := forced G sys (all A p).1 (all U j).1 (all A p).2.2 (all A p).2.1
    (same A p) (pal A p U j) zh ya
  exact fun e => sys.proper A (all A p).1 x (sdiff_subset_sdiff (all T i).1.1 (Subset.refl _) xa)
    y (sdiff_subset_sdiff (all U j).1.1 (Subset.refl _) ya) e (cx.symm.trans cy)

#print axioms leaf
#print axioms stableLeaves
end E628.Turn
