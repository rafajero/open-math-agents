import FiveStrongConclusion
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Short Sumner.Round49
namespace Sumner.Round54
private def idx (i j : Fin 4) : Fin 6 :=
  if i=0 then ⟨(j.val-1)%6, Nat.mod_lt _ (by decide)⟩ else if i=1 then ⟨(j.val+1)%6, Nat.mod_lt _ (by decide)⟩ else 5
private def edge (u : Fin 6 → Bool) (i j : Fin 4) := if i<j then u (idx i j) else !(u (idx j i))
private theorem table (u : Fin 6 → Bool) (b : Fin 3 → Bool) :
    ∃ f : Fin 4 → Fin 4, Function.Injective f ∧
      ∀ k : Fin 3, (if b k then edge u (f k.castSucc) (f k.succ)
                     else edge u (f k.succ) (f k.castSucc)) = true := by
  revert u b
  decide +kernel
private theorem four (A : Digraph (Fin 4)) [DecidableRel A.Adj] (t : A.IsTournament) (b : ℕ → Bool) :
    ∃ f : Fin 4 ↪ Fin 4, ∀ k : Fin 3, step A (b k.val) (f k.castSucc) (f k.succ) := by
  let u : Fin 6 → Bool := ![decide (A.Adj 0 1),decide (A.Adj 0 2),decide (A.Adj 0 3),
    decide (A.Adj 1 2),decide (A.Adj 1 3),decide (A.Adj 2 3)]
  have up (i j : Fin 4) (lt : i<j) : u (idx i j)=decide (A.Adj i j) := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (by decide : ¬ _ ) lt | contradiction
  have sound {i j : Fin 4} (ne : i≠j) (h : edge u i j=true) : A.Adj i j := by
    by_cases lt : i<j
    · exact of_decide_eq_true (by simpa [edge,lt,up i j lt] using h)
    · exact (t.2 i j ne).mpr (by simpa [edge,lt,up j i (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)] using h)
  obtain ⟨f,fi,test⟩ := table u (fun k => b k.val)
  refine ⟨⟨f,fi⟩, fun k => ?_⟩
  have ne : f k.castSucc ≠ f k.succ := fi.ne (by intro eq; have := congrArg Fin.val eq; simp at this)
  have h := test k
  cases eq : b k.val <;> simp [step,eq] at h ⊢
  · exact sound ne.symm h
  · exact sound ne h
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
theorem tailFour (t : G.IsTournament) (H : Finset V) (sz : 4≤H.card) (bits : ℕ → Bool) :
    ∃ f : ℕ → V, (∀ k<4, f k∈H) ∧ (∀ k<4, ∀ l<4, f k=f l → k=l) ∧
      ∀ k<3, step G (bits k) (f k) (f (k+1)) := by
  classical
  let take : Fin 4 ↪ V := (Fin.castLEEmb (show 4≤Fintype.card ↥H by simpa using sz)).trans
      ((Fintype.equivFin ↥H).symm.toEmbedding.trans (Function.Embedding.subtype _))
  have inH (i : Fin 4) : take i∈H := ((Fintype.equivFin ↥H).symm (Fin.castLE (by simpa using sz) i)).property
  let A : Digraph (Fin 4) := ⟨fun x y => G.Adj (take x) (take y)⟩
  let _ : DecidableRel A.Adj := fun x y => inferInstanceAs (Decidable (G.Adj _ _))
  have atour : A.IsTournament := ⟨fun x => t.1 _,fun x y h => t.2 _ _ (take.injective.ne h)⟩
  obtain ⟨route,steps⟩ := four A atour bits
  let f (k : ℕ) := take (route ⟨k%4,Nat.mod_lt _ (by decide)⟩)
  have finH (k) (_ : k<4) : f k∈H := inH _
  have fi (k) (hk : k<4) (l) (hl : l<4) (e : f k=f l) : k=l := by
    have q := congrArg Fin.val (route.injective (take.injective e))
    simpa [Nat.mod_eq_of_lt,hk,hl] using q
  have fe (k) (hk : k<3) : Sumner.Short.step G (bits k) (f k) (f (k+1)) := by
    have v := steps ⟨k,hk⟩
    have e1 : (⟨k%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)=(⟨k,hk⟩ : Fin 3).castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(k+1)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)=(⟨k,hk⟩ : Fin 3).succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    cases eq : bits k <;> simpa [Sumner.Short.step,f,e1,e2,A,eq] using v
  exact ⟨f,finH,fi,fe⟩
end Sumner.Round54
