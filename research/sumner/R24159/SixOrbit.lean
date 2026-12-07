import Cover
import CoreComplete
open Sumner.Round55
namespace Sumner.Round59
def unpack6 (v : Nat) := v/1048576%16 :: unpackKeys v
def hit6 (bk : Book) (tags : List ℕ) (p : Move) : Bool :=
  let z := sorted (tags.map p.key)
  ((bk.rows.find (codeKeys z)).map unpack6)==some z

def covers6 (bk : Book) (m : ℕ) : Bool :=
  bk.moves.all (fun p => p.valid m bk.arcs bk.arcs) &&
    (words (2*m) 6 0).all (fun tags => !filled (tips m bk.arcs) tags || bk.moves.any (hit6 bk tags))

theorem readRows {bk : Book} {m : ℕ} (ok : covers6 bk m=true) (keys : List ℕ)
    (len : keys.length=6) (order : keys.Pairwise (·≤·)) (bound : ∀ x∈keys,x<2*m)
    (ends : filled (tips m bk.arcs) keys=true) :
    ∃ p : Move, p.valid m bk.arcs bk.arcs=true ∧ ∃ v, bk.rows.find v=some v ∧
      unpack6 v=sorted (keys.map p.key) := by
  obtain ⟨all,cover⟩ := Bool.and_eq_true_iff.mp ok
  have mem := memWords keys 0 (2*m) order (fun x hx => ⟨Nat.zero_le _,bound x hx⟩)
  rw [len] at mem
  have h := List.all_eq_true.mp cover keys mem
  simp only [ends,Bool.not_true,Bool.false_or] at h
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
  refine ⟨p,List.all_eq_true.mp all p hp,?_⟩
  let z := sorted (keys.map p.key)
  change ((bk.rows.find (codeKeys z)).map unpack6 == some z)=true at h
  have e := eq_of_beq h
  cases hh : bk.rows.find (codeKeys z) with
  | none => simp [hh] at e
  | some v =>
    have self (a : ℕ) (r : Keys) : ∀ {v},r.find a=some v → a=v := by
      induction r with
      | nil => simp [Keys.find]
      | node i l r ih jh =>
        intro w h
        simp only [Keys.find] at h
        split at h <;> rename_i cond
        · simpa only [cond,Option.some.injEq] using h
        · split at h
          · exact ih h
          · exact jh h
    exact ⟨v,self _ _ hh ▸ hh,by simpa [hh] using e⟩
end Sumner.Round59
