import SieveCeiling
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P65. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Sieve
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Freeze
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

def cut (f : V → Fin 5) (i : Fin 5) (Q : Finset V) :=
  Q.filter fun v => f v ≠ i

omit [Fintype V] [DecidableEq V] in
theorem recoverPair (ij : i ≠ j) (jk : j ≠ k)
    (l : cut f i Q = cut f i T) (r : cut f i U = cut f i Z)
    (c : cut f j Q = cut f j U) (d : cut f k T = cut f k Z) : Q = U := by
  ext v
  by_cases e : f v = j
  · have s : f v ≠ i := e ▸ ij.symm
    have t : f v ≠ k := e ▸ jk
    have p₁ := Finset.ext_iff.mp l v
    have p₂ := Finset.ext_iff.mp r v
    have p₃ := Finset.ext_iff.mp d v
    simp only [cut,mem_filter] at p₁ p₂ p₃
    rw [and_iff_left s,and_iff_left s] at p₁ p₂
    rw [and_iff_left t,and_iff_left t] at p₃
    exact p₁.trans (p₃.trans p₂.symm)
  have p := Finset.ext_iff.mp c v
  simp only [cut,mem_filter] at p
  rwa [and_iff_left e,and_iff_left e] at p

omit [Fintype V] in
theorem squares (M : Finset (Finset V)) (f : V → Fin 5)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∑ R ∈ M.image (cut f i), (M.filter fun Q => cut f i Q = R).card *
      (M.filter fun Q => cut f i Q = R).card ≤
    (M.image (cut f j)).card * (M.image (cut f k)).card := by
  classical
  let L := fun R => M.filter fun Q => cut f i Q = R
  let A := (M.image (cut f i)).sigma (fun R => (L R) ×ˢ (L R))
  let B := (M.image (cut f j)) ×ˢ (M.image (cut f k))
  let t := fun p : Σ _ : Finset V, Finset V × Finset V => (cut f j p.2.1, cut f k p.2.2)
  suffices A.card ≤ B.card by
    simpa only [A,B,L,card_sigma,card_product] using this
  apply card_le_card_of_injOn t
  · rintro ⟨R,Q,T⟩ h
    obtain ⟨a,b⟩ := mem_product.mp (mem_sigma.mp h).2
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mp a).1,
      mem_image_of_mem _ (mem_filter.mp b).1⟩
  rintro ⟨R,Q,T⟩ h ⟨R',U,Z⟩ m e
  obtain ⟨a,b⟩ := mem_product.mp (mem_sigma.mp h).2
  obtain ⟨c,d⟩ := mem_product.mp (mem_sigma.mp m).2
  have p := (mem_filter.mp a).2
  have q := (mem_filter.mp b).2
  have s := (mem_filter.mp c).2
  have u := (mem_filter.mp d).2
  change cut f i Q = R at p
  change cut f i T = R at q
  change cut f i U = R' at s
  change cut f i Z = R' at u
  have l : cut f j Q = cut f j U := congrArg Prod.fst e
  have r : cut f k T = cut f k Z := congrArg Prod.snd e
  have e₁ := recoverPair ij jk (p.trans q.symm) (s.trans u.symm) l r
  have e₂ := recoverPair ik jk.symm (q.trans p.symm) (u.trans s.symm) r l
  subst U Z
  have e₃ := p.symm.trans s
  rw [← e₃]

#print axioms recoverPair
#print axioms squares
end E628.Sieve
