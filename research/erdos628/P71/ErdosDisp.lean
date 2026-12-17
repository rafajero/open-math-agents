import GlobalLabel
import Dispersion

/- VH01, 16 Dec 2026. Transfer of S28 and DR02 to E628-266/267/269.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   A necessary condition, retaining a single choice per triangle.
   D may be any fixed common subset of the chosen quintuples. -/
open Finset SumnerNeighbour E628.Global
namespace Varredura
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
  (W D : Finset V) (L : Finset (Finset V)) (F : Finset V → Finset V)

theorem distancias
    (tri : ∀ T ∈ L, T ∈ triangles G W)
    (ok : ∀ T ∈ L, F T ∈ feasible G W T)
    (fixo : ∀ T ∈ L, D ⊆ F T) :
    ∀ T ∈ L, ∀ R ∈ L, ((R \ T).card : ℤ) ≤ diff (fun i => F i \ D) T R := by
  have entry (i) (hi : i ∈ L) := (globalMem G).mp
    ((priceMem G).mp ((feasibleMem G).mp (ok i hi)).1).1
  intro T ht R hr
  unfold diff
  apply Int.ofNat_le.mpr
  refine ((entry T ht).2.2.2 R (tri R hr)).trans (card_le_card ?_)
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have no : x ∉ F R := fun h => hn ((entry R hr).1.1 h)
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,fun h => no (fixo R hr h)⟩,
    fun h => no (mem_sdiff.mp h).1⟩

theorem dispersao (U : Finset V)
    (tri : ∀ T ∈ L, T ∈ triangles G W)
    (ok : ∀ T ∈ L, F T ∈ feasible G W T)
    (fixo : ∀ T ∈ L, D ⊆ F T)
    (sub : ∀ T ∈ L, F T \ D ⊆ U) :
    4 * (∑ T ∈ L, ∑ R ∈ L, ((R \ T).card : ℤ)) ≤
      (U.card : ℤ) * ((L.card : ℤ) * L.card) := by
  apply le_trans _ (sum_diff L U (fun i => F i \ D) sub)
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun T ht => sum_le_sum (distancias G W D L F tri ok fixo T ht)) (by decide)

theorem semEscolha (U : Finset V)
    (tri : ∀ T ∈ L, T ∈ triangles G W)
    (small : (U.card : ℤ) * ((L.card : ℤ) * L.card) <
      4 * (∑ T ∈ L, ∑ R ∈ L, ((R \ T).card : ℤ))) :
    ∃ T ∈ L, ∀ B ∈ feasible G W T, D ⊆ B → ¬ B \ D ⊆ U := by
  classical
  by_contra! all
  choose! f a b c using all
  exact (not_le.mpr small) (dispersao G W D L f U tri a b c)

theorem igualdade (U : Finset V)
    (tri : ∀ T ∈ L, T ∈ triangles G W)
    (ok : ∀ T ∈ L, F T ∈ feasible G W T)
    (fixo : ∀ T ∈ L, D ⊆ F T)
    (sub : ∀ T ∈ L, F T \ D ⊆ U)
    (s p : ℤ) (sep : ∀ T ∈ L, ∀ R ∈ L, T ≠ R → s ≤ ((R \ T).card : ℤ)) :
    let t : ℤ := L.card
    let A := fun i => F i \ D
    let M := ∑ x ∈ U, Derived.loadAt L A x
    let Z := (t - 2*p - 1)*M + p*(p+1)*U.card
    s*t*(t-1) ≤ Z ∧
    (s*t*(t-1) = Z ↔
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → diff A i j = s) ∧
      ∀ x ∈ U, Derived.loadAt L A x = p ∨ Derived.loadAt L A x = p+1) := by
  exact Derived.dispersion L U (fun i => F i \ D) sub s p
    fun i a j b ne => (sep i a j b ne).trans (distancias G W D L F tri ok fixo i a j b)
#print axioms distancias
#print axioms dispersao
#print axioms semEscolha
#print axioms igualdade
end Varredura
