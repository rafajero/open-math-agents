import TrioCost
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]


noncomputable def weight (D : Finset V) (r : Set (V × V)) : ℕ := by
  classical
  exact if r ∈ partitions G D 4 then 1 else 5

theorem weightOf (l : 4 ≤ (D.image g).card)
    (r : (D.image g).card ≤ 5) :
    (D.image g).card.choose 4 ≤ weight G D (trace D g) := by
  classical
  unfold weight
  split
  · rename_i i
    obtain ⟨_,f,_,n,e⟩ := mem_filter.mp i
    have h := traceBound e (Subset.refl D)
    rw [show (D.image g).card = 4 from by omega,Nat.choose_self]
  exact (Nat.choose_le_choose 4 r).trans (by decide)

theorem aggregate (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (all : ∀ T ∈ M, Good G W K u f B₀ S T)
    {m : ℕ} (pos : 1 ≤ m)
    (lim : ∀ N ⊆ M, FixedEdge K N → Private G W (window W K u f S) N → N.card ≤ m) :
    M.card ≤ (∑ r ∈ M.image (fun T => trace (window W K u f S) (P T)),
      weight G (window W K u f S) r) * m := by
  classical
  let D := window W K u f S
  let t := fun T => trace D (P T)
  let N := fun r => M.filter fun T => t T = r
  have cov : M ⊆ (M.image t).biUnion N :=
    fun _ i => mem_biUnion.mpr ⟨_,mem_image_of_mem t i,mem_filter.mpr ⟨i,rfl⟩⟩
  have per (r) (j : r ∈ M.image t) : (N r).card ≤ m * weight G D r := by
    obtain ⟨U,l,rfl⟩ := mem_image.mp j
    have sub : N (t U) ⊆ M := filter_subset _ _
    have same (T) (i : T ∈ N (t U)) : trace D (P T) = trace D (P U) := (mem_filter.mp i).2
    have he := fibre G sys two (fun T i => all T (sub i))
      ⟨U,mem_filter.mpr ⟨l,rfl⟩⟩ (fun T i A a => (same T i).trans (same A a).symm)
    have z := all U l
    have lo := (fourVisible G sys z.1.1 z.2.2 rfl).trans
      (card_le_card (image_subset_image inter_subset_right))
    have d := fibreCost G sys (fun T i => ⟨(all T (sub i)).1.1,(all T (sub i)).2⟩)
      same lo pos (fun X a priv => lim X (a.trans sub) (by
        obtain ⟨b,k,c,h,o⟩ := he
        exact ⟨b,k,c,h,fun T q => o T (a q)⟩) priv)
    rw [mul_comm m]
    apply d.trans
    apply Nat.mul_le_mul_right
    exact weightOf G lo
      ((card_le_card (image_subset_image z.2.1)).trans (sys.size U z.1.1).le)
  have k := (card_le_card cov).trans (card_biUnion_le.trans (sum_le_sum per))
  rw [times,mul_comm] at k
  exact k

#print axioms weightOf
#print axioms aggregate
end E628.Trio
