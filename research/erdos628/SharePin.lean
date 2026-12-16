import ShareScreen
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P66. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Shared
open Finset E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]

/-- Pin a common neighbour across the entire family, retaining a
single simultaneous system on every triangle of W. -/
theorem pin (sys : System G W 5 3 P F) (h : V) :
    ∃ B, System G W 5 3 P B ∧ ∀ T, Target G W 3 T →
      h ∈ common G W T → h ∈ B T := by
  classical
  let f := fun T => (F T).filter fun v => P T v ≠ P T h
  let B := fun T => if h ∈ common G W T then insert h (f T) else F T
  have ok : ∀ T, Target G W 3 T → B T ⊆ common G W T ∧
      (B T).card = 5 ∧ (B T).image (P T) = (W \ T).image (P T) := by
    intro T t
    by_cases m : h ∈ common G W T
    · have e : (f T).image (P T) = ((W \ T).image (P T)).erase (P T h) := by
        rw [← sys.full T t]
        ext v
        simp only [mem_image,mem_erase,mem_filter,f]
        constructor
        · rintro ⟨x,⟨b,d⟩,rfl⟩
          exact ⟨d,x,b,rfl⟩
        rintro ⟨d,x,b,rfl⟩
        exact ⟨x,⟨b,d⟩,rfl⟩
      have j := mem_image_of_mem (P T) ((commonMem G).mp m).1
      have inj : Set.InjOn (P T) (↑(f T) : Set V) := fun _ b _ c =>
        Sync.inject G sys t (mem_filter.mp b).1 (mem_filter.mp c).1
      have no : h ∉ f T := fun i => (mem_filter.mp i).2 rfl
      rw [show B T = insert h (f T) by simp [B,m]]
      refine ⟨insert_subset m ((filter_subset _ _).trans (sys.inside _ t)),?_,?_⟩
      · rw [card_insert_of_notMem no,← card_image_of_injOn inj,e,
          card_erase_of_mem j,sys.size _ t]
      rw [image_insert,e,insert_erase j]
    rw [show B T = F T by simp [B,m]]
    exact ⟨sys.inside _ t,sys.count _ t,sys.full _ t⟩
  refine ⟨B,⟨sys.proper,sys.size,fun _ t => (ok _ t).1,
    fun _ t => (ok _ t).2.1,fun _ t => (ok _ t).2.2⟩,?_⟩
  intro T _ m
  simp [B,m]

/-- Exact incidence identity for the P65 region, using any order k. -/
theorem incidence (sys : System G W 5 3 P F)
    (all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ F T) (k : ℕ) :
    ∑ A ∈ powersetCard k (region G W h L),
      (L.filter fun T => A ⊆ (F T).erase h).card = L.card * Nat.choose 4 k := by
  simp_rw [card_filter]
  rw [sum_comm]
  trans ∑ _ ∈ L, Nat.choose 4 k
  · refine sum_congr rfl ?_
    intro T j
    obtain ⟨t,m⟩ := all T j
    have sub : (F T).erase h ⊆ region G W h L := fun _ i =>
      mem_biUnion.mpr ⟨T,j,erase_subset_erase h (sys.inside _ t) i⟩
    rw [← card_filter]
    have e : (powersetCard k (region G W h L)).filter (fun A => A ⊆ (F T).erase h) =
        powersetCard k ((F T).erase h) := by
      ext A
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨a.1.trans sub,a.2⟩,a.1⟩⟩
    rw [e,card_powersetCard,card_erase_of_mem m,sys.count _ t]
  simp

theorem packed (sys : System G W 5 3 P F)
    (all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ F T)
    (lin : ∀ T ∈ L, ∀ R ∈ L, T ≠ R → (T ∩ R).card + 2 ≤ k) :
    L.card * Nat.choose 4 k ≤ Nat.choose (region G W h L).card k := by
  rw [← incidence G sys all k,← card_powersetCard]
  refine le_trans (sum_le_sum (g:=fun _ => 1) ?_) (by simp)
  intro A j
  apply card_le_one.mpr
  intro T t R r
  obtain ⟨i,b⟩ := mem_filter.mp t
  obtain ⟨l,c⟩ := mem_filter.mp r
  by_contra ne
  have lo := lin T i R l ne
  have up := meet G sys (all T i).1 (all R l).1
  have a := card_le_card (subset_inter (insert_subset (all T i).2 (b.trans (erase_subset _ _)))
    (insert_subset (all R l).2 (c.trans (erase_subset _ _))))
  rw [card_insert_of_notMem (fun z => notMem_erase _ _ (b z)),(mem_powersetCard.mp j).2] at a
  omega

#print axioms pin
#print axioms incidence
#print axioms packed
end E628.Shared
