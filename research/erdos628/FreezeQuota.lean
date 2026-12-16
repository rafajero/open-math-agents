import FreezeFinal
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P64. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Freeze
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

open OMA.R_Erdos628_erdos_628_R2 (color_minimum)

/-- Any critical point of an independent set is the unique blocked point
of that set for a colouring of the fixed complement. -/
theorem uniqueStop (st : Stable G I) (ij : I ⊆ J) (high : 6 ≤ rk G J)
    (i : x ∈ I) (low : rk G (J.erase x) ≤ 5) :
    let D := J \ I
    ∃ g, Proper G D g ∧ (D.image g).card ≤ 5 ∧
      ∀ y ∈ I, Stops G D g 5 y ↔ x = y := by
  let D := J \ I
  obtain ⟨g,p,n⟩ := (color_minimum G (J.erase x)).1
  have a : ((J.erase x).image g).card ≤ 5 := n.le.trans low
  have inc : D ⊆ J.erase x := fun _ m => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp m).2 (e.symm ▸ i),(mem_sdiff.mp m).1⟩
  have pg : Proper G D g := fun _ m _ k => p _ (inc m) _ (inc k)
  have b := (card_le_card (image_subset_image (f:=g) inc)).trans a
  have h : 6 ≤ rk G (D ∪ I) := by rwa [show D ∪ I = J from sdiff_union_of_subset ij]
  obtain ⟨v,j,l⟩ := (coverIff G st).mpr h g pg b
  have uniq : ∀ y ∈ I, Stops G D g 5 y → x = y := fun y m e => by
    by_contra no
    exact slack G p a inc (mem_erase.mpr ⟨Ne.symm no,ij m⟩) e
  exact ⟨g,pg,b,fun y m => ⟨uniq y m,fun e => (show v = y from (uniq v j l).symm.trans e) ▸ l⟩⟩

theorem quota (st : Stable G I) (ij : I ⊆ J) (high : 6 ≤ rk G J)
    (low : ∀ x ∈ I, rk G (J.erase x) ≤ 5) :
    I.card ≤ (partitions G (J \ I) 5).card := by
  classical
  let D := J \ I
  choose! g p n z using fun x (i : x ∈ I) => uniqueStop G st ij high i (low x i)
  let b := fun x => trace D (g x)
  have sub : I.image b ⊆ partitions G D 5 := by
    intro r m
    obtain ⟨x,i,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_univ _,g x,p x i,n x i,rfl⟩
  have inj : Set.InjOn b (I : Set V) := by
    intro x i y j e
    exact (z x i y j).mp ((invariant G (D:=D) (g:=g x) (h:=g y) e 5 y).mpr
      ((z y j y j).mpr rfl))
  exact (card_image_of_injOn inj).ge.trans (card_le_card sub)

#print axioms uniqueStop
#print axioms quota
end E628.Freeze
