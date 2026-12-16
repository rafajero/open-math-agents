import SieveSpare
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

theorem plusOne (sys : System G W 5 3 P B₀)
    (low : rk G Z ≤ 3) (aw : a ∈ W)
    (base : ∀ R ∈ M, a ∉ R ∧ Target G W 3 (insert a R) ∧ insert a R ⊆ Z)
    (pg : Proper G (W \ Z) g) (sz : ((W \ Z).image g).card ≤ 5)
    (block : Stops G (W \ Z) g 5 a)
    (no : ∀ T : Finset V, Target G W 3 T → ¬ ∀ x ∈ T, Stops G (W \ Z) g 5 x) :
    M.card + 1 ≤ (reserved G (W \ Z) a).card := by
  classical
  let D := W \ Z
  have mem : trace D g ∈ reserved G D a := mem_filter.mpr ⟨mem_univ _,g,pg,sz,block,rfl⟩
  suffices M.card ≤ ((reserved G D a).erase (trace D g)).card by
    have e := card_erase_add_one mem
    exact (Nat.add_le_add_right this _).trans e.le
  have get : ∀ R ∈ M, ∃ h, Proper G D h ∧ (D.image h).card = 5 ∧
      ∀ x ∈ W, Stops G D h 5 x ↔ x ∈ insert a R := by
    intro R i
    obtain ⟨_,q,s⟩ := base R i
    exact (mem_filter.mp ((exactCatalogue G sys low).mpr ⟨q,s⟩)).2.2
  choose! p pr n e using get
  apply card_le_card_of_injOn (fun R => trace D (p R))
  · intro R i
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,p R,pr R i,(n R i).le,
      (e R i a aw).mpr (mem_insert_self _ _),rfl⟩⟩
    intro eq
    have t := (base R i).2.1
    exact no _ t fun x j => (invariant G eq 5 x).mp ((e R i x (t.1 j)).mpr j)
  intro R i T j h
  have a₁ := uniqSignature G (e R i) (e T j) (base R i).2.1.1 (base T j).2.1.1 h
  have t := congrArg (fun v : Finset V => v.erase a) a₁
  simpa only [erase_insert (base R i).1,erase_insert (base T j).1] using t

/-- The original colouring supplies two singleton colours in the
restoration off the base end. -/
theorem original (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (n : S.card = 3) (iS : i ∈ S) (eq : K = {a,b}) :
    let Y := cut f i (strip W K u f S)
    I ⊆ core W Y ∅ a → rk G ((core W Y I a ∪ I) \ ({b,u} : Finset V)) ≤ 3 := by
  intro Y inc
  let D := (core W Y I a ∪ I) \ ({b,u} : Finset V)
  have m : ∀ x ∈ D, x ∈ W \ Y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ u := by
    intro x j
    obtain ⟨k,l⟩ := mem_sdiff.mp j
    have p : x ∈ core W Y ∅ a := by
      rcases mem_union.mp k with t|t
      · exact sdiff_subset_sdiff (Subset.refl W)
          (union_subset_union (Subset.refl Y) (insert_subset_insert a (empty_subset I))) t
      exact inc t
    simp only [core,mem_sdiff,mem_union,mem_insert,notMem_empty,or_false,mem_singleton] at p l
    simp only [mem_sdiff]
    tauto
  have sub : D ⊆ (W \ K).erase u := by
    intro x j
    obtain ⟨h,b₁,c,d⟩ := m x j
    exact mem_erase.mpr ⟨d,mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,by simp [eq,b₁,c]⟩⟩
  have img : D.image f ⊆ (univ : Finset (Fin 5)) \ S.erase i := by
    intro v j
    obtain ⟨x,h,rfl⟩ := mem_image.mp j
    obtain ⟨l,r⟩ := mem_erase.mp (sub h)
    refine mem_sdiff.mpr ⟨mem_univ _,fun p => (mem_sdiff.mp (m x h).1).2 ?_⟩
    obtain ⟨t,w⟩ := mem_erase.mp p
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨r,
      fun k => ((mem_filter.mp k).2.resolve_left l) w⟩,t⟩
  have e := (TihanyCompression.lower G (c:=f) (S:=D)
    (fun _ h _ j => hf _ (sub h) _ (sub j))).trans (card_le_card img)
  rwa [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_erase_of_mem iS,n] at e


#print axioms plusOne
#print axioms original
end E628.Sieve
