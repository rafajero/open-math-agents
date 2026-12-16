import SieveLedger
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

theorem sliced (hf : TihanySeparator.Proper G X f) (im : X.image f ⊆ S)
    (n : S.card = 3) (iS : i ∈ S) :
    rk G (cut f i X) ≤ 2 := by
  have sub : cut f i X ⊆ X := filter_subset _ _
  have c : (cut f i X).image f ⊆ S.erase i := by
    intro j m
    obtain ⟨x,k,rfl⟩ := mem_image.mp m
    exact mem_erase.mpr ⟨(mem_filter.mp k).2,im (mem_image_of_mem _ (sub k))⟩
  have l := (TihanyCompression.lower G (c:=f) (S:=cut f i X)
    (fun _ a _ b => hf _ (sub a) _ (sub b))).trans (card_le_card c)
  rwa [card_erase_of_mem iS,n] at l

theorem edgeOf (hf : TihanySeparator.Proper G X f) (im : X.image f ⊆ S)
    (n : S.card = 3) (iS : i ∈ S)
    (q : Target G W 3 Q) (sub : Q ⊆ X) :
    Target G W 2 (cut f i Q) ∧ cut f i Q ⊆ cut f i X ∧
      common G W Q ⊆ common G W (cut f i Q) := by
  have inj : Set.InjOn f (↑Q : Set V) := by
    intro x a y b e
    by_contra ne
    exact hf _ (sub a) _ (sub b) (q.2.1 a b ne) e
  have full := eq_of_subset_of_card_le ((image_subset_image sub).trans im)
    (show S.card ≤ (Q.image f).card by rw [card_image_of_injOn inj,q.2.2,n])
  obtain ⟨z,j,rfl⟩ := mem_image.mp (full.symm ▸ iS : i ∈ Q.image f)
  have small : cut f (f z) Q ⊆ Q := filter_subset _ _
  refine ⟨⟨small.trans q.1,fun _ a _ b => q.2.1 (small a) (small b),?_⟩,
    fun _ a => mem_filter.mpr ⟨sub (small a),(mem_filter.mp a).2⟩,?_⟩
  · have eq : cut f (f z) Q = Q.erase z := by
      ext x
      rw [cut,mem_filter,mem_erase]
      exact ⟨fun p => ⟨fun e => p.2 (congrArg _ e),p.1⟩,
        fun p => ⟨p.2,fun e => p.1 (inj p.2 j e)⟩⟩
    rw [eq,card_erase_of_mem j,q.2.2]
  intro x m
  obtain ⟨a,b⟩ := (commonMem G).mp m
  exact (commonMem G).mpr ⟨sdiff_subset_sdiff (Subset.refl _) small a,
    fun y v => b y (small v)⟩

def Edges (W Y U : Finset V) (a : V) (M : Finset (Finset V)) :=
  ∀ R ∈ M, Target G W 2 R ∧ R ⊆ Y ∧ a ∈ common G W R ∧
    4 ≤ (U ∩ common G W R).card

theorem edges (sys : System G W 5 3 P B₀)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f) (n : S.card = 3)
    (sd : Side G W K u f S a M) (iS : i ∈ S) :
    Edges G W (cut f i (strip W K u f S)) (region G W a M) a (M.image (cut f i)) := by
  intro R j
  obtain ⟨Q,m,rfl⟩ := mem_image.mp j
  obtain ⟨p,t,l⟩ := sd Q m
  have d : a ∈ common G W Q ∩ K := by rw [l];simp
  obtain ⟨v,w⟩ := onStrip G (S:=S) hf
  obtain ⟨q,b,c⟩ := edgeOf G v w n iS p t
  refine ⟨q,b,c (mem_inter.mp d).1,((wings G sys cap sd).2.1 Q m).trans (card_le_card ?_)⟩
  exact fun _ k => mem_inter.mpr ⟨mem_biUnion.mpr ⟨Q,m,k⟩,c (mem_erase.mp k).2⟩

#print axioms sliced
#print axioms edgeOf
#print axioms edges
end E628.Sieve
