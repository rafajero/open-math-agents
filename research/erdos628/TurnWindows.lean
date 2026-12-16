import TurnDouble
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

omit [Fintype V] in
theorem bandOf (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (h : Target G W 3 Q) (q : Q ⊆ (W \ K).erase u) :
    (Q.image f).card = 3 ∧ Q ⊆ strip W K u f (Q.image f) := by
  have inj : Set.InjOn f (↑Q : Set V) := by
    intro x i y j e
    by_contra n
    exact hf _ (q i) _ (q j) (h.2.1 i j n) e
  refine ⟨(card_image_of_injOn inj).trans h.2.2,?_⟩
  intro x i
  obtain ⟨xu,xm⟩ := mem_erase.mp (q i)
  exact mem_sdiff.mpr ⟨xm,fun p =>
    ((mem_filter.mp p).2.resolve_left xu) (mem_image_of_mem f i)⟩

theorem windowChoice (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    {F : Finset (Finset V)} (many : 433 ≤ F.card)
    (all : ∀ Q ∈ F, Target G W 3 Q ∧ Q ⊆ (W \ K).erase u ∧
      ∃ a ∈ K, common G W Q ∩ K = {a}) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧ ∃ M : Finset (Finset V), 44 ≤ M.card ∧
      ∀ Q ∈ M, Target G W 3 Q ∧ Q ⊆ strip W K u f S ∧
        ∃ a ∈ K, common G W Q ∩ K = {a} := by
  classical
  let L := powersetCard 3 (univ : Finset (Fin 5))
  have eq : L.card = 10 := by
    unfold L
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have into : (↑F : Set (Finset V)).MapsTo (fun Q => Q.image f) L :=
    fun _ i => mem_powersetCard.mpr ⟨subset_univ _,(bandOf G hf (all _ i).1 (all _ i).2.1).1⟩
  have big : ∃ S ∈ L, 44 ≤ (F.filter fun Q => Q.image f = S).card := by
    by_contra! bad
    have n := sum_le_sum (s:=L) fun _ i => Nat.le_of_lt_succ (bad _ i)
    rw [← card_eq_sum_card_fiberwise into,sum_const,smul_eq_mul,eq] at n
    omega
  obtain ⟨S,j,r⟩ := big
  refine ⟨S,(mem_powersetCard.mp j).2,_,r,?_⟩
  intro Q i
  obtain ⟨m,e⟩ := mem_filter.mp i
  obtain ⟨t,p,l⟩ := all Q m
  exact ⟨t,by rw [← e];exact (bandOf G hf t p).2,l⟩

/-- The rank-three and rank-five domains are complementary. -/
theorem ranks (rank : rk G W = 8) (sys : System G W 5 3 P B₀)
    (lo : rk G X ≤ 3) (xs : X ⊆ W) (h : Target G W 3 Q) (sub : Q ⊆ X) :
    rk G X = 3 ∧ rk G (W \ X) = 5 := by
  have q := rmono G sub
  rw [clRank G h.2.1,h.2.2] at q
  have n := runion G X (W \ X)
  rw [union_sdiff_of_subset xs,rank] at n
  have c : rk G (W \ Q) ≤ ((W \ Q).image (P Q)).card :=
    TihanyCompression.lower G (sys.proper Q h)
  rw [sys.size Q h] at c
  have d := (rmono G (sdiff_subset_sdiff (Subset.refl W) sub)).trans c
  omega

theorem fortyFour (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧
      let X := strip W K u f S
      rk G X = 3 ∧ rk G (W \ X) = 5 ∧
      44 ≤ (signatures G W (W \ X)).card ∧ 44 ≤ (partitions G (W \ X) 5).card ∧
      ∃ M : Finset (Finset V), 44 ≤ M.card ∧
        ∀ Q ∈ M, Target G W 3 Q ∧ Q ⊆ X ∧ ∃ a ∈ K, common G W Q ∩ K = {a} := by
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨F,b,all⟩ := rotations G rank ns cap kw ck two ur sys
  obtain ⟨S,n,M,m,p⟩ := windowChoice G hf b all
  let X := strip W K u f S
  have low := stripRank G hf n
  have high : 44 ≤ (signatures G W (W \ X)).card :=
    m.trans (card_le_card fun _ i => (exactCatalogue G sys low).mpr ⟨(p _ i).1,(p _ i).2.1⟩)
  obtain ⟨Q,j⟩ := card_pos.mp (show 0 < M.card by omega)
  have xs : X ⊆ W := sdiff_subset.trans sdiff_subset
  obtain ⟨r,t⟩ := ranks G rank sys low xs (p Q j).1 (p Q j).2.1
  exact ⟨S,n,r,t,high,high.trans ((Nat.le_add_right _ _).trans
    (signatureBound G W (W \ X))),M,m,p⟩

#print axioms bandOf
#print axioms windowChoice
#print axioms ranks
#print axioms fortyFour
end E628.Turn
