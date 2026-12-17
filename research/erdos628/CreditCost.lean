import AnchorRows
namespace E628.Window75
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Sieve E628.Saturate
open E628.Global E628.Shared E628.Spread E628.Coherent E628.Plateau E628.Mixed E628.Fibre
open E628.AllTurns
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W Q T B C A X U : Finset V} {h b u x y z : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {f : V → Fin 5} {S : Finset (Fin 5)} {J L I : Finset (Finset V)} {g : V → ℕ}
variable [Fintype V]

theorem priceRow {n : ℕ} (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (t : Target G W 3 Q) (q : Q ∈ L) (w : Witness G W Q B g) (i : h ∈ B)
    (s : BaseCost G W h L J n) :
    n + (n-1)*bonus G W Q h g ≤ (row G W h L J Q).card := by
  classical
  let X := away G W Q h g \ B
  let R := part J h B
  have p : B ∈ pins G W Q h := mem_filter.mpr ⟨fromWitness G cap t w,i⟩
  have l : n ≤ R.card := s Q q B p
  let D := fun x => (row G W h L J Q \ R).filter fun A => x ∈ A ∧ A ⊆ insert x B
  have gain (x) (m : x ∈ X) : n-1 ≤ (D x).card := by
    obtain ⟨C,c,j,k,o⟩ := changeOne G w i m
    have r : C ∈ pins G W Q h := mem_filter.mpr ⟨fromWitness G cap t c,j⟩
    have ne : B ≠ C := fun e => (mem_sdiff.mp m).2 (e.symm ▸ k)
    have low := s Q q C r
    have a := overlapOne G (J:=J) q r p ne.symm
    have z := card_sdiff_add_card_inter (part J h C) (part J h B)
    have sub : part J h C \ part J h B ⊆ D x := by
      intro A u
      obtain ⟨v,e⟩ := mem_sdiff.mp u
      obtain ⟨aj,ac⟩ := mem_inter.mp v
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp ac
      have ss := sub.trans ((erase_subset h C).trans o)
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨partRow G q r v,e⟩,?_,ss⟩
      by_contra miss
      apply e
      refine mem_inter.mpr ⟨aj,mem_powersetCard.mpr ⟨?_,sz⟩⟩
      intro y b
      exact mem_erase.mpr ⟨(mem_erase.mp (sub b)).1,
        (mem_insert.mp (ss b)).resolve_left (fun d => miss (d ▸ b))⟩
    have k' := card_le_card sub
    omega
  have sep : Set.PairwiseDisjoint (↑X : Set V) D := by
    intro x m y _ ne
    apply disjoint_left.mpr
    intro A a b
    have k := (mem_filter.mp a).2.1
    exact (mem_sdiff.mp m).2 ((mem_insert.mp ((mem_filter.mp b).2.2 k)).resolve_left ne)
  have sub : X.biUnion D ⊆ row G W h L J Q \ R := by
    intro A a
    obtain ⟨x,_,j⟩ := mem_biUnion.mp a
    exact (mem_filter.mp j).1
  have r : R ⊆ row G W h L J Q := partRow G q p
  have j := (sum_le_sum gain).trans ((card_biUnion sep).symm.le.trans (card_le_card sub))
  rw [sum_const,smul_eq_mul,mul_comm,card_sdiff_of_subset r] at j
  rw [← (outsideCount G w i).1]
  have v := card_le_card r
  change n + (n-1)*X.card ≤ _
  omega

theorem priceAll {n : ℕ} (d : Scene G W h b u f S L)
    (sys : System G W 5 3 P F) (s : BaseCost G W h L J n)
    (m : J ⊆ powersetCard 3 (region G W h L)) :
    n*L.card+(n-1)*credits G W h L P ≤ ceilingSum G W h b u f S L J := by
  have r (Q) (q : Q ∈ L) : n + (n-1)*bonus G W Q h (P Q) ≤ (row G W h L J Q).card := by
    obtain ⟨B,w,i⟩ := replaceLabel G (localize G sys (d.sd Q q).1) (anchorMem G d q)
    exact priceRow G d.cap (d.sd Q q).1 q w i s
  have z := sum_le_sum r
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,← mul_sum,← rowSum] at z
  exact z.trans (Mixed.upper G d m)

theorem counts (d : Scene G W h b u f S L) (sys : System G W 5 3 P F) :
    (markedRows G W h L P).card ≤ credits G W h L P ∧
    markedRows G W h L P ⊆ multiple G W h L := by
  classical
  have a (Q) (q : Q ∈ L) :
      (if RepeatedAway G W Q h (P Q) then 1 else 0) ≤ bonus G W Q h (P Q) := by
    obtain ⟨B,w,i⟩ := replaceLabel G (localize G sys (d.sd Q q).1) (anchorMem G d q)
    split
    · exact (bonusPos G w i).mpr ‹_›
    exact Nat.zero_le _
  have b := sum_le_sum a
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at b
  refine ⟨b,?_⟩
  intro Q r
  obtain ⟨q,m⟩ := mem_filter.mp r
  obtain ⟨B,w,i⟩ := replaceLabel G (localize G sys (d.sd Q q).1) (anchorMem G d q)
  have p : B ∈ pins G W Q h := mem_filter.mpr ⟨fromWitness G d.cap (d.sd Q q).1 w,i⟩
  rw [← bonusPos G w i,← (outsideCount G w i).1] at m
  obtain ⟨x,xm⟩ := card_pos.mp m
  obtain ⟨C,c,j,k,_⟩ := changeOne G w i xm
  have u : C ∈ pins G W Q h := mem_filter.mpr ⟨fromWitness G d.cap (d.sd Q q).1 c,j⟩
  exact mem_filter.mpr ⟨q,one_lt_card.mpr ⟨B,p,C,u,fun e => (mem_sdiff.mp xm).2 (e.symm ▸ k)⟩⟩

def threshold (A n m : ℕ) := if A < m*n then 0 else (A-m*n)/(m-1)+1

theorem firstCredit {A n k : ℕ} :
    (A < 4*n+3*k ↔ threshold A n 4 ≤ k) ∧
    (A < 3*n+2*k ↔ threshold A n 3 ≤ k) ∧
    (A < 2*n+k ↔ threshold A n 2 ≤ k) := by
  unfold threshold
  simp only [show (4:ℕ)-1=3 from rfl,show (3:ℕ)-1=2 from rfl,show (2:ℕ)-1=1 from rfl,Nat.div_one]
  split_ifs <;> omega

theorem twentyFive {A k : ℕ} :
    (A ≤ 99+3*k ↔ threshold A 25 4 ≤ k) ∧
    (A ≤ 74+2*k ↔ threshold A 25 3 ≤ k) ∧
    (A ≤ 49+k ↔ threshold A 25 2 ≤ k) := by
  obtain ⟨a,b,c⟩ := firstCredit (A:=A) (n:=25) (k:=k)
  omega

noncomputable def required (W : Finset V) (h b u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (L : Finset (Finset V)) :=
  let funds := ceilingSum G W h b u f S L
  let D := quiet G W h b u f S L
  let E := quiet G W h u b f S L
  min (threshold (funds (powersetCard 3 (region G W h L))) L.card 4)
    (min (threshold (funds D) L.card 3) (threshold (funds (D ∩ E)) L.card 2))

theorem headroom (d : Scene G W h b u f S L) (sys : System G W 5 3 P F) :
    (markedRows G W h L P).card ≤ credits G W h L P ∧
    credits G W h L P < required G W h b u f S L := by
  have v : quiet G W h b u f S L ⊆ powersetCard 3 (region G W h L) := filter_subset _ _
  have l := priceAll G d sys (allCost G) (Subset.refl _)
  have m := priceAll G d sys (oneCost G d) v
  have r := priceAll G d sys (bothCost G d) (inter_subset_left.trans v)
  refine ⟨(counts G d sys).1,lt_min ?_ (lt_min ?_ ?_)⟩
  · exact lt_of_not_ge fun i => (not_lt_of_ge l) ((firstCredit).1.mpr i)
  · exact lt_of_not_ge fun i => (not_lt_of_ge m) ((firstCredit).2.1.mpr i)
  exact lt_of_not_ge fun i => (not_lt_of_ge (show 2*L.card+credits G W h L P ≤ _ from
    by simpa using r)) ((firstCredit).2.2.mpr i)
#print axioms priceRow
#print axioms priceAll
#print axioms counts
#print axioms firstCredit
#print axioms twentyFive
#print axioms headroom
end E628.Window75
