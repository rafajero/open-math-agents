import MixedDomains
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P69. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on saturated capacities and Kempe links in the (6,3) branch. -/
namespace E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}


noncomputable def pins (W Q : Finset V) (h : V) :=
  (feasible G W Q).filter fun B => h ∈ B

noncomputable def row (W : Finset V) (h : V) (L J : Finset (Finset V)) (Q : Finset V) :=
  J.filter fun A => Q ∈ support G W L (insert h A)

def part (J : Finset (Finset V)) (h : V) (B : Finset V) :=
  J ∩ powersetCard 3 (B.erase h)

noncomputable def weight (W : Finset V) (h : V) (L J : Finset (Finset V)) :=
  ∑ A ∈ J, (support G W L (insert h A)).card

theorem rowSum : weight G W h L J = ∑ Q ∈ L, (row G W h L J Q).card := by
  unfold weight row
  have e (A : Finset V) : support G W L (insert h A) =
      L.filter fun Q => Q ∈ support G W L (insert h A) := by
    ext Q
    simp only [mem_filter]
    exact ⟨fun i => ⟨((suppMem G).mp i).1,i⟩,And.right⟩
  conv_lhs => arg 2; ext A; rw [e A]
  simp_rw [card_filter]
  rw [sum_comm]

theorem wing (q : Q ∈ L) (p : B ∈ pins G W Q h) :
    B.erase h ⊆ region G W h L ∧ (B.erase h).card = 4 := by
  obtain ⟨m,r⟩ := mem_filter.mp p
  obtain ⟨g,w⟩ := witnessOf G m
  exact ⟨fun _ i => mem_biUnion.mpr ⟨Q,q,erase_subset_erase h w.inside i⟩,
    by rw [card_erase_of_mem r,w.count]⟩

theorem partRow (q : Q ∈ L) (p : B ∈ pins G W Q h) :
    part J h B ⊆ row G W h L J Q := by
  intro A i
  obtain ⟨m,r⟩ := mem_filter.mp p
  obtain ⟨j,a⟩ := mem_inter.mp i
  exact mem_filter.mpr ⟨j,(suppMem G).mpr ⟨q,B,m,insert_subset r
    ((mem_powersetCard.mp a).1.trans (erase_subset _ _))⟩⟩

theorem uniqueRow (q : Q ∈ L) (j : J ⊆ powersetCard 3 (region G W h L))
    (p : pins G W Q h = {B}) : row G W h L J Q = part J h B := by
  refine Subset.antisymm ?_ (partRow G q (by rw [p];simp))
  intro A i
  obtain ⟨a,r⟩ := mem_filter.mp i
  obtain ⟨_,C,m,c⟩ := (suppMem G).mp r
  have k : C ∈ pins G W Q h := mem_filter.mpr ⟨m,c (mem_insert_self _ _)⟩
  rw [p,mem_singleton] at k
  subst C
  obtain ⟨v,n⟩ := mem_powersetCard.mp (j a)
  refine mem_inter.mpr ⟨a,mem_powersetCard.mpr ⟨?_,n⟩⟩
  intro x i
  obtain ⟨_,_,w⟩ := mem_biUnion.mp (v i)
  exact mem_erase.mpr ⟨(mem_erase.mp w).1,c (mem_insert_of_mem i)⟩

theorem overlapOne (q : Q ∈ L) (p : B ∈ pins G W Q h) (r : C ∈ pins G W Q h)
    (ne : B ≠ C) : (part J h B ∩ part J h C).card ≤ 1 := by
  have i := (wing G q p).2
  have j := (wing G q r).2
  have small : (B.erase h ∩ C.erase h).card ≤ 3 := by
    by_contra! l
    have m := eq_of_subset_of_card_le (inter_subset_left (s₁:=B.erase h) (s₂:=C.erase h))
      (by omega)
    have z := eq_of_subset_of_card_le (inter_subset_right (s₁:=B.erase h) (s₂:=C.erase h))
      (by omega)
    have e := congrArg (insert h) (m.symm.trans z)
    rw [insert_erase (mem_filter.mp p).2,insert_erase (mem_filter.mp r).2] at e
    exact ne e
  have sub : part J h B ∩ part J h C ⊆ powersetCard 3 (B.erase h ∩ C.erase h) := by
    intro A a
    obtain ⟨x,y⟩ := mem_inter.mp a
    obtain ⟨s,n⟩ := mem_powersetCard.mp (mem_inter.mp x).2
    exact mem_powersetCard.mpr ⟨subset_inter s (mem_powersetCard.mp (mem_inter.mp y).2).1,n⟩
  apply (card_le_card sub).trans
  rw [card_powersetCard]
  exact (Nat.choose_le_choose 3 small).trans (by decide)


#print axioms rowSum
#print axioms wing
#print axioms partRow
#print axioms uniqueRow
#print axioms overlapOne
end E628.Plateau

/- Erdős 628 P69. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on saturated capacities and Kempe links in the (6,3) branch. -/
namespace E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}


noncomputable def multiple (W : Finset V) (h : V) (L : Finset (Finset V)) :=
  L.filter fun Q => 2 ≤ (pins G W Q h).card

def Ready (W : Finset V) (h : V) (L : Finset (Finset V)) : Prop :=
  ∀ Q ∈ L, (pins G W Q h).Nonempty

def BaseCost (W : Finset V) (h : V) (L J : Finset (Finset V)) (n : ℕ) : Prop :=
  ∀ Q ∈ L, ∀ B ∈ pins G W Q h, n ≤ (part J h B).card

theorem twoPrice (s : BaseCost G W h L J n) (q : Q ∈ L)
    (m : 2 ≤ (pins G W Q h).card) : 2*n ≤ (row G W h L J Q).card + 1 := by
  obtain ⟨B,p,C,r,e⟩ := one_lt_card.mp (show 1 < (pins G W Q h).card from m)
  have bound := card_le_card (union_subset (partRow G (J:=J) q p) (partRow G q r))
  have add := card_union_add_card_inter (part J h B) (part J h C)
  have small := overlapOne G (J:=J) q p r e
  have i := s _ q _ p
  have j := s _ q _ r
  omega

theorem gain (ok : Ready G W h L) (s : BaseCost G W h L J n) :
    n * L.card + (n-1) * (multiple G W h L).card ≤ weight G W h L J := by
  rw [rowSum]
  have l (Q) (q : Q ∈ L) :
      n + (if 2 ≤ (pins G W Q h).card then n-1 else 0) ≤
        (row G W h L J Q).card := by
    obtain ⟨B,p⟩ := ok Q q
    have v := (s _ q _ p).trans (card_le_card (partRow G q p))
    split
    · rename_i m
      have k := twoPrice G s q m
      omega
    simp [v]
  have a := sum_le_sum l
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    Nat.mul_comm L.card,Nat.mul_comm _ (n-1)] at a
  exact a

theorem sharp (ok : Ready G W h L) (s : BaseCost G W h L J n) (pos : 2 ≤ n)
    (j : J ⊆ powersetCard 3 (region G W h L)) :
    weight G W h L J = n * L.card ↔
    ∀ Q ∈ L, ∃ B, pins G W Q h = {B} ∧ (part J h B).card = n := by
  have lb (Q) (q : Q ∈ L) : n ≤ (row G W h L J Q).card := by
    obtain ⟨B,p⟩ := ok Q q
    exact (s _ q _ p).trans (card_le_card (partRow G q p))
  rw [rowSum,eq_comm,show n * L.card = ∑ _Q ∈ L, n by simp [Nat.mul_comm],
    sum_eq_sum_iff_of_le lb]
  constructor
  · intro e Q q
    have a := e Q q
    have r : (pins G W Q h).card = 1 := by
      have u := card_pos.mpr (ok Q q)
      by_contra ne
      have b := twoPrice G s q (by omega)
      omega
    obtain ⟨B,b⟩ := card_eq_one.mp r
    exact ⟨B,b,(uniqueRow G q j b ▸ a.symm : (part J h B).card = n)⟩
  intro e Q q
  obtain ⟨B,p,m⟩ := e Q q
  rw [uniqueRow G q j p,m]

theorem allPart (q : Q ∈ L) (p : B ∈ pins G W Q h) :
    (part (powersetCard 3 (region G W h L)) h B).card = 4 := by
  obtain ⟨a,n⟩ := wing G q p
  have j : powersetCard 3 (B.erase h) ⊆ powersetCard 3 (region G W h L) :=
    fun _ i => mem_powersetCard.mpr ⟨(mem_powersetCard.mp i).1.trans a,(mem_powersetCard.mp i).2⟩
  rw [part,inter_eq_right.mpr j,card_powersetCard,n]
  rfl

theorem allCost : BaseCost G W h L (powersetCard 3 (region G W h L)) 4 :=
  fun _ q _ p => (allPart G q p).ge


#print axioms twoPrice
#print axioms gain
#print axioms sharp
#print axioms allPart
#print axioms allCost
end E628.Plateau

/- Erdős 628 P69. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on saturated capacities and Kempe links in the (6,3) branch. -/
namespace E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}


variable (d : Scene G W h b u f S L)
include d

theorem oneCost : BaseCost G W h L (quiet G W h b u f S L) 3 := by
  intro Q q B p
  obtain ⟨a,n⟩ := wing G q p
  obtain ⟨m,i⟩ := mem_filter.mp p
  obtain ⟨g,w⟩ := witnessOf G m
  obtain ⟨x,k,v,_⟩ := unused G w i (outsideQ G d q) (baseEdge G d)
  rw [← threeOfFour n k]
  apply card_le_card
  intro A l
  obtain ⟨t,c⟩ := mem_filter.mp l
  obtain ⟨s,j⟩ := mem_powersetCard.mp t
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨s.trans a,j⟩,
    silent G d (s.trans a) c v⟩,t⟩

theorem bothCost : BaseCost G W h L
    (quiet G W h b u f S L ∩ quiet G W h u b f S L) 2 := by
  intro Q q B p
  let X := part (quiet G W h b u f S L) h B
  let Y := part (quiet G W h u b f S L) h B
  have l : 3 ≤ X.card := oneCost G d _ q _ p
  have r : 3 ≤ Y.card := oneCost G (pivot G d) _ q _ p
  have a := card_union_add_card_inter X Y
  have e : (X ∪ Y).card ≤ 4 := by
    have k := card_le_card (show X ∪ Y ⊆ powersetCard 3 (B.erase h) from
      union_subset inter_subset_right inter_subset_right)
    rw [card_powersetCard,(wing G q p).2] at k
    exact k
  have t : X ∩ Y = part (quiet G W h b u f S L ∩ quiet G W h u b f S L) h B := by
    ext A
    simp only [X,Y,part,mem_inter]
    exact ⟨fun x => ⟨⟨x.1.1,x.2.1⟩,x.1.2⟩,fun x => ⟨⟨x.1.1,x.2⟩,x.1.2,x.2⟩⟩
  rw [← t]
  omega

theorem balance : total G W h L + refuge G W h b u f S L =
    reserve G W h b u f S L + reserve G W h u b f S L := by
  let X := quiet G W h b u f S L
  let Y := quiet G W h u b f S L
  have sub : X ∪ Y ⊆ powersetCard 3 (region G W h L) :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have e : weight G W h L (X ∪ Y) = total G W h L := by
    apply sum_subset sub
    intro A m z
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro Q q
    obtain ⟨a,n⟩ := mem_powersetCard.mp m
    apply exclusive G d q a n
    constructor
    · intro x i
      by_contra v
      exact z (mem_union_left _ (mem_filter.mpr ⟨m,silent G d a i v⟩))
    intro x i
    by_contra v
    exact z (mem_union_right _ (mem_filter.mpr ⟨m,silent G (pivot G d) a i v⟩))
  rw [← e]
  exact sum_union_inter

theorem stronger (ok : Ready G W h L) :
    let m := (multiple G W h L).card
    4 * L.card + 3 * m ≤ total G W h L ∧
    3 * L.card + 2 * m ≤ reserve G W h b u f S L ∧
    3 * L.card + 2 * m ≤ reserve G W h u b f S L ∧
    2 * L.card + m ≤ refuge G W h b u f S L := by
  intro m
  have r := gain G ok (bothCost G d)
  rw [show 2-1 = 1 from rfl,one_mul] at r
  exact ⟨gain G ok (allCost G),gain G ok (oneCost G d),
    gain G ok (oneCost G (pivot G d)),r⟩

omit d in
theorem iffTotal (ok : Ready G W h L) : total G W h L = 4 * L.card ↔
    ∀ Q ∈ L, ∃ B, pins G W Q h = {B} := by
  have eq := sharp G ok (allCost G) (by decide) (Subset.refl _)
  refine eq.trans ⟨fun e Q q => ?_,fun e Q q => ?_⟩
  · obtain ⟨B,p,_⟩ := e Q q
    exact ⟨B,p⟩
  obtain ⟨B,p⟩ := e Q q
  exact ⟨B,p,allPart G q (by rw [p];simp)⟩

theorem iffOne (ok : Ready G W h L) : reserve G W h b u f S L = 3 * L.card ↔
    ∀ Q ∈ L, ∃ B, pins G W Q h = {B} ∧
      (part (quiet G W h b u f S L) h B).card = 3 :=
  sharp G ok (oneCost G d) (by decide) (filter_subset _ _)

theorem iffBoth (ok : Ready G W h L) : refuge G W h b u f S L = 2 * L.card ↔
    reserve G W h b u f S L = 3 * L.card ∧ reserve G W h u b f S L = 3 * L.card := by
  obtain ⟨l,r,s,t⟩ := stronger G d ok
  have e := balance G d
  constructor
  · intro eq
    have a := (sharp G ok (bothCost G d) (by decide)
      (inter_subset_left.trans (filter_subset _ _))).mp eq
    have z := (iffTotal G ok).mpr (by
      intro Q q
      obtain ⟨B,p,_⟩ := a Q q
      exact ⟨B,p⟩)
    omega
  omega


#print axioms oneCost
#print axioms bothCost
#print axioms balance
#print axioms stronger
#print axioms iffTotal
#print axioms iffOne
#print axioms iffBoth
end E628.Plateau

/- Erdős 628 P69. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on saturated capacities and Kempe links in the (6,3) branch. -/
namespace E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}


def Paint (W Q : Finset V) (g : V → ℕ) : Prop :=
  Proper G (W \ Q) g ∧ ((W \ Q).image g).card ≤ 5

def Frozen (W Q : Finset V) (h : V) (B : Finset V) : Prop :=
  ∀ g : V → ℕ, Paint G W Q g → Witness G W Q B g ∧
    ∀ x ∈ common G W Q, x ∉ B → g x = g h

theorem injective (w : Witness G W Q B g) : Set.InjOn g (B : Set V) :=
  card_image_iff.mp (by rw [w.full,w.size,w.count])

theorem fixed (rank : rk G W = 8) (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (t : Target G W 3 Q) (e : pins G W Q h = {B}) : Frozen G W Q h B := by
  have p : B ∈ pins G W Q h := by rw [e];simp
  obtain ⟨m,hb⟩ := mem_filter.mp p
  obtain ⟨g₀,w₀⟩ := witnessOf G m
  intro g a
  obtain ⟨C,w,i,l⟩ := repin G rank cap t (w₀.inside hb) a.1 a.2
  have j : C ∈ pins G W Q h := mem_filter.mpr ⟨l,i⟩
  rw [e,mem_singleton] at j
  subst C
  refine ⟨w,?_⟩
  intro x v nx
  by_contra ne
  let D := B.filter fun y => g y ≠ g x
  have im : D.image g = ((W \ Q).image g).erase (g x) := by
    rw [← w.full]
    ext y
    simp only [D,mem_image,mem_filter,mem_erase]
    exact ⟨by rintro ⟨z,⟨k,r⟩,rfl⟩;exact ⟨r,z,k,rfl⟩,
      by rintro ⟨r,z,k,rfl⟩;exact ⟨z,⟨k,r⟩,rfl⟩⟩
  have k := mem_image_of_mem g ((commonMem G).mp v).1
  have di : Set.InjOn g (D : Set V) :=
    fun _ i' _ j => injective G w (mem_filter.mp i').1 (mem_filter.mp j).1
  have no : x ∉ D := fun u => nx (mem_filter.mp u).1
  have ww : Witness G W Q (insert x D) g := by
    refine ⟨insert_subset v ((filter_subset _ _).trans w.inside),?_,w.proper,w.size,?_⟩
    · rw [card_insert_of_notMem no,← card_image_of_injOn di,im,card_erase_of_mem k,w.size]
    rw [image_insert,im,insert_erase k]
  have b : insert x D ∈ pins G W Q h := mem_filter.mpr
    ⟨fromWitness G cap t ww,mem_insert_of_mem (mem_filter.mpr ⟨hb,Ne.symm ne⟩)⟩
  rw [e,mem_singleton] at b
  exact nx (b ▸ mem_insert_self x D)

theorem frozenIff (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (t : Target G W 3 Q) (p : B ∈ pins G W Q h) :
    pins G W Q h = {B} ↔ Frozen G W Q h B := by
  refine ⟨fixed G rank cap t,fun fr => Subset.antisymm ?_ (singleton_subset_iff.mpr p)⟩
  intro C r
  obtain ⟨l,i⟩ := mem_filter.mp r
  obtain ⟨g,w⟩ := witnessOf G l
  obtain ⟨v,k⟩ := fr g ⟨w.proper,w.size.le⟩
  apply mem_singleton.mpr
  apply eq_of_subset_of_card_le _ (by rw [w.count,v.count])
  intro x j
  by_contra b
  have e := injective G w j i (k _ (w.inside j) b)
  exact b (e.symm ▸ (mem_filter.mp p).2)

theorem change (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (t : Target G W 3 Q) (p : B ∈ pins G W Q h)
    (a : Paint G W Q g) (bad : ¬ Witness G W Q B g ∨
      ∃ x ∈ common G W Q, x ∉ B ∧ g x ≠ g h) :
    2 ≤ (pins G W Q h).card := by
  by_contra! l
  have e : pins G W Q h = {B} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr p) (by rw [card_singleton];omega)).symm
  obtain ⟨w,r⟩ := fixed G rank cap t e _ a
  rcases bad with no|⟨x,c,n,v⟩
  · exact no w
  exact v (r x c n)


#print axioms injective
#print axioms fixed
#print axioms frozenIff
#print axioms change
end E628.Plateau

/- Erdős 628 P69. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on saturated capacities and Kempe links in the (6,3) branch. -/
namespace E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}


/-- A label in Q missed by each vertex outside Q and its common neighbourhood. -/
def Miss (W Q : Finset V) (a : V → V) : Prop :=
  ∀ x ∈ W \ Q, x ∉ common G W Q → a x ∈ Q ∧ ¬ G.Adj x (a x)

theorem chooseMiss : ∃ a : V → V, Miss G W Q a := by
  classical
  have p : ∀ x : V, ∃ y : V, x ∈ W \ Q → x ∉ common G W Q → y ∈ Q ∧ ¬ G.Adj x y := by
    intro x
    by_cases s : x ∈ W \ Q ∧ x ∉ common G W Q
    · have v : ¬ ∀ y ∈ Q, G.Adj x y := fun k => s.2 ((commonMem G).mpr ⟨s.1,k⟩)
      push Not at v
      obtain ⟨y,m,l⟩ := v
      exact ⟨y,fun _ _ => ⟨m,l⟩⟩
    exact ⟨x,fun i j => (s ⟨i,j⟩).elim⟩
  choose a h using p
  exact ⟨a,h⟩

variable {J₀ : Finset V}
theorem putBack {a : V → V} (miss : Miss G W Q a)
    (jd : J₀ ⊆ W \ Q) (out : ∀ x ∈ J₀, x ∉ common G W Q)
    (safe : ∀ x ∈ J₀, ∀ y ∈ J₀, G.Adj x y → a x ≠ a y) :
    rk G (Q ∪ J₀) ≤ Q.card := by
  let c := fun x => if x ∈ Q then x else a x
  have p : TihanyCompression.Good G (Q ∪ J₀) c := by
    intro x i y j e
    by_cases m : x ∈ Q <;> by_cases n : y ∈ Q
    · simpa only [c,if_pos m,if_pos n] using e.ne
    · have k := (mem_union.mp j).resolve_left n
      simp only [c,if_pos m,if_neg n]
      intro v
      exact (miss y (jd k) (out y k)).2 (v ▸ e.symm)
    · have k := (mem_union.mp i).resolve_left m
      simp only [c,if_neg m,if_pos n]
      intro v
      exact (miss x (jd k) (out x k)).2 (v.symm ▸ e)
    simpa only [c,if_neg m,if_neg n] using
      safe _ ((mem_union.mp i).resolve_left m) _ ((mem_union.mp j).resolve_left n) e
  apply (TihanyCompression.lower G p).trans
  apply card_le_card
  intro y i
  obtain ⟨x,l,rfl⟩ := mem_image.mp i
  unfold c
  split
  · assumption
  rename_i m
  have k := (mem_union.mp l).resolve_left m
  exact (miss x (jd k) (out x k)).1

theorem fourParts (rank : rk G W = 8) (n : Q.card = 3) (p : Paint G W Q g)
    {r s : ℕ} (ir : r ∈ (W \ Q).image g) (is' : s ∈ (W \ Q).image g) (ne : r ≠ s)
    (cover : ∀ x ∈ W \ Q, g x = r ∨ g x = s → x ∈ I ∪ X)
    (st : Stable G I) (low : rk G (Q ∪ X) ≤ Q.card) : False := by
  let Y := (W \ Q).filter fun x => g x ≠ r ∧ g x ≠ s
  have c : W ⊆ ((Q ∪ X) ∪ I) ∪ Y := by
    intro x i
    by_cases m : x ∈ Q
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ m))
    have j := mem_sdiff.mpr ⟨i,m⟩
    by_cases u : g x = r ∨ g x = s
    · rcases mem_union.mp (cover x j u) with k|k
      · exact mem_union_left _ (mem_union_right _ k)
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ k))
    exact mem_union_right _ (mem_filter.mpr ⟨j,not_or.mp u⟩)
  have y : rk G Y ≤ 3 := by
    have il : Y.image g ⊆ (W \ Q).image g \ {r,s} := by
      intro _ m
      obtain ⟨x,l,rfl⟩ := mem_image.mp m
      obtain ⟨j,a,b⟩ := mem_filter.mp l
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ j,by simp [a,b]⟩
    have v : rk G Y ≤ (Y.image g).card := TihanyCompression.lower G
      (c:=g) (fun _ i _ j => p.1 _ (mem_filter.mp i).1 _ (mem_filter.mp j).1)
    have b := v.trans (card_le_card il)
    rw [card_sdiff_of_subset (insert_subset ir (singleton_subset_iff.mpr is')),card_pair ne] at b
    have h := p.2
    omega
  have i : rk G I ≤ 1 := by
    have a : TihanyCompression.Good G I (fun _ => (0 : ℕ)) :=
      fun _ m _ j e => (st _ m _ j e).elim
    exact (TihanyCompression.lower G a).trans (card_le_one.mpr (by
      intro x hx y hy
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      obtain ⟨_,_,rfl⟩ := mem_image.mp hy
      rfl))
  have t := (rmono G c).trans (runion G _ _)
  have l := runion G (Q ∪ X) I
  omega


#print axioms chooseMiss
#print axioms putBack
#print axioms fourParts
end E628.Plateau

/- Erdős 628 P69. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on saturated capacities and Kempe links in the (6,3) branch. -/
namespace E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}


/-- Moving from s back to r needs equal missed vertices.
Forward steps from r to s are unrestricted. -/
def Arc (D : Finset V) (g : V → ℕ) (r s : ℕ) (a : V → V) (x y : V) : Prop :=
  x ∈ D ∧ y ∈ D ∧ G.Adj x y ∧
  ((g x = r ∧ g y = s) ∨ (g x = s ∧ g y = r ∧ a x = a y))

variable {r s : ℕ} {a₀ : V → V}
omit [Fintype V] [DecidableEq V] in
theorem forget (m : Arc G D g r s a₀ x y) : Kempe.Step G D g r s x y := by
  obtain ⟨i,j,e,l|l⟩ := m
  · exact ⟨i,j,Or.inl l.1,Or.inr l.2,e⟩
  exact ⟨i,j,Or.inr l.1,Or.inl l.2.1,e⟩

theorem cut (rank : rk G W = 8) (n : Q.card = 3) (p : Paint G W Q g)
    (ir : r ∈ (W \ Q).image g) (is' : s ∈ (W \ Q).image g) (ne : r ≠ s)
    (miss : Miss G W Q a₀) (R : V → Prop)
    (src : ∀ x ∈ common G W Q, g x = r → R x)
    (cl : ∀ x y, R x → Arc G (W \ Q) g r s a₀ x y → R y) :
    ∃ y ∈ common G W Q, g y = s ∧ R y := by
  classical
  by_contra! no
  let I := (W \ Q).filter fun x => (g x = r ∧ R x) ∨ (g x = s ∧ ¬ R x)
  let X := (W \ Q).filter fun x => (g x = r ∧ ¬ R x) ∨ (g x = s ∧ R x)
  have v : ∀ x ∈ W \ Q, g x = r ∨ g x = s → x ∈ I ∪ X := by
    intro x m h
    by_cases j : R x
    · rcases h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨m,Or.inl ⟨h,j⟩⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨m,Or.inr ⟨h,j⟩⟩)
    rcases h with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨m,Or.inl ⟨h,j⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨m,Or.inr ⟨h,j⟩⟩)
  have st : Stable G I := by
    intro x i y j e
    obtain ⟨xd,⟨a,b⟩|⟨a,b⟩⟩ := mem_filter.mp i <;>
      obtain ⟨yd,⟨c,d⟩|⟨c,d⟩⟩ := mem_filter.mp j
    · exact p.1 _ xd _ yd e (a.trans c.symm)
    · exact d (cl x y b ⟨xd,yd,e,Or.inl ⟨a,c⟩⟩)
    · exact b (cl y x d ⟨yd,xd,e.symm,Or.inl ⟨c,a⟩⟩)
    exact p.1 _ xd _ yd e (a.trans c.symm)
  apply fourParts G rank n p ir is' ne v st
  apply putBack G miss (filter_subset _ _)
  · intro x i m
    rcases (mem_filter.mp i).2 with ⟨a,b⟩|⟨a,b⟩
    · exact b (src x m a)
    exact no x m a b
  intro x i y j e l
  obtain ⟨xd,⟨a,b⟩|⟨a,b⟩⟩ := mem_filter.mp i <;>
    obtain ⟨yd,⟨c,d⟩|⟨c,d⟩⟩ := mem_filter.mp j
  · exact p.1 _ xd _ yd e (a.trans c.symm)
  · exact b (cl y x d ⟨yd,xd,e.symm,Or.inr ⟨c,a,l.symm⟩⟩)
  · exact d (cl x y b ⟨xd,yd,e,Or.inr ⟨a,c,l⟩⟩)
  exact p.1 _ xd _ yd e (a.trans c.symm)

/-- Applies to every admissible labelling, without any ambient minimality. -/
theorem route (rank : rk G W = 8) (n : Q.card = 3) (p : Paint G W Q g)
    (ir : r ∈ (W \ Q).image g) (is' : s ∈ (W \ Q).image g) (ne : r ≠ s)
    (miss : Miss G W Q a₀) :
    ∃ x ∈ common G W Q, ∃ y ∈ common G W Q, g x = r ∧ g y = s ∧
      Relation.ReflTransGen (Arc G (W \ Q) g r s a₀) x y := by
  let R := fun y => ∃ x ∈ common G W Q, g x = r ∧
    Relation.ReflTransGen (Arc G (W \ Q) g r s a₀) x y
  obtain ⟨y,i,c,x,j,t,d⟩ := cut G rank n p ir is' ne miss R
    (fun x j t => ⟨x,j,t,.refl⟩) (by
      rintro u v ⟨x,j,t,k⟩ e
      exact ⟨x,j,t,k.tail e⟩)
  exact ⟨x,j,y,i,t,c,d⟩


#print axioms forget
#print axioms cut
#print axioms route
end E628.Plateau

/- Erdős 628 P69. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on saturated capacities and Kempe links in the (6,3) branch. -/
namespace E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}


variable (d : Scene G W h b u f S L)
include d

theorem anchorMem (q : Q ∈ L) : h ∈ common G W Q := by
  have i : h ∈ common G W Q ∩ ({h,b} : Finset V) := by rw [(d.sd Q q).2.2];simp
  exact (mem_inter.mp i).1

theorem noCommon (q : Q ∈ L) : b ∉ common G W Q := by
  intro i
  have t := (d.sd Q q).1
  exact Ink.stable G t.1 t.2.1 t.2.2 d.cap _ i _ (anchorMem G d q) (baseEdge G d)

/-- Adjacent neighbours of the anchor cannot both miss only the same row. -/
theorem rowsDiffer (q : Q ∈ L) (i : x ∈ Q) :
    ∃ y ∈ Q, y ≠ x ∧ (¬ G.Adj b y ∨ ¬ G.Adj u y) := by
  by_contra! no
  have t := (d.sd Q q).1
  obtain ⟨hd,see⟩ := (commonMem G).mp (anchorMem G d q)
  let C := insert h (Q.erase x)
  have cw : C ⊆ W := insert_subset (mem_sdiff.mp hd).1 ((erase_subset _ _).trans t.1)
  have c : G.IsClique (C : Set V) := by
    rw [show C = insert h (Q.erase x) from rfl,coe_insert]
    have w : G.IsClique (↑(Q.erase x) : Set V) :=
      fun _ a _ e => t.2.1 (mem_erase.mp a).2 (mem_erase.mp e).2
    exact w.insert (fun y a _ => see y (mem_erase.mp a).2)
  have n : C.card = 3 := by
    have nh : h ∉ Q.erase x := fun l => (mem_sdiff.mp hd).2 (mem_erase.mp l).2
    rw [show C = insert h (Q.erase x) from rfl,card_insert_of_notMem nh,
      card_erase_of_mem i,t.2.2]
  have hit (v : V) (o : v ∈ W \ Q) (e : G.Adj v h)
      (a : ∀ y ∈ Q, y ≠ x → G.Adj v y) : v ∈ common G W C := by
    apply (commonMem G).mpr
    constructor
    · refine mem_sdiff.mpr ⟨(mem_sdiff.mp o).1,?_⟩
      intro l
      rcases mem_insert.mp l with r|r
      · exact e.ne r
      exact (mem_sdiff.mp o).2 (mem_erase.mp r).2
    intro y j
    rcases mem_insert.mp j with rfl|l
    · exact e
    exact a _ (mem_erase.mp l).2 (mem_erase.mp l).1
  have dp := pivot G d
  exact Ink.stable G cw c n d.cap
    b (hit _ (outsideQ G d q) (baseEdge G d) (fun y j l => (no y j l).1))
    u (hit _ (outsideQ G dp q) (baseEdge G dp) (fun y j l => (no y j l).2))
    (((commonMem G).mp d.ur).2 b (by simp)).symm

theorem distinctMiss (q : Q ∈ L) :
    ∃ a : V → V, Miss G W Q a ∧ a b ≠ a u := by
  classical
  obtain ⟨a,l⟩ := chooseMiss G (W:=W) (Q:=Q)
  by_cases n : a b = a u
  · obtain ⟨y,i,t,r⟩ := rowsDiffer G d q (l b (outsideQ G d q) (noCommon G d q)).1
    have ne := (((commonMem G).mp d.ur).2 b (by simp)).ne
    have upd (v) (m : ¬ G.Adj v y) : Miss G W Q (Function.update a v y) := by
      intro x xd no
      by_cases e : x = v
      · subst x
        rw [Function.update_self]
        exact ⟨i,m⟩
      rw [Function.update_of_ne e]
      exact l x xd no
    rcases r with v|v
    · exact ⟨_,upd b v,by rw [Function.update_self,Function.update_of_ne ne,← n];exact t⟩
    exact ⟨_,upd u v,by rw [Function.update_self,Function.update_of_ne ne.symm];exact t.symm⟩
  exact ⟨a,l,n⟩


#print axioms anchorMem
#print axioms noCommon
#print axioms rowsDiffer
#print axioms distinctMiss
end E628.Plateau

/- Erdős 628 P69. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on saturated capacities and Kempe links in the (6,3) branch. -/
namespace E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}


def Bypass (D : Finset V) (g : V → ℕ) (b u : V) (x y : V) : Prop :=
  Kempe.Step G D g (g b) (g u) x y ∧ ¬ (x = b ∧ y = u) ∧ ¬ (x = u ∧ y = b)

variable (d : Scene G W h b u f S L)
include d

/-- The edge bu alone cannot account for the connection. -/
theorem bypass (rank : rk G W = 8) (q : Q ∈ L) (p : Paint G W Q g)
    (xp : x ∈ common G W Q) (xr : g x = g b) (xu : G.Adj x u) :
    ∃ v ∈ common G W Q, ∃ w ∈ common G W Q, g v = g b ∧ g w = g u ∧
      Relation.ReflTransGen (Bypass G (W \ Q) g b u) v w := by
  obtain ⟨a,m,t⟩ := distinctMiss G d q
  have dp := pivot G d
  have bd := outsideQ G d q
  have ud := outsideQ G dp q
  have bu := (((commonMem G).mp d.ur).2 b (by simp)).symm
  have ne := p.1 b bd u ud bu
  let R := fun y => ∃ v ∈ common G W Q, g v = g b ∧
    Relation.ReflTransGen (Bypass G (W \ Q) g b u) v y
  have ru : R u := by
    have nx : x ≠ b := fun l => noCommon G d q (l ▸ xp)
    exact ⟨x,xp,xr,Relation.ReflTransGen.single
      ⟨⟨((commonMem G).mp xp).1,ud,Or.inl xr,Or.inr rfl,xu⟩,
        fun z => nx z.1,fun z => xu.ne z.1⟩⟩
  have cl : ∀ v w, R v → Arc G (W \ Q) g (g b) (g u) a v w → R w := by
    rintro v w ⟨z,zp,e,k⟩ l
    by_cases o : v = b ∧ w = u
    · rw [o.2]
      exact ru
    refine ⟨z,zp,e,k.tail ⟨forget G l,o,?_⟩⟩
    rintro ⟨rfl,rfl⟩
    rcases l.2.2.2 with c|c
    · exact ne c.1.symm
    exact t c.2.2.symm
  obtain ⟨w,wp,s,v,vp,r,k⟩ := cut G rank (d.sd Q q).1.2.2 p (mem_image_of_mem g bd)
    (mem_image_of_mem g ud) ne m R (fun v j l => ⟨v,j,l,.refl⟩) cl
  exact ⟨v,vp,w,wp,r,s,k⟩

omit d in
theorem sole (fr : Frozen G W Q h B) (p : Paint G W Q g)
    (v : x ∈ B.erase h) (m : y ∈ common G W Q) (e : g y = g x) (i : h ∈ B) : y = x := by
  obtain ⟨w,a⟩ := fr g p
  obtain ⟨ne,j⟩ := mem_erase.mp v
  by_cases k : y ∈ B
  · exact injective G w k j e
  exact (ne (injective G w j i (e.symm.trans (a y m k)))).elim

theorem forcedBypass (rank : rk G W = 8) (q : Q ∈ L) (p : Paint G W Q g)
    (m : pins G W Q h = {B}) (x₀ : x ∈ B.erase h) (y₀ : y ∈ B.erase h)
    (xr : g x = g b) (ys : g y = g u) (xu : G.Adj x u) :
    Relation.ReflTransGen (Bypass G (W \ Q) g b u) x y := by
  have fr := fixed G rank d.cap (d.sd Q q).1 m
  have i : B ∈ pins G W Q h := by rw [m];simp
  have j := (mem_filter.mp i).2
  obtain ⟨v,r,w,s,o,l,k⟩ := bypass G d rank q p
    ((fr g p).1.inside (mem_erase.mp x₀).2) xr xu
  rw [sole G fr p x₀ r (o.trans xr.symm) j,sole G fr p y₀ s (l.trans ys.symm) j] at k
  exact k


#print axioms bypass
#print axioms sole
#print axioms forcedBypass
end E628.Plateau

/- Erdős 628 P69. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on saturated capacities and Kempe links in the (6,3) branch. -/
namespace E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}


variable {r s : ℕ}

omit [Fintype V] in
/-- Swap the component of x. A prescribed equality or inequality valid
in every admissible colouring cannot change. -/
theorem joined (p : Paint G W Q g) (xd : x ∈ W \ Q) (_yd : y ∈ W \ Q)
    (xs : g x = r) (ne : r ≠ s) (m : s ∈ (W \ Q).image g)
    (ys : g y = r ∨ g y = s)
    (fixedPair : ∀ v, Paint G W Q v → (v x = v y ↔ g x = g y)) :
    Relation.ReflTransGen (Kempe.Step G (W \ Q) g r s) x y := by
  classical
  let R := fun z => Relation.ReflTransGen (Kempe.Step G (W \ Q) g r s) x z
  have e : R x := .refl
  have col (v) (a : R v) : g v = r ∨ g v = s := by
    rcases Relation.ReflTransGen.cases_tail a with h|⟨_,_,k⟩
    · exact Or.inl (h.symm ▸ xs)
    exact k.2.2.2.1
  have i : r ∈ (W \ Q).image g := xs ▸ mem_image_of_mem _ xd
  let v := fun a => if R a then Equiv.swap r s (g a) else g a
  have v0 : Paint G W Q v := by
    obtain ⟨w,k⟩ := Kempe.switch G p.1 i m R col (fun _ _ l z => l.tail z)
    exact ⟨w,(card_le_card k).trans p.2⟩
  by_contra no
  have k := fixedPair v v0
  have a : ¬ R y := no
  simp only [v,if_pos e,if_neg a,xs,Equiv.swap_apply_left] at k
  rcases ys with l|l
  · exact ne (l.symm.trans (k.mpr l.symm).symm)
  exact ne ((k.mp l.symm).trans l)

omit [Fintype V] in
theorem together (p : Paint G W Q g) (xd : x ∈ W \ Q) (yd : y ∈ W \ Q)
    (same : ∀ v, Paint G W Q v → v x = v y)
    (m : s ∈ (W \ Q).image g) (ne : g x ≠ s) :
    Relation.ReflTransGen (Kempe.Step G (W \ Q) g (g x) s) x y :=
  joined G p xd yd rfl ne m (Or.inl (same g p).symm)
    (fun v z => ⟨fun _ => same g p,fun _ => same v z⟩)

theorem rainbowChain (fr : Frozen G W Q h B) (p : Paint G W Q g)
    (i : x ∈ B) (j : y ∈ B) (n : x ≠ y) :
    Relation.ReflTransGen (Kempe.Step G (W \ Q) g (g x) (g y)) x y := by
  have diff (v) (l : Paint G W Q v) : v x ≠ v y :=
    fun eq => n (injective G (fr v l).1 i j eq)
  have sub := (fr _ p).1.inside
  have yd := ((commonMem G).mp (sub j)).1
  exact joined G p ((commonMem G).mp (sub i)).1 yd rfl (diff _ p)
    (mem_image_of_mem _ yd) (Or.inr rfl)
    (fun v l => ⟨fun e => (diff _ l e).elim,fun e => (diff _ p e).elim⟩)

theorem surplusChain (fr : Frozen G W Q h B) (p : Paint G W Q g)
    (hb : h ∈ B) (j : z ∈ common G W Q) (out : z ∉ B)
    (m : s ∈ (W \ Q).image g) (ne : g h ≠ s) :
    Relation.ReflTransGen (Kempe.Step G (W \ Q) g (g h) s) h z :=
  together G p ((commonMem G).mp ((fr _ p).1.inside hb)).1 ((commonMem G).mp j).1
    (fun v a => ((fr v a).2 _ j out).symm) m ne

theorem contactChain (d : Scene G W h b u f S L) (q : Q ∈ L) (fr : Frozen G W Q h B)
    (p : Paint G W Q g) (a : A ⊆ region G W h L) (n : A.card = 3)
    (pin : insert h A ⊆ B) (v : ∀ x ∈ A, G.Adj x b)
    (zw : z ∈ W \ Q) (zb : G.Adj z b) (za : ∀ x ∈ A, G.Adj z x)
    (m : s ∈ (W \ Q).image g) (ne : g h ≠ s) :
    Relation.ReflTransGen (Kempe.Step G (W \ Q) g (g h) s) h z :=
  together G p ((commonMem G).mp (anchorMem G d q)).1 zw
    (fun g' c => (lockAt G d q (fr g' c).1 pin a n v zw zb za).symm) m ne


#print axioms joined
#print axioms together
#print axioms rainbowChain
#print axioms surplusChain
#print axioms contactChain
end E628.Plateau

/- Erdős 628 P69. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on saturated capacities and Kempe links in the (6,3) branch. -/
namespace E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}


/-- A witness with a forbidden disconnection already certifies
two distinct choices without enumerating the list. -/
def Gap (W Q : Finset V) (h b u : V) : Prop :=
  ∃ B ∈ pins G W Q h, ∃ g, Paint G W Q g ∧
    (¬ Frozen G W Q h B ∨
     (∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧
       ¬ Relation.ReflTransGen (Kempe.Step G (W \ Q) g (g x) (g y)) x y) ∨
     (∃ x ∈ B.erase h, ∃ y ∈ B.erase h, g x = g b ∧ g y = g u ∧ G.Adj x u ∧
       ¬ Relation.ReflTransGen (Bypass G (W \ Q) g b u) x y))

variable (d : Scene G W h b u f S L)
include d

theorem second (rank : rk G W = 8) (q : Q ∈ L) (bad : Gap G W Q h b u) :
    Q ∈ multiple G W h L := by
  obtain ⟨B,i,g,p,l⟩ := bad
  refine mem_filter.mpr ⟨q,?_⟩
  by_contra! low
  have e : pins G W Q h = {B} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr i) (by rw [card_singleton];omega)).symm
  have fr := fixed G rank d.cap (d.sd Q q).1 e
  rcases l with no|⟨x,a,y,c,ne,no⟩|⟨x,a,y,c,r,s,k,no⟩
  · exact no fr
  · exact no (rainbowChain G fr p a c ne)
  exact no (forcedBypass G d rank q p e a c r s k)

theorem collect (rank : rk G W = 8) (sub : J ⊆ L)
    (bad : ∀ Q ∈ J, Gap G W Q h b u ∨ Gap G W Q h u b) :
    J.card ≤ (multiple G W h L).card := by
  apply card_le_card
  intro Q q
  rcases bad _ q with v|v
  · exact second G d rank (sub q) v
  exact second G (pivot G d) rank (sub q) v

theorem ready (rank : rk G W = 8) (ok : ∀ Q ∈ L, (feasible G W Q).Nonempty) :
    Ready G W h L := by
  intro Q q
  obtain ⟨B,p,k⟩ := anchors G d rank ok _ q
  exact ⟨B,mem_filter.mpr ⟨p,k⟩⟩

theorem adjusted (rank : rk G W = 8) (big : 22 ≤ L.card)
    (m : n ≤ (multiple G W h L).card)
    (low : ceilingSum G W h b u f S L (powersetCard 3 (region G W h L)) ≤ 87 + 3*n ∨
      ceilingSum G W h b u f S L (quiet G W h b u f S L) ≤ 65 + 2*n ∨
      ceilingSum G W h b u f S L
        (quiet G W h b u f S L ∩ quiet G W h u b f S L) ≤ 43 + n) :
    ∃ Q ∈ L, 6 ≤ rk G (W \ Q) := by
  apply (alternative G rank d.cap (h:=h)
    (fun Q q => ⟨(d.sd Q q).1,anchorMem G d q⟩) big).mp
  left
  by_contra! ok
  obtain ⟨t,r,_,v⟩ := stronger G d (ready G d rank ok)
  have j : quiet G W h b u f S L ⊆ powersetCard 3 (region G W h L) := filter_subset _ _
  rcases low with a|a|a
  · have l : total G W h L ≤ 87 + 3*n := (Mixed.upper G d (Subset.refl _)).trans a
    omega
  · have l : reserve G W h b u f S L ≤ 65 + 2*n := (Mixed.upper G d j).trans a
    omega
  have l : refuge G W h b u f S L ≤ 43+n :=
    (Mixed.upper G d (inter_subset_left.trans j)).trans a
  omega

theorem combined (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (fl : Floor G W (common G W {h,b}).card) (big : 22 ≤ L.card)
    (sub : J ⊆ L) (bad : ∀ Q ∈ J, Gap G W Q h b u ∨ Gap G W Q h u b) :
    504 ≤ subtotal G W {h,b} u f ∧ subtotal G W {h,b} u f ≤ score G W {h,b} u f ∧
    88 + 3 * J.card ≤ total G W h L ∧
    66 + 2 * J.card ≤ reserve G W h b u f S L ∧
    66 + 2 * J.card ≤ reserve G W h u b f S L ∧
    44 + J.card ≤ refuge G W h b u f S L := by
  obtain ⟨x,y,_⟩ := Mixed.simultaneous G d rank ns fl big
  obtain ⟨P,F,w⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have ok := ready G d rank (fun Q i => ⟨_, truePass G w d.cap (d.sd Q i).1⟩)
  obtain ⟨t,a,b,c⟩ := stronger G d ok
  have k := collect G d rank sub bad
  exact ⟨x,y,by omega,by omega,by omega,by omega⟩


#print axioms second
#print axioms collect
#print axioms ready
#print axioms adjusted
#print axioms combined
end E628.Plateau

/- Erdős 628 P69. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on saturated capacities and Kempe links in the (6,3) branch. -/
namespace E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}


/-- Each outside vertex receives the name of a missed triangle vertex.
C covers all edges whose endpoints received the same name. -/
def Cover (W Q : Finset V) (a : V → V) (C : Finset V) : Prop :=
  C ⊆ (W \ Q) \ common G W Q ∧
  ∀ x ∈ (W \ Q) \ common G W Q, ∀ y ∈ (W \ Q) \ common G W Q,
    G.Adj x y → a x = a y → x ∈ C ∨ y ∈ C

variable {a₀ : V → V}

theorem coverWithCommon (rank : rk G W = 8) (n : Q.card = 3)
    (miss : Miss G W Q a₀) (c : Cover G W Q a₀ C) :
    5 ≤ rk G (common G W Q ∪ C) := by
  let Z := (W \ Q) \ common G W Q
  have a : rk G (Q ∪ (Z \ C)) ≤ Q.card := by
    apply putBack G miss (sdiff_subset.trans sdiff_subset)
    · exact fun _ i => (mem_sdiff.mp (mem_sdiff.mp i).1).2
    intro x i y j e l
    obtain ⟨p,k⟩ := mem_sdiff.mp i
    obtain ⟨v,w⟩ := mem_sdiff.mp j
    exact (c.2 x p y v e l).elim k w
  have b : W ⊆ (Q ∪ (Z \ C)) ∪ (common G W Q ∪ C) := by
    intro x i
    by_cases m : x ∈ Q
    · exact mem_union_left _ (mem_union_left _ m)
    by_cases k : x ∈ common G W Q ∪ C
    · exact mem_union_right _ k
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨i,m⟩,fun v => k (mem_union_left _ v)⟩,
        fun v => k (mem_union_right _ v)⟩))
  have u := (rmono G b).trans (runion G _ _)
  omega

theorem coverRank (rank : rk G W = 8) (t : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (miss : Miss G W Q a₀) (c : Cover G W Q a₀ C) : 4 ≤ rk G C := by
  have v := coverWithCommon G rank t.2.2 miss c
  have j := runion G (common G W Q) C
  have a : TihanyCompression.Good G (common G W Q) (fun _ => (0 : ℕ)) :=
    fun _ m _ r e => (Ink.stable G t.1 t.2.1 t.2.2 cap _ m _ r e).elim
  have n : rk G (common G W Q) ≤ 1 := (TihanyCompression.lower G a).trans
    (card_le_one.mpr (by
      intro x hx y hy
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      obtain ⟨_,_,rfl⟩ := mem_image.mp hy
      rfl))
  omega

theorem allPairs (rank : rk G W = 8) (t : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (p : Paint G W Q g) {r s : ℕ} (ir : r ∈ (W \ Q).image g)
    (is' : s ∈ (W \ Q).image g) (ne : r ≠ s) (miss : Miss G W Q a₀) :
    ∃ x ∈ (W \ Q) \ common G W Q, ∃ y ∈ (W \ Q) \ common G W Q,
      g x = r ∧ g y = s ∧ G.Adj x y ∧ a₀ x = a₀ y := by
  let Z := (W \ Q) \ common G W Q
  let C := Z.filter fun x => g x ≠ r ∧ g x ≠ s
  by_contra! no
  have c : Cover G W Q a₀ C := by
    refine ⟨filter_subset _ _,?_⟩
    intro x i y j e l
    by_contra! k
    have r1 : g x = r ∨ g x = s := by
      by_contra! h'
      exact k.1 (mem_filter.mpr ⟨i,h'⟩)
    have r2 : g y = r ∨ g y = s := by
      by_contra! h'
      exact k.2 (mem_filter.mpr ⟨j,h'⟩)
    have z := p.1 x (mem_sdiff.mp i).1 y (mem_sdiff.mp j).1 e
    rcases r1 with v|v <;> rcases r2 with u|u
    · exact z (v.trans u.symm)
    · exact no x i y j v u e l
    · exact no y j x i u v e.symm l.symm
    exact z (v.trans u.symm)
  have sd : C ⊆ W \ Q := (filter_subset _ _).trans sdiff_subset
  have w : rk G C ≤ (C.image g).card := TihanyCompression.lower G
    (c:=g) (fun _ i _ j => p.1 _ (sd i) _ (sd j))
  have a : C.image g ⊆ (W \ Q).image g \ {r,s} := by
    intro _ i
    obtain ⟨x,k,rfl⟩ := mem_image.mp i
    obtain ⟨_,m,l⟩ := mem_filter.mp k
    exact mem_sdiff.mpr ⟨mem_image_of_mem g (sd k),by simp [m,l]⟩
  have b := (coverRank G rank t cap miss c).trans (w.trans (card_le_card a))
  rw [card_sdiff_of_subset (insert_subset ir (singleton_subset_iff.mpr is')),card_pair ne] at b
  have h₀ := p.2
  omega


#print axioms coverWithCommon
#print axioms coverRank
#print axioms allPairs
end E628.Plateau

