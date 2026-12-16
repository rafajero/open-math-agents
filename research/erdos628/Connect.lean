import Contract
import Overlap
import Palette

/- Erdős 628 P31. Rafael Jerônimo (@rafajero) with Codex.
   Minimum order is taken over all graphs allowed by Eight.Minimal.
   The cut reduction uses P24–P30 with the P23 contraction interface. -/
namespace E628.Connect
open Finset E628.Block E628.Eight E628.Wide E628.Merge
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B X S : Finset V}

/-- In the range 7–10 the only possible obstruction to this contraction
is the five-colour transfer. It requires at least nine boundary points. -/
theorem blocked (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (xw : X ⊆ W) (sx : S ⊆ X) (big : 7 ≤ S.card) (small : S.card ≤ 10)
    (low : rk G X ≤ 7) (st : Stable G S) (flex : Flex G X S)
    (full : ∀ g : V → Fin 7, TihanySeparator.Proper G X g → (S.image g).card = 7) :
    ¬ Ready G X S 5 ∧ 9 ≤ S.card := by
  have contacts := Overlap.contactCap G flex st sx big small (fun Q q => cap Q (q.trans xw))
  have m2 : Ready G X S 2 := by
    intro Y sy yx ry
    obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 2) univ
      (S:=Y) (by simpa [rk] using ry)
    have size := card_le_univ (S.image f)
    rw [Fintype.card_fin] at size
    exact Palette.uniformize G flex sy yx (Or.inr ⟨small,by omega⟩) hf
  have no : ¬ Ready G X S 5 :=
    Contract.eliminate G ns cap mn xw sx (by omega) low st full contacts m2
  refine ⟨no,?_⟩
  by_contra! few
  exact no (Palette.ready G flex (by omega) (Or.inr rfl))

/-- Residual data for a cut of order at most nine. The chosen orientation
touches every point of S, which has exactly nine vertices. -/
def Remnant (W A S : Finset V) : Prop :=
  ∃ (f : V → Fin 2) (i : Fin 2), TihanySeparator.Proper G A f ∧
    Side.U G A S f i = S ∧ S.card = 9 ∧ rk G (W \ A) = 7 ∧
    Flex G (W \ A) S ∧ Stable G S ∧
    (∀ g : V → Fin 7, TihanySeparator.Proper G (W \ A) g → (S.image g).card = 7) ∧
    ¬ Ready G (W \ A) S 5

theorem residual (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (an : A.Nonempty) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (lo : rk G A ≤ 2) (fx : Rigid.Fixed G A) (sz : (W \ (A ∪ B)).card ≤ 9) :
    Remnant G W A (W \ (A ∪ B)) := by
  let S := W \ (A ∪ B)
  have nt := Faces.noTri G rank ns cap aw anti sz lo
  have high := Six.outside G rank anti lo (by omega) nt
  obtain ⟨low,f,i,hf,big,st,flex,full⟩ := Contract.prep G rank ns cap mn aw an anti
    lo fx (by omega) high nt
  have sx : S ⊆ W \ A := by
    intro x hx
    simp only [S,mem_sdiff,mem_union] at hx ⊢
    tauto
  have us : Side.U G A S f i ⊆ S := Side.sub G
  have sm := (card_le_card us).trans sz
  obtain ⟨no,lower⟩ := blocked G ns cap mn sdiff_subset (us.trans sx) big
    (by omega) low st flex full
  have eq := eq_of_subset_of_card_le us (sz.trans lower)
  have size := lower.trans (card_le_card us)
  refine ⟨f,i,hf,eq,sz.antisymm size,low.antisymm high,?_⟩
  change Flex G (W \ A) S ∧ Stable G S ∧
    (∀ g : V → Fin 7, TihanySeparator.Proper G (W \ A) g → (S.image g).card = 7) ∧
    ¬ Ready G (W \ A) S 5
  rw [← eq]
  exact ⟨flex,st,full,no⟩

#print axioms blocked
#print axioms Remnant
#print axioms residual

/-- Select the rigid part before applying the low-side argument.
The boundary stays unchanged. -/
theorem reduce (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (lo : rk G A ≤ 2) (sz : (W \ (A ∪ B)).card ≤ 9) :
    ∃ D ⊆ A, ∃ E, D.Nonempty ∧ Rigid.Fixed G D ∧ E ⊆ W ∧ Disjoint D E ∧
      (∀ x ∈ D, ∀ y ∈ E, ¬ G.Adj x y) ∧ D ∪ E = A ∪ B ∧ Remnant G W D (W \ (D ∪ E)) := by
  obtain ⟨D,da,E,dn,fx,ew,ds,de,eq⟩ := Rigid.smaller G aw bw an dis anti
  have small := (rmono G da).trans lo
  exact ⟨D,da,E,dn,fx,ew,ds,de,eq,
    residual G rank ns cap mn (da.trans aw) dn de small fx (by rw [eq]; exact sz)⟩

/-- Any separator of order at most nine admits the same residual
description after choosing which side to shrink. -/
theorem cutCase (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty) (bn : B.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card ≤ 9) :
    ∃ D ⊆ W, ∃ E ⊆ W, D.Nonempty ∧ Rigid.Fixed G D ∧ rk G D ≤ 2 ∧ Disjoint D E ∧
      (∀ x ∈ D, ∀ y ∈ E, ¬ G.Adj x y) ∧ D ∪ E = A ∪ B ∧ Remnant G W D (W \ (D ∪ E)) := by
  by_cases lo : rk G A ≤ 2
  · obtain ⟨D,da,E,dn,fx,ew,ds,de,eq,r⟩ := reduce G rank ns cap mn aw bw an dis anti lo sz
    exact ⟨D,da.trans aw,E,ew,dn,fx,(rmono G da).trans lo,ds,de,eq,r⟩
  have lb : rk G B ≤ 2 := by
    by_contra! high
    exact ns (Nine.highSplit G rank.ge aw bw dis anti sz (by omega) high)
  obtain ⟨D,db,E,dn,fx,ew,ds,de,eq,r⟩ := reduce G rank ns cap mn bw aw bn dis.symm
    (fun _ b _ a e => anti _ a _ b e.symm) lb (by rw [union_comm]; exact sz)
  exact ⟨D,db.trans bw,E,ew,dn,fx,(rmono G db).trans lb,ds,de,eq.trans (union_comm _ _),r⟩

/-- In a minimum counterexample with rank eight and clique cap four,
every separation with both interiors nonempty has order at least nine. -/
theorem nine (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty) (bn : B.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    9 ≤ (W \ (A ∪ B)).card := by
  by_contra! bad
  obtain ⟨D,_,E,_,_,_,_,_,_,eq,_,_,_,_,size,_⟩ :=
    cutCase G rank ns cap mn aw bw an bn dis anti bad.le
  rw [eq] at size
  omega

#print axioms reduce
#print axioms cutCase
#print axioms nine
end E628.Connect
