import Ten
import SideLift

/- Erdős 628 P34. Rafael Jerônimo (@rafajero) with Codex.
   Small separators with a bipartite interior. The one extra
   boundary point is handled by SideLift.restore. -/
namespace E628.LowTen
open Finset E628.Block E628.Eight
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B : Finset V}

/-- A rigid interior of rank at most two cannot have a boundary
of size at most ten. The opposite interior may be empty. -/
theorem excludeFixed (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (an : A.Nonempty) (dis : Disjoint A B)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (lo : rk G A ≤ 2) (fx : Rigid.Fixed G A)
    (sz : (W \ (A ∪ B)).card ≤ 10) : False := by
  have nt := Twelve.noTri G rank ns cap aw anti (by omega) lo
  have high := Six.outside G rank anti lo sz nt
  obtain ⟨low,f,i,hf,big,st,flex,full⟩ := Contract.prep G rank ns cap mn
    aw an anti lo fx (by omega) high nt
  let S := W \ (A ∪ B)
  let U := Side.U G A S f i
  have sx : S ⊆ W \ A := by
    intro x hx
    simp only [S,mem_sdiff,mem_union] at hx ⊢
    tauto
  have us : U ⊆ S := Side.sub G
  have small := (card_le_card us).trans sz
  obtain ⟨no,lower⟩ := Connect.blocked G ns cap mn sdiff_subset (us.trans sx)
    big small low st flex full
  have few : (S \ U).card ≤ 1 := by
    rw [card_sdiff_of_subset us]
    exact Nat.sub_le_iff_le_add.mpr (sz.trans (by omega))
  apply no
  apply Ten.ready5 G rank ns aw anti dis high fx hf i rfl small few flex
  intro Y sy yx g hg p q ne large all
  exact SideLift.restore G rank ns aw anti high fx hf i rfl small few sy yx hg ne large all
#print axioms excludeFixed

/-- The rank bound holds on a nonempty interior without assuming
rigidity. Extracting a rigid component preserves the separator. -/
theorem high (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card ≤ 10) : 3 ≤ rk G A := by
  by_contra! bad
  obtain ⟨D,da,E,dn,fx,_,ds,de,eq⟩ := Rigid.smaller G aw bw an dis anti
  exact excludeFixed G rank ns cap mn (da.trans aw) dn ds de
    ((rmono G da).trans (Nat.le_of_lt_succ bad)) fx (by rw [eq]; exact sz)
#print axioms high

/-- The remaining case has order exactly ten and two high interiors.
Both complementary induced subgraphs admit five-colourings. -/
theorem remaining (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty) (bn : B.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card ≤ 10) :
    (W \ (A ∪ B)).card = 10 ∧ 3 ≤ rk G A ∧ 3 ≤ rk G B ∧
      rk G (W \ A) ≤ 5 ∧ rk G (W \ B) ≤ 5 := by
  have eq := sz.antisymm (Ten.ten G rank ns cap mn aw bw an bn dis anti)
  have la := high G rank ns cap mn aw bw an dis anti sz
  have lb := high G rank ns cap mn bw aw bn dis.symm
    (fun _ b _ a e => anti _ a _ b e.symm) (by rw [union_comm]; exact sz)
  exact ⟨eq,la,lb,Nat.le_of_lt_succ (Partners.lowOutside G ns aw la),
    Nat.le_of_lt_succ (Partners.lowOutside G ns bw lb)⟩
#print axioms remaining

/-- Conditional upgrade from connectivity ten to eleven. Only the
high-interior result for this particular separation is needed. -/
theorem liftHigh (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty) (bn : B.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (glue : (W \ (A ∪ B)).card = 10 → 3 ≤ rk G A → 3 ≤ rk G B → Split G W 6 3) :
    11 ≤ (W \ (A ∪ B)).card := by
  by_contra! bad
  obtain ⟨eq,la,lb,_⟩ := remaining G rank ns cap mn aw bw an bn dis anti (by omega)
  exact ns (glue eq la lb)
#print axioms liftHigh
end E628.LowTen
