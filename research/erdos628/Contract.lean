import Flexible
import Quiet
/- Erdős 628, Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Contract
open Finset E628.Block E628.Eight E628.Fold E628.Merge E628.Wide
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B X S : Finset V}

theorem eliminate (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (xw : X ⊆ W) (sx : S ⊆ X) (big : 2 ≤ S.card) (low : rk G X ≤ 7)
    (st : Stable G S)
    (full : ∀ f : V → Fin 7, TihanySeparator.Proper G X f → (S.image f).card = 7)
    (contacts : ∀ Q ⊆ X \ S, G.IsClique (Q : Set V) →
      (∀ x ∈ Q, ∃ s ∈ S, G.Adj x s) → Q.card ≤ 3)
    (m2 : Ready G X S 2) (m5 : Ready G X S 5) : False := by
  let Z := X \ S
  obtain ⟨h,hs⟩ := card_pos.mp (show 0 < S.card by omega)
  have out : h ∉ Z := fun m => (mem_sdiff.mp m).2 hs
  have zx : Z ⊆ X := sdiff_subset
  have ds : Disjoint Z S := disjoint_left.mpr fun _ z s => (mem_sdiff.mp z).2 s
  have cover : X ⊆ Z ∪ S := by
    intro x hx
    simp only [Z,mem_union,mem_sdiff]
    tauto
  have r := rankFold G out st cover ((rmono G zx).trans low) (by
    rintro f hf ⟨c,hc⟩
    have inc : S.image f ⊆ {c} := by
      intro i hi
      obtain ⟨x,xs,rfl⟩ := mem_image.mp hi
      exact mem_singleton.mpr (hc x xs)
    have up := card_le_card inc
    rw [full f hf,card_singleton] at up
    omega)
  have small : (insert h Z).card < W.card := by
    have size := card_le_card ((union_subset zx sx).trans xw)
    rw [card_union_of_disjoint ds] at size
    rw [card_insert_of_notMem out]
    omega
  exact transfer G m2 m5 (union_subset zx sx) xw out ds ns
    (mn _ _ small r (capLift G (d:=3) (fun _ d => cap _ ((d.trans zx).trans xw)) contacts))

theorem prep (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (an : A.Nonempty)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (lo : rk G A ≤ 2) (fx : Rigid.Fixed G A)
    (sz : (W \ (A ∪ B)).card ≤ 11)
    (high : 7 ≤ rk G (W \ A))
    (nt : ∀ r ∈ A, ∀ u ∈ W, ∀ v ∈ W, G.Adj r u → G.Adj r v → ¬ G.Adj u v) :
    rk G (W \ A) ≤ 7 ∧ ∃ (f : V → Fin 2) (i : Fin 2),
      let U := Side.U G A (W \ (A ∪ B)) f i
      TihanySeparator.Proper G A f ∧ 7 ≤ U.card ∧ Stable G U ∧ Flex G (W \ A) U ∧
      ∀ g : V → Fin 7, TihanySeparator.Proper G (W \ A) g → (U.image g).card = 7 := by
  obtain ⟨a,ha⟩ := an
  have sub : W \ A ⊆ W.erase a := fun _ h =>
    mem_erase.mpr ⟨fun eq => (mem_sdiff.mp h).2 (eq ▸ ha),(mem_sdiff.mp h).1⟩
  have drop := (rmono G sub).trans_lt ((smallerCritical G rank ns cap mn a (aw ha)).trans_eq rank)
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 2) univ (S:=A)
    (by simpa [rk] using lo)
  obtain ⟨i,full⟩ := Side.forced G rank ns aw anti high sz fx hf
  obtain ⟨g,hg,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 7) univ (S:=W \ A)
    (by rw [card_univ,Fintype.card_fin]; exact Nat.le_of_lt_succ drop)
  have big := (full g hg).ge.trans card_image_le
  exact ⟨Nat.le_of_lt_succ drop,f,i,hf,big,Quiet.stable G rank ns aw anti high sz fx hf nt i big,
    bySide G ns aw fx hf i full,full⟩

#print axioms eliminate
#print axioms prep
end E628.Contract
