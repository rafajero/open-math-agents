import PairGlue
import ChooseSide
/- Erdős 628 P41. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.ChooseSide
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B : Finset V}

theorem maps (rank : 8 ≤ rk G W) (la : 3 ≤ rk G A) (lb : 3 ≤ rk G B)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {p q : V → V} (hp : Preserves G (W \ B) p) (hq : Preserves G (W \ A) q)
    (sm : ((W \ (A ∪ B)).image fun x => (p x,q x)).card ≤ 10) : Choice G W A B := by
  apply choose G la lb
  intro f g hf hg
  have sub : ((W \ (A ∪ B)).image fun x => ((f ∘ p) x,(g ∘ q) x)) ⊆
      ((W \ (A ∪ B)).image fun x => (p x,q x)).image (fun z => (f z.1,g z.2)) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨(p x,q x),mem_image_of_mem (fun x => (p x,q x)) hx,rfl⟩
  have upper := PairGlue.glue G dis anti (pull G hp hf) (pull G hq hg)
    ((card_le_card sub).trans (card_image_le.trans sm))
  omega

theorem byMaps (rank : 8 ≤ rk G W) (aw : A ⊆ W) (bw : B ⊆ W)
    (la : 3 ≤ rk G A) (lb : 3 ≤ rk G B)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {p q : V → V} (hp : Preserves G (W \ B) p) (hq : Preserves G (W \ A) q)
    (sm : ((W \ (A ∪ B)).image fun x => (p x,q x)).card ≤ 10) : Split G W 6 3 :=
  split G aw bw (maps G rank la lb dis anti hp hq sm)
#print axioms maps
#print axioms byMaps
end E628.ChooseSide
