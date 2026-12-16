import Residual
import Concentrate
/- Erdős 628 P42. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Residual
open Finset E628.Block E628.ChooseSide
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B : Finset V} {p q : V → V}

theorem partitionChoice (rank : 8 ≤ rk G W) (la : 3 ≤ rk G A) (lb : 3 ≤ rk G B)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (hp : Preserves G (W \ B) p) (hq : Preserves G (W \ A) q)
    (ok : Good G ((W \ (A ∪ B)).image fun x => (p x,q x))) : Choice G W A B := by
  apply choose G la lb
  intro f g hf hg
  let t : V → V × V := fun x => (p x,q x)
  have s : ((W \ (A ∪ B)).image t).image Prod.fst ⊆ W \ B := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨xw,no⟩ := mem_sdiff.mp hx
    exact hp.1 x (mem_sdiff.mpr ⟨xw,fun b => no (mem_union_right _ b)⟩)
  obtain ⟨U,us,lf,alt⟩ := pass G hf s ok
  have up := PairGlue.liftPairs G t (f ∘ Prod.fst) (g ∘ Prod.snd) dis anti
    (pull G hp hf) (pull G hq hg)
    (Concentrate.select _ _ us lf alt)
  omega

theorem partition (rank : 8 ≤ rk G W) (aw : A ⊆ W) (bw : B ⊆ W)
    (la : 3 ≤ rk G A) (lb : 3 ≤ rk G B)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (hp : Preserves G (W \ B) p) (hq : Preserves G (W \ A) q)
    (ok : Good G ((W \ (A ∪ B)).image fun x => (p x,q x)) ∨
       Good G ((W \ (A ∪ B)).image fun x => (q x,p x))) : Split G W 6 3 := by
  rcases ok with h|h
  · exact ChooseSide.split G aw bw (partitionChoice G rank la lb dis anti hp hq h)
  rw [union_comm] at h
  exact ChooseSide.split G bw aw (partitionChoice G rank lb la dis.symm
    (fun _ b _ a e => anti _ a _ b e.symm) hq hp h)
#print axioms partitionChoice
#print axioms partition
end E628.Residual
