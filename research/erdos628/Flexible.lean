import Wide
import Side
/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Wide
open Finset E628.Block E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A X S K : Finset V} {k m : ℕ}

theorem flex (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (full : ∀ g : V → Fin 7, TihanySeparator.Proper G (W \ A) g → (S.image g).card = 7)
    (same : ∀ K ⊆ W \ A, ∀ g : V → Fin 2, TihanySeparator.Proper G (A ∪ K) g →
      ∀ u ∈ S ∩ K, ∀ v ∈ S ∩ K, g u = g v) : Flex G (W \ A) S := by
  intro K kx lo few
  have b := restore G ns aw full kx lo few
  obtain ⟨g,hg,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 2) univ
    (S:=A ∪ K) (by simpa [rk] using b)
  have pick : ∃ i : Fin 2, ∀ u ∈ S ∩ K, g u = i := by
    by_cases ne : (S ∩ K).Nonempty
    · obtain ⟨x,hx⟩ := ne
      exact ⟨g x,fun y hy => same K kx g hg y hy x hx⟩
    · exact ⟨0,fun y hy => False.elim (ne ⟨y,hy⟩)⟩
  obtain ⟨c,hc⟩ := pick
  let f : V → Fin 2 := fun x => if g x = c then 0 else 1
  refine ⟨f,?_,fun x hx => if_pos (hc x hx)⟩
  intro x hx y hy e
  have ne := hg x (mem_union_right _ hx) y (mem_union_right _ hy) e
  unfold f
  split_ifs <;> omega

theorem bySide (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (fx : Rigid.Fixed G A) {f : V → Fin 2} (hf : TihanySeparator.Proper G A f) (i : Fin 2)
    (full : ∀ g : V → Fin 7, TihanySeparator.Proper G (W \ A) g →
      ((Side.U G A S f i).image g).card = 7) : Flex G (W \ A) (Side.U G A S f i) :=
  flex G ns aw full (fun _ _ _ hg => Side.same G fx hf i hg)

theorem byPoint (ns : ¬ Split G W 6 3) {b : V} (bw : b ∈ W)
    (full : ∀ g : V → Fin 7, TihanySeparator.Proper G (W \ {b}) g →
      ((nb G W b).image g).card = 7) : Flex G (W \ {b}) (nb G W b) := by
  refine flex G ns (singleton_subset_iff.mpr bw) full ?_
  intro K _ g hg u hu v hv
  have avoid {x : V} (h : x ∈ nb G W b ∩ K) : g b ≠ g x :=
    hg b (by simp) x (mem_union_right _ (mem_inter.mp h).2)
      ((nbMem G).mp (mem_inter.mp h).1).2
  have a := avoid hu
  have c := avoid hv
  omega
#print axioms flex
#print axioms bySide
#print axioms byPoint
end E628.Wide
