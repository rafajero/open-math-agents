import FanSaturation
import SingleCenterPacking

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.ArmCenter
open Degrees

/-- Strong connectivity rules out the extremal two-block tournament at the
critical order for a center with prescribed positive in- and outdegrees. -/
theorem exists_center_at_boundary
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (tour : G.IsTournament) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (size : Fintype.card V + 2 = 2*a + 2*b)
    (incoming : ∀ H : Finset V, H.Nonempty → H ≠ univ →
      ∃ u ∈ H, ∃ v ∉ H, G.Adj v u) :
    ∃ x, a ≤ #(out G.Adj univ x) ∧ b ≤ #(inc G.Adj univ x) := by
  classical
  by_contra absent
  have missing : ¬ ∃ x ∈ (univ : Finset V),
      a ≤ #(out G.Adj univ x) ∧ b ≤ #(inc G.Adj univ x) := by
    rintro ⟨x, _, hx⟩
    exact absent ⟨x, hx⟩
  obtain ⟨L, _, H, _, cover, dis, sizeL, sizeH, _, _, cross⟩ :=
    FanSaturation.partition_of_missing_center tour univ ha hb (by simpa using size) missing
  obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < L.card)
  have proper : H ≠ univ := by
    intro eq
    exact disjoint_left.mp dis hl (eq.symm ▸ mem_univ l)
  obtain ⟨u, hu, v, hv, vu⟩ := incoming H (card_pos.mp (by omega)) proper
  have vL := (mem_union.mp (cover.symm ▸ mem_univ v)).resolve_right hv
  have ne : u ≠ v := fun h => hv (h ▸ hu)
  exact (tour.2 u v ne).mp (cross u hu v vL) vu

#print axioms exists_center_at_boundary

/-- Both directional budgets may total the full order of the tree in a
strongly connected host.  This permits one extra position for packing. -/
theorem embeds_of_center_with_one_extra
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 2 ≤ n) (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (incoming : ∀ H : Finset V, H.Nonempty → H ≠ univ →
      ∃ u ∈ H, ∃ v ∉ H, G.Adj v u)
    (B C : Finset W) (z : W) (part : B ∪ C = univ.erase z) (dis : Disjoint B C)
    (cross : ∀ a ∈ B, ∀ b ∈ C, ¬ D.Adj a b ∧ ¬ D.Adj b a)
    (toCenter : ∀ a, D.Adj a z → a ∈ B) (fromCenter : ∀ a, D.Adj z a → a ∈ C)
    {i o : ℕ} (ip : 0 < i) (op : 0 < o) (total : i+o=n)
    (roomB : FanResidual.FitsAvailableRoom D B i)
    (roomC : FanResidual.FitsAvailableRoom D C o) : Embeds D G := by
  classical
  obtain ⟨x, outRoom, inRoom⟩ := exists_center_at_boundary tour op ip (by omega) incoming
  have monotone (A : Finset W) {a b : ℕ} (fits : FanResidual.FitsAvailableRoom D A a)
      (le : a ≤ b) : FanResidual.FitsAvailableRoom D A b := by
    intro S sub pos
    obtain ⟨T, ts, ne, room, sep⟩ := fits S sub pos
    exact ⟨T, ts, ne, room.trans le, sep⟩
  obtain ⟨f,fi⟩ := SingleCenterPacking.pack_at_center ih tree tour univ B C ⟨z,mem_univ z⟩
    part dis cross (fun a => toCenter a.val) (fun a => fromCenter a.val) (by simp [pat])
    univ x (mem_univ x) (monotone B roomB inRoom) (monotone C roomC outRoom)
  let g : D →g G := ⟨fun a => (f ⟨a,mem_univ a⟩).val,
    fun {a b} arc => f.map_adj' (u := ⟨a,mem_univ a⟩) (v := ⟨b,mem_univ b⟩) arc⟩
  exact ⟨g,fun _ _ eq => congrArg Subtype.val (fi (Subtype.ext eq))⟩

#print axioms embeds_of_center_with_one_extra

end SumnerLowDegree.ArmCenter
