import LinkEdge
/- Erdős 628 P59. Rafael Jerônimo (@rafajero) with Codex. Auxiliary. -/
namespace E628.Link
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A B H : Finset V} {u v z x y : V}

open E628.ActiveLayer (active)
variable [Fintype V] {W : Finset V} {r : V}
theorem exterior (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (rw' : r ∈ W) (xh : x ∈ active G W r) (yx : y ∈ nb G (active G W r) x) :
    (∀ z ∈ nb G (nb G (active G W r) x) y,
      2 ≤ (nb G (outside G (active G W r) x y) z).card) ∧
    (∀ w ∈ outside G (active G W r) x y,
      ∃ z ∈ nb G (nb G (active G W r) x) y, ¬ G.Adj z w) := by
  rw [atFace G xh]
  obtain ⟨xw,rx,_⟩ := (ActiveLayer.mem G).mp xh
  obtain ⟨yw,ry,_⟩ := (ActiveLayer.mem G).mp (included G yx)
  have xy := ((nbMem G).mp yx).2
  let P := insert y ({r,x} : Finset V)
  have pw : P ⊆ W := insert_subset yw (insert_subset rw' (singleton_subset_iff.mpr xw))
  have rp : r ∈ P := by simp [P]
  have xp : x ∈ P.erase r := mem_erase.mpr ⟨rx.ne.symm,by simp [P]⟩
  have yp : y ∈ P.erase r := mem_erase.mpr ⟨ry.ne.symm,by simp [P]⟩
  rw [atEdge G xh] at yx
  have pc := cliqueAdd G (EdgeHull.pair G rx) yx
  have sz : P.card = 3 := by
    unfold P
    rw [card_insert_of_notMem (mem_sdiff.mp ((commonMem G).mp yx).1).2,
      card_pair rx.ne]
  constructor
  · intro z hz
    obtain ⟨zw,zp⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
    apply (ExtraPoint.witnesses G rank ns cap pw pc sz rp hz).trans
    apply card_le_card
    intro t ht
    obtain ⟨tw,eq⟩ := mem_filter.mp ht
    have sees {a : V} (i : a ∈ insert z P) (n : a ∉ P.erase r) : G.Adj a t := by
      by_contra no
      exact n (eq ▸ (missMem G).mpr ⟨i,fun e => no e.symm⟩)
    have misses (a) (i : a ∈ P.erase r) : ¬ G.Adj t a :=
      ((missMem G).mp (eq.symm ▸ i : a ∈ missing G (insert z P) t)).2
    have zt := sees (mem_insert_self _ _) (fun m => zp (mem_erase.mp m).2)
    have ti : t ∈ active G W r := (ActiveLayer.mem G).mpr ⟨tw,
      sees (mem_insert_of_mem rp) (notMem_erase _ _),z,zw,(((commonMem G).mp hz).2 r rp).symm,zt⟩
    exact (nbMem G).mpr ⟨mem_sdiff.mpr ⟨ti,fun a => (mem_union.mp a).elim
      (fun i => misses x xp ((nbMem G).mp i).2.symm)
      (fun i => misses y yp ((nbMem G).mp i).2.symm)⟩,zt⟩
  intro w hw
  obtain ⟨wh,nt⟩ := mem_sdiff.mp hw
  obtain ⟨ww,rw'',_⟩ := (ActiveLayer.mem G).mp wh
  have wp : w ∉ P := by
    intro i
    rcases mem_insert.mp i with wy|i
    · exact nt (mem_union_left _ ((nbMem G).mpr ⟨wh,wy.symm ▸ xy⟩))
    rcases mem_insert.mp i with wr|i
    · exact rw''.ne.symm wr
    exact nt (mem_union_right _ ((nbMem G).mpr ⟨wh,(mem_singleton.mp i).symm ▸ xy.symm⟩))
  have lo := lowOutside G ns pw (show 3 ≤ rk G P by rw [clRank G pc,sz])
  obtain ⟨z,hz,wz⟩ := FaceEscape.evade G (a:=6) (by omega) (by decide) pw pc sz lo
    (mem_sdiff.mpr ⟨ww,wp⟩)
  exact ⟨z,hz,fun e => wz e.symm⟩

theorem systemOf (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (rw' : r ∈ W) :
    System G (active G W r) := by
  have a := fun x hx => edgeInfo G rank ns cap rw' (x:=x) hx
  have b := fun x hx y hy => exterior G rank ns cap rw' (x:=x) hx (y:=y) hy
  exact ⟨fun x i => (a x i).1,fun x i => (a x i).2.1,fun x i => (a x i).2.2.1,
    fun x i => (a x i).2.2.2,fun x i y j => (b x i y j).1,fun x i y j => (b x i y j).2⟩

#print axioms exterior
#print axioms systemOf
end E628.Link
