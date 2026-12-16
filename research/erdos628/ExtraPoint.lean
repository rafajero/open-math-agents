import TriangleDegree
/- Erdős 628 P51. Rafael Jerônimo (@rafajero) with Codex.
   Apply the double-omission count of Escape to a prescribed triangle
   corner and any one of its four-clique extensions. -/
namespace E628.ExtraPoint
open Finset E628.Block E628.Partners E628.Escape
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W P : Finset V} {r z : V}

theorem witnesses (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (pw : P ⊆ W) (cl : G.IsClique (P : Set V)) (sz : P.card = 3) (rp : r ∈ P)
    (hz : z ∈ common G W P) :
    2 ≤ (W.filter fun t => missing G (insert z P) t = P.erase r).card := by
  obtain ⟨zw,zp⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (show (P.erase r).card = 2 by
    rw [card_erase_of_mem rp,sz])
  have sub : P.erase r ⊆ insert z P := (erase_subset _ _).trans (subset_insert _ _)
  rw [eq] at sub ⊢
  apply doubleCost G (a:=6) (b:=3) (by omega) (by decide)
    (insert_subset zw pw) (cliqueAdd G cl hz) (by rw [card_insert_of_notMem zp,sz])
    cap (sub (by simp)) (sub (by simp)) ne
  rintro D ⟨dw,dc,ds⟩ _
  exact lowOutside G ns dw (by rw [clRank G dc,ds])

theorem extra (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (pw : P ⊆ W) (cl : G.IsClique (P : Set V)) (sz : P.card = 3) (rp : r ∈ P) :
    ∃ t ∈ W, G.Adj r t ∧ (∃ y ∈ W, G.Adj r y ∧ G.Adj y t) ∧
      (∀ y ∈ P.erase r, ¬ G.Adj t y) := by
  have lo := lowOutside G ns pw (show 3 ≤ rk G P by rw [clRank G cl,sz])
  have h := faceDegree G (a:=6) (by omega) (by decide) pw cl sz lo
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (common G W P).card by omega)
  obtain ⟨zw,zp⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
  have b := witnesses G rank ns cap pw cl sz rp hz
  obtain ⟨t,ht⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) b)
  obtain ⟨tw,eq⟩ := mem_filter.mp ht
  have sees {a : V} (inQ : a ∈ insert z P) (out : a ∉ P.erase r) : G.Adj a t := by
    by_contra no
    exact out (eq ▸ (missMem G).mpr ⟨inQ,fun e => no e.symm⟩)
  refine ⟨t,tw,sees (mem_insert_of_mem rp) (notMem_erase _ _),
    ⟨z,zw,(((commonMem G).mp hz).2 r rp).symm,
      sees (mem_insert_self _ _) (fun m => zp (mem_erase.mp m).2)⟩,?_⟩
  intro y hy
  exact ((missMem G).mp (eq.symm ▸ hy : y ∈ missing G (insert z P) t)).2

#print axioms witnesses
#print axioms extra
end E628.ExtraPoint
