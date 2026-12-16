import LinkFace
/- Erdős 628 P59. Rafael Jerônimo (@rafajero) with Codex. Auxiliary. -/
namespace E628.Link
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A B H : Finset V} {u v z x y : V}

open E628.ActiveLayer (active)
variable [Fintype V] {W P S L : Finset V} {r s : V}

/-- There are at least 27 distinct neighbours on triangles through r. -/
theorem face (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (pw : P ⊆ W) (cl : G.IsClique (P : Set V)) (sz : P.card = 3) (rp : r ∈ P)
    (bound : ∀ x ∈ W, G.Adj r x → (∃ y ∈ W, G.Adj r y ∧ G.Adj y x) → x ∈ T) :
    27 ≤ T.card := by
  obtain ⟨t,tw,rt,wit,_⟩ := ExtraPoint.extra G rank ns cap pw cl sz rp
  have pos : (active G W r).Nonempty := ⟨t,(ActiveLayer.mem G).mpr ⟨tw,rt,wit⟩⟩
  have sub : active G W r ⊆ T := by
    intro x hx
    obtain ⟨xw,rx,e⟩ := (ActiveLayer.mem G).mp hx
    exact bound x xw rx e
  exact (twentySeven G (systemOf G rank ns cap (pw rp)) pos).trans (card_le_card sub)

/-- Existence of a split is
classical, with no assumption of minimality or connectivity. -/
theorem smallLink (rank : rk G W = 8)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (rw' : r ∈ W) (ne : (active G W r).Nonempty) (sm : (active G W r).card ≤ 26) :
    Split G W 6 3 := by
  by_contra ns
  exact absurd sm (by have := twentySeven G (systemOf G rank ns cap rw') ne;omega)

theorem lowDegree (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (rw' : r ∈ W) (sm : (nb G W r).card ≤ 26) : Stable G (nb G W r) := by
  intro x hx y hy xy
  obtain ⟨xw,rx⟩ := (nbMem G).mp hx
  obtain ⟨yw,ry⟩ := (nbMem G).mp hy
  have sub : active G W r ⊆ nb G W r := by
    intro t ht
    obtain ⟨tw,rt,_⟩ := (ActiveLayer.mem G).mp ht
    exact (nbMem G).mpr ⟨tw,rt⟩
  exact ns (smallLink G rank cap rw' ⟨y,(ActiveLayer.mem G).mpr ⟨yw,ry,x,xw,rx,xy⟩⟩
    ((card_le_card sub).trans sm))

theorem inEveryCore (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (rw' : r ∈ W) (hs : S = nb G W r) (st : Stable G S)
    (he : H = W \ insert r S) (rh : rk G H = 7) (ss : s ∈ S)
    (ne : (active G W s).Nonempty) (lh : L ⊆ H) (big : 7 ≤ rk G L) :
    27 ≤ (nb G L s).card := by
  have sw := included G (hs ▸ ss : s ∈ nb G W r)
  have bound := ActiveLayer.locked G rank ns rw' hs st he rh ss L lh big
  have sub : active G W s ⊆ nb G L s :=
    fun _ i => (nbMem G).mpr ⟨bound i,((ActiveLayer.mem G).mp i).2.1⟩
  exact (twentySeven G (systemOf G rank ns cap sw) ne).trans (card_le_card sub)

#print axioms face
#print axioms smallLink
#print axioms lowDegree
#print axioms inEveryCore
end E628.Link
