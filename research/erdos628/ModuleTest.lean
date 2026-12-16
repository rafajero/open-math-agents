import ExtraPoint
import High

/- Erdős 628. Local assessment of R3 for the (6,3) case.
   Rafael Jerônimo (@rafajero) with Codex. Uses E628-159 and E628-99.
   TihanyCompression is by @rautej1 (PR #255536) for @yuka30240's R3.
   This verifies only a structural property of a hypothetical counterexample. -/
namespace E628.ModuleTest
open Finset E628.Block TihanyCompression
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W M : Finset V}

/-- A proper homogeneous set cannot have both an internal edge and an
external neighbour. This local step does not require vertex criticality. -/
theorem noCross (rank8 : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (mw : M ⊆ W) (mo : ModuleOn G W M)
    {x y w : V} (xm : x ∈ M) (ym : y ∈ M) (xy : G.Adj x y)
    (wo : w ∈ W \ M) (wx : G.Adj w x) : False := by
  have wy := uniform G mo wo xm wx y ym
  let T : Finset V := {w,x,y}
  have tw : T ⊆ W := insert_subset (mem_sdiff.mp wo).1
    (insert_subset (mw xm) (singleton_subset_iff.mpr (mw ym)))
  have cl : G.IsClique (T : Set V) := by
    intro p hp q hq ne
    change p ∈ T at hp
    change q ∈ T at hq
    simp only [T,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | exact xy.symm | exact wx.symm | exact wy.symm
  have sz : T.card = 3 := by simp [T,wx.ne,wy.ne,xy.ne]
  obtain ⟨t,tw',xt,_,avoid⟩ := ExtraPoint.extra G rank8 ns cap tw cl sz (r:=x) (by simp [T])
  by_cases tm : t ∈ M
  · exact avoid w (by simp [T,wx.ne]) (uniform G mo wo xm wx t tm).symm
  · exact avoid y (by simp [T,xy.ne.symm]) (uniform G mo (mem_sdiff.mpr ⟨tw',tm⟩) xm xt.symm y ym)

/-- Any stable module in a vertex-critical graph has at most one vertex. -/
theorem stableSmall (crit : ∀ u ∈ W, rk G (W.erase u) < rk G W)
    (mw : M ⊆ W) (mo : ModuleOn G W M) (st : Stable G M) : M.card ≤ 1 := by
  by_contra! h
  obtain ⟨x,xm,y,ym,ne⟩ := one_lt_card.mp h
  let f : V → V := fun p => if p = x then y else p
  have sub : ∀ p ∈ W, f p ∈ W.erase x := by
    intro p pw
    by_cases e : p = x
    · simpa only [f,if_pos e] using (mem_erase.mpr ⟨ne.symm,mw ym⟩ : y ∈ W.erase x)
    · simpa only [f,if_neg e] using (mem_erase.mpr ⟨e,pw⟩ : p ∈ W.erase x)
  have edges : ∀ p ∈ W, ∀ q ∈ W, G.Adj p q → G.Adj (f p) (f q) := by
    intro p pw q qw pq
    by_cases e : p = x
    · subst p
      have out : q ∉ M := fun qm => st x xm q qm pq
      simpa only [f,if_pos rfl,if_neg pq.ne.symm] using
        (uniform G mo (mem_sdiff.mpr ⟨qw,out⟩) xm pq.symm y ym).symm
    by_cases d : q = x
    · subst q
      have out : p ∉ M := fun pm => st p pm x xm pq
      simpa only [f,if_neg e,if_pos rfl] using
        (uniform G mo (mem_sdiff.mpr ⟨pw,out⟩) xm pq y ym)
    simpa only [f,if_neg e,if_neg d] using pq
  obtain ⟨c,hc,n⟩ := best G (W.erase x)
  have bound : rk G W ≤ (W.image (c ∘ f)).card :=
    lower G (c:=c ∘ f) (fun p pw q qw pq => hc _ (sub p pw) _ (sub q qw) (edges p pw q qw pq))
  have inc : W.image (c ∘ f) ⊆ (W.erase x).image c := by
    intro _ h'
    obtain ⟨p,pw,rfl⟩ := mem_image.mp h'
    exact mem_image_of_mem _ (sub p pw)
  exact (crit x (mw xm)).not_ge (bound.trans ((card_le_card inc).trans n.le))

/-- Strengthens the module hypothesis of R3.H3 on this specific profile. -/
theorem small (rank8 : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (crit : ∀ u ∈ W, rk G (W.erase u) < rk G W)
    (mw : M ⊂ W) (mo : ModuleOn G W M) : M.card ≤ 1 := by
  apply stableSmall G crit mw.1 mo
  intro x xm y ym xy
  have anti : ∀ u ∈ M, ∀ w ∈ W \ M, ¬ G.Adj u w := by
    intro u um w wo uw
    exact noCross G rank8 ns cap mw.1 mo xm ym xy wo (uniform G mo wo um uw.symm x xm)
  have k := High.seven G rank8 crit ns mw.1 sdiff_subset ⟨x,xm⟩
    (sdiff_nonempty.mpr mw.2) disjoint_sdiff anti
  rw [union_sdiff_of_subset mw.1,sdiff_self] at k
  change 7 ≤ 0 at k
  omega
#print axioms noCross
#print axioms stableSmall
#print axioms small
open E628.Partners E628.Escape
variable {D Q : Finset V} {x y w z : V}

/-- In a retained four-clique with two vertices inside the module and
one outside, at least six vertices are absent from the retained domain. -/
theorem fourCost (rank8 : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ P ⊆ W, G.IsClique (P : Set V) → P.card ≤ 4)
    (dw : D ⊆ W) (_md : M ⊆ D) (mo : ModuleOn G D M)
    (qd : Q ⊆ D) (cq : G.IsClique (Q : Set V)) (sz : Q.card = 4)
    (xm : x ∈ M) (ym : y ∈ M) (wo : w ∈ D \ M)
    (xq : x ∈ Q) (yq : y ∈ Q) (wq : w ∈ Q) (zq : z ∈ Q)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (wz : w ≠ z) :
    6 ≤ (W \ D).card := by
  classical
  let F := fun p q => W.filter fun t => missing G Q t = {p,q}
  have outside {p q : V} (pm : p ∈ M) (qo : q ∈ D \ M) : p ≠ q :=
    fun e => (mem_sdiff.mp qo).2 (e ▸ pm)
  have cost {p q r : V} (pm : p ∈ M) (qo : q ∈ D \ M) (rm : r ∈ M)
      (pq : p ∈ Q) (qq : q ∈ Q) (rq : r ∈ Q) (pr : p ≠ r) :
      2 ≤ (F p q).card ∧ F p q ⊆ W \ D := by
    have ne := outside pm qo
    constructor
    · apply doubleCost G (a:=6) (b:=3) (by omega) (by decide)
        (qd.trans dw) cq sz cap pq qq ne
      rintro T ⟨tw,tc,ts⟩ _
      exact lowOutside G ns tw (by rw [clRank G tc,ts])
    intro t ht
    obtain ⟨tw,eq⟩ := mem_filter.mp ht
    refine mem_sdiff.mpr ⟨tw,fun td => ?_⟩
    have sees : G.Adj t r := by
      by_contra h
      have i := (missMem G).mpr ⟨rq,h⟩
      rw [eq] at i
      exact (mem_insert.mp i).elim pr.symm (fun e => outside rm qo (mem_singleton.mp e))
    by_cases tm : t ∈ M
    · have h : q ∈ missing G Q t := by rw [eq]; simp
      exact ((missMem G).mp h).2 (uniform G mo qo pm (cq qq pq ne.symm) t tm).symm
    · have h : p ∈ missing G Q t := by rw [eq]; simp
      exact ((missMem G).mp h).2 (uniform G mo (mem_sdiff.mpr ⟨td,tm⟩) rm sees p pm)
  have diff {p q r s : V} (e : p ≠ r) (f : p ≠ s) : Disjoint (F p q) (F r s) := by
    apply disjoint_left.mpr
    intro t i j
    have h := (mem_filter.mp i).2.symm.trans (mem_filter.mp j).2
    have g : p ∈ ({r,s} : Finset V) := h ▸ mem_insert_self _ _
    exact (mem_insert.mp g).elim e (fun l => f (mem_singleton.mp l))
  have a := cost xm wo ym xq wq yq xy
  have b := cost ym wo xm yq wq xq xy.symm
  have dx := outside xm wo
  have dy := outside ym wo
  have c : ∃ U : Finset V, 2 ≤ U.card ∧ U ⊆ W \ D ∧
      Disjoint U (F x w) ∧ Disjoint U (F y w) := by
    by_cases zm : z ∈ M
    · have h := cost zm wo xm zq wq xq xz.symm
      exact ⟨F z w,h.1,h.2,diff xz.symm wz.symm,diff yz.symm wz.symm⟩
    · have h := cost xm (mem_sdiff.mpr ⟨qd zq,zm⟩) ym xq zq yq xy
      have e : Disjoint (F x w) (F x z) := by
        apply disjoint_left.mpr
        intro t i j
        have eq := (mem_filter.mp i).2.symm.trans (mem_filter.mp j).2
        have g : w ∈ ({x,z} : Finset V) := by rw [← eq]; simp
        exact (mem_insert.mp g).elim dx.symm (fun l => wz (mem_singleton.mp l))
      exact ⟨F x z,h.1,h.2,e.symm,diff xy dx⟩
  obtain ⟨U,hu,sub,ux,uy⟩ := c
  have bound := card_le_card (union_subset sub (union_subset a.2 b.2))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨ux,uy⟩),
    card_union_of_disjoint (diff xy dx)] at bound
  exact (Nat.add_le_add hu (Nat.add_le_add a.1 b.1)).trans bound

/-- Even after deleting up to five vertices a module with an edge can
have no external neighbour. No criticality or minimality is needed. -/
theorem deletionCost (rank8 : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ P ⊆ W, G.IsClique (P : Set V) → P.card ≤ 4)
    (dw : D ⊆ W) (md : M ⊆ D) (mo : ModuleOn G D M)
    (xm : x ∈ M) (ym : y ∈ M) (xy : G.Adj x y)
    (wo : w ∈ D \ M) (wx : G.Adj w x) : 6 ≤ (W \ D).card := by
  have wy := uniform G mo wo xm wx y ym
  let T : Finset V := {w,x,y}
  have td : T ⊆ D := insert_subset (mem_sdiff.mp wo).1
    (insert_subset (md xm) (singleton_subset_iff.mpr (md ym)))
  have cl : G.IsClique (T : Set V) := by
    intro p hp q hq ne
    change p ∈ T at hp
    change q ∈ T at hq
    simp only [T,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | exact xy.symm | exact wx.symm | exact wy.symm
  have sz : T.card = 3 := by simp [T,wx.ne,wy.ne,xy.ne]
  have tw := td.trans dw
  have lo := lowOutside G ns tw (show 3 ≤ rk G T by rw [clRank G cl,sz])
  have many := faceDegree G (a:=6) (by omega) (by decide) tw cl sz lo
  obtain ⟨t,tw',xt,_,avoid⟩ := ExtraPoint.extra G rank8 ns cap tw cl sz (r:=x) (by simp [T])
  have away : t ∉ D := by
    intro ht
    by_cases tm : t ∈ M
    · exact avoid w (by simp [T,wx.ne]) (uniform G mo wo xm wx t tm).symm
    · exact avoid y (by simp [T,xy.ne.symm]) (uniform G mo (mem_sdiff.mpr ⟨ht,tm⟩) xm xt.symm y ym)
  by_cases has : ∃ z ∈ common G W T, z ∈ D
  · obtain ⟨z,hz,zd⟩ := has
    obtain ⟨_,zt⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
    have sub := insert_subset zd td
    have c := cliqueAdd G cl hz
    have n : (insert z T).card = 4 := by rw [card_insert_of_notMem zt,sz]
    have az : ∀ r ∈ T, r ≠ z := fun r h e => zt (e ▸ h)
    exact fourCost G rank8 ns cap dw md mo sub c n xm ym wo (by simp [T]) (by simp [T])
      (by simp [T]) (mem_insert_self _ _) xy.ne (az x (by simp [T])) (az y (by simp [T]))
      (az w (by simp [T]))
  · have sub : common G W T ⊆ W \ D := by
      intro z hz
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp ((commonMem G).mp hz).1).1,fun h => has ⟨z,hz,h⟩⟩
    have nt : t ∉ common G W T := fun h => avoid w (by simp [T,wx.ne])
      (((commonMem G).mp h).2 w (by simp [T]))
    have total := card_le_card (insert_subset (mem_sdiff.mpr ⟨tw',away⟩) sub)
    rw [card_insert_of_notMem nt] at total
    omega

#print axioms fourCost
#print axioms deletionCost

/-- A proper module of any domain obtained by at most five deletions
is stable. Criticality is used on W only, never on the retained domain. -/
theorem afterFive (rank8 : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ P ⊆ W, G.IsClique (P : Set V) → P.card ≤ 4)
    (crit : ∀ u ∈ W, rk G (W.erase u) < rk G W)
    (dw : D ⊆ W) (few : (W \ D).card ≤ 5)
    (md : M ⊂ D) (mo : ModuleOn G D M) : Stable G M := by
  intro p pm q qm pq
  have anti : ∀ u ∈ M, ∀ v ∈ D \ M, ¬ G.Adj u v := by
    intro u um v vo uv
    have cost := deletionCost G rank8 ns cap dw md.1 mo pm qm pq vo
      (uniform G mo vo um uv.symm p pm)
    omega
  have k := High.seven G rank8 crit ns (md.1.trans dw) (sdiff_subset.trans dw)
    ⟨p,pm⟩ (sdiff_nonempty.mpr md.2) disjoint_sdiff anti
  rw [union_sdiff_of_subset md.1] at k
  omega

#print axioms afterFive
end E628.ModuleTest
