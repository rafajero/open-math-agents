import VirtualOrientation
import VirtualHighScore

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.ReverseOne
open Degrees HallCut VirtualOrientation

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

/-- The second branch of the one-arc reversal: the pivot image has exactly
one predecessor, at the marked ordinary vertex, and its outgoing children
block at least two of the marked vertex's colors. -/
def IncomingWitness (D : Digraph W) (L : Finset W) (G : Digraph V) [DecidableRel G.Adj]
    (v h : V) : Prop :=
  ∃ (f : ThreeLeafPin.Copy D L (cutHost G v (univ.erase h))) (u p : ↥(Lᶜ)) (S : Finset V),
    Function.Injective f ∧ f u = v ∧ f p = h ∧ D.Adj p.val u.val ∧
    (∀ w : ↥(Lᶜ), D.Adj w.val u.val → w = p) ∧ 2 ≤ S.card ∧
    S ⊆ out G.Adj (out G.Adj univ v) h ∧
    ∀ q ∈ S, ∃ b : ↥(Lᶜ), D.Adj u.val b.val ∧ f b ≠ h ∧
      G.Adj (f b) v ∧ G.Adj (f b) q

/-- Reverse only the arc of a marked ordinary vertex. Under failure of
pinning, either a different ordinary vertex has the full high-score
certificate or the copy exposes a one-input vertex with an outgoing cover. -/
theorem reversed_arc_alternative {n : ℕ} (hn : 4 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (two : L.card = 2) (P : LeafPlan D L) (pure : ∀ l, P.sink l = true)
    (i j : L) (diff : P.parent i ≠ P.parent j) (v : V) (four : #(out G.Adj univ v) = 4)
    (one : ∀ u : ↥(Lᶜ), (∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val) → #(out D.Adj Lᶜ u.val) = 1)
    (h : V) (wide : 3 ≤ #(out G.Adj (out G.Adj univ v) h))
    (bad : ¬ HasPinnedSink D G v) :
    (∃ (u y : ↥(Lᶜ)) (z : V), (∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val) ∧ D.Adj u.val y.val ∧
      z ≠ h ∧ G.Adj z v ∧ 3 ≤ #(out G.Adj (out G.Adj univ v) z) ∧
      n + #(out D.Adj Lᶜ y.val) ≤ #(out G.Adj univ z)) ∨ IncomingWitness D L G v h := by
  classical
  obtain ⟨f,u,C,fi,zone,uv,sub,three,conf⟩ := three_incompatible hn ih pat tree host tour exc
    two P pure i j diff v four bad (univ.erase h)
  let Q := out G.Adj univ v
  have outEdge (b : ↥(Lᶜ)) (ub : D.Adj u.val b.val) : f b ≠ v ∧ f b ≠ h := by
    have a := f.map_adj' (u:=u) (v:=b) ub
    simpa only [cutHost,uv,if_pos,mem_erase,mem_univ,and_true] using a
  have inEdge (b : ↥(Lᶜ)) (bu : D.Adj b.val u.val) : f b = h := by
    have a := f.map_adj' (u:=b) (v:=u) bu
    by_cases bv : f b = v
    · exact ((cut_tournament tour v (univ.erase h)).1 v (by simpa only [bv,uv] using a)).elim
    · simpa only [cutHost,bv,if_false,uv,if_true,mem_erase,mem_univ,and_true,not_not] using a
  have outWin (b : ↥(Lᶜ)) (ub : D.Adj u.val b.val) {q : V} (qQ : q ∈ Q)
      (no : ¬ G.Adj q (f b)) : G.Adj (f b) q := by
    have ordinary := (zone b).resolve_left (outEdge b ub).1
    have vq := (mem_filter.mp qQ).2
    have bq : f b ≠ q := fun e =>
      (tour.2 (f b) v (outEdge b ub).1).mp ordinary (e.symm ▸ vq)
    exact (tour.2 _ _ bq).mpr no
  by_cases source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val
  · left
    obtain ⟨x,hx⟩ := card_eq_one.mp (one u source)
    have xin := mem_filter.mp (hx.symm ▸ mem_singleton_self x)
    let y : ↥(Lᶜ) := ⟨x,xin.1⟩
    have uy : D.Adj u.val y.val := xin.2
    have single (b : ↥(Lᶜ)) (ub : D.Adj u.val b.val) : b = y :=
      Subtype.ext (mem_singleton.mp (hx ▸ mem_filter.mpr ⟨b.property,ub⟩))
    have yv := (zone y).resolve_left (outEdge y uy).1
    have covered : C ⊆ out G.Adj Q (f y) := by
      intro q qC
      obtain ⟨b,⟨ub,no⟩ | ⟨bu,no⟩⟩ := conf q qC
      · exact mem_filter.mpr ⟨sub qC,single b ub ▸ outWin b ub (sub qC) no⟩
      · exact (source b bu).elim
    have colors := three.trans (card_le_card covered)
    let g : ThreeLeafPin.Copy D L (VirtualSource.virtual G v) := ⟨f,by
      intro a b ab
      have bv : f b ≠ v := fun e => source a (fi (e.trans uv.symm) ▸ ab)
      have cut := f.map_adj' (u:=a) (v:=b) ab
      change f b ≠ v ∧ (f a = v ∨ G.Adj (f a) (f b))
      refine ⟨bv,?_⟩
      by_cases av : f a = v
      · exact Or.inl av
      · exact Or.inr (by simpa [cutHost,av,bv] using cut)⟩
    obtain ⟨q,qQ⟩ := card_pos.mp (show 0 < Q.card by rw [show Q.card = 4 from four]; decide)
    have free (z : V) (zv : G.Adj z v) (fresh : z ∉ coreImage (fun a => g a)) : G.Adj (g y) z := by
      have yz : g y ≠ z := fun e => fresh (e ▸ mem_image_of_mem (fun a => g a) (mem_univ y))
      apply (tour.2 _ _ yz).mpr
      intro zy
      apply VirtualSource.fresh_ordinary_cannot_repair (by omega) tour exc two P pure i j diff
        v q (mem_filter.mp qQ).2 bad g fi zone z zv fresh
      intro a b av ab
      have au := fi (av.trans uv.symm)
      exact (single b (au ▸ ab)).symm ▸ zy
    exact ⟨u,y,f y,source,uy,(outEdge y uy).2,yv,colors,VirtualSource.virtual_child_score hn pat host tour
      two v four g fi zone u y uv yv colors free⟩
  · right
    push Not at source
    obtain ⟨p,pu⟩ := source
    let H := out G.Adj Q h
    have both : C ∪ H ⊆ Q := union_subset sub (filter_subset _ _)
    have bound := card_le_card both
    have sum := card_union_add_card_inter C H
    have qs : Q.card = 4 := four
    have hs : 3 ≤ H.card := wide
    refine ⟨f,u,p,C ∩ H,fi,uv,inEdge p pu,pu,fun w wu => fi ((inEdge w wu).trans (inEdge p pu).symm),
      by omega,inter_subset_right,?_⟩
    intro q qS
    obtain ⟨qC,qH⟩ := mem_inter.mp qS
    obtain ⟨b,⟨ub,no⟩ | ⟨bu,no⟩⟩ := conf q qC
    · exact ⟨b,ub,(outEdge b ub).2,(zone b).resolve_left (outEdge b ub).1,outWin b ub (sub qC) no⟩
    · exact (no ((inEdge b bu).symm ▸ (mem_filter.mp qH).2)).elim

private theorem one_input (u p : ↥(Lᶜ)) (pu : D.Adj p.val u.val)
    (only : ∀ w : ↥(Lᶜ), D.Adj w.val u.val → w = p) : #(inc D.Adj Lᶜ u.val) = 1 := by
  apply card_eq_one.mpr
  refine ⟨p.val,?_⟩
  ext a
  simp only [inc,mem_filter,mem_singleton]
  exact ⟨fun h => congrArg (fun w : ↥(Lᶜ) => w.val) (only ⟨a,h.1⟩ h.2),
    fun e => e.symm ▸ ⟨p.property,pu⟩⟩

/-- If a vertex of indegree one has at most one child, the incoming branch
needs one other ordinary vertex beating two of the marked colors. Otherwise
the copy exhibits a vertex with indegree one and at least two children. -/
theorem incoming_requires_branch_or_shared_colors (v h : V)
    (witness : IncomingWitness D L G v h) :
    (∃ u : ↥(Lᶜ), #(inc D.Adj Lᶜ u.val) = 1 ∧ 2 ≤ #(out D.Adj Lᶜ u.val)) ∨
    (∃ z : V, z ≠ h ∧ G.Adj z v ∧ 2 ≤ #(out G.Adj (out G.Adj (out G.Adj univ v) h) z)) := by
  classical
  obtain ⟨f,u,p,S,_,_,_,pu,only,large,sub,cover⟩ := witness
  have single := one_input u p pu only
  by_cases many : 2 ≤ #(out D.Adj Lᶜ u.val)
  · exact Or.inl ⟨u,single,many⟩
  right
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,ub,bh,bv,_⟩ := cover q hq
  have atMost : #(out D.Adj Lᶜ u.val) ≤ 1 := by omega
  have bu : b.val ∈ out D.Adj Lᶜ u.val := mem_filter.mpr ⟨b.property,ub⟩
  refine ⟨f b,bh,bv,large.trans (card_le_card ?_)⟩
  intro t ht
  obtain ⟨c,uc,_,_,ct⟩ := cover t ht
  have eq : b = c := Subtype.ext ((card_le_one.mp atMost) _ bu _ (mem_filter.mpr ⟨c.property,uc⟩))
  exact mem_filter.mpr ⟨sub ht,eq.symm ▸ ct⟩

/-- A unique high ordinary vertex can survive the first virtual source
test. When every vertex of indegree one in the pruning is terminal, the
one-arc reversal rules out that remaining exception as well. -/
theorem pin_of_one_high_and_terminal_inputs {n : ℕ} (hn : 4 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (two : L.card = 2) (P : LeafPlan D L) (pure : ∀ l, P.sink l = true)
    (i j : L) (diff : P.parent i ≠ P.parent j) (v : V) (four : #(out G.Adj univ v) = 4)
    (one : ∀ u : ↥(Lᶜ), (∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val) → #(out D.Adj Lᶜ u.val) = 1)
    (terminal : ∀ u : ↥(Lᶜ), #(inc D.Adj Lᶜ u.val) = 1 → #(out D.Adj Lᶜ u.val) = 0)
    (cap : #((inc G.Adj univ v).filter (fun z =>
      3 ≤ #(out G.Adj (out G.Adj univ v) z) ∧ n ≤ #(out G.Adj univ z))) ≤ 1) :
    HasPinnedSink D G v := by
  by_contra bad
  obtain ⟨_,_,h,_,_,hv,hw,hi⟩ := VirtualSource.high_ordinary_of_unique_source_child
    hn ih pat tree host tour exc two P pure i j diff v four one bad
  rcases reversed_arc_alternative hn ih pat tree host tour exc two P pure i j diff v four one h hw bad with
    ⟨_,_,z,_,_,zh,zv,zw,zi⟩ | ⟨f,u,p,S,_,_,_,pu,only,large,_,cover⟩
  · exact zh ((card_le_one.mp cap) z
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,zv⟩,zw,by omega⟩) h
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv⟩,hw,by omega⟩))
  · obtain ⟨q,hq⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨b,ub,_⟩ := cover q hq
    have pos := card_pos.mpr (show (out D.Adj Lᶜ u.val).Nonempty from
      ⟨b.val,mem_filter.mpr ⟨b.property,ub⟩⟩)
    rw [terminal u (one_input u p pu only)] at pos
    omega

/-- A second sufficient class permits nonterminal vertices with one input
and one child. The marked high vertex and each other ordinary vertex may
have at most one common win inside the quartet. -/
theorem pin_of_small_quartet_overlap {n : ℕ} (hn : 4 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (two : L.card = 2) (P : LeafPlan D L) (pure : ∀ l, P.sink l = true)
    (i j : L) (diff : P.parent i ≠ P.parent j) (v : V) (four : #(out G.Adj univ v) = 4)
    (one : ∀ u : ↥(Lᶜ), (∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val) → #(out D.Adj Lᶜ u.val) = 1)
    (nonbranch : ∀ u : ↥(Lᶜ), #(inc D.Adj Lᶜ u.val) = 1 → #(out D.Adj Lᶜ u.val) ≤ 1)
    (h : V) (wide : 3 ≤ #(out G.Adj (out G.Adj univ v) h))
    (overlap : ∀ z, z ≠ h → G.Adj z v → #(out G.Adj (out G.Adj (out G.Adj univ v) h) z) ≤ 1) :
    HasPinnedSink D G v := by
  by_contra bad
  rcases reversed_arc_alternative hn ih pat tree host tour exc two P pure i j diff v four one h wide bad
    with ⟨_,_,z,_,_,zh,zv,zw,zi⟩ | witness
  · let Q := out G.Adj univ v
    let H := out G.Adj Q h
    let Z := out G.Adj Q z
    have cover : Z ∪ H ⊆ Q := union_subset (filter_subset _ _) (filter_subset _ _)
    have bound := card_le_card cover
    have sum := card_union_add_card_inter Z H
    have eq : Z ∩ H = out G.Adj H z := by
      ext x
      simp [Z,H,out,and_left_comm,and_comm,and_assoc]
    have small := overlap z zh zv
    change #(out G.Adj H z) ≤ 1 at small
    rw [←eq] at small
    change 3 ≤ Z.card at zw
    change 3 ≤ H.card at wide
    change Q.card = 4 at four
    omega
  · rcases incoming_requires_branch_or_shared_colors v h witness with ⟨u,ui,uo⟩ | ⟨z,zh,zv,col⟩
    · have := nonbranch u ui
      omega
    · have := overlap z zh zv
      omega

#print axioms pin_of_small_quartet_overlap
#print axioms incoming_requires_branch_or_shared_colors
#print axioms pin_of_one_high_and_terminal_inputs
#print axioms reversed_arc_alternative
end SumnerLowDegree.ReverseOne
