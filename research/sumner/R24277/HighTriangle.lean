import PrescribedCut
import VirtualHighScore
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.HighTriangle
open Degrees HallCut
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

/-- Ordinary vertices beating three colors and meeting the prescribed score. -/
def candidates (G : Digraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) : Finset V :=
  (inc G.Adj univ v).filter fun x => 3 ≤ #(out G.Adj (out G.Adj univ v) x) ∧ k ≤ #(out G.Adj univ x)

/-- For a prescribed source with unique child, every ordinary vertex is
beaten by a possible image of that child. The same image has at least
three quartet wins and the full score from the free ordinary positions. -/
theorem high_child_beats_each_ordinary {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (two : L.card = 2) (P : LeafPlan D L) (pure : ∀ l, P.sink l = true)
    (i j : L) (diff : P.parent i ≠ P.parent j) (v : V) (four : #(out G.Adj univ v) = 4)
    (u y : ↥(Lᶜ)) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val) (uy : D.Adj u.val y.val)
    (single : ∀ b : ↥(Lᶜ), D.Adj u.val b.val → b = y)
    (bad : ¬ HasPinnedSink D G v) (z : V) (zv : G.Adj z v) :
    ∃ f : ThreeLeafPin.Copy D L (VirtualSource.virtual G v), Function.Injective f ∧ f u = v ∧
      (∀ a, f a ≠ z) ∧ f y ∈ candidates G v (n + #(out D.Adj Lᶜ y.val)) ∧ G.Adj (f y) z := by
  classical
  have zn : z ≠ v := fun e => tour.1 v (by simpa only [e] using zv)
  obtain ⟨f,fi,uv,zone,miss⟩ := PrescribedCut.copy_at_source hn ih pat tree host tour two v four.le u source z zn
  have unique := VirtualSource.unique_repair_color (by omega : 3 ≤ n) tour exc two P pure i j diff v bad f fi zone
  have ea : f y ≠ v ∧ (f u = v ∨ G.Adj (f u) (f y)) := f.map_adj' uy
  have yv := (zone y).resolve_left ea.1
  have repairable (c : V) (cy : G.Adj c (f y)) (a b : ↥(Lᶜ)) (av : f a = v)
      (ab : D.Adj a.val b.val) : G.Adj c (f b) :=
    (single b (fi (av.trans uv.symm) ▸ ab)).symm ▸ cy
  have colors : 3 ≤ #(out G.Adj (out G.Adj univ v) (f y)) := by
    have result := ColorCover.three_colors_covered tour v four {f y}
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,yv⟩))
      (fun p t vp vt hp ht => unique p t vp vt
        (repairable p (hp _ (mem_singleton_self _))) (repairable t (ht _ (mem_singleton_self _))))
    simpa using result
  obtain ⟨q,qQ⟩ := card_pos.mp (show 0 < #(out G.Adj univ v) by omega)
  have free (x : V) (xv : G.Adj x v) (fresh : x ∉ coreImage (fun a => f a)) : G.Adj (f y) x := by
    have ne : f y ≠ x := fun e => fresh (e ▸ mem_image_of_mem (fun a => f a) (mem_univ y))
    exact (tour.2 _ _ ne).mpr (fun xy => VirtualSource.fresh_ordinary_cannot_repair (by omega) tour exc two P
      pure i j diff v q (mem_filter.mp qQ).2 bad f fi zone x xv fresh (repairable x xy))
  have zFresh : z ∉ coreImage (fun a => f a) := by
    intro t
    obtain ⟨a,_,eq⟩ := mem_image.mp t
    exact miss a eq
  exact ⟨f,fi,uv,miss,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,yv⟩,colors,
    VirtualSource.virtual_child_score (by omega) pat host tour two v four f fi zone u y uv yv colors free⟩,
    free z zv zFresh⟩

/-- The high ordinary vertices contain a directed triangle, for every
prescribed source of retained outdegree one. -/
theorem high_triangle_of_failed_pin {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (two : L.card = 2) (P : LeafPlan D L) (pure : ∀ l, P.sink l = true)
    (i j : L) (diff : P.parent i ≠ P.parent j) (v : V) (four : #(out G.Adj univ v) = 4)
    (u y : ↥(Lᶜ)) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val) (uy : D.Adj u.val y.val)
    (single : ∀ b : ↥(Lᶜ), D.Adj u.val b.val → b = y)
    (bad : ¬ HasPinnedSink D G v) :
    let H := candidates G v (n + #(out D.Adj Lᶜ y.val))
    ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  classical
  let H := candidates G v (n + #(out D.Adj Lᶜ y.val))
  have pred (z : V) (zv : G.Adj z v) : ∃ w ∈ H, G.Adj w z := by
    obtain ⟨f,_,_,_,high,edge⟩ := high_child_beats_each_ordinary hn ih pat tree host tour exc
      two P pure i j diff v four u y source uy single bad z zv
    exact ⟨f y,high,edge⟩
  have split := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host,four] at split
  obtain ⟨z,zh⟩ := card_pos.mp (show 0 < #(inc G.Adj univ v) by omega)
  obtain ⟨w,wh,_⟩ := pred z (mem_filter.mp zh).2
  let Gr : Digraph V := ⟨fun a b => G.Adj b a⟩
  let _ : DecidableRel Gr.Adj := fun a b => inferInstanceAs (Decidable (G.Adj b a))
  obtain ⟨a,ah,b,bh,c,ch,ba,cb,ac⟩ := FilteredFanWitness.triangle_of_every_vertex_has_successor (G:=Gr)
    (Reversal.reverseTour G.Adj tour) H ⟨w,wh⟩ (fun t ht => pred t (mem_filter.mp (mem_filter.mp ht).1).2)
  exact ⟨a,ah,c,ch,b,bh,ac,cb,ba⟩

/-- Two exceptional ordinary vertices are insufficient to prevent pinning
when one prescribed source of the double pruning has a unique child. -/
theorem pin_of_at_most_two_high {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (two : L.card = 2) (P : LeafPlan D L) (pure : ∀ l, P.sink l = true)
    (i j : L) (diff : P.parent i ≠ P.parent j) (v : V) (four : #(out G.Adj univ v) = 4)
    (u y : ↥(Lᶜ)) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val) (uy : D.Adj u.val y.val)
    (single : ∀ b : ↥(Lᶜ), D.Adj u.val b.val → b = y)
    (cap : #(candidates G v (n + #(out D.Adj Lᶜ y.val))) ≤ 2) : HasPinnedSink D G v := by
  by_contra bad
  have tri := high_triangle_of_failed_pin hn ih pat tree host tour exc two P pure i j diff v four
    u y source uy single bad
  have lower := FilteredFanWitness.three_of_triangle tour _ tri
  omega

/-- An original source leaf supplies the prescribed source above. If its
sole neighbor had been deleted, its isolated position would admit every
color repair, contradicting failure of pinning. -/
theorem triangle_from_source_leaf {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (two : L.card = 2) (P : LeafPlan D L) (pure : ∀ l, P.sink l = true)
    (i j : L) (diff : P.parent i ≠ P.parent j) (v : V) (four : #(out G.Adj univ v) = 4)
    (s p : W) (sp : D.Adj s p) (noIn : ∀ w, ¬ D.Adj w s)
    (only : ∀ w, D.Adj s w → w = p) (bad : ¬ HasPinnedSink D G v) :
    let H := candidates G v (n + #(out D.Adj Lᶜ p))
    ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  classical
  have sc : s ∈ Lᶜ := mem_compl.mpr fun hs =>
    (sink_of_plan P ⟨s,hs⟩ (pure ⟨s,hs⟩)).2 p sp
  let u : ↥(Lᶜ) := ⟨s,sc⟩
  have source (w : ↥(Lᶜ)) : ¬ D.Adj w.val u.val := noIn w.val
  by_cases pc : p ∈ Lᶜ
  · let y : ↥(Lᶜ) := ⟨p,pc⟩
    exact high_triangle_of_failed_pin hn ih pat tree host tour exc two P pure i j diff v four
      u y source sp (fun b ub => Subtype.ext (only b.val ub)) bad
  · obtain ⟨q,qQ,r,rQ,qr⟩ := one_lt_card.mp (show 1 < #(out G.Adj univ v) by omega)
    have vq := (mem_filter.mp qQ).2
    obtain ⟨f,fi,uv,zone,_⟩ := PrescribedCut.copy_at_source hn ih pat tree host tour two v four.le u
      source q (fun e => tour.1 v (e ▸ vq))
    have wins (c : V) (a b : ↥(Lᶜ)) (av : f a = v) (ab : D.Adj a.val b.val) :
        G.Adj c (f b) := by
      have ub : D.Adj u.val b.val := fi (av.trans uv.symm) ▸ ab
      exact (pc (only b.val ub ▸ b.property)).elim
    exact (qr (VirtualSource.unique_repair_color (by omega) tour exc two P pure i j diff v bad f fi zone
      q r vq (mem_filter.mp rQ).2 (wins q) (wins r))).elim

#print axioms triangle_from_source_leaf
#print axioms high_child_beats_each_ordinary
#print axioms high_triangle_of_failed_pin
#print axioms pin_of_at_most_two_high
end SumnerLowDegree.HighTriangle
