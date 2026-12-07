import EightLeaves
open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open Sumner.Eight
namespace Sumner.Seven.Five
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj]

omit [Fintype W] [DecidableEq W] in
private theorem walkClosed {S : Finset W} (closed : ∀ x ∈ S, ∀ y, T.Adj x y → y ∈ S)
    {x y : W} (p : T.Walk x y) (hx : x ∈ S) : y ∈ S := by
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih (closed _ hx _ e)

theorem regrowFive (ht : T.IsTree) (ho : D.IsOrientation T) (hs : semi G (Fintype.card W+1)) (t : G.IsTournament)
    (M : Finset W) (mc : M.card=5)
    (r : W) (S : Finset W) (hr : r ∈ S)
    (conn : ∀ x ∈ S, ∃ p : T.Walk r x, ∀ z ∈ p.support, z ∈ S)
    (g : W → V) (inj : Set.InjOn g (↑S : Set W))
    (clean : M⊆S → ∀ A, five G A → ¬∀ w∈M, g w∈A)
    (edges : ∀ x ∈ S, ∀ y ∈ S, D.Adj x y → G.Adj (g x) (g y)) :
    ∃ f : D →g G, Function.Injective f ∧ (∀ x ∈ S, f x = g x) ∧ (∀ A, five G A → ¬∀ w∈M, f w∈A) := by
  classical
  generalize hfuel : Fintype.card W - S.card = fuel
  induction fuel using Nat.strong_induction_on generalizing S g with
  | h fuel ih =>
    by_cases full : S = univ
    · subst S
      exact ⟨⟨g,fun {x y} e => edges x (mem_univ _) y (mem_univ _) e⟩,
        fun {x y} e => inj (mem_univ x) (mem_univ y) e, (fun _ _ => rfl),clean (subset_univ _)⟩
    have cross : ∃ x ∈ S, ∃ y ∉ S, T.Adj x y := by
      by_contra! h
      apply full
      apply eq_univ_of_forall
      intro w
      exact walkClosed (fun x hx y e => by by_contra hy; exact h x hx y hy e)
        (ht.connected r w).some hr
    obtain ⟨x,hx,y,hy,e⟩ := cross
    have uniq (z : W) (hz : z ∈ S) (a : T.Adj y z) : z = x := by
      obtain ⟨px,spx⟩ := conn x hx
      obtain ⟨pz,spz⟩ := conn z hz
      let walk := px.reverse.append pz
      let path := walk.toPath
      have inS : ∀ w ∈ (path.val).support, w ∈ S := by
        intro w hw
        have hmem := walk.support_toPath_subset_support hw
        rcases (Walk.mem_support_append_iff _ _).mp hmem with left|right
        · exact spx _ (by simpa using left)
        · exact spz _ right
      let q := path.val.cons e.symm
      have qp : q.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨path.property,fun h => hy (inS _ h)⟩
      have ez := ht.isAcyclic.eq_snd_of_adj_start qp a
        (show z ∈ q.support by exact List.mem_cons_of_mem _ path.val.end_mem_support)
      simpa [q,Walk.snd_cons] using ez
    have room : S.card < Fintype.card W := by
      have sub := ssubset_univ_iff.mpr full
      simpa using card_lt_card sub
    let image := S.image g
    let forbid (v : V) := y∈M ∧ M.erase y ⊆ S ∧ ∃ A, five G A ∧ (M.erase y).image g ⊆ A ∧ v∈A
    have single {v w} (nv : v∉image) (nw : w∉image) (fv : forbid v) (fw : forbid w) : v=w := by
      obtain ⟨ym,sub,A,hA,sa,va⟩ := fv
      obtain ⟨_,_,B,hB,sb,wb⟩ := fw
      let U := (M.erase y).image g
      have uc : U.card=4 := by
        rw [show U.card=(M.erase y).card from card_image_of_injOn (fun _ h _ k => inj (sub h) (sub k)),
          card_erase_of_mem ym,mc]
      obtain ⟨z,hz⟩ := card_pos.mp (show 0<U.card by omega)
      have eq := (block_eq t hA (sa hz)).symm.trans (block_eq t hB (sb hz))
      subst B
      have ui : U ⊆ image := image_subset_image sub
      have vU : v∉U := fun h => nv (ui h)
      have wU : w∉U := fun h => nw (ui h)
      have full : insert v U=A := eq_of_subset_of_card_le (insert_subset va sa)
        (by rw [card_insert_of_notMem vU,uc,hA.1])
      rw [←full] at wb
      exact ((mem_insert.mp wb).resolve_right wU).symm
    have pick (N : Finset V) (sz : Fintype.card W+1 ≤ N.card) : ∃ v ∈ N, v ∉ image ∧ ¬forbid v := by
      have := le_card_sdiff image N
      have small : image.card ≤ S.card := card_image_le
      obtain ⟨u,v,hu,hv,ne⟩ := one_lt_card_iff.mp (show 1 < (N \ image).card by omega)
      by_cases h : forbid u
      · exact ⟨v,(mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2,fun k => ne (single (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2 h k)⟩
      · exact ⟨u,(mem_sdiff.mp hu).1,(mem_sdiff.mp hu).2,h⟩
    obtain ⟨v,nv,good,outE,inE⟩ : ∃ v ∉ image, ¬forbid v ∧ (D.Adj x y → G.Adj (g x) v) ∧
        (D.Adj y x → G.Adj v (g x)) := by
      rcases adj_or_rev_orient ho e with h|h
      · obtain ⟨v,hv,nv,good⟩ := pick _ (hs (g x)).1
        exact ⟨v,nv,good,fun _ => (mem_filter.mp hv).2,fun h' => absurd h' ((ho.2 _ _ e).mp h)⟩
      · obtain ⟨v,hv,nv,good⟩ := pick _ (hs (g x)).2
        exact ⟨v,nv,good,fun h' => absurd h' ((ho.2 _ _ e.symm).mp h),fun _ => (mem_filter.mp hv).2⟩
    let g' (w : W) := if w=y then v else g w
    have old (w) (hw : w ∈ S) : g' w = g w := if_neg (fun (eq : w=y) => hy (eq ▸ hw))
    have fresh (w) (hw : w ∈ S) : v ≠ g w := fun eq => nv (eq ▸ mem_image_of_mem g hw)
    have ins : Set.InjOn g' (↑(insert y S) : Set W) := by
      intro a ha b hb h
      rcases mem_insert.mp ha with ea|ha <;> rcases mem_insert.mp hb with eb|hb
      · exact ea.trans eb.symm
      · subst a; rw [old _ hb] at h; exact False.elim (fresh _ hb (by simpa [g'] using h))
      · subst b; rw [old _ ha] at h; exact False.elim (fresh _ ha (by simpa [g'] using h.symm))
      · exact inj ha hb ((old _ ha).symm.trans (h.trans (old _ hb)))
    have ed : ∀ a ∈ insert y S, ∀ b ∈ insert y S, D.Adj a b → G.Adj (g' a) (g' b) := by
      intro a ha b hb arc
      rcases mem_insert.mp ha with ea|ha <;> rcases mem_insert.mp hb with eb|hb
      · subst a; subst b; exact False.elim ((ho.1 _ _ arc).ne rfl)
      · subst a; have eq := uniq b hb (ho.1 _ _ arc); subst b; rw [old _ hb]; simpa [g'] using inE arc
      · subst b; have eq := uniq a ha (ho.1 _ _ arc).symm; subst a; rw [old _ ha]; simpa [g'] using outE arc
      · rw [old _ ha,old _ hb]; exact edges _ ha _ hb arc
    have co : ∀ w ∈ insert y S, ∃ p : T.Walk r w, ∀ z ∈ p.support, z ∈ insert y S := by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · obtain ⟨p,pp⟩ := conn x hx
        refine ⟨p.concat e,fun z hz => ?_⟩
        simp only [Walk.support_concat,List.mem_append,List.mem_singleton] at hz
        exact hz.elim (fun h => mem_insert_of_mem (pp z h)) (fun eq => mem_insert.mpr (Or.inl eq))
      · obtain ⟨p,pp⟩ := conn w hw
        exact ⟨p,fun z hz => mem_insert_of_mem (pp z hz)⟩
    have smaller : Fintype.card W - (insert y S).card < fuel := by rw [card_insert_of_notMem hy]; omega
    have nextClean : M⊆insert y S → ∀ A, five G A → ¬∀ w∈M, g' w∈A := by
      intro incl A hA inside
      have sub : M.erase y ⊆ S := fun w hw =>
        (mem_insert.mp (incl (mem_erase.mp hw).2)).resolve_left (mem_erase.mp hw).1
      by_cases ym : y∈M
      · apply good
        refine ⟨ym,sub,A,hA,?_,by simpa [g'] using inside y ym⟩
        intro z hz; obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
        rw [←old _ (sub hw)]; exact inside w (mem_erase.mp hw).2
      · rw [erase_eq_of_notMem ym] at sub
        apply clean sub A hA
        intro w hw; rw [←old _ (sub hw)]; exact inside w hw
    obtain ⟨f,fi,fe,ok⟩ := ih _ smaller (insert y S) (mem_insert_of_mem hr) co g' ins nextClean ed rfl
    exact ⟨f,fi,(fun w hw => (fe _ (mem_insert_of_mem hw)).trans (old w hw)),ok⟩
end Sumner.Seven.Five
#print axioms Sumner.Seven.Five.regrowFive
