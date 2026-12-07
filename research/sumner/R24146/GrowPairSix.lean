import SixHall
import Detour
import Minority
open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Seven.Repair
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj]

open private walkClosed from GrowSafe
open Sumner.Repeated
theorem growPair (sign : Bool) (ht : T.IsTree) (ho : D.IsOrientation T) (hs : semi G (Fintype.card W+1)) (t : G.IsTournament)
    (a b : W) (ab : a≠b)
    (r : W) (S : Finset W) (hr : r ∈ S)
    (conn : ∀ x ∈ S, ∃ p : T.Walk r x, ∀ z ∈ p.support, z ∈ S)
    (g : W → V) (inj : Set.InjOn g (↑S : Set W))
    (clean : a∈S → b∈S → ¬Block (signed G sign) (g a) (g b))
    (edges : ∀ x ∈ S, ∀ y ∈ S, D.Adj x y → G.Adj (g x) (g y)) :
    ∃ f : D →g G, Function.Injective f ∧ (∀ x ∈ S, f x = g x) ∧ ¬Block (signed G sign) (f a) (f b) := by
  classical
  generalize hfuel : Fintype.card W - S.card = fuel
  induction fuel using Nat.strong_induction_on generalizing S g with
  | h fuel ih =>
    by_cases full : S = univ
    · subst S
      exact ⟨⟨g,fun {x y} e => edges x (mem_univ _) y (mem_univ _) e⟩,
        fun {x y} e => inj (mem_univ x) (mem_univ y) e, (fun _ _ => rfl),clean (mem_univ _) (mem_univ _)⟩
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
    let ban := if y=a then univ.filter (Block (signed G sign) (g b)) else if y=b then univ.filter (Block (signed G sign) (g a)) else ∅
    let forbid (v : V) := v∈ban
    have small : ban.card≤2 := by dsimp [ban]; split_ifs <;> first | exact block_card (by cases sign <;> first | exact t | exact ⟨t.1,fun x y ne => t.2 y x ne.symm⟩ : (signed G sign).IsTournament) _ | simp
    have pick (N : Finset V) (sz : Fintype.card W+1 ≤ N.card) (self : g x∉N) :
        ∃ v ∈ N, v ∉ image ∧ ¬forbid v := by
      let F := (image.erase (g x))∪ban
      have bound := card_union_le (image.erase (g x)) ban
      have inside : g x∈image := mem_image_of_mem _ hx
      have pos := card_pos.mpr (show image.Nonempty from ⟨_,inside⟩)
      have isz : image.card≤S.card := card_image_le
      rw [card_erase_of_mem inside] at bound
      have count := le_card_sdiff F N
      obtain ⟨v,hv⟩ := card_pos.mp (show 0<(N \ F).card by dsimp [F] at count ⊢; omega)
      obtain ⟨hv,out⟩ := mem_sdiff.mp hv
      exact ⟨v,hv,fun h => out (mem_union_left _ (mem_erase.mpr ⟨fun eq => self (eq ▸ hv),h⟩)),fun h => out (mem_union_right _ h)⟩
    obtain ⟨v,nv,good,outE,inE⟩ : ∃ v ∉ image, ¬forbid v ∧ (D.Adj x y → G.Adj (g x) v) ∧
        (D.Adj y x → G.Adj v (g x)) := by
      rcases adj_or_rev_orient ho e with h|h
      · obtain ⟨v,hv,nv,good⟩ := pick _ (hs (g x)).1 (by simp [t.1])
        exact ⟨v,nv,good,fun _ => (mem_filter.mp hv).2,fun h' => absurd h' ((ho.2 _ _ e).mp h)⟩
      · obtain ⟨v,hv,nv,good⟩ := pick _ (hs (g x)).2 (by simp [t.1])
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
    have nextClean : a∈insert y S → b∈insert y S → ¬Block (signed G sign) (g' a) (g' b) := by
      intro ha hb bad
      rcases mem_insert.mp ha with ay|ha
      · subst y
        have rev : Block (signed G sign) (g b) v := by
          have h : Block (signed G sign) v (g b) := by simpa [g',Ne.symm ab] using bad
          exact h.elim Or.inr Or.inl
        exact good (by simpa [forbid,ban] using rev)
      rcases mem_insert.mp hb with by'|hb
      · subst y
        have h : Block (signed G sign) (g a) v := by simpa [g',ab] using bad
        exact good (by simpa [forbid,ban,Ne.symm ab] using h)
      rw [old a ha,old b hb] at bad
      exact clean ha hb bad
    obtain ⟨f,fi,fe,ok⟩ := ih _ smaller (insert y S) (mem_insert_of_mem hr) co g' ins nextClean ed rfl
    exact ⟨f,fi,(fun w hw => (fe _ (mem_insert_of_mem hw)).trans (old w hw)),ok⟩
end Sumner.Seven.Repair
