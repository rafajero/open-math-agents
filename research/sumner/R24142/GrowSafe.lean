import EightLeaves
import Minority
open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Seven.Repair
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj]

theorem badRotate {α : Type} {R : α → α → Prop} {a b c : α} (h : Bad R a b c) : Bad R b c a := by
  obtain ⟨ab,ac,bc,cy,un⟩ := h
  refine ⟨bc,ab.symm,ac.symm,?_,?_⟩
  · rcases cy with ⟨u,v,w⟩|⟨u,v,w⟩
    · exact Or.inl ⟨v,w,u⟩
    · exact Or.inr ⟨v,w,u⟩
  · intro z zb zc za; obtain ⟨p,q⟩ := un z za zb zc; exact ⟨p.symm.trans q,p.symm⟩

theorem badSwap {α : Type} {R : α → α → Prop} {a b c : α} (h : Bad R a b c) : Bad R b a c := by
  obtain ⟨ab,ac,bc,cy,un⟩ := h
  refine ⟨ab.symm,bc,ac,?_,?_⟩
  · rcases cy with ⟨u,v,w⟩|⟨u,v,w⟩
    · exact Or.inr ⟨u,w,v⟩
    · exact Or.inl ⟨u,w,v⟩
  · intro z zb za zc; obtain ⟨p,q⟩ := un z za zb zc; exact ⟨p.symm,p.symm.trans q⟩

theorem badPerm {α β : Type} {R : β → β → Prop} {f : α → β} {a b c x y z : α}
    (hx : x=a ∨ x=b ∨ x=c) (hy : y=a ∨ y=b ∨ y=c) (hz : z=a ∨ z=b ∨ z=c)
    (h : Bad R (f x) (f y) (f z)) : Bad R (f a) (f b) (f c) := by
  have ⟨xy,xz,yz,_⟩ := h
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;>
    first | contradiction | exact h | exact badRotate h | exact badRotate (badRotate h)
          | exact badSwap h | exact badRotate (badSwap h) | exact badSwap (badRotate h)

omit [Fintype W] [DecidableEq W] in
private theorem walkClosed {S : Finset W} (closed : ∀ x ∈ S, ∀ y, T.Adj x y → y ∈ S)
    {x y : W} (p : T.Walk x y) (hx : x ∈ S) : y ∈ S := by
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih (closed _ hx _ e)

theorem growSafe (ht : T.IsTree) (ho : D.IsOrientation T) (hs : semi G (Fintype.card W+1)) (asym : ∀ x y, G.Adj x y → ¬G.Adj y x)
    (a b c : W) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (r : W) (S : Finset W) (hr : r ∈ S)
    (conn : ∀ x ∈ S, ∃ p : T.Walk r x, ∀ z ∈ p.support, z ∈ S)
    (g : W → V) (inj : Set.InjOn g (↑S : Set W))
    (clean : a∈S → b∈S → c∈S → ¬Bad G.Adj (g a) (g b) (g c))
    (edges : ∀ x ∈ S, ∀ y ∈ S, D.Adj x y → G.Adj (g x) (g y)) :
    ∃ f : D →g G, Function.Injective f ∧ (∀ x ∈ S, f x = g x) ∧ ¬Bad G.Adj (f a) (f b) (f c) := by
  classical
  generalize hfuel : Fintype.card W - S.card = fuel
  induction fuel using Nat.strong_induction_on generalizing S g with
  | h fuel ih =>
    by_cases full : S = univ
    · subst S
      exact ⟨⟨g,fun {x y} e => edges x (mem_univ _) y (mem_univ _) e⟩,
        fun {x y} e => inj (mem_univ x) (mem_univ y) e, (fun _ _ => rfl),clean (mem_univ _) (mem_univ _) (mem_univ _)⟩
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
    let forbid (v : V) :=
      (y=a ∧ Bad G.Adj v (g b) (g c)) ∨ (y=b ∧ Bad G.Adj (g a) v (g c)) ∨
        (y=c ∧ Bad G.Adj (g a) (g b) v)
    have single {v w} (h : forbid v) (k : forbid w) : v=w := by
      rcases h with ⟨ha,h⟩|⟨hb,h⟩|⟨hc,h⟩ <;> rcases k with ⟨ka,k⟩|⟨kb,k⟩|⟨kc,k⟩ <;>
        first | exact uniqueThird G.Adj asym (badRotate h) (badRotate k)
              | exact uniqueThird G.Adj asym (badRotate (badRotate h)) (badRotate (badRotate k))
              | exact uniqueThird G.Adj asym h k | grind
    have pick (N : Finset V) (sz : Fintype.card W+1 ≤ N.card) : ∃ v ∈ N, v ∉ image ∧ ¬forbid v := by
      have := le_card_sdiff image N
      have small : image.card ≤ S.card := card_image_le
      obtain ⟨u,v,hu,hv,ne⟩ := one_lt_card_iff.mp (show 1 < (N \ image).card by omega)
      by_cases h : forbid u
      · exact ⟨v,(mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2,fun k => ne (single h k)⟩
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
    have nextClean : a∈insert y S → b∈insert y S → c∈insert y S → ¬Bad G.Adj (g' a) (g' b) (g' c) := by
      intro ha hb hc h
      rcases mem_insert.mp ha with ay|ha
      · subst y; simp [g',Ne.symm ab,Ne.symm ac] at h; exact good (Or.inl ⟨rfl,h⟩)
      rcases mem_insert.mp hb with by'|hb
      · subst y; simp [g',ab,Ne.symm bc] at h; exact good (Or.inr (Or.inl ⟨rfl,h⟩))
      rcases mem_insert.mp hc with cy|hc
      · subst y; simp [g',ac,bc] at h; exact good (Or.inr (Or.inr ⟨rfl,h⟩))
      rw [old a ha,old b hb,old c hc] at h; exact clean ha hb hc h
    obtain ⟨f,fi,fe,ok⟩ := ih _ smaller (insert y S) (mem_insert_of_mem hr) co g' ins nextClean ed rfl
    exact ⟨f,fi,(fun w hw => (fe _ (mem_insert_of_mem hw)).trans (old w hw)),ok⟩
end Sumner.Seven.Repair
#print axioms Sumner.Seven.Repair.growSafe
