import ForkSlots
namespace BurrP1.Twin.Spine.Fork
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k : ℕ}
abbrev Base (c : ℕ) := Fin c ⊕ Unit
abbrev tip (c : ℕ) : Base c := .inr ()

def Link : Base c → Base c → Prop
  | .inl j, .inl i => i.val+1 = j.val
  | .inl j, .inr _ => j.val=1
  | _,_ => False

def Edge (u : Fin d → Base c) : Base c ⊕ Fin d → Base c ⊕ Fin d → Prop
  | .inl x, .inl y => Link x y
  | .inr z, .inl i => u z=i
  | _,_ => False

def Shape (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Base c ⊕ Fin d), ∃ u : Fin d → Base c,
    1 < c ∧ ∀ x y, T.Adj x y → Edge u (e x) (e y)

theorem relabel (hc : 1 < c) (u : Fin d → Base c) :
    ∃ σ : Equiv.Perm (Base c), (∀ x y, Link x y → Link (σ x) (σ y)) ∧
      (∀ z, σ (u z) = tip c → ∃ w, σ (u w) ≠ tip c) := by
  by_cases h : ∃ w, u w ≠ tip c
  · exact ⟨Equiv.refl _,fun _ _ a => a,fun _ _ => h⟩
  push Not at h
  let o : Fin c := ⟨0,by omega⟩
  let σ := Equiv.swap (tip c) (Sum.inl o)
  have a : σ (tip c) = Sum.inl o := Equiv.swap_apply_left _ _
  have b : σ (.inl o) = tip c := Equiv.swap_apply_right _ _
  have keep (i : Fin c) (p : 0 < i.val) : σ (.inl i) = Sum.inl i :=
    Equiv.swap_apply_of_ne_of_ne (by simp [tip]) (fun e => by
      have := Sum.inl.inj e
      subst i; exact (Nat.lt_irrefl 0) p)
  refine ⟨σ,?_,fun z e => ?_⟩
  · rintro (j|j) (i|⟨⟩) l <;> simp only [Link] at l
    · rw [keep j (by omega)]
      by_cases z : i.val=0
      · rw [show i=o from Fin.ext z,b]
        change j.val=1
        omega
      rw [keep i (by omega)]
      exact l
    rw [keep j (by omega),show σ (.inr ()) = .inl o from a]
    exact l.symm
  rw [h z,a] at e
  cases e

set_option maxHeartbeats 1000000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,hc,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+d-2
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2 = 2*k-2 by unfold m;omega];exact chi
  obtain ⟨p,w,pi,sep,path,branch,full,short⟩ := splitPair E.Adj ori hc (by unfold m;omega) ch
  let B := insert w (univ.image p)
  let g : Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj pi (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ B := by
    rcases x with i|z
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
    exact mem_insert_self _ _
  have ge : ∀ x y, Link x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Link] at a
    · exact path i j a
    exact branch _ a
  obtain ⟨σ,link,other⟩ := relabel hc u
  let L := fun z => inc E.Adj univ (g (σ (u z))) \ B
  have good (z) (ne : σ (u z) ≠ tip c) : d ≤ (L z).card := by
    unfold L
    cases a : σ (u z) with
    | inl i =>
      change d ≤ (inc E.Adj univ (p i) \ insert w (univ.image p)).card
      have := full i
      unfold m at this;omega
    | inr t => exact (ne a).elim
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card := by
    have le : J.card ≤ d := by simpa using card_le_univ J
    by_cases h : ∃ z ∈ J, σ (u z) ≠ tip c
    · obtain ⟨z,hz,n⟩ := h
      exact (le.trans (good _ n)).trans (card_le_card (fun _ a => mem_biUnion.mpr ⟨z,hz,a⟩))
    push Not at h
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      obtain ⟨v,hv⟩ := other z (h z hz)
      have lt := card_le_card (show J ⊆ univ.erase v from fun i hi =>
        mem_erase.mpr ⟨fun a => hv (a ▸ h i hi),mem_univ _⟩)
      rw [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin] at lt
      have bound : J.card ≤ (L z).card := by
        unfold L
        rw [h z hz]
        change J.card ≤ (inc E.Adj univ w \ insert w (univ.image p)).card
        unfold m at short;omega
      exact bound.trans (card_le_card (fun _ a => mem_biUnion.mpr ⟨z,hz,a⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨l,li,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let f := Sum.elim (g ∘ σ) l
  have dis (x z) : (g ∘ σ) x ≠ l z := fun h =>
    (mem_sdiff.mp (gl z)).2 (h ▸ (show (g ∘ σ) x ∈ B from gb _))
  have copy : ∀ x y, Edge u x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|v) h <;> simp only [Edge] at h
    · exact ge _ _ (link _ _ h)
    subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj (gi.comp σ.injective) li dis).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩
theorem embedDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embed (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

theorem reduceFork (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ¬ Shape T → ¬ Shape (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply reduceAllLoads
  intro k hk W inst D chi T tree mixed far f g a b
  by_cases x : Shape T
  · exact embed D hk chi T x
  by_cases y : Shape (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b x y
#print axioms relabel
#print axioms embed
#print axioms embedDual
#print axioms reduceFork
end BurrP1.Twin.Spine.Fork
