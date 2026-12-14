import DriftAnchor
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k h : ℕ}

def Mixed (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c,
    ∃ r i : Fin c, 2 ≤ r.val ∧ r.val ≤ i.val ∧
    (let l := (univ.filter fun z => u z=Sum.inl i).card
     r.val+1 ≤ 2*l ∧ Span r.val i.val (c-(i.val+1)) d l) ∧
    ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

theorem central (r i : Fin c) (ri : r.val ≤ i.val) (pos : 2 ≤ r.val)
    (lower : r.val+d ≤ i.val+2*l+3-r.val/2)
    (upper : i.val+1+d+r.val/2 ≤ c) :
    Span r.val i.val (c-(i.val+1)) d l := by
  by_cases short : Jump.loss r.val i.val ≤ 1
  · exact .inl short
  have fee' : Jump.loss r.val i.val ≤ r.val := by unfold Jump.loss;split_ifs <;> omega
  exact .inr (.inl (by omega))
#print axioms central

set_option maxHeartbeats 1700000 in
theorem embedMixed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Mixed T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,i,pos,ri,⟨support,cost⟩,arcs⟩ := shape
  let J₀ := univ.filter fun z => u z=Sum.inl i
  have sz : k = c+1+d := by simpa [Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+d-2
  let a := c-(i.val+1)
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2 = 2*k-2 by unfold m;omega];exact chi
  obtain ⟨s,F,ok,reach⟩ := longFork E.Adj ori (c:=c+a+2*d+r.val-1)
    (by omega) (by unfold m a;omega) ch
  obtain ⟨p,w,B,pi,sep,path,branch,pb,wb,full,stocks⟩ :=
    anchor E.Adj ori r i pos ri (a:=a) (d:=d) (by unfold a;omega) support cost (by unfold m;omega) F ok reach
  let g : Wide.Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj pi (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ B := by
    rcases x with j|t
    · exact pb j
    exact wb
  have ge : ∀ x y, Wide.Link r x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Wide.Link] at a
    · exact path i j a
    subst j;exact branch
  let L := fun z => inc E.Adj univ (g (u z)) \ B
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card := by
    have get (z) (hz : z ∈ J) := card_le_card (show L z ⊆ J.biUnion L from
      fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩)
    by_cases hit : ∃ z ∈ J, u z=Sum.inl i
    · obtain ⟨z,hz,e⟩ := hit
      have good : d ≤ (L z).card := by simp only [L,e,g,Sum.elim_inl];exact full
      have : J.card ≤ d := by simpa using card_le_univ J
      exact this.trans (good.trans (get _ hz))
    have dis : Disjoint J J₀ := Finset.disjoint_left.mpr fun z hz a =>
      hit ⟨z,hz,(mem_filter.mp a).2⟩
    have bill := card_le_univ (J ∪ J₀)
    rw [card_union_of_disjoint dis,Fintype.card_fin] at bill
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have stock : d ≤ (L z).card + J₀.card := stocks _ (gb (u z))
      have := get z hz
      omega
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨l,li,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let f := Sum.elim g l
  have dis (x z) : g x ≠ l z := fun a => (mem_sdiff.mp (gl z)).2 (a ▸ gb x)
  have copy : ∀ x y, Wide.Edge r u x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|v) a <;> simp only [Wide.Edge] at a
    · exact ge _ _ a
    subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj gi li dis).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩

#print axioms embedMixed

theorem embedPair (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape T) : ContainsSubdigraph D T := by
  obtain ⟨c,a,l,t,e,r,len,fit,arcs⟩ := shape
  have sz : k=c+1+(l+t) := by simpa [Wide.Base] using Fintype.card_congr e
  have high : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber := by
    rwa [← sz]
  obtain ⟨g,gi,ge⟩ := pair D r len fit high
  exact ⟨g ∘ e,gi.comp e.injective,fun _ _ h => ge _ _ (arcs _ _ h)⟩
#print axioms embedPair

def Covered (T : Digraph (Fin k)) := Shape T ∨ Mixed T

theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Covered T) : ContainsSubdigraph D T :=
  shape.elim (embedPair D chi T) (embedMixed D hk chi T)
#print axioms embed

theorem embedDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Covered (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embed (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms embedDual

theorem reduce (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ¬ Fork.Shape T → ¬ Fork.Shape (rev T) →
      ¬ Third.Shape T → ¬ Third.Shape (rev T) →
      ¬ Wide.Shape 0 T → ¬ Wide.Shape 0 (rev T) →
      ¬ Jump.Shape T → ¬ Jump.Shape (rev T) →
      ¬ JumpSource.Shape T → ¬ JumpSource.Shape (rev T) →
      ¬ Arm.Shape 0 T → ¬ Arm.Shape 0 (rev T) →
      ¬ Arm.Mixed T → ¬ Arm.Mixed (rev T) →
      ¬ Relay.Mixed T → ¬ Relay.Mixed (rev T) →
      ¬ Covered T → ¬ Covered (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Relay.reduceMixed
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh
  by_cases x : Covered T
  · exact embed D hk chi T x
  by_cases y : Covered (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh x y


#print axioms reduce
end BurrP1.Twin.Spine.Drift
