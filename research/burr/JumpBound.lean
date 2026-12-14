import JumpBase
namespace BurrP1.Twin.Spine.Jump
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k h : ℕ}

def penalty (r i : Fin c) (x : Wide.Base c) :=
  if x = Sum.inl i then 0 else Sum.elim (fun j => loss r.val j.val) (fun _ => r.val+2) x

/-- Count only requests whose certified supply is at most that of z. -/
def Profile (r i : Fin c) (u : Fin d → Wide.Base c) : Prop :=
  2 ≤ r.val ∧ r.val ≤ i.val ∧ Room (loss r.val i.val) (c-(i.val+1)) d ∧
  (∀ z j, u z = Sum.inl j → j.val ≤ i.val) ∧
  ∀ z, 2*(univ.filter (fun v => penalty r i (u z) ≤ penalty r i (u v))).card +
    penalty r i (u z) ≤ 2*d+1

def Shape (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r i : Fin c,
    Profile r i u ∧ ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

theorem concentrated (r i : Fin c) (hr : 2 ≤ r.val) (hi : r.val ≤ i.val)
    (fit : Room (loss r.val i.val) (c-(i.val+1)) d) :
    Profile r i (fun _ : Fin d => Sum.inl i) := by
  refine ⟨hr,hi,fit,?_,?_⟩
  · intro z j e
    cases e
    exact le_rfl
  simp [penalty]

/-- At r=3 the incoming leaves can be distributed arbitrarily from 2 to
    the first occupied position i ≥ 3, given two steps above i if i > 3. -/
theorem three (r i : Fin c) (hr : r.val=3) (hi : r.val ≤ i.val)
    (fit : i=r ∨ i.val+3 ≤ c) (u : Fin d → Wide.Base c)
    (cover : ∀ z, ∃ j : Fin c, u z=Sum.inl j ∧ 2 ≤ j.val ∧ j.val ≤ i.val)
    (top : ∃ v, u v=Sum.inl i) : Profile r i u := by
  refine ⟨by omega,hi,?_,?_,?_⟩
  · unfold Room loss
    rcases fit with e|len
    · subst i;simp [hr]
    split_ifs <;> omega
  · intro z j e
    obtain ⟨k,h,_,b⟩ := cover z
    cases Sum.inl.inj (e.symm.trans h)
    exact b
  intro z
  let C := univ.filter (fun v => penalty r i (u z) ≤ penalty r i (u v))
  have bd : C.card ≤ d := by simpa using card_le_univ C
  change 2*C.card+penalty r i (u z) ≤ 2*d+1
  by_cases good : penalty r i (u z) ≤ 1
  · omega
  obtain ⟨v,hv⟩ := top
  have strict : C.card ≤ (univ.erase v).card := by
    apply card_le_card
    intro t ht
    exact mem_erase.mpr ⟨by
      rintro rfl
      have e := (mem_filter.mp ht).2
      rw [hv,show penalty r i (Sum.inl i) = 0 by simp [penalty]] at e
      omega,mem_univ _⟩
  have sz := card_erase_add_one (mem_univ v)
  rw [card_univ,Fintype.card_fin] at sz
  have small : penalty r i (u z) ≤ 3 := by
    obtain ⟨j,h,u',_⟩ := cover z
    rw [h,penalty]
    split
    · omega
    change loss r.val j.val ≤ 3
    unfold loss;split_ifs <;> omega
  omega

set_option maxHeartbeats 1700000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,i,⟨pos,ri,cost,prior,count⟩,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+d-2
  let a := c-(i.val+1)
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2 = 2*k-2 by unfold m;omega];exact chi
  obtain ⟨s,F,ok,reach⟩ := longFork E.Adj ori (c:=c+a+2*d+r.val-1)
    (by omega) (by unfold m a;omega) ch
  obtain ⟨p,w,B,pi,sep,path,branch,pb,wb,full,partialPath,partialW⟩ :=
    base E.Adj ori r i pos ri (a:=a) (d:=d) (by unfold a;omega) cost (by unfold m;omega) F ok reach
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
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,mn⟩ := J.exists_min_image (fun t => penalty r i (u t)) ne
      have lim := card_le_card (show J ⊆ univ.filter (fun v => penalty r i (u z) ≤ penalty r i (u v)) from
        fun t ht => mem_filter.mpr ⟨mem_univ _,mn t ht⟩)
      have slots : 2*d ≤ 2*(L z).card+penalty r i (u z) := by
        unfold L penalty
        split
        next e =>
          rw [e,Nat.add_zero]
          exact Nat.mul_le_mul_left _ full
        cases b : u z with
        | inl j => exact partialPath j (prior z j b)
        | inr v => exact partialW
      have := count z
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

theorem reduceJump (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ¬ Fork.Shape T → ¬ Fork.Shape (rev T) →
      ¬ Third.Shape T → ¬ Third.Shape (rev T) →
      ¬ Wide.Shape 0 T → ¬ Wide.Shape 0 (rev T) →
      ¬ Shape T → ¬ Shape (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Wide.reduceWide
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w
  by_cases x : Shape T
  · exact embed D hk chi T x
  by_cases y : Shape (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w x y

#print axioms concentrated
#print axioms three
#print axioms embed
#print axioms embedDual
#print axioms reduceJump
end BurrP1.Twin.Spine.Jump
