import JumpBound
namespace BurrP1.Twin.Spine.JumpSource
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s : ℕ}

-- Minimize the source rank among all strictly ranked forks. The spare
-- successor can be above the source and need not be a low-rank witness.
def Candidate (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (v : V) : Prop :=
  f v ≤ 2*r.val ∧ ∃ (p : Fin c → V) (w : V), p r=v ∧
    (∀ j, 0 < f (p j)) ∧ (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
    (∀ j, p j ≠ w) ∧ (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A v w

theorem switch (A : V → V → Prop) {f : V → ℕ} (ok : Wide.Good A f)
    (r : Fin c) (last : c=r.val+1) {x y : V} (e : A x y)
    (enough : r.val < f x) (up : f x < f y) (lim : f y ≤ 2*r.val) :
    Candidate A f r x := by
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro z a
    refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨v,g,k⟩ := (ok z b).1
    exact ⟨v,g,by omega⟩
  obtain ⟨q,qx,qr,qe⟩ := traceRank _ _ _ _ valid (f x-1) x (by omega)
  let p := fun i : Fin c => q (f x-c+i.val)
  have rank (i : Fin c) : f (p i)=f x-c+i.val+1 := qr _ (by omega)
  refine ⟨by omega,p,y,?_,fun i => by rw [rank];omega,fun i j h => by rw [rank,rank];omega,
    ?_,?_,e⟩
  · unfold p
    rw [show f x-c+r.val=f x-1 by omega,qx]
  · intro j eq
    have := rank j
    rw [eq] at this;omega
  intro i j eq
  unfold p
  rw [← eq,← Nat.add_assoc]
  exact qe _ (by omega)

set_option maxHeartbeats 2100000 in
theorem source (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (last : c=r.val+1) (pos : 0 < r.val)
    (f : V → ℕ) (ok : Wide.Stage A m s f) (reach : ∃ v, c+r.val-1 ≤ f v)
    (cost : c+d ≤ m+2) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ j, p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      d ≤ (inc A univ (p r) \ insert w (univ.image p)).card := by
  let S := univ.filter (Candidate A f r)
  have ex : S.Nonempty := by
    obtain ⟨p,w,_,sep,path,br,bd,_,_,mono,_⟩ := Jump.forkTrace A ok.path r pos reach
    exact ⟨p r,mem_filter.mpr ⟨mem_univ _,(bd r).2.1.trans (by omega),p,w,rfl,
      fun j => (bd j).1,mono,sep,path,br⟩⟩
  obtain ⟨x,hx,mn⟩ := S.exists_min_image f ex
  obtain ⟨top,p,w,eq,positive,mono,sep,path,branch⟩ := (mem_filter.mp hx).2
  subst x
  have pi : Function.Injective (f ∘ p) := by
    intro i j h
    change f (p i)=f (p j) at h
    rcases lt_trichotomy i.val j.val with b|b|b
    · exact False.elim ((mono i j b).ne h)
    · exact Fin.ext b
    exact False.elim ((mono j i b).ne h.symm)
  refine ⟨p,w,Function.Injective.of_comp pi,sep,path,branch,?_⟩
  obtain ⟨t,_,lt,cnt⟩ := ok.safe (p r) (positive r)
  let B := insert w (univ.image p)
  let I := inc A (pool f t) (p r)
  let U := inc A univ (p r) \ B
  let J := I ∩ B
  have which (v) (h : v ∈ J) : ∃ j, p j=v ∧ t < f (p j) ∧ f (p j) ≤ r.val ∧ j ≠ r := by
    obtain ⟨g,k⟩ := mem_inter.mp h
    obtain ⟨l,e⟩ := mem_filter.mp g
    have ne : v ≠ w := by rintro rfl;exact ori _ _ branch e
    obtain ⟨j,_,rfl⟩ := mem_image.mp ((mem_insert.mp k).resolve_left ne)
    have jr : j ≠ r := by rintro rfl;exact ori _ _ e e
    have earlier : j.val < r.val := lt_of_le_of_ne (by omega) (fun h => jr (Fin.ext h))
    refine ⟨j,rfl,(mem_filter.mp l).2.resolve_left (positive j).ne',?_,jr⟩
    by_contra! big
    have low := mono _ _ earlier
    have hit : p j ∈ S := mem_filter.mpr ⟨mem_univ _,switch A ok.path r last e big low top⟩
    exact low.not_ge (mn _ hit)
  have cap : J.card ≤ r.val-t := by
    have sub : J.image f ⊆ Ioc t r.val := by
      intro z h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      obtain ⟨j,rfl,a,b,_⟩ := which _ hv
      exact mem_Ioc.mpr ⟨a,b⟩
    have fi : Set.InjOn f J := by
      intro v hv u hu eq
      obtain ⟨j,rfl,_⟩ := which _ hv
      obtain ⟨k,rfl,_⟩ := which _ hu
      exact congrArg p (pi eq)
    have := card_le_card sub
    rwa [card_image_of_injOn fi,Nat.card_Ioc] at this
  have strict : J.card < r.val := by
    let b : Fin c := ⟨r.val-1,by omega⟩
    have bv : b.val+1=r.val := by dsimp [b];omega
    have sub : J ⊆ ((univ.erase r).erase b).image p := by
      intro v hv
      obtain ⟨j,rfl,_,_,jr⟩ := which _ hv
      have jb : j ≠ b := by
        rintro rfl
        exact ori _ _ (path _ _ bv) (mem_filter.mp (mem_inter.mp hv).1).2
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨jb,mem_erase.mpr ⟨jr,mem_univ _⟩⟩,rfl⟩
    have := (card_le_card sub).trans card_image_le
    have bmem : b ∈ univ.erase r := mem_erase.mpr ⟨by intro z;rw [z] at bv;omega,mem_univ _⟩
    have := card_erase_add_one bmem
    have z := card_erase_add_one (mem_univ r)
    rw [card_univ,Fintype.card_fin] at z
    omega
  have sub : I \ B ⊆ U := sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
  have := card_le_card sub
  have size : (I \ B).card + J.card = I.card := card_sdiff_add_card_inter I B
  change 2*m+1 ≤ 2*I.card+t at cnt
  change d ≤ U.card
  omega

def Shape (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ r : Fin c,
    0 < r.val ∧ c=r.val+1 ∧
    ∀ x y, T.Adj x y → Wide.Edge r (fun _ : Fin d => Sum.inl r) (e x) (e y)

set_option maxHeartbeats 1700000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,r,pos,last,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+d-2
  let u := fun _ : Fin d => (Sum.inl r : Wide.Base c)
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2 = 2*k-2 by unfold m;omega];exact chi
  obtain ⟨s,F,ok,reach⟩ := longFork E.Adj ori (c:=c+r.val-1) (by omega) (by unfold m;omega) ch
  obtain ⟨p,w,pi,sep,path,branch,free⟩ := source E.Adj ori r last pos F ok reach (d:=d) (by unfold m;omega)
  let B := insert w (univ.image p)
  let g : Wide.Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj pi (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ B := by
    rcases x with j|t
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ j))
    exact mem_insert_self _ _
  have ge : ∀ x y, Wide.Link r x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Wide.Link] at a
    · exact path i j a
    subst j;exact branch
  let L := fun z => inc E.Adj univ (g (u z)) \ B
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card := by
    by_cases h : J.Nonempty
    · obtain ⟨z,hz⟩ := h
      have n : J.card ≤ d := by simpa using card_le_univ J
      have size : d ≤ (L z).card := free
      exact (n.trans size).trans (card_le_card fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩)
    simp [not_nonempty_iff_eq_empty.mp h]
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

theorem reduceSource (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ¬ Fork.Shape T → ¬ Fork.Shape (rev T) →
      ¬ Third.Shape T → ¬ Third.Shape (rev T) →
      ¬ Wide.Shape 0 T → ¬ Wide.Shape 0 (rev T) →
      ¬ Jump.Shape T → ¬ Jump.Shape (rev T) →
      ¬ Shape T → ¬ Shape (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Jump.reduceJump
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q
  by_cases x : Shape T
  · exact embed D hk chi T x
  by_cases y : Shape (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q x y

#print axioms switch
#print axioms source
#print axioms embed
#print axioms embedDual
#print axioms reduceSource
end BurrP1.Twin.Spine.JumpSource
