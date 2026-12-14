import ArmExtend
namespace BurrP1.Twin.Spine.Arm
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s h : ℕ}

/-- a edges before the fork, d additional leaves pointing to the fork.
    h = 0 gives the exact chromatic threshold. -/
def Profile (a d h : ℕ) := a ≤ 2*h+5 ∨ d = 1

theorem two (d : ℕ) : Profile 2 d 0 := .inl (by decide)

theorem five (d : ℕ) : Profile 5 d 0 := .inl (by decide)

theorem single (a : ℕ) : Profile a 1 0 := .inr rfl

theorem allowance (a d : ℕ) : Profile a d ((a-4)/2) := .inl (by omega)

set_option maxHeartbeats 2000000 in
theorem select (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (pos : 0 < r.val) (fit : Profile (c-(r.val+1)) d h)
    (cost : c+d+h=m+2)
    (chi : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ j, p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      d ≤ (inc A univ (p r) \ insert w (univ.image p)).card := by
  by_cases last : c=r.val+1
  · obtain ⟨s,F,ok,reach⟩ := longFork A ori (c:=c+r.val-1) (by omega) (by omega) chi
    exact JumpSource.source A ori r last pos F ok reach (by omega)
  let a := c-(r.val+1)
  have non : 0 < a := by unfold a;omega
  have len : c=r.val+1+a := by unfold a;omega
  change Profile a d h at fit
  by_cases mid : 2 ≤ a ∧ a ≤ 2*h+5
  · let L := a-1
    let n := r.val+1+L
    have nl : n+1=c := by unfold n L;omega
    have al : a=L+1 := by unfold L;omega
    let R : Fin n := ⟨r.val,by omega⟩
    let K : Fin n := ⟨n-1,by omega⟩
    have lastK : K.val+1=n := by change n-1+1=n;omega
    obtain ⟨s,F,ok,reach⟩ := longFork A ori (c:=n+r.val-1) (by omega) (by omega) chi
    obtain ⟨g,w,gi,sep,path,br,cnt,top⟩ := stock A ori R (L:=L) rfl pos (by omega) F ok reach
    specialize top K lastK
    change 2*m+3 ≤ 2*(inc A univ (g R) \ core R g w).card+2*r.val+L at cnt
    change 2*m+1 ≤ 2*(inc A univ (g K) \ insert w (univ.image g)).card+2*r.val+2*L at top
    exact extend A r R K rfl nl.symm lastK (L:=L) rfl g w gi sep path br (by omega) (by omega)
  let L := if a ≤ 2*h+2 then a else 2*a-1
  have big : a ≤ L := by unfold L;split <;> omega
  let n := r.val+1+L
  let R : Fin n := ⟨r.val,by unfold n;omega⟩
  have room : n+r.val-1 ≤ 2*m+2 := by unfold n L;split <;> omega
  obtain ⟨s,F,ok,reach⟩ := longFork A ori (c:=n+r.val-1) (by unfold n;omega) room chi
  obtain ⟨g,w,gi,sep,path,br,cnt,_⟩ := stock A ori R (L:=L) rfl pos (by omega) F ok reach
  refine trim A r R rfl len rfl non big g w gi sep path br ?_
  change 2*m+3 ≤ 2*(inc A univ (g R) \ core R g w).card+2*r.val+L at cnt
  by_cases le : a ≤ 2*h+2
  · have : L=a := if_pos le
    exact .inl (by omega)
  have : L=2*a-1 := if_neg le
  have dd := fit.resolve_left (by omega)
  exact .inr ⟨dd.le,by omega,by omega⟩

def Shape (h : ℕ) (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ r : Fin c,
    0 < r.val ∧ Profile (c-(r.val+1)) d h ∧
    ∀ x y, T.Adj x y → Wide.Edge r (fun _ : Fin d => Sum.inl r) (e x) (e y)

set_option maxHeartbeats 1700000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2+2*h : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape h T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,r,pos,last,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+d+h-2
  let u := fun _ : Fin d => (Sum.inl r : Wide.Base c)
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2 = 2*k-2+2*h by unfold m;omega];exact chi
  obtain ⟨p,w,pi,sep,path,branch,free⟩ :=
    select E.Adj ori r pos last (m:=m) (by unfold m;omega) ch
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
    (chi : ((2*k-2+2*h : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape h (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embed (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

theorem reduceArm (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ¬ Fork.Shape T → ¬ Fork.Shape (rev T) →
      ¬ Third.Shape T → ¬ Third.Shape (rev T) →
      ¬ Wide.Shape 0 T → ¬ Wide.Shape 0 (rev T) →
      ¬ Jump.Shape T → ¬ Jump.Shape (rev T) →
      ¬ JumpSource.Shape T → ¬ JumpSource.Shape (rev T) →
      ¬ Shape 0 T → ¬ Shape 0 (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply JumpSource.reduceSource
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb
  by_cases x : Shape 0 T
  · exact embed D hk (h:=0) (by simpa using chi) T x
  by_cases y : Shape 0 (rev T)
  · exact embedDual D hk (h:=0) (by simpa using chi) T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb x y


#print axioms two
#print axioms five
#print axioms single
#print axioms allowance
#print axioms select
#print axioms embed
#print axioms embedDual
#print axioms reduceArm
end BurrP1.Twin.Spine.Arm
