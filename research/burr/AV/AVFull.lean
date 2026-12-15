import AVFit
namespace BurrP1.Twin.Spine.Prefix
open Finset SimpleGraph Wide Notch Tier Reach
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L j q R M s : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f g : V → ℕ} {w : V} {P : ℕ → V}
variable {r i top : Fin c} {u : Fin d → Wide.Base c} {y z : Fin d} {p : Fin c → V}
set_option maxHeartbeats 4400000


/-- The failed order is witnessed by a *lower* request, even if the
    first unpaid item one finds is on the upper arm. -/
theorem witness (first : First r u) (arm : r.val+1<c) (no : ¬ Ordered r u) :
    ∃ s, 1≤s ∧ (below r u (s+1)).card≤s ∧
      ∃ z i, u z=Sum.inl i ∧ i.val<r.val ∧ s<fee r.val i.val := by
  unfold Ordered at no
  push Not at no
  obtain ⟨y,j,ey,less⟩ := no
  let h := cost r j
  have pos : 0<h := by unfold h;omega
  obtain ⟨x,k,ex,top⟩ := first.1
  have zero : cost r k=0 := by
    rw [cost,if_neg (by omega),Descent.price,if_neg (by omega),if_neg (by omega)]
    omega
  have ne : 0<(below r u h).card := card_pos.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,k,ex,zero.trans_lt pos⟩⟩
  change (below r u h).card<h at less
  let s := (below r u h).card
  have lt : s<h := less
  refine ⟨s,ne,card_le_card ?_,?_⟩
  · intro v hv
    obtain ⟨i,e,b⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,i,e,by omega⟩
  by_cases early : j.val<r.val
  · exact ⟨y,j,ey,early,by simpa [h,cost,early] using lt⟩
  have pay := first.2.2 y j ey
  have eq : h=Descent.price r j := if_neg early
  by_contra! absent
  have sub : PathBelow r u (Descent.price r j) ⊆ below r u h := by
    intro v hv
    obtain ⟨i,e,b⟩ := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ _,i,e,?_⟩
    unfold cost
    split
    next lo => exact lt_of_le_of_lt (absent v i e lo) lt
    omega
  exact less.not_ge (eq.le.trans (pay.trans (card_le_card sub)))
#print axioms witness

def Cluster (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∃ s, 1≤s ∧ (below r u (s+1)).card≤s ∧ 4*s+7≤r.val ∧
    ∃ z i, u z=Sum.inl i ∧ s<fee r.val i.val ∧
      2*s+2≤ i.val ∧ i.val+2*s+4≤r.val ∧ (2*s+3≤ i.val ∨ 2*i.val+2*s+3≤r.val)

/-- The upper and lower obstructions must occur in the same request list. -/
theorem necessary (ori : ∀ x y,A x y → ¬ A y x) (act : Relay.Active A (c+1+d))
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (size : r.val+a+1=c) (hr : 3≤r.val) (first : First r u) (no : ¬ Trio.FitsHere A r u) :
    11≤r.val ∧ r.val+2*(tips u).card<min (2*(a/2)) (2*(d-(tips u).card)) ∧
      Secure.Mixed r u ∧ ¬ Secure.Sorted r a u ∧ Cluster r u := by
  obtain ⟨ten,big,both,old,_⟩ := Secure.residual ori act chi size hr first no
  have fail : ¬ Ordered r u := fun h => no (fit ori chi (by omega) (by omega) h (by omega))
  obtain ⟨s,pos,little,z,i,e,_,gt⟩ := witness first (by omega) fail
  obtain ⟨radius,inside⟩ := central pos gt
  exact ⟨by omega,big,both,old,s,pos,little,radius,z,i,e,gt,inside⟩
#print axioms necessary

theorem general (ori : ∀ x y,A x y → ¬ A y x) (act : Relay.Active A (c+1+d))
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (first : First r u) (safe : ¬ Cluster r u) : Trio.FitsHere A r u := by
  by_contra no
  exact safe (necessary ori act chi (a:=c-r.val-1) (by omega) hr first no).2.2.2.2
#print axioms general

/-- A closed form sufficient condition computable just by counting
    the requests costing at most one. -/
theorem easy (r : Fin c) (u : Fin d → Wide.Base c)
    (h : r.val < 4 * max 1 (below r u 2).card + 7 ∨
      ∀ z i, u z=Sum.inl i → i.val<r.val → fee r.val i.val ≤ max 1 (below r u 2).card) :
    ¬ Cluster r u := by
  rintro ⟨s,pos,little,radius,z,i,e,big,_,lim,_⟩
  have sub : below r u 2 ⊆ below r u (s+1) := by
    intro v hv
    obtain ⟨j,g,b⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,j,g,by omega⟩
  have := card_le_card sub
  rcases h with h|h
  · omega
  specialize h z i e (by omega)
  omega
#print axioms easy

def Covered (r : Fin c) (u : Fin d → Wide.Base c) :=
  Secure.Covered r u ∨ (3≤r.val ∧ First r u ∧ ¬ Cluster r u) ∨
  (7≤r.val ∧ r.val+1<c ∧ Ordered r u ∧ (r.val-1)/2+(tips u).card ≤ d)

theorem combined (ori : ∀ x y,A x y → ¬ A y x) (act : Relay.Active A (c+1+d))
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (covered : Covered r u) : Trio.FitsHere A r u := by
  rcases covered with old|⟨hr,first,safe⟩|⟨hr,arm,ord,room⟩
  · exact Secure.combined ori act chi old
  · exact general ori act chi hr first safe
  exact fit ori chi hr arm ord room
#print axioms combined

def Shape (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    Covered r u ∧
      ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,covered,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,hch,act⟩ := Relay.critical D hk chi
  rw [sz] at act
  have ch : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(c+d)=2*k-2 by omega];exact hch
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := combined ori act ch covered
  let g : Wide.Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj pi (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ insert w (univ.image p) := by
    rcases x with i|z
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
    exact mem_insert_self _ _
  have ge : ∀ x y, Wide.Link r x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Wide.Link] at a
    · exact path i j a
    subst j;exact branch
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

#print axioms embed
#print axioms embedDual
end BurrP1.Twin.Spine.Prefix
