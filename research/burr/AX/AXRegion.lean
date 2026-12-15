import AXWide
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

theorem applyWide (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (scope : Spread r u) : Trio.FitsHere A r u := by
  by_cases range : Range r u
  · exact fit ori chi hr range
  unfold Range at range
  have := tipCount src
  exact wide ori chi (by omega) src rfl this rfl (by omega) scope
#print axioms applyWide

def Region (r : Fin c) (u : Fin d → Wide.Base c) := Range r u ∨ Spread r u

theorem universalRange (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (scope : Region r u) : Trio.FitsHere A r u := by
  rcases scope with scope|scope
  · exact fit ori chi hr scope
  by_cases easy : c≤r.val+1
  · exact Chord.fit A ori r hr u chi (by unfold Chord.eligible;omega)
  by_cases src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c
  · exact applyWide ori chi hr src scope
  apply Notch.crop A r u 0 chi (by omega) _ (fun z i e h => src ⟨z,i,e,h⟩)
  intro n eq R he v ch first same
  have le := ArmFree.cropCount eq first same
  have ge : (tips u).card≤(tips v).card := by
    rw [←card_image_of_injective _ (Fin.succ_injective d)]
    apply card_le_card
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have a := same y
    rw [(mem_filter.mp hy).2] at a
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases e : v y.succ with
    | inl i => rw [e] at a;contradiction
    | inr z => rfl
  obtain ⟨j,h,l⟩ := first
  by_cases sm : Range R v
  · exact fit ori ch (by omega) sm
  unfold Range at sm
  apply applyWide (r:=R) (u:=v) (d:=d+1) ori ch (by omega) ⟨0,j,h,l⟩
  intro z i hz
  cases z using Fin.cases with
  | zero =>
    rw [h] at hz
    have := Sum.inl.inj hz
    omega
  | succ y =>
    have z := same y
    rw [hz,Sum.map_inl] at z
    have p := scope y _ z.symm
    simp only [Fin.val_castLE] at p
    omega
#print axioms universalRange

def WideShape (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    (3≤r.val ∧ Region r u) ∧
      ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem embedWide (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : WideShape T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,covered,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,hch,act⟩ := Relay.critical D hk chi
  rw [sz] at act
  have ch : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(c+d)=2*k-2 by omega];exact hch
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := Side.universalRange ori ch covered.1 covered.2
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

theorem embedWideDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : WideShape (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embedWide (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms embedWide
#print axioms embedWideDual


end BurrP1.Twin.Spine.Side
