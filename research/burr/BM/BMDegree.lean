import BMCut
namespace BurrP1.Twin.Spine.Rigid
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

def DegreeGap (D : Digraph V) (h : ℕ) : Prop :=
  ∀ x, (univ.filter fun y => D.Adj y x).card<h ∨
    h<(univ.filter fun y => D.Adj y x ∧ ¬D.Adj x y).card

set_option maxHeartbeats 1800000 in
theorem byDegree {G : ℕ} (D : Digraph V) (_hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (ban : DegreeGap D (10*t+11*G+31)) (T : Digraph (Fin k)) (shape : Group t G T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,covered,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  rw [←eq] at chi
  have ch : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(c+d)=2*k-2 by omega];exact chi
  have ok : Trio.FitsHere E.Adj r u := by
    by_contra no
    obtain ⟨_,x,_,_,_,ct,_,_⟩ := maximumCut ori ch covered no
    rcases ban x with small|large
    · apply small.not_ge
      rw [←ct]
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _,sub _ _ (mem_filter.mp hy).2⟩
    apply large.not_ge
    rw [←ct]
    apply card_le_card
    intro y hy
    obtain ⟨_,yx,ne⟩ := mem_filter.mp hy
    have diff : y≠x := by rintro rfl;exact ne yx
    have he : (fromRel E.Adj).Adj y x := by
      rw [eq,fromRel_adj];exact ⟨diff,.inl yx⟩
    exact mem_filter.mpr ⟨mem_univ _,((fromRel_adj _ _ _).mp he).2.resolve_right (fun e => ne (sub _ _ e))⟩
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := ok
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

theorem byDegreeDual {G : ℕ} (D : Digraph V) (_hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (ban : DegreeGap (rev D) (10*t+11*G+31)) (T : Digraph (Fin k)) (shape : Group t G (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := byDegree (rev D) _hk chi ban (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms byDegree
#print axioms byDegreeDual

end BurrP1.Twin.Spine.Rigid
