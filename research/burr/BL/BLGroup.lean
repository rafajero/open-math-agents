import BLRigidity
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

def NoFan (R : V → V → Prop) (L : ℕ) :=
  ∀ (x : V) (l : Fin L → V), Function.Injective l →
    (∀ i j : Fin L, i.val+1=j.val → R (l j) (l i)) → (∀ i, R (l i) x) → False

def Group (t G : ℕ) (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    EdgeCase r u t G ∧
      ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem contain {G : ℕ} (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (ban : NoFan D.Adj (10*t+11*G+30)) (T : Digraph (Fin k)) (shape : Group t G T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,covered,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,hch,act⟩ := Relay.critical D hk chi
  rw [sz] at act
  have ch : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(c+d)=2*k-2 by omega];exact hch
  have ok : Trio.FitsHere E.Adj r u := by
    by_contra no
    obtain ⟨x,_,_,_,_,_,_,_,l,li,send,path⟩ := forced ori ch covered no
    exact ban x l li (fun i j h => sub _ _ (path i j h)) (fun i => sub _ _ (send i))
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

theorem containDual {G : ℕ} (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (ban : NoFan (rev D).Adj (10*t+11*G+30)) (T : Digraph (Fin k)) (shape : Group t G (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := contain (rev D) hk chi ban (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms contain
#print axioms containDual

end BurrP1.Twin.Spine.Rigid
