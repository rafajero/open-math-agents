import AZLane
namespace BurrP1.Twin.Spine.Retry
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5500000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

def Covered (r : Fin c) (u : Fin d → Wide.Base c) : Prop :=
  Rebook.Scope r u ∨ Rebook.Range r u ∨ Rebate.Near r u ∨
  Rebate.Sorted r (c-r.val-1) u ∨ Lane r u

theorem fit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (rg : Covered r u) : Trio.FitsHere A r u := by
  rcases rg with h|h|h|h|h
  · exact Rebook.fit ori chi hr h
  · exact Rebook.universal ori chi hr h
  · exact Rebate.near ori chi hr h
  · by_cases easy : r.val=3 ∨ c≤r.val+2
    · exact Chord.fit A ori r hr u chi (by unfold Chord.eligible;omega)
    exact Rebate.fitLists ori chi (by omega) (by omega) (by omega) (Rebate.sorted.mpr h)
  exact lane ori chi hr h

theorem longFit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (hl : Long r u) : Trio.FitsHere A r u :=
  lane ori chi hr (allTargets r u hl)

#print axioms fit
#print axioms longFit

def Family (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    (3≤r.val ∧ Covered r u) ∧
      ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Family T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,covered,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,hch,act⟩ := Relay.critical D hk chi
  rw [sz] at act
  have ch : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(c+d)=2*k-2 by omega];exact hch
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := Retry.fit ori ch covered.1 covered.2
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
    (T : Digraph (Fin k)) (shape : Family (rev T)) : ContainsSubdigraph D T := by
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

end BurrP1.Twin.Spine.Retry
