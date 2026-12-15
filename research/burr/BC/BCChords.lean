import BCPrice
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


variable {Q : Finset V} {h l δ v : ℕ} {prices : Fin d → ℕ}

def Entry (A : V → V → Prop) [DecidableRel A] (P : Fin n → V)
    (x y : Fin n) (a b e : ℕ) :=
  a ≤ (univ.filter fun j : Fin n => y.val≤j.val ∧ j.val<b ∧ A (P j) (P x)).card ∧
    (univ.filter fun j : Fin n => b≤j.val ∧ A (P j) (P x)).card≤e

/-- Each allowed chord leaves many entries before the new end and
at most d−t−l−1 entries at or after it. -/
theorem chords (ori : ∀ x y,A x y → ¬ A y x)
    (full : Unified.Full A m f) (bd : c+d=m+2) (b : Frame A f R P w)
    (len : n=c+(c-r.val-1)+2*t)
    (rv : R.val=r.val) (hr : 4≤r.val) (tt : (tips u).card=t)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (high : ∀ (i : Fin c) (j : Fin n),j.val=i.val+s → p i=P j)
    (prior : ∀ i, ∀ x∈Q, f x<f (p i))
    (stop : Blocked A P r u s t h) (order : Order r i u s t h l δ prices)
    (no : ¬Trio.FitsHere A r u) (ri : r.val≤ i.val) (pos : 1≤l)
    (sm : i.val+s+1<c) (span : i.val+s+1+δ≤c+2*t) (x : Fin n) (xe : x.val=i.val+s)
    (y : Fin n) (lo : x.val<y.val) (hi : y.val≤x.val+1+δ) (arc : A (P y) (P x)) :
    Entry A P x y ((c-1-x.val)+count r i s t l) (c+s+(y.val-x.val-1)) (d-t-l-1) := by
  let v := y.val-x.val-1
  have ye : y.val=x.val+1+v := by unfold v;omega
  obtain ⟨idx,inj,step,new,stock,before⟩ :=
    shift b rv fr st high prior ri (by omega) x y xe ye arc
  have poor := shortageAt ori full bd hr tt fr high idx inj step new stock before
    stop order (by omega) (by omega) no
  have eq : idx i=x := Fin.ext (by rw [step,if_neg (lt_irrefl _)];omega)
  have cap : f ((P ∘ idx) i)≤r.val-1+i.val+s := by
    simp only [Function.comp_apply,eq,←high i x xe]
    exact fr.cap i
  have bound := excess ori full bd new stock hr i l pos (before i) cap (by omega) (by omega) poor
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  constructor
  · rw [xe]
    rw [←card_image_of_injective _ inj] at bound
    apply bound.trans (card_le_card ?_)
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    obtain ⟨_,lt,e⟩ := mem_filter.mp ha
    simp only [Function.comp_apply,eq] at e
    have va := step a
    rw [if_pos lt] at va
    exact mem_filter.mpr ⟨mem_univ _,by omega,by unfold v at *;omega,e⟩
  let H := univ.filter fun j : Fin n => c+s+v≤j.val ∧ A (P j) (P x)
  let D := inc A univ (P (idx i)) \ (insert w (univ.image (P ∘ idx)) ∪ Q)
  change D.card+t+l<d at poor
  have sub : H.image P⊆D := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨_,gt,e⟩ := mem_filter.mp hj
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [eq];exact e⟩,fun hit => ?_⟩
    rcases mem_union.mp hit with a|a
    · obtain ⟨k,_,same⟩ := mem_image.mp ((mem_insert.mp a).resolve_left (b.sep j))
      have ek := congrArg Fin.val (pi same)
      rw [step] at ek
      split at ek <;> omega
    have low := before i (P j) a
    rw [eq] at low
    exact low.asymm (b.mono _ _ (by omega))
  have := card_le_card sub
  rw [card_image_of_injective _ pi] at this
  change H.card≤d-t-l-1
  omega
#print axioms chords

end BurrP1.Twin.Spine.Packing
