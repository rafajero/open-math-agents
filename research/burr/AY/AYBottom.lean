import AYTop
namespace BurrP1.Twin.Spine.Rebook
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach
variable {s C : ℕ}
theorem bottom (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Unified.Full A m f) (budget : c+d=m+2) (b : Loose A f s r p w)
    (lex : Optimal A f s C r p w) {Q : Finset V} (st : Stock A f r p w t Q)
    (i : Fin c) (low : i.val<r.val) (loss : ℕ) (one : 1≤loss)
    (cheap : f (p i)≤C) (ok : C+1≤2*(r.val+loss) ∨ i.val+s≤r.val+t+2*loss) :
    d≤(inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card+t+loss := by
  by_contra! short
  have bad : (inc A univ (p i) \ insert w (univ.image p)).card+1<d := by
    let I := inc A univ (p i)
    let B := insert w (univ.image p)
    have part : I \ B ⊆ (I \ (B ∪ Q)) ∪ Q := by
      intro x hx
      obtain ⟨a,h⟩ := mem_sdiff.mp hx
      by_cases u : x∈Q
      · exact mem_union_right _ u
      exact mem_union_left _ (mem_sdiff.mpr ⟨a,fun g => (mem_union.mp g).elim h u⟩)
    have := (card_le_card part).trans (card_union_le _ _)
    rw [st.size] at this
    change (I \ (B ∪ Q)).card+t+loss<d at short
    change (I \ B).card+1<d
    omega
  obtain ⟨q,cut,cert⟩ := full _ (b.pos i)
  have pos : 0<q := by
    by_contra! z
    let B := insert w (univ.image p)
    let I := inc A univ (p i)
    have sub : I ∩ B ⊆ B.erase (p i) := by
      intro x hx
      obtain ⟨h,g⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨by rintro rfl;have a := (mem_filter.mp h).2;exact ori _ _ a a,g⟩
    have card : B.card≤c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
    have er := card_erase_add_one (show p i ∈ B from mem_insert_of_mem (mem_image_of_mem p (mem_univ i)))
    have eq := card_sdiff_add_card_inter I B
    have := card_le_card sub
    change (I \ B).card+1<d at bad
    have le : (inc A (pool f q) (p i)).card≤I.card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    have := cert.1.1.1
    omega
  obtain ⟨L,dl,il,lt,hw,mx,_⟩ := longest good b i
  by_cases large : r.val≤L
  · have shorter : Down A f w (p i) (r.val-1) := by
      obtain ⟨Q,top,po,st,step,sep⟩ := dl
      let y (i : ℕ) := L-(r.val-1)+i
      refine ⟨Q ∘ y,?_,fun j h => po _ (by dsimp [y];omega),
        fun j k u v => st _ _ (by dsimp [y];omega) (by dsimp [y];omega),
        fun j h => step (y j) (by dsimp [y];omega),fun j h => sep _ (by dsimp [y];omega)⟩
      simpa [y,show L-(r.val-1)+(r.val-1)=L by omega] using top
    have a := highCount ori b lex cheap shorter (by omega) (by omega) q
    dsimp only at a

    by_cases nl : q<f w
    · rw [if_pos nl] at a
      have h := discount b i q
      have dc := Ascent.width (backers A f p i q) 0 i.val
        (fun j hj => ⟨by omega,(mem_filter.mp hj).2.1⟩)
      have adj : (both A f q (p i)).image f ⊆ Icc 1 q := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        have h : x∈Rich.Low f q := by
          rcases mem_union.mp hx with h|h <;> exact (mem_filter.mp h).1
        exact mem_Icc.mpr (mem_filter.mp h).2
      have cap := card_le_card adj
      rw [Nat.card_Icc] at cap
      have := cert.2 pos
      have := b.wh
      have e := external A f q (p i) (insert w (univ.image p))
      omega
    rw [if_neg nl] at a
    have v := charged b st budget cut pos cert r.val 0 (by dsimp only;omega)
    have g := gaps b st i low
    have := b.cap r
    have small : (Q.filter fun x => f (p i)<f x).card≤t := st.size ▸ card_le_card (filter_subset _ _)
    omega
  have a := highCount ori b lex cheap dl (by omega) il q
  dsimp only at a
  have u := unionBound good b cut hw mx
  have h := discount b i q
  have e := external A f q (p i) (insert w (univ.image p))
  have charge := cert.2 pos
  by_cases tip : q<f w
  · rw [if_pos tip] at a u
    omega
  rw [if_neg tip] at a u
  omega

#print axioms bottom

end BurrP1.Twin.Spine.Rebook
