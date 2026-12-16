import Refine
import Twelve
/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.SideLift
open Finset E628.Block E628.Partners E628.Palette E628.Refine
open TihanySeparator (lower)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B Y U : Finset V} {b : V → Fin 2} {i : Fin 2}
variable {f : V → Fin 5} {p q : Fin 5}

omit [Fintype V] in
theorem otherSide (rank : rk G W = 8)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (hb : TihanySeparator.Proper G A b)
    (mark : ∀ x ∈ A, ∀ y ∈ W \ (A ∪ B), G.Adj x y → (b x = i ↔ y ∈ U))
    (few : ((W \ (A ∪ B)) \ U).card ≤ 1)
    (sy : U ⊆ Y) (hf : TihanySeparator.Proper G (A ∪ Y) f)
    {g : V → Fin 7} (hg : TihanySeparator.Proper G (W \ A) g)
    (rep : ∀ c : Fin 5, ∃ j : Fin 7, ∀ x ∈ U, g x = j → f x = c) : False := by
  choose t ht using rep
  let D := (W \ (A ∪ B)) \ U
  let P := (univ.image t) ∪ D.image g
  have size : P.card < 7 := by
    have d : (D.image g).card ≤ 1 := card_image_le.trans few
    have a : (univ.image t).card ≤ 5 := card_image_le.trans (by simp)
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨j,_,nj⟩ := not_subset.mp (show ¬ univ ⊆ P by
    intro h
    have m := card_le_card h
    rw [card_univ,Fintype.card_fin] at m
    omega)
  have no (c : Fin 5) : t c ≠ j := fun eq =>
    nj (mem_union_left _ (mem_image.mpr ⟨c,mem_univ _,eq⟩))
  let z := fun x => if b x = i then t (f x) else j
  have cross {x y : V} (xa : x ∈ A) (yw : y ∈ W) (ya : y ∉ A)
      (e : G.Adj x y) : z x ≠ g y := by
    have ys : y ∈ W \ (A ∪ B) := mem_sdiff.mpr ⟨yw,
      fun m => (mem_union.mp m).elim ya (fun yb => anti x xa y yb e)⟩
    have eq := mark x xa y ys e
    by_cases h : b x = i
    · have yu := eq.mp h
      simp only [z,if_pos h]
      exact fun d => hf _ (mem_union_left _ xa) _ (mem_union_right _ (sy yu)) e
        (ht (f x) y yu d.symm).symm
    · simp only [z,if_neg h]
      exact fun d => nj (mem_union_right _ (mem_image.mpr
        ⟨y,mem_sdiff.mpr ⟨ys,fun a => h (eq.mpr a)⟩,d.symm⟩))
  let h := fun x => if x ∈ A then z x else g x
  have ph : TihanySeparator.Proper G W h := by
    intro x hx y hy e
    by_cases xa : x ∈ A <;> by_cases ya : y ∈ A
    · have ne := hb x xa y ya e
      simp only [h,if_pos xa,if_pos ya,z]
      split_ifs <;> first | exact no _ | exact (no _).symm | omega
    · simpa only [h,if_pos xa,if_neg ya] using cross xa hy ya e
    · simpa only [h,if_neg xa,if_pos ya] using (cross ya hx xa e.symm).symm
    · simpa only [h,if_neg xa,if_neg ya] using
        hg _ (mem_sdiff.mpr ⟨hx,xa⟩) _ (mem_sdiff.mpr ⟨hy,ya⟩) e
  have bound : rk G W ≤ 7 := lower G ph
  omega
#print axioms otherSide

theorem restore (rank : rk G W = 8) (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (high : 7 ≤ rk G (W \ A)) (fx : Rigid.Fixed G A)
    (hb : TihanySeparator.Proper G A b) (i : Fin 2)
    (eq : Side.U G A (W \ (A ∪ B)) b i = U)
    (size : U.card ≤ 10) (few : ((W \ (A ∪ B)) \ U).card ≤ 1)
    (sy : U ⊆ Y) (yx : Y ⊆ W \ A) (hf : TihanySeparator.Proper G (A ∪ Y) f)
    (ne : p ≠ q) (big : 5 ≤ (rest U f p q).card)
    (all : ∀ c, (rest U f p q).card +
      2 * ((rest U f p q).filter fun x => f x = c).card ≤ U.card) :
    rk G (A ∪ (Y.filter fun x => f x = p ∨ f x = q)) ≤ 2 := by
  by_contra! h
  let K := Y.filter fun x => f x = p ∨ f x = q
  have low := lowOutside G ns (union_subset aw ((filter_subset _ _).trans (yx.trans sdiff_subset))) h
  have e : (W \ A) \ K = W \ (A ∪ K) := by
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  obtain ⟨g,hg,gp,gq⟩ := mix G sy yx ne (TihanySeparator.restrict G hf subset_union_right)
    (by rw [show (Y.filter fun x => f x = p ∨ f x = q) = K from rfl,e]; exact Nat.le_of_lt_succ low)
  refine otherSide G rank anti hb (i:=i) ?_ few sy hf hg (reps ne size big all gp gq)
  have sx : W \ (A ∪ B) ⊆ W \ A := by
    intro x hx
    simp only [mem_sdiff,mem_union] at hx ⊢
    tauto
  intro x xa y ys xy
  rw [← eq]
  refine ⟨fun m => (Side.memU G).mpr ⟨ys,x,xa,m,xy⟩,?_⟩
  intro yi
  by_contra n
  have d := Side.separate G ns aw high sx fx hb n
  exact disjoint_left.mp d ((Side.memU G).mpr ⟨ys,x,xa,rfl,xy⟩) yi
#print axioms restore
end E628.SideLift
