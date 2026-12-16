import Return
import Palette
/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Refine
open Finset E628.Block E628.Palette E628.Partners
open TihanySeparator (paint lower)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B X S K Y : Finset V} {f : V → Fin 5} {p q : Fin 5}

omit [Fintype V] in
theorem lift (rank : rk G W = 8)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sy : W \ (A ∪ B) ⊆ Y) (hf : TihanySeparator.Proper G (A ∪ Y) f)
    {g : V → Fin 7} (hg : TihanySeparator.Proper G (W \ A) g)
    (rep : ∀ c : Fin 5, ∃ j : Fin 7, ∀ x ∈ W \ (A ∪ B), g x = j → f x = c)
    (all : ∀ j : Fin 7, ∃ x ∈ W \ (A ∪ B), g x = j) : False := by
  choose t ht using rep
  have inj : Function.Injective t := by
    intro c d eq
    obtain ⟨x,hx,e⟩ := all (t c)
    exact (ht c x hx e).symm.trans (ht d x hx (e.trans eq))
  have cross {x y : V} (xa : x ∈ A) (yw : y ∈ W) (ya : y ∉ A)
      (e : G.Adj x y) : t (f x) ≠ g y := by
    have ys : y ∈ W \ (A ∪ B) := mem_sdiff.mpr ⟨yw,
      fun m => (mem_union.mp m).elim ya (fun yb => anti x xa y yb e)⟩
    exact fun eq => hf x (mem_union_left _ xa) y (mem_union_right _ (sy ys)) e
      (ht (f x) y ys eq.symm).symm
  let h := fun x => if x ∈ A then t (f x) else g x
  have ph : TihanySeparator.Proper G W h := by
    intro x hx y hy e
    by_cases xa : x ∈ A <;> by_cases ya : y ∈ A
    · simp only [h,if_pos xa,if_pos ya]
      exact fun z => hf _ (mem_union_left _ xa) _ (mem_union_left _ ya) e (inj z)
    · simpa only [h,if_pos xa,if_neg ya] using cross xa hy ya e
    · simpa only [h,if_neg xa,if_pos ya] using (cross ya hx xa e.symm).symm
    · simpa only [h,if_neg xa,if_neg ya] using
        hg _ (mem_sdiff.mpr ⟨hx,xa⟩) _ (mem_sdiff.mpr ⟨hy,ya⟩) e
  have bound : rk G W ≤ 7 := lower G ph
  omega
#print axioms lift

/-- Keep two specified classes and use five fresh labels for the rest. -/
theorem mix (sy : S ⊆ Y) (yx : Y ⊆ X) (ne : p ≠ q)
    (hf : TihanySeparator.Proper G Y f)
    (low : rk G (X \ (Y.filter fun u => f u = p ∨ f u = q)) ≤ 5) :
    ∃ g : V → Fin 7, TihanySeparator.Proper G X g ∧
      (∀ x ∈ S, g x = 0 ↔ f x = p) ∧ (∀ x ∈ S, g x = 1 ↔ f x = q) := by
  let K := Y.filter fun u => f u = p ∨ f u = q
  let P : Finset (Fin 7) := univ \ {0,1}
  have pc : P.card = 5 := by decide
  obtain ⟨t,ht,sub,_⟩ := paint G (by decide : 0 < 7) P (S:=X \ K) (low.trans pc.ge)
  let g : V → Fin 7 := fun x => if x ∈ K then (if f x = p then 0 else 1) else t x
  have out {x : V} (xx : x ∈ X) (no : x ∉ K) : t x ≠ 0 ∧ t x ≠ 1 := by
    have h := (mem_sdiff.mp (sub (mem_image_of_mem _ (mem_sdiff.mpr ⟨xx,no⟩)))).2
    simpa only [mem_insert,mem_singleton,not_or] using h
  have cross {x y : V} (xk : x ∈ K) (yx : y ∈ X) (yk : y ∉ K) : g x ≠ g y := by
    simp only [g,if_pos xk,if_neg yk]
    split
    · exact (out yx yk).1.symm
    · exact (out yx yk).2.symm
  have proper : TihanySeparator.Proper G X g := by
    intro x xx y yx e
    by_cases xk : x ∈ K <;> by_cases yk : y ∈ K
    · obtain ⟨xy,a⟩ := mem_filter.mp xk
      obtain ⟨yy,b⟩ := mem_filter.mp yk
      have diff := hf x xy y yy e
      simp only [g,if_pos xk,if_pos yk]
      split_ifs <;> omega
    · exact cross xk yx yk
    · exact (cross yk xx xk).symm
    · simpa only [g,if_neg xk,if_neg yk] using
        ht x (mem_sdiff.mpr ⟨xx,xk⟩) y (mem_sdiff.mpr ⟨yx,yk⟩) e
  refine ⟨g,proper,?_,?_⟩ <;> intro x xs <;> by_cases xk : x ∈ K
  · simp [g,xk]
  · have d := out (yx (sy xs)) xk
    have a : f x ≠ p := fun h => xk (mem_filter.mpr ⟨sy xs,Or.inl h⟩)
    simp [g,xk,d.1,a]
  · have a := (mem_filter.mp xk).2
    simp only [g,if_pos xk]
    split_ifs <;> omega
  · have d := out (yx (sy xs)) xk
    have a : f x ≠ q := fun h => xk (mem_filter.mpr ⟨sy xs,Or.inr h⟩)
    simp [g,xk,d.2,a]
#print axioms mix

omit [Fintype V] [DecidableEq V] in
theorem reps (ne : p ≠ q) (size : S.card ≤ 10)
    (big : 5 ≤ (rest S f p q).card)
    (all : ∀ c, (rest S f p q).card + 2 * ((rest S f p q).filter fun x => f x = c).card ≤ S.card)
    {g : V → Fin 7} (gp : ∀ x ∈ S, g x = 0 ↔ f x = p)
    (gq : ∀ x ∈ S, g x = 1 ↔ f x = q) :
    ∀ c : Fin 5, ∃ j : Fin 7, ∀ x ∈ S, g x = j → f x = c := by
  intro c
  by_cases cp : c = p
  · subst c
    exact ⟨0,fun x hx => (gp x hx).mp⟩
  by_cases cq : c = q
  · subst c
    exact ⟨1,fun x hx => (gq x hx).mp⟩
  let R := rest S f p q
  let T := R.filter fun x => f x ≠ c
  have inc : T.image f ⊆ univ \ {c,p,q} := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨xr,xc⟩ := mem_filter.mp hx
    obtain ⟨xp,xq⟩ := mem_filter.mp xr
    simp [xc,xq,(mem_filter.mp xp).2]
  have b := card_le_card inc
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp [cp,cq]),card_pair ne] at b
  have num := card_le_mul_card_image (f:=f) T 2 (by
    intro i _
    apply (card_le_card (filter_subset_filter _ (show T ⊆ R from filter_subset _ _))).trans
    have a := all i
    unfold R
    omega)
  have miss : ¬ (univ \ ({0,1} : Finset (Fin 7))) ⊆ T.image g := by
    intro h
    have z := (card_le_card h).trans card_image_le
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_pair (by decide : (0 : Fin 7) ≠ 1)] at z
    omega
  obtain ⟨j,hj,no⟩ := not_subset.mp miss
  have jj := (mem_sdiff.mp hj).2
  simp only [mem_insert,mem_singleton,not_or] at jj
  refine ⟨j,?_⟩
  intro x hx eq
  by_contra xc
  have xp : f x ≠ p := fun h => jj.1 (eq.symm.trans ((gp x hx).mpr h))
  have xq : f x ≠ q := fun h => jj.2 (eq.symm.trans ((gq x hx).mpr h))
  exact no (mem_image.mpr ⟨x,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,xp⟩,xq⟩,xc⟩,eq⟩)
#print axioms reps

theorem restoreFive (rank : rk G W = 8) (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (full : ∀ g : V → Fin 7, TihanySeparator.Proper G (W \ A) g →
      ((W \ (A ∪ B)).image g).card = 7)
    (sy : W \ (A ∪ B) ⊆ Y) (yx : Y ⊆ W \ A)
    (hf : TihanySeparator.Proper G (A ∪ Y) f)
    (ne : p ≠ q) (size : (W \ (A ∪ B)).card ≤ 10)
    (big : 5 ≤ (rest (W \ (A ∪ B)) f p q).card)
    (all : ∀ c, (rest (W \ (A ∪ B)) f p q).card +
      2 * ((rest (W \ (A ∪ B)) f p q).filter fun x => f x = c).card ≤ (W \ (A ∪ B)).card) :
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
  apply lift G rank anti sy hf hg (reps ne size big all gp gq)
  have eq : (W \ (A ∪ B)).image g = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [full g hg,card_univ,Fintype.card_fin])
  exact fun j => mem_image.mp (eq.symm ▸ mem_univ j : j ∈ (W \ (A ∪ B)).image g)
#print axioms restoreFive
end E628.Refine
