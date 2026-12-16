import Nine

/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Wide
open Finset E628.Block E628.Partners
open TihanySeparator (paint)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A X S K : Finset V} {k m : ℕ}

/-- After splitting the available palette, the boundary needs at
least k-m vertices outside any block receiving the first m colours. -/
theorem residue (hk : 0 < k) (mk : m ≤ k)
    (full : ∀ f : V → Fin k, TihanySeparator.Proper G X f → (S.image f).card = k)
    (low : rk G K ≤ m) (rest : rk G (X \ K) ≤ k - m) : k - m ≤ (S \ K).card := by
  obtain ⟨P,pu,pc⟩ := exists_subset_card_eq (s:= (univ : Finset (Fin k))) (n:=m)
    (by simpa using mk)
  obtain ⟨f,hf,fp,_⟩ := paint G hk P (S:=K) (low.trans pc.ge)
  obtain ⟨g,hg,gp,_⟩ := paint G hk (univ \ P) (S:=X \ K)
    (by rw [card_sdiff_of_subset pu,card_univ,Fintype.card_fin,pc]; exact rest)
  let h := fun x => if x ∈ K then f x else g x
  have diff {x y : V} (xk : x ∈ K) (yx : y ∈ X) (yk : y ∉ K) : f x ≠ g y := by
    intro e
    exact (mem_sdiff.mp (gp (mem_image_of_mem g (mem_sdiff.mpr ⟨yx,yk⟩)))).2
      (e ▸ fp (mem_image_of_mem f xk))
  have ph : TihanySeparator.Proper G X h := by
    intro x hx y hy e
    by_cases xk : x ∈ K <;> by_cases yk : y ∈ K
    · simpa only [h,if_pos xk,if_pos yk] using hf x xk y yk e
    · simpa only [h,if_pos xk,if_neg yk] using diff xk hy yk
    · simpa only [h,if_neg xk,if_pos yk] using (diff yk hx xk).symm
    · simpa only [h,if_neg xk,if_neg yk] using
        hg x (mem_sdiff.mpr ⟨hx,xk⟩) y (mem_sdiff.mpr ⟨hy,yk⟩) e
  have inc : S.image h ⊆ P ∪ ((S \ K).image h) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    by_cases xk : x ∈ K
    · exact mem_union_left _ (by simp only [h,if_pos xk]; exact fp (mem_image_of_mem _ xk))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,xk⟩))
  have b := (card_le_card inc).trans (card_union_le _ _)
  have d : ((S \ K).image h).card ≤ (S \ K).card := card_image_le
  rw [pc,full h ph] at b
  omega

def Flex (X S : Finset V) : Prop :=
  ∀ K ⊆ X, rk G K ≤ 2 → (S \ K).card ≤ 4 →
    ∃ f : V → Fin 2, TihanySeparator.Proper G K f ∧ ∀ x ∈ S ∩ K, f x = 0

theorem restore (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (full : ∀ f : V → Fin 7, TihanySeparator.Proper G (W \ A) f → (S.image f).card = 7)
    (kx : K ⊆ W \ A) (low : rk G K ≤ 2) (few : (S \ K).card ≤ 4) :
    rk G (A ∪ K) ≤ 2 := by
  by_contra! big
  have bad := lowOutside G ns (union_subset aw (kx.trans sdiff_subset)) big
  have eq : (W \ A) \ K = W \ (A ∪ K) := by
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  have tiny := residue G (by decide : 0 < 7) (by decide : 2 ≤ 7)
    full low (by rw [eq]; exact Nat.le_of_lt_succ bad)
  omega

#print axioms residue
#print axioms Flex
#print axioms restore
end E628.Wide
