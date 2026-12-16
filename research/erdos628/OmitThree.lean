import Sight
/- Erdős 628 P38. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Sight
open Finset E628.Block E628.Partners E628.UniformCut
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W S Y : Finset V} {v t : V} {f : V → Fin 5}

theorem omitThree (rank : rk G W = 8) (ns : ¬ Split G W 6 3) (vw : v ∈ W)
    (eq : S = nb G W v) (st : Stable G S) (sy : S ⊆ Y) (yx : Y ⊆ W \ {v})
    (hf : TihanySeparator.Proper G Y f) (four : (S.image f).card = 4)
    (hi : ∀ p ∈ S.image f, ∀ q ∈ S.image f, p ≠ q →
        3 ≤ rk G (insert v (Y.filter fun x => f x = p ∨ f x = q)))
    (tw : t ∈ W \ {v}) (out : t ∉ Y ∨ f t ∉ S.image f) :
    3 ≤ ((holes G S t).image f).card := by
  by_contra! low
  have sub : holes G S t ⊆ S := fun _ h => ((holeMem G).mp h).1
  obtain ⟨P,l,r,c⟩ := exists_subsuperset_card_eq (image_subset_image sub (f:=f))
    (by omega : ((holes G S t).image f).card ≤ 2) (by omega)
  obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp c
  have ps := r (mem_insert_self p {q})
  have qs := r (mem_insert_of_mem (mem_singleton_self q))
  obtain ⟨R,rs,_,_,no⟩ := witnesses G rank ns vw eq st sy yx hf ne
    (Subset.refl _) (hi p ps q qs ne)
  obtain ⟨s,sr,m⟩ := no t (mem_sdiff.mpr ⟨(mem_sdiff.mp tw).1,by
    intro a
    rcases mem_insert.mp a with e|b
    · exact (mem_sdiff.mp tw).2 (mem_singleton.mpr e)
    obtain ⟨ty,d⟩ := mem_filter.mp b
    exact out.elim (fun h => h ty) (fun h => h (d.elim (fun e => e ▸ ps) (fun e => e ▸ qs)))⟩)
  obtain ⟨sa,sq⟩ := mem_filter.mp (rs sr)
  obtain ⟨ss,sp⟩ := mem_filter.mp sa
  have b := l (mem_image_of_mem f ((holeMem G).mpr ⟨ss,m⟩))
  simp [sp,sq] at b

#print axioms omitThree
end E628.Sight
