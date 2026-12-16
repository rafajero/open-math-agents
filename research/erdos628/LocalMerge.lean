import Palette

/- Erdős 628 P32. Rafael Jerônimo (@rafajero) with Codex.
   Local form of Palette.mergePair. A single witness on the two
   classes suffices, without a cardinality bound on the boundary. -/
namespace E628.LocalMerge
open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {S Y : Finset V} {k : ℕ} {f : V → Fin k} {p q : Fin k}

theorem merge (sy : S ⊆ Y) (hf : TihanySeparator.Proper G Y f)
    (ps : p ∈ S.image f) (qs : q ∈ S.image f) (ne : p ≠ q)
    (mono : ∃ q' : V → Fin 2, TihanySeparator.Proper G
      (Y.filter fun u => f u = p ∨ f u = q) q' ∧
      ∀ x ∈ S ∩ (Y.filter fun u => f u = p ∨ f u = q), q' x = 0) :
    ∃ g : V → Fin k, TihanySeparator.Proper G Y g ∧ (S.image g).card < (S.image f).card := by
  let K := Y.filter fun u => f u = p ∨ f u = q
  have outside {u : V} (uy : u ∈ Y) (no : u ∉ K) : f u ≠ p ∧ f u ≠ q :=
    ⟨fun e => no (mem_filter.mpr ⟨uy,Or.inl e⟩),fun e => no (mem_filter.mpr ⟨uy,Or.inr e⟩)⟩
  obtain ⟨h,ph,zero⟩ := mono
  let r := fun u => if h u = 0 then p else q
  let g := fun u => if u ∈ K then r u else f u
  have cross {u v : V} (vy : v ∈ Y) (no : v ∉ K) : r u ≠ f v := by
    unfold r
    split
    · exact (outside vy no).1.symm
    · exact (outside vy no).2.symm
  have pg : TihanySeparator.Proper G Y g := by
    intro u hu v hv e
    by_cases uk : u ∈ K <;> by_cases vk : v ∈ K
    · have d := ph u uk v vk e
      simp only [g,if_pos uk,if_pos vk,r]
      split_ifs <;> omega
    · simpa only [g,if_pos uk,if_neg vk] using (cross (u:=u) hv vk)
    · simpa only [g,if_neg uk,if_pos vk] using (cross (u:=v) hu uk).symm
    · simpa only [g,if_neg uk,if_neg vk] using hf _ hu _ hv e
  have inc : S.image g ⊆ (S.image f).erase q := by
    intro i hi
    obtain ⟨u,us,rfl⟩ := mem_image.mp hi
    by_cases uk : u ∈ K
    · simp only [g,if_pos uk,r,if_pos (zero u (mem_inter.mpr ⟨us,uk⟩))]
      exact mem_erase.mpr ⟨ne,ps⟩
    · simp only [g,if_neg uk]
      exact mem_erase.mpr ⟨(outside (sy us) uk).2,mem_image_of_mem f us⟩
  exact ⟨g,pg,(card_le_card inc).trans_lt (card_erase_lt_of_mem qs)⟩

#print axioms merge
end E628.LocalMerge
