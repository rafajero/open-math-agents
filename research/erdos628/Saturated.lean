import Patterns
/- Erdős 628 P45. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Saturated
open Finset E628.Block E628.Partners E628.Second E628.CoreClass
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {D P W S H T F : Finset V} {f : V → ℕ} {i c k : ℕ} {x v : V}

def Full (D : Finset V) (f : V → ℕ) (u : V) :=
  ∀ j ∈ D.image f, j ≠ f u → ∃ w ∈ D, G.Adj u w ∧ f w = j

theorem rigid (rkD : rk G D = k)
    (forced : ∀ g : V → ℕ, Proper G D g → (D.image g).card ≤ k → D.image g ⊆ P.image g)
    (hf : Proper G D f) (sz : (D.image f).card ≤ k) (hi : i ∈ D.image f) :
    ∃ u ∈ P, f u = i ∧ Full G D f u := by
  classical
  by_contra! bad
  let I := P.filter (fun u => f u = i)
  have choices : ∀ u ∈ I, ∃ j ∈ D.image f, j ≠ i ∧ ∀ w ∈ D, G.Adj u w → f w ≠ j := by
    intro u hu
    obtain ⟨p,e⟩ := mem_filter.mp hu
    have no := bad u p e
    unfold Full at no
    push Not at no
    rw [e] at no
    exact no
  choose! b hb ne avoid using choices
  let g : V → ℕ := fun u => if u ∈ I then b u else f u
  have hg : Proper G D g := by
    intro u ud w wd e
    unfold g
    split_ifs with a d d
    · exact False.elim (hf _ ud _ wd e ((mem_filter.mp a).2.trans (mem_filter.mp d).2.symm))
    · exact (avoid u a w wd e).symm
    · exact avoid w d u ud e.symm
    · exact hf _ ud _ wd e
  have sub : D.image g ⊆ D.image f := by
    intro j hj
    obtain ⟨u,a,rfl⟩ := mem_image.mp hj
    unfold g
    split
    · exact hb _ ‹_›
    · exact mem_image_of_mem f a
  have low : rk G D ≤ (D.image g).card := TihanyCompression.lower G hg
  have same := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨u,p,e⟩ := mem_image.mp (forced g hg ((card_le_card sub).trans sz) (same ▸ hi : i ∈ D.image g))
  by_cases a : u ∈ I
  · exact ne u a ((show b u = g u from (if_pos a).symm).trans e)
  exact a (mem_filter.mpr ⟨p,((show f u = g u from (if_neg a).symm).trans e)⟩)
#print axioms rigid

theorem pairFull (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (cl : G.IsClique (T : Set V)) (two : T.card = 2)
    (ed : D = H \ T) (rkD : rk G D = 5) (hf : Proper G D f)
    (sz : (D.image f).card ≤ 5) (hi : i ∈ D.image f) :
    ∃ u ∈ common G (layer G S H) T, f u = i ∧ Full G D f u := by
  subst D
  exact rigid G rkD (fun g p s => localPalette G rank hs st he cl (a:=6)
    (by omega) p (by omega)) hf sz hi

theorem cross (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (cl : G.IsClique (T : Set V)) (two : T.card = 2)
    (ed : D = H \ T) (rkD : rk G D = 5) (hf : Proper G D f)
    (sz : (D.image f).card ≤ 5) (hi : i ∈ D.image f)
    (xd : x ∈ D) (ne : i ≠ f x)
    (out : i ∉ (common G (layer G S H) (insert x T)).image f) :
    ∃ u ∈ common G (layer G S H) T, f u = i ∧ ¬ G.Adj x u ∧
      Full G (D.erase x) f u ∧ ∃ w ∈ D.erase x, G.Adj u w ∧ f w = f x := by
  obtain ⟨u,pu,e,full⟩ := pairFull G rank hs st he cl two ed rkD hf sz hi
  have no : ¬ G.Adj x u := by
    intro xu
    obtain ⟨a,b⟩ := (commonMem G).mp pu
    apply out
    refine mem_image.mpr ⟨u,(commonMem G).mpr ⟨?_,?_⟩,e⟩
    · exact mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,fun h =>
        (mem_insert.mp h).elim xu.ne.symm (mem_sdiff.mp a).2⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|p
      · exact xu.symm
      exact b _ p
  have each : ∀ j ∈ D.image f, j ≠ f u → ∃ w ∈ D.erase x, G.Adj u w ∧ f w = j := by
    intro j h n
    obtain ⟨w,d,a,b⟩ := full j h n
    exact ⟨w,mem_erase.mpr ⟨fun h => no (h ▸ a.symm),d⟩,a,b⟩
  exact ⟨u,pu,e,no,(fun j a => each j (image_subset_image (erase_subset _ _) a)),
    each _ (mem_image_of_mem f xd) (fun h => ne (e.symm.trans h.symm))⟩
#print axioms pairFull
#print axioms cross
end E628.Saturated
