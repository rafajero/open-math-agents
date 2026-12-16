import CoveredFaces
/- Erdős 628 P56. Rafael Jerônimo (@rafajero) with Codex.
   Compare faces of *all* the four-cliques on a fixed triangle. -/
namespace E628.SwapGrid
open Finset E628.Block E628.Partners E628.Second E628.Escape
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W T U F : Finset V} {x z b c : V} {f : V → ℕ}

def face (T : Finset V) (z b : V) := insert b (T.erase z)
noncomputable def rest (W T : Finset V) := (W \ T) \ common G W T

theorem data (tw : T ⊆ W) (cl : G.IsClique (T : Set V)) (three : T.card = 3)
    (zt : z ∈ T) (hb : b ∈ common G W T) :
    face T z b ⊆ W ∧ G.IsClique (↑(face T z b) : Set V) ∧ (face T z b).card = 3 := by
  have h := (commonMem G).mp hb
  have c := cliqueAdd G cl hb
  have s : face T z b ⊆ insert b T := insert_subset_insert b (erase_subset _ _)
  refine ⟨s.trans (insert_subset (mem_sdiff.mp h.1).1 tw),fun _ i _ j => c (s i) (s j),?_⟩
  have ne : b ∉ T.erase z := fun k => (mem_sdiff.mp h.1).2 (mem_erase.mp k).2
  rw [face,card_insert_of_notMem ne,card_erase_of_mem zt,three]

theorem keep (hb : b ∈ common G W T) : rest G W T ⊆ W \ face T z b := by
  intro x hx
  obtain ⟨h,k⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,?_⟩
  intro j
  rcases mem_insert.mp j with rfl|r
  · exact k hb
  · exact (mem_sdiff.mp h).2 (mem_erase.mp r).2

theorem cornerIn (tw : T ⊆ W) (zt : z ∈ T) (hb : b ∈ common G W T) :
    z ∈ W \ face T z b := by
  have n := (mem_sdiff.mp ((commonMem G).mp hb).1).2
  have ne : z ≠ b := by rintro rfl; exact n zt
  simp [face,tw zt,ne]

theorem pivotIn (hb : b ∈ common G W T) (ne : b ≠ c) : b ∈ W \ face T x c := by
  obtain ⟨h,k⟩ := mem_sdiff.mp ((commonMem G).mp hb).1
  simp [face,h,ne,k]

def Cell (W T : Finset V) (z b : V) (f : V → ℕ) (U : Finset V) : Prop :=
  U ⊆ rest G W T ∧ U.card = 4 ∧ (U.image f).card = 4 ∧
  Proper G (W \ face T z b) f ∧ ((W \ face T z b).image f).card = 5 ∧
  (∀ u ∈ U, G.Adj b u) ∧ ∀ t ∈ T, t ≠ z → ∀ u ∈ U, G.Adj t u

theorem selectCell (rank : rk G W = 8) (tw : T ⊆ W) (cl : G.IsClique (T : Set V))
    (three : T.card = 3) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (zt : z ∈ T) (hb : b ∈ common G W T) (low : rk G (W \ face T z b) < 6) :
    ∃ f U, Cell G W T z b f U := by
  obtain ⟨pw,cp,np⟩ := data G tw cl three zt hb
  obtain ⟨g,R,sub,hg,k,m,im⟩ := Ink.rainbow G (a:=6) rank (by decide) pw cp np low
  have l : 4 ≤ (R.erase z).card := by
    by_cases p : z ∈ R
    · rw [card_erase_of_mem p,m]
    rw [erase_eq_of_notMem p,m]; decide
  obtain ⟨S,hS,sz⟩ := exists_subset_card_eq l
  have sr := hS.trans (erase_subset _ _)
  have br : b ∈ face T z b := mem_insert_self _ _
  have a : ∀ u ∈ S, G.Adj b u :=
    fun _ h => (((commonMem G).mp (sub (sr h))).2 b br).symm
  have d : S ⊆ rest G W T := by
    intro u hu
    have h := mem_sdiff.mp ((commonMem G).mp (sub (sr hu))).1
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h.1,fun t => h.2 (mem_insert_of_mem
      (mem_erase.mpr ⟨(mem_erase.mp (hS hu)).1,t⟩))⟩,
        fun t => Ink.stable G tw cl three cap b hb u t (a u hu)⟩
  have inj := card_image_iff.mp (im.trans m.symm)
  refine ⟨g,S,d,sz,?_,hg,k,a,?_⟩
  · exact (card_image_iff.mpr (fun _ h _ j => inj (sr h) (sr j))).trans sz
  · intro t ht ne u hu
    exact (((commonMem G).mp (sub (sr hu))).2 t
      (mem_insert_of_mem (mem_erase.mpr ⟨ne,ht⟩))).symm

omit [Fintype V] [DecidableEq V] in
theorem twoSpare (h : Proper G F f) (sz : (F.image f).card ≤ 5)
    (uf : U ⊆ F) (bf : b ∈ F) (xf : x ∈ F) (bx : G.Adj b x)
    (bu : ∀ u ∈ U, G.Adj b u) (xu : ∀ u ∈ U, G.Adj x u) :
    (U.image f).card ≤ 3 := by
  have sub : U.image f ⊆ ((F.image f).erase (f b)).erase (f x) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨h u (uf hu) x xf (xu _ hu).symm,
      mem_erase.mpr ⟨h u (uf hu) b bf (bu _ hu).symm,mem_image_of_mem f (uf hu)⟩⟩
  have e := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨h x xf b bf bx.symm,mem_image_of_mem f xf⟩),
      card_erase_of_mem (mem_image_of_mem f bf)] at e
  omega

theorem cross (tw : T ⊆ W) (xt : x ∈ T) (hb : b ∈ common G W T)
    (hc : c ∈ common G W T) (ne : b ≠ c) (ud : U ⊆ rest G W T)
    (bu : ∀ u ∈ U, G.Adj b u) (xu : ∀ u ∈ U, G.Adj x u)
    (h : Proper G (W \ face T x c) f) (sz : ((W \ face T x c).image f).card ≤ 5) :
    (U.image f).card ≤ 3 :=
  twoSpare G h sz (ud.trans (keep G hc)) (pivotIn G hb ne) (cornerIn G tw xt hc)
    (((commonMem G).mp hb).2 x xt) bu xu
#print axioms data
#print axioms keep
#print axioms cornerIn
#print axioms pivotIn
#print axioms selectCell
#print axioms twoSpare
#print axioms cross
end E628.SwapGrid
