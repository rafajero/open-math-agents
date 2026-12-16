import OMAReductions.R_Erdos628_erdos_628_R2

/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary observations for the strategy review after P13.
   We use the R2 interface of @aptimass and do not assume R2.H2. -/
namespace E628.Anchor
open Finset OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
noncomputable abbrev r (A : Finset V) := (G.induce (A : Set V)).chromaticNumber.toNat
def Split (W : Finset V) (a b : ℕ) :=
  ∃ S ⊆ W, a ≤ r G S ∧ b ≤ r G (W \ S)
variable {W P Y C : Finset V} {a p t : ℕ}

/-- If some set outside P survives the deletion of Y with a colours,
we get the required partition, provided P and Y meet the other demand. -/
theorem splitOfSurvival (pw : P ⊆ W) (yw : Y ⊆ W \ P) (ch : C ⊆ W \ P)
    (high : p + t ≤ r G (P ∪ Y)) (surv : a ≤ r G (C \ Y)) :
    Split G W a (p+t) := by
  obtain ⟨mono, _⟩ := join_facts G (r G) (color_minimum G)
  refine ⟨C \ Y, sdiff_subset.trans (ch.trans sdiff_subset), surv, high.trans (mono ?_)⟩
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact mem_sdiff.mpr ⟨pw h, fun e => (mem_sdiff.mp (ch (mem_sdiff.mp e).1)).2 h⟩
  · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (yw h)).1, fun e => (mem_sdiff.mp e).2 h⟩

/-- In the absence of a split, every full-rank subset of W minus P
must lose all t colours on deletion of every admissible block Y. -/
theorem blockLoss (bal : a + (p+t) = r G W + 1) (no : ¬ Split G W a (p+t))
    (pw : P ⊆ W) (rp : r G P ≤ p) (yw : Y ⊆ W \ P) (ry : r G Y ≤ t)
    (high : p+t ≤ r G (P ∪ Y)) :
    r G (W \ P) + 1 = a + t ∧
    ∀ C ⊆ W \ P, r G (W \ P) ≤ r G C →
      r G (C ∩ Y) = t ∧ r G (C \ Y) + 1 = a := by
  obtain ⟨mono, un, _⟩ := join_facts G (r G) (color_minimum G)
  have base := un P (W \ P)
  rw [union_sdiff_of_subset pw] at base
  have loss (D : Finset V) (dh : D ⊆ W \ P) :
      r G D ≤ r G (D ∩ Y) + r G (D \ Y) ∧ r G (D ∩ Y) ≤ t ∧ r G (D \ Y) < a := by
    have cov : D ⊆ (D ∩ Y) ∪ (D \ Y) := by
      intro x hx
      by_cases hy : x ∈ Y
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,hy⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hy⟩)
    exact ⟨(mono cov).trans (un _ _), (mono inter_subset_right).trans ry,
      lt_of_not_ge (fun e => no (splitOfSurvival G pw yw dh high e))⟩
  obtain ⟨l,u,v⟩ := loss _ (Subset.refl (W \ P))
  constructor
  · omega
  intro D dh ge
  obtain ⟨h,i,j⟩ := loss D dh
  constructor <;> omega

/-- For a compatible pair of vertices the endpoints belong to every
full-rank subset of the residual graph, and their deletion costs exactly two.
This does not assert that every edge of that graph is compatible. -/
theorem pairLoss (bal : a + (p+2) = r G W + 1) (no : ¬ Split G W a (p+2))
    (pw : P ⊆ W) (rp : r G P ≤ p) {x y : V} (yw : ({x,y} : Finset V) ⊆ W \ P)
    (high : p+2 ≤ r G (P ∪ {x,y})) :
    r G (W \ P) = a+1 ∧
    ∀ C ⊆ W \ P, r G (W \ P) ≤ r G C →
      x ∈ C ∧ y ∈ C ∧ r G (C \ {x,y}) + 1 = a := by
  have small (D : Finset V) : r G D ≤ D.card := by
    obtain ⟨_,_,h⟩ := (color_minimum G D).1
    unfold r
    rw [← h]
    exact card_image_le
  have ry : r G {x,y} ≤ 2 := (small _).trans (by
    by_cases e : x = y <;> simp [e])
  obtain ⟨eq,loss⟩ := blockLoss G bal no pw rp yw ry high
  refine ⟨by omega, ?_⟩
  intro D dh ge
  obtain ⟨sz,low⟩ := loss D dh ge
  have full := small (D ∩ {x,y})
  have inc : ({x,y} : Finset V) ⊆ D := by
    intro v hv
    by_contra h
    have lt := card_lt_card (show D ∩ {x,y} ⊂ ({x,y} : Finset V) from
      ⟨inter_subset_right, fun sub => h (mem_inter.mp (sub hv)).1⟩)
    have two : ({x,y} : Finset V).card ≤ 2 := by
      by_cases e : x = y <;> simp [e]
    omega
  exact ⟨inc (by simp), inc (by simp), low⟩

#print axioms splitOfSurvival
#print axioms blockLoss
#print axioms pairLoss
end E628.Anchor
