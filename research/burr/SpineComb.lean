import SpineIn
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k : ℕ}

def Spacing (u : Fin d → Fin c) :=
  ∀ z : Fin d, 2*(univ.filter (fun w => (u z).val ≤ (u w).val)).card + (u z).val ≤ 2*d+2

def CombEdge (u : Fin d → Fin c) : Fin c ⊕ Fin d → Fin c ⊕ Fin d → Prop
  | .inl j, .inl i => i.val+1 = j.val
  | .inr z, .inl i => u z=i
  | _, _ => False

def Comb (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Fin c ⊕ Fin d), ∃ u : Fin d → Fin c,
    0 < c ∧ Spacing u ∧ ∀ x y, T.Adj x y → CombEdge u (e x) (e y)

set_option maxHeartbeats 900000 in
theorem comb (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Comb T) : ContainsSubdigraph D T := by
  classical
  obtain ⟨c,d,e,u,hc,sp,arcs⟩ := shape
  have sz : k = c+d := by simpa using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  have ch : ((2*(k-2)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(k-2)+2 = 2*k-2 by omega];exact chi
  obtain ⟨p,pi,rank,path⟩ := backwards E.Adj hc (by omega) ch
  have edge : ∀ i j, i.val+1=j.val → E.Adj (p j) (p i) := path
  let L := fun z => inc E.Adj univ (p (u z)) \ univ.image p
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,small⟩ := J.exists_min_image (fun w => (u w).val) ne
      have s : J ⊆ univ.filter (fun w => (u z).val ≤ (u w).val) :=
        fun w h => mem_filter.mpr ⟨mem_univ _,small w h⟩
      have := card_le_card s
      have := sp z
      have cap := (rank (u z)).2
      change 2*(k-2)+1 ≤ 2*(inc E.Adj univ (p (u z))).card+(u z).val at cap
      have n := card_le_univ J
      rw [Fintype.card_fin] at n
      have lower : J.card ≤ (L z).card := by
        unfold L
        by_cases pos : 0 < (u z).val
        · have := missTwo E.Adj ori p pi edge univ (u z) pos
          omega
        have := outside E.Adj ori univ p (u z)
        omega
      exact lower.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have sep (i z) : p i ≠ g z := fun v => (mem_sdiff.mp (gl z)).2
    (mem_image.mpr ⟨i,mem_univ _,v⟩)
  let f := Sum.elim p g
  have copy : ∀ x y, CombEdge u x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|w) h <;> simp only [CombEdge] at h
    · exact edge j i h
    subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj pi gi sep).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩

theorem combDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Comb (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := comb (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩
#print axioms comb
#print axioms combDual
end BurrP1.Twin.Spine
