import SyncOverlap
/- Erdős 628 P61. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Sync
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

open E628.SameRow
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable [Fintype V] {U Q H X L : Finset V} {s t : ℕ}
variable {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}

variable {f : V → Fin 5} {i j : Fin 5}

def Direction (W X H T : Finset V) := X ⊆ W \ T ∧ (T ∩ H).Nonempty

theorem opposing (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ i j, j ≠ i ∧ ∃ M : Finset (Finset V), M.card = 19 ∧
      ∀ T ∈ M, Target G W 3 T ∧
        let X := zone G W K u f i j
        let H := zone G W K u f j i
        common G W T ⊆ X ∩ H ∧ (Direction W X H T ∨ Direction W H X T) := by
  obtain ⟨i,j,ne,d⟩ := pairDemand G rank ns cap kw ck two ur hf
  obtain ⟨L,l,p⟩ := collectAt G kw two ur hf ne
  obtain ⟨N,n,q⟩ := collectAt G kw two ur hf ne.symm
  have dis : Disjoint L N := by
    apply disjoint_left.mpr
    intro T a b
    obtain ⟨x,h⟩ := (p T a).2.2.2
    exact (mem_sdiff.mp ((q T b).2.1 (mem_inter.mp h).2)).2 (mem_inter.mp h).1
  rw [l,n,← card_union_of_disjoint dis] at d
  obtain ⟨M,m,k⟩ := exists_subset_card_eq d
  refine ⟨i,j,ne,M,k,?_⟩
  intro T t
  rcases mem_union.mp (m t) with a|a
  · obtain ⟨r,s,c,b⟩ := p T a
    exact ⟨r,c,Or.inl ⟨s,b⟩⟩
  obtain ⟨r,s,c,b⟩ := q T a
  rw [inter_comm] at c
  exact ⟨r,c,Or.inr ⟨s,b⟩⟩

noncomputable def oneWay (D X H : Finset V) (s : ℕ) := by
  classical
  exact (agreeing G D X s \ agreeing G D H s) ∪ (agreeing G D H s \ agreeing G D X s)

theorem directionTest (sys : System G W s t P B₀) (h : Target G W t T)
    (d : Direction W X H T) (dx : D ⊆ X) (bd : B₀ T ⊆ D)
    (a : A ⊆ X) (r : D ∪ (H \ X) ⊆ B) :
    trace D (P T) ∈ agreeing G D A s ∧ trace D (P T) ∉ agreeing G D B s := by
  have at' := a.trans d.1
  constructor
  · apply (agrees G).mpr
    exact ⟨belongs G sys h (dx.trans d.1),P T,fun _ i _ j => sys.proper T h _ (at' i) _ (at' j),
      (card_le_card (image_subset_image at')).trans (sys.size T h).le,
      fun _ i _ j => ⟨fun eq => ⟨(mem_inter.mp i).1,(mem_inter.mp j).1,eq⟩,fun k => k.2.2⟩⟩
  intro e
  have k := returned G sys h bd e
  have bb : B₀ T ⊆ B := bd.trans (subset_union_left.trans r)
  rw [sdiff_eq_empty_iff_subset.mpr bb,card_empty] at k
  obtain ⟨x,i⟩ := d.2
  obtain ⟨xt,xh⟩ := mem_inter.mp i
  have xb := r (mem_union_right _ (mem_sdiff.mpr ⟨xh,fun j => (mem_sdiff.mp (d.1 j)).2 xt⟩))
  exact (card_pos.mpr ⟨x,mem_inter.mpr ⟨xt,xb⟩⟩).not_ge k

#print axioms opposing
#print axioms directionTest
end E628.Sync
