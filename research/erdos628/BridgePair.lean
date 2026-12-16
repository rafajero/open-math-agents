import Ink
/- Erdős 628 P56. Rafael Jerônimo (@rafajero) with Codex.
   Pair contacts and missing triangle contacts on a general boundary. -/
namespace E628.BridgePair
open Finset E628.Block E628.Partners E628.Second E628.Escape
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B X T P : Finset V} {x y s : V} {a : ℕ}

/-- This is a direct six-colour certificate at a pair with no joint contact.
No agreement of two-colourings or nonpartition hypothesis is needed. -/
theorem preserve (rank : rk G W = a + 2) (ha : 2 ≤ a)
    (sa : Stable G A) (sb : Stable G B) (he : X = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t)
    (no : ∀ t ∈ B, G.Adj t x → ¬ G.Adj t y) : a ≤ rk G (X \ {x,y}) := by
  by_contra! low
  have b := Quiet.pairLow G sb no
  have c : rk G ((X \ {x,y}) ∪ A) ≤ a - 1 :=
    Quiet.spare G (by omega) sa (J:=∅)
      (fun u hu t ht e => False.elim (anti u hu t (mem_sdiff.mp ht).1 e)) (by simp;omega)
  have cv : W ⊆ ((X \ {x,y}) ∪ A) ∪ (B ∪ {x,y}) := by
    rw [he]
    intro u hu
    simp only [mem_sdiff,mem_union]
    tauto
  have d := (rmono G cv).trans (runion G _ _)
  omega

theorem contact (rank : rk G W = a + 2) (ha : 2 ≤ a)
    (sa : Stable G A) (sb : Stable G B) (he : X = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t)
    (two : P.card = 2) (low : rk G (X \ P) < a) :
    ∃ s ∈ B, ∀ u ∈ P, G.Adj s u := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp two
  by_contra! bad
  apply low.not_ge
  apply preserve G rank ha sa sb he anti
  intro t tb tx ty
  obtain ⟨u,hu,nu⟩ := bad t tb
  rcases mem_insert.mp hu with rfl|p
  · exact nu tx
  exact nu (by rwa [mem_singleton.mp p])

theorem locate (sb : Stable G B) (he : X = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t)
    (px : P ⊆ X) (ne : P.Nonempty) (ss : s ∈ B)
    (h : x ∈ common G W (insert s P)) :
    x ∈ layer G B X ∧ x ∉ P ∧ G.Adj s x ∧ ∀ y ∈ P, G.Adj y x := by
  obtain ⟨h1,h2⟩ := (commonMem G).mp h
  obtain ⟨xw,no⟩ := mem_sdiff.mp h1
  have sx := (h2 s (mem_insert_self _ _)).symm
  have xx : x ∈ X := by
    rw [he]
    refine mem_sdiff.mpr ⟨xw,fun p => ?_⟩
    rcases mem_union.mp p with qa|qb
    · obtain ⟨z,hz⟩ := ne
      exact anti x qa z (px hz) (h2 z (mem_insert_of_mem hz))
    exact sb s ss x qb sx
  exact ⟨(Second.mem G).mpr ⟨xx,s,ss,sx⟩,fun p => no (mem_insert_of_mem p),sx,
    fun y hy => (h2 y (mem_insert_of_mem hy)).symm⟩

theorem inside (he : X = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t) (tx : T ⊆ X) (ne : T.Nonempty)
    (no : ∀ s ∈ B, ¬ (∀ t ∈ T, G.Adj s t)) : common G W T ⊆ X \ T := by
  intro u hu
  obtain ⟨m,n⟩ := (commonMem G).mp hu
  obtain ⟨uw,ut⟩ := mem_sdiff.mp m
  refine mem_sdiff.mpr ⟨?_,ut⟩
  rw [he]
  refine mem_sdiff.mpr ⟨uw,fun h => ?_⟩
  obtain ⟨x,hx⟩ := ne
  exact (mem_union.mp h).elim (fun p => anti u p x (tx hx) (n x hx)) (fun p => no u p n)

theorem win
    (aw : A ⊆ W) (bw : B ⊆ W) (he : X = W \ (A ∪ B))
    (sync : Aligned.Sync G A B X)
    (xl : x ∈ layer G B X) (yl : y ∈ layer G B X) (xy : G.Adj x y)
    (hi : a ≤ rk G (X \ {x,y})) : Split G W a 3 := by
  have hw : X ⊆ W := he ▸ sdiff_subset
  have qw : ({x,y} : Finset V) ⊆ W :=
    insert_subset (hw ((Second.mem G).mp xl).1)
      (singleton_subset_iff.mpr (hw ((Second.mem G).mp yl).1))
  refine ⟨X \ {x,y},sdiff_subset.trans hw,hi,?_⟩
  have cv : (A ∪ B) ∪ {x,y} ⊆ W \ (X \ {x,y}) := by
    intro t ht
    refine mem_sdiff.mpr ⟨union_subset (union_subset aw bw) qw ht,fun bad => ?_⟩
    rw [he] at bad
    simp only [mem_sdiff,mem_union] at ht bad
    tauto
  exact (Aligned.wall G sync xl yl xy).trans (rmono G cv)
#print axioms preserve
#print axioms contact
#print axioms locate
#print axioms inside
#print axioms win
end E628.BridgePair
