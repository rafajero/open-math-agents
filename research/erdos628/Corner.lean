import BridgePair
/- Erdős 628 P56. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Corner
open Finset E628.Block E628.Partners E628.Second E628.Escape E628.BridgePair
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B X T U : Finset V} {s z : V} {a : ℕ}

/-- Colour z after deleting the opposite edge.  The selected vertices
see both ends, carry distinct colours, and lie outside the triangle. -/
def Stamp (X T U : Finset V) (z : V) (a : ℕ) (f : V → ℕ) : Prop :=
  U ⊆ X \ T ∧ U.card = a - 1 ∧ (U.image f).card = a - 1 ∧
  Proper G (insert z (X \ T)) f ∧ ((insert z (X \ T)).image f).card ≤ a - 1 ∧
  ∀ t ∈ T, t ≠ z → ∀ u ∈ U, G.Adj t u

theorem marked (rank : rk G W = a + 2) (ha : 2 ≤ a) (ns : ¬ Split G W a 3)
    (bw : B ⊆ W) (sb : Stable G B) (he : X = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t)
    (tx : T ⊆ X) (cl : G.IsClique (T : Set V)) (three : T.card = 3)
    (zt : z ∈ T) (ss : s ∈ B) (miss : ¬ G.Adj s z)
    (touch : ∀ u ∈ T.erase z, G.Adj s u) :
    ∃ f : V → ℕ, ∃ U, Stamp G X T U z a f ∧ U ⊆ layer G B X ∧
      (∀ u ∈ U, G.Adj s u) := by
  let P := T.erase z
  have px : P ⊆ X := (erase_subset _ _).trans tx
  have hw : X ⊆ W := he ▸ sdiff_subset
  have ps : s ∉ P := fun h => (touch s h).ne rfl
  have sz : P.card = 2 := by unfold P; rw [card_erase_of_mem zt,three]
  have cp : G.IsClique (P : Set V) :=
    fun _ h _ k n => cl (mem_erase.mp h).2 (mem_erase.mp k).2 n
  have co : s ∈ common G W P := (commonMem G).mpr ⟨mem_sdiff.mpr ⟨bw ss,ps⟩,touch⟩
  have ct := cliqueAdd G cp co
  have sw := insert_subset (bw ss) (px.trans hw)
  have n : (insert s P).card = 3 := by rw [card_insert_of_notMem ps,sz]
  have low := lowOutside G ns sw (by rw [clRank G ct,n])
  obtain ⟨f,U,sub,hf,k,m,b⟩ := Ink.rainbow G rank ha sw ct n low
  have loc := fun u (h : u ∈ U) =>
    locate G sb he anti px (card_pos.mp (by omega)) ss (sub h)
  have ux : U ⊆ X \ T := by
    intro u h
    obtain ⟨l,p,e,_⟩ := loc u h
    exact mem_sdiff.mpr ⟨((Second.mem G).mp l).1,fun ht =>
      p (mem_erase.mpr ⟨fun eq => miss (eq ▸ e),ht⟩)⟩
  have all : insert z (X \ T) ⊆ W \ insert s P := by
    intro u h
    have ex : u ∈ X ∧ u ∉ P := by
      rcases mem_insert.mp h with rfl|j
      · exact ⟨tx zt,notMem_erase _ _⟩
      exact ⟨(mem_sdiff.mp j).1,fun q => (mem_sdiff.mp j).2 (mem_erase.mp q).2⟩
    have ne : u ≠ s := by
      intro e
      have h' := ex.1
      rw [he,e] at h'
      exact (mem_sdiff.mp h').2 (mem_union_right _ ss)
    exact mem_sdiff.mpr ⟨hw ex.1,fun q => ex.2 ((mem_insert.mp q).resolve_left ne)⟩
  have stamp : Stamp G X T U z a f :=
    ⟨ux,m,b,fun _ h _ j => hf _ (all h) _ (all j),
      (card_le_card (image_subset_image (f:=f) all)).trans_eq k,
      fun t ht ne u hu => (loc u hu).2.2.2 t (mem_erase.mpr ⟨ne,ht⟩)⟩
  have l : U ⊆ layer G B X := fun u h => (loc u h).1
  have t : ∀ u ∈ U, G.Adj s u := fun u h => (loc u h).2.2.1
  exact ⟨f,U,stamp,l,t⟩

theorem per (rank : rk G W = a + 2) (ha : 2 ≤ a) (ns : ¬ Split G W a 3)
    (aw : A ⊆ W) (bw : B ⊆ W) (sa : Stable G A) (sb : Stable G B)
    (he : X = W \ (A ∪ B)) (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t)
    (sync : Aligned.Sync G A B X) (tl : T ⊆ layer G B X)
    (cl : G.IsClique (T : Set V)) (three : T.card = 3)
    (no : ∀ s ∈ B, ¬ (∀ t ∈ T, G.Adj s t)) (zt : z ∈ T) :
    ∃ f : V → ℕ, ∃ U, Stamp G X T U z a f := by
  have sz : (T.erase z).card = 2 := by rw [card_erase_of_mem zt,three]
  have low : rk G (X \ T.erase z) < a := by
    obtain ⟨x,y,ne,h⟩ := card_eq_two.mp sz
    have sub : ({x,y} : Finset V) ⊆ T := h ▸ erase_subset z T
    have xt := sub (mem_insert_self _ _)
    have yt := sub (mem_insert_of_mem (mem_singleton_self _))
    rw [h]
    exact lt_of_not_ge fun hi => ns (win G aw bw he sync (tl xt) (tl yt) (cl xt yt ne) hi)
  obtain ⟨s,ss,touch⟩ := contact G rank ha sa sb he anti sz low
  have miss : ¬ G.Adj s z := fun sz' => no s ss (fun t ht => by
    by_cases e : t = z
    · exact e ▸ sz'
    exact touch _ (mem_erase.mpr ⟨e,ht⟩))
  have tx : T ⊆ X := fun _ h => ((Second.mem G).mp (tl h)).1
  obtain ⟨f,U,m,_⟩ := marked G rank ha ns bw sb he anti tx cl three zt ss miss touch
  exact ⟨f,U,m⟩
#print axioms Stamp
#print axioms marked
#print axioms per
end E628.Corner
