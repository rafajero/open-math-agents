import FaceBound
namespace E628.Tight77
open Finset E628.Global E628.Block E628.Partners E628.Cross E628.Sync E628.Faces76
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C Q T U : Finset V} {g : V → ℕ} {x y r h : V}
variable {J I : Finset (Finset V)}
variable {F : Finset V → Finset V} {P : Finset V → V → ℕ}
variable (d : Frame G W Q A C) (sys : System G W 5 3 P F)
variable (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
include d sys cap
theorem hitsCore (t : Target G W 3 T) (different : T ≠ Q) :
    ∃ z ∈ C, z ∈ common G W T := by
  classical
  have ex : ¬ F T ⊆ A := by
    intro sub
    have all : Q ⊆ T := by
      intro y m
      rw [← (simultaneous G sys t t).1]
      exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨d.tri.1 m, fun a =>
        (star G d m).2.1 (sub a)⟩,fun _ j => (star G d m).2.2 _ (sub j)⟩
    exact different (eq_of_subset_of_card_le all (by rw [t.2.2,d.tri.2.2])).symm
  obtain ⟨v,m⟩ := sdiff_nonempty.mpr ex
  obtain ⟨k,n⟩ := mem_sdiff.mp m
  have q : ¬ F T ⊆ Q := by
    intro a
    have u := card_le_card a
    rw [sys.count T t,d.tri.2.2] at u
    omega
  obtain ⟨y,j⟩ := sdiff_nonempty.mpr q
  obtain ⟨l,z⟩ := mem_sdiff.mp j
  have u (v) (a : v ∈ F T) (b : v ∉ Q) (c : v ∉ A) : v ∈ C := by
    have i := (mem_sdiff.mp ((commonMem G).mp (sys.inside T t a)).1).1
    exact (mem_union.mp (show v ∈ C ∪ A by rw [d.cut]; exact mem_sdiff.mpr ⟨i,b⟩)).resolve_right c
  by_cases e : v ∈ Q
  · have r : y ∉ A := fun a =>
      Ink.stable G t.1 t.2.1 t.2.2 cap v (sys.inside T t k) y (sys.inside T t l)
        ((star G d e).2.2 y a)
    exact ⟨y,u y l z r,sys.inside T t l⟩
  exact ⟨v,u v k e n,sys.inside T t k⟩

theorem innerTriangle (q : x ∈ Q) :
    ∃ v ∈ C, ∃ w ∈ C, ∃ z ∈ C, G.Adj x v ∧ G.Adj x w ∧ G.Adj x z ∧
      G.Adj v w ∧ G.Adj v z ∧ G.Adj w z := by
  classical
  obtain ⟨v,i,w,j,a,b,e⟩ := edgeInside G d sys q
  have c (v) (l : v ∈ C) : v ∈ W \ Q := by rw [← d.cut]; exact mem_union_left A l
  have n := (mem_sdiff.mp (c v i)).2
  have t : Target G W 3 {x,v,w} := by
    refine ⟨insert_subset (d.tri.1 q) (insert_subset (mem_sdiff.mp (c v i)).1
      (singleton_subset_iff.mpr (mem_sdiff.mp (c w j)).1)),?_,?_⟩
    · intro y u z l h
      simp only [mem_coe,mem_insert,mem_singleton] at u l
      rcases u with rfl|rfl|rfl <;> rcases l with rfl|rfl|rfl <;> first
        | exact (h rfl).elim
        | assumption
        | exact a.symm
        | exact b.symm
        | exact e.symm
    simp [a.ne,b.ne,e.ne]
  have ne : ({x,v,w} : Finset V) ≠ Q := fun l => n (l ▸ (by simp : v ∈ ({x,v,w} : Finset V)))
  obtain ⟨z,k,p⟩ := hitsCore G d sys cap t ne
  have l := ((commonMem G).mp p).2
  exact ⟨v,i,w,j,z,k,a,b,(l x (by simp)).symm,e,(l v (by simp)).symm,(l w (by simp)).symm⟩

#print axioms hitsCore
#print axioms innerTriangle
end E628.Tight77
