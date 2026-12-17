import GlobalLocal
namespace E628.Tight77
open Finset E628.Global E628.Block E628.Partners E628.Cross E628.Sync
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C Q T U : Finset V} {g : V → ℕ} {x y r h : V}
variable {J I : Finset (Finset V)}
variable (w : Witness G W Q B g)
include w
theorem rainbow : Set.InjOn g (↑B : Set V) :=
  card_image_iff.mp (by rw [w.full,w.size,w.count])

theorem seen (u : x ∈ W \ Q) : ∃! r, r ∈ B ∧ g r = g x := by
  have a : g x ∈ B.image g := by rw [w.full];exact mem_image_of_mem g u
  obtain ⟨r,m,e⟩ := mem_image.mp a
  exact ⟨r,⟨m,e⟩,fun _ b => rainbow G w b.1 m (b.2.trans e.symm)⟩

theorem pairMiss (m : r ∈ B) (u : x ∈ W \ Q) (e : g r = g x) : ¬ G.Adj r x :=
  fun a => w.proper _ ((commonMem G).mp (w.inside m)).1 _ u a e

theorem coloursSub (s : T ⊆ W) :
    (T \ Q).image g ⊆ (B \ common G W T).image g := by
  intro i m
  obtain ⟨x,j,rfl⟩ := mem_image.mp m
  obtain ⟨t,n⟩ := mem_sdiff.mp j
  have u : x ∈ W \ Q := mem_sdiff.mpr ⟨s t,n⟩
  obtain ⟨r,⟨a,e⟩,_⟩ := seen G w u
  exact mem_image.mpr ⟨r,mem_sdiff.mpr ⟨a,fun b =>
    pairMiss G w a u e (((commonMem G).mp b).2 x t)⟩,e⟩

theorem injectDiff (s : T ⊆ W) (l : G.IsClique (T : Set V)) :
    Set.InjOn g (↑(T \ Q) : Set V) := by
  intro x a y b e
  obtain ⟨t,n⟩ := mem_sdiff.mp a
  obtain ⟨k,m⟩ := mem_sdiff.mp b
  by_contra ne
  exact w.proper x (mem_sdiff.mpr ⟨s t,n⟩) y (mem_sdiff.mpr ⟨s k,m⟩) (l t k ne) e

theorem tightImages (s : T ⊆ W) (l : G.IsClique (T : Set V))
    (eq : (T \ Q).card = (B \ common G W T).card) :
    (T \ Q).image g = (B \ common G W T).image g := by
  apply eq_of_subset_of_card_le (coloursSub G w s)
  rw [card_image_of_injOn (injectDiff G w s l),eq]
  exact card_image_le

theorem partner (s : T ⊆ W) (l : G.IsClique (T : Set V))
    (eq : (T \ Q).card = (B \ common G W T).card) (m : r ∈ B \ common G W T) :
    ∃! x, x ∈ T \ Q ∧ g x = g r := by
  have k : g r ∈ (T \ Q).image g := by
    rw [tightImages G w s l eq]
    exact mem_image_of_mem g m
  obtain ⟨x,j,e⟩ := mem_image.mp k
  exact ⟨x,⟨j,e⟩,fun _ b => injectDiff G w s l b.1 j (b.2.trans e.symm)⟩

#print axioms rainbow
#print axioms seen
#print axioms pairMiss
#print axioms coloursSub
#print axioms injectDiff
#print axioms tightImages
#print axioms partner
end E628.Tight77
