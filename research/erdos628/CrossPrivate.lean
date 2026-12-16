import CrossFinal
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable [Fintype V] {U : Finset V} {s t : ℕ} {g : V → ℕ}

/-- Any transversal of the colours on the common neighbourhood
recovers the deleted clique by taking common neighbours again. -/
theorem recover (tw : T ⊆ W) (bc : B ⊆ common G W T)
    (hg : Proper G (W \ T) g) (full : B.image g = (W \ T).image g) :
    common G W B = T := by
  apply Subset.antisymm
  · intro x h
    obtain ⟨i,a⟩ := (commonMem G).mp h
    by_contra nt
    have xt := mem_sdiff.mpr ⟨(mem_sdiff.mp i).1,nt⟩
    obtain ⟨z,j,e⟩ := mem_image.mp (show g x ∈ B.image g by
      rw [full];exact mem_image_of_mem _ xt)
    exact hg _ xt _ ((commonMem G).mp (bc j)).1 (a z j) e.symm
  intro x i
  have a : ∀ z ∈ B, G.Adj x z := fun z j => (((commonMem G).mp (bc j)).2 x i).symm
  exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨tw i,fun h => (a x h).ne rfl⟩,a⟩

/-- Moving q points of the clique forces at least q points of
its transversal to disappear, even before choosing a new transversal. -/
theorem distance (bc : B ⊆ common G W T)
    (hg : Proper G (W \ T) g) (full : B.image g = (W \ T).image g)
    (inj : Set.InjOn g (↑B : Set V)) (uw : U ⊆ W) (cl : G.IsClique (U : Set V))
    (ac : A ⊆ common G W U) : (U \ T).card ≤ (B \ A).card := by
  have sub : U \ T ⊆ W \ T := sdiff_subset_sdiff uw (Subset.refl _)
  have maps : (U \ T).image g ⊆ (B \ A).image g := by
    intro i h
    obtain ⟨x,xt,rfl⟩ := mem_image.mp h
    obtain ⟨y,yb,e⟩ := mem_image.mp (show g x ∈ B.image g by
      rw [full];exact mem_image_of_mem _ (sub xt))
    refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨yb,fun ya => ?_⟩,e⟩
    exact hg _ ((commonMem G).mp (bc yb)).1 _ (sub xt)
      (((commonMem G).mp (ac ya)).2 x (mem_sdiff.mp xt).1) e
  have c : G.IsClique (↑(U \ T) : Set V) :=
    fun _ i _ j => cl (mem_sdiff.mp i).1 (mem_sdiff.mp j).1
  have lo : rk G (U \ T) ≤ ((U \ T).image g).card :=
    (color_minimum G _).2 ⟨g,fun _ i _ j => hg _ (sub i) _ (sub j),rfl⟩
  rw [clRank G c] at lo
  have eq := card_image_iff.mpr (show Set.InjOn g (↑(B \ A) : Set V) from
    fun _ i _ j => inj (mem_sdiff.mp i).1 (mem_sdiff.mp j).1)
  exact (lo.trans (card_le_card maps)).trans eq.le

theorem witness (rank : rk G W = s + t) (ns : ¬ Split G W (s+1) t)
    (pos : 0 < s) (tw : T ⊆ W) (ct : G.IsClique (T : Set V)) (n : T.card = t) :
    ∃ B ⊆ common G W T, B.card = s ∧ common G W B = T ∧
      ∀ U ⊆ W, G.IsClique (U : Set V) → (U \ T).card ≤ (B \ common G W U).card := by
  have low := lowOutside G ns tw (show t ≤ rk G T by rw [clRank G ct,n])
  obtain ⟨g,hg,sz⟩ := (color_minimum G (W \ T)).1
  change ((W \ T).image g).card = rk G (W \ T) at sz
  obtain ⟨c,all⟩ := allLabels G rank tw ct n hg (by omega)
  obtain ⟨B,b,m,e⟩ := Ink.select (show ((common G W T).image g).Nonempty by
    rw [← card_pos,all,c];exact pos)
  have inj := card_image_iff.mp (show (B.image g).card = B.card by rw [e,m])
  rw [all] at e m
  exact ⟨B,b,m.trans c,recover G tw b hg e,fun _ u i =>
    distance G b hg e inj u i (Subset.refl _)⟩

#print axioms recover
#print axioms distance
#print axioms witness
end E628.Cross
