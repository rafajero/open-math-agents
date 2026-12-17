import PaintSlot
namespace E628.Trans78
open Finset E628.Block E628.Partners
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C D E I P Q R S U X Y : Finset V} {x y v w z : V}
open E628.Faces76
theorem buildPaint (a : Slot G C (C ∪ A) S z D) (dis : Disjoint C A) (m : z ∈ A) :
    ∃ c : V → Fin 5, TihanySeparator.Proper G C c ∧ (C.filter fun v => c v = 0) = D ∧
      ∀ x ∈ S, Reach G C A c x z 0 := by
  let K := (C ∪ A).erase z \ D
  let L := (univ : Finset (Fin 5)).erase 0
  have n : TihanySeparator.rank G K ≤ L.card := by
    rw [show L.card = 4 by simp [L]]
    exact a.2.2.2
  obtain ⟨f,p,l,_⟩ := TihanySeparator.paint G (by decide) L n
  let c := fun v => if v ∈ D then (0 : Fin 5) else f v
  have nz (v) (h : v ∈ K) : f v ≠ 0 := (mem_erase.mp (l (mem_image_of_mem f h))).1
  have inside (v) (h : v ∈ C) (e : v ∉ D) : v ∈ K :=
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun t => disjoint_left.mp dis h (t.symm ▸ m),
      mem_union_left _ h⟩,e⟩
  have eq (v) (h : v ∈ C) : c v = 0 ↔ v ∈ D := by
    by_cases e : v ∈ D
    · simp [c,e]
    · simp [c,e,nz v (inside v h e)]
  refine ⟨c,?_,?_,?_⟩
  · intro v h w k e i
    by_cases d : v ∈ D
    · exact a.2.1 v d w ((eq w k).mp (i.symm.trans ((eq v h).mpr d))) e
    have b : w ∉ D := fun t => d ((eq v h).mp (i.trans ((eq w k).mpr t)))
    exact p v (inside v h d) w (inside w k b) e (by simpa [c,d,b] using i)
  · ext v
    exact ⟨fun h => (eq v (mem_filter.mp h).1).mp (mem_filter.mp h).2,
      fun d => mem_filter.mpr ⟨a.1 d,(eq v (a.1 d)).mpr d⟩⟩
  · intro x q
    refine ⟨(allowed G).mpr (fun v h e i => a.2.2.1 x q v ((eq v h).mp i.symm) e),?_⟩
    intro y t
    obtain ⟨b,k⟩ := mem_erase.mp t
    have u : y ∈ K := mem_sdiff.mpr ⟨mem_erase.mpr ⟨b,mem_union_right _ k⟩,
      fun d => disjoint_left.mp dis (a.1 d) k⟩
    refine ⟨f y,(allowed G).mpr ?_,nz y u⟩
    intro v h e i
    by_cases d : v ∈ D
    · exact nz y u (i.trans ((eq v h).mpr d))
    exact p y u v (inside v h d) e (by simpa [c,d] using i)

theorem commonPaint (n : S.Nonempty) (st : Stable G A) (dis : Disjoint C A) (m : z ∈ A) :
    (∃ D, Slot G C (C ∪ A) S z D) ↔
      ∃ (c : V → Fin 5) (i : Fin 5), TihanySeparator.Proper G C c ∧
        ∀ x ∈ S, Reach G C A c x z i := by
  constructor
  · rintro ⟨D,a⟩
    obtain ⟨c,p,_,r⟩ := buildPaint G a dis m
    exact ⟨c,0,p,r⟩
  · rintro ⟨c,i,p,r⟩
    exact ⟨_,ofReach G st p r n dis⟩

#print axioms buildPaint
#print axioms commonPaint
end E628.Trans78
