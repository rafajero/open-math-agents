import NoThird
/- Erdős 628 P43. Rafael Jerônimo (@rafajero) with Codex.
   Induced cores via rankCore of the proposed R2.H2 reduction.
   Uses R2 of @aptimass and strict_card of @rautej1. -/
namespace E628.CoreIntersection
open Finset E628.Block E628.Partners E628.Second E628.CoreClass E628.NoThird
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
open OMA.R_Erdos628_erdos_628_R2_H2_R1 (rankCore rankSmall)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W S H I X : Finset V} {v x y z : V} {k : ℕ}

theorem extract (hi : k ≤ rk G (X \ I)) :
    ∃ D ⊆ X, Critical G D k ∧ Disjoint D I := by
  obtain ⟨D,d,a,b⟩ := rankCore (rankSmall G (rk G) (color_minimum G)) (runion G) hi
  exact ⟨D,d.trans sdiff_subset,⟨a,b⟩,disjoint_left.mpr fun _ h => (mem_sdiff.mp (d h)).2⟩

theorem meetSix (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (vw : v ∈ W) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (rh : rk G H = 7)
    (xh : x ∈ H) (yh : y ∈ H) :
    (∀ D ⊆ H \ {x}, Critical G D 6 → y ∈ D) ↔
      x ∈ layer G S H ∧ y ∈ layer G S H ∧ G.Adj x y := by
  have e : (H \ {x}) \ {y} = H \ {x,y} := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_singleton]
    tauto
  have a : 6 ≤ rk G (H \ {x}) := by
    have s := runion G {x} (H \ {x})
    rw [union_sdiff_of_subset (singleton_subset_iff.mpr xh)] at s
    have one : rk G {x} ≤ 1 := stableLow G (by simp [Stable])
    omega
  constructor
  · intro all
    have low : rk G (H \ {x,y}) ≤ 5 := by
      by_contra! high
      rw [← e] at high
      obtain ⟨D,d,c,m⟩ := extract G (k:=6) high
      exact disjoint_left.mp m (all _ d c) (mem_singleton_self y)
    have ne : x ≠ y := by
      intro bad
      rw [bad,insert_eq_of_mem (mem_singleton_self y)] at low
      rw [bad] at a
      omega
    obtain ⟨cl,l,_⟩ := maximalLoss G rank hs st he rh
      (insert_subset xh (singleton_subset_iff.mpr yh)) (by rw [card_pair ne]; omega)
    have u := mem_insert_self x ({y} : Finset V)
    have w : y ∈ ({x,y} : Finset V) := by simp
    exact ⟨l u,l w,cl u w ne⟩
  · rintro ⟨xl,yl,xy⟩ D d c
    by_contra bad
    have sub : D ⊆ (H \ {x}) \ {y} := fun _ h =>
      mem_sdiff.mpr ⟨d h,fun eq => bad ((mem_singleton.mp eq) ▸ h)⟩
    rw [e] at sub
    have b := rmono G sub
    rw [c.1,Second.double G rank ns vw hs st he rh xl yl xy] at b
    omega

theorem avoidStable (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (xy : G.Adj x y)
    (sub : I ⊆ H \ {x,y}) (si : Stable G I)
    (no : Disjoint I (common G (layer G S H) {x,y})) :
    ∃ D ⊆ H \ {x,y}, Critical G D 5 ∧ Disjoint D I := by
  apply extract
  by_contra! low
  have cl : G.IsClique (↑({x,y} : Finset V) : Set V) := by
    intro u hu z hz ne
    simp only [mem_coe,mem_insert,mem_singleton] at hu hz
    rcases hu with rfl|rfl <;> rcases hz with rfl|rfl <;>
      first | exact False.elim (ne rfl) | exact xy | exact xy.symm
  have c : Class G (H \ {x,y}) I 6 := ⟨sub,si,by omega⟩
  obtain ⟨z,zi,zp⟩ := localClass G rank hs st he cl (by rw [card_pair xy.ne]) c
  exact disjoint_left.mp no zi zp

theorem avoidOne (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (rh : rk G H = 7) (lin : Linear G (layer G S H))
    (xh : x ∈ H) (yh : y ∈ H) (xy : G.Adj x y) (zh : z ∈ H \ {x,y}) :
    ∃ D ⊆ H \ {x,y}, Critical G D 5 ∧ z ∉ D := by
  have sub := insert_subset (mem_sdiff.mp zh).1 (insert_subset xh (singleton_subset_iff.mpr yh))
  have n : (insert z ({x,y} : Finset V)).card = 3 := by
    rw [card_insert_of_notMem (mem_sdiff.mp zh).2,card_pair xy.ne]
  have m := robust G rank hs st he rh lin sub n
  rw [show H \ insert z {x,y} = (H \ {x,y}) \ {z} by
    ext i; simp only [mem_sdiff,mem_insert,mem_singleton]; tauto] at m
  obtain ⟨D,d,c,b⟩ := extract G m
  exact ⟨D,d,c,fun h => disjoint_left.mp b h (mem_singleton_self _)⟩

#print axioms extract
#print axioms meetSix
#print axioms avoidStable
#print axioms avoidOne
end E628.CoreIntersection
