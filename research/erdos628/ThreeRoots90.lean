/-
Three roots, a common set and ten simultaneous two-colour paths.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 18 December 2026.
Erdős 628, partial structural results under the no-split assumption.
Needs public DegreeThirty89 and Separation87. No official verification claimed.
-/
import DegreeThirty89

namespace E628.P90
open Finset Block Matched Partners P83 P84 P85 P86 P87 P89 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w p q r s : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}


/-- Saturation uses a distinguished set, without any new vertex type. -/
def Saturates (G : SimpleGraph V) (D C : Finset V) : Prop :=
  ∀ f : V → ℕ, Paint G D f (range 5) → range 5 ⊆ (D ∩ C).image f

omit [Fintype V] in
theorem Saturates.up (s' : Saturates G D C) (j : D ⊆ U) : Saturates G U C := by
  intro h k
  exact (s' _ (restrictPaint k j)).trans
    (image_subset_image (inter_subset_inter j (Subset.refl _)))

theorem Saturates.higher (s' : Saturates G D C) (join : ∀ v ∈ C, G.Adj t v) :
    6 ≤ rk G (insert t D) := by
  by_contra! low
  obtain ⟨h,k⟩ := paletteExists (G := G) (X := insert t D) (P := range 5)
    (by rw [card_range];omega)
  obtain ⟨v,m,q'⟩ := mem_image.mp (s' _ (restrictPaint k (subset_insert t D))
    (k.1 _ (mem_insert_self _ _)))
  obtain ⟨dv,cv⟩ := mem_inter.mp m
  exact k.2 _ (mem_insert_of_mem dv) _ (mem_insert_self _ _) (join _ cv).symm q'

theorem Saturates.spokes (s' : Saturates G D C) (h : t ∉ D)
    (join : ∀ v ∈ C, G.Adj t v) : 6 ≤ rk (trim G t C) (insert t D) := by
  have sat : Saturates (trim G t C) D C := fun g k => s' _ ⟨k.1,trimPaint h k.2⟩
  exact sat.higher fun v i => ⟨join _ i,fun _ => i,fun e => ((join _ i).ne e.symm).elim⟩

theorem spokeIff (_h : t ∉ D) (join : ∀ v ∈ C, G.Adj t v) :
    6 ≤ rk (trim G t C) (insert t D) ↔ Saturates G D C := by
  refine ⟨?_,fun p' => p'.spokes _h join⟩
  intro high g pg i m
  by_contra no
  let k : V → ℕ := fun v => if v = t then i else g v
  have c : Paint (trim G t C) (insert t D) k (range 5) := by
    constructor
    · intro v j
      dsimp [k]
      split
      · exact m
      exact pg.1 _ ((mem_insert.mp j).resolve_left (by assumption))
    intro v j u l e
    dsimp [k]
    split_ifs with a b b
    · exact (e.1.ne (a.trans b.symm)).elim
    · exact fun eq => no (mem_image.mpr ⟨u,mem_inter.mpr
        ⟨(mem_insert.mp l).resolve_left b,e.2.1 a⟩,eq.symm⟩)
    · exact fun eq => no (mem_image.mpr ⟨v,mem_inter.mpr
        ⟨(mem_insert.mp j).resolve_left a,e.2.2 b⟩,eq⟩)
    exact pg.2 _ ((mem_insert.mp j).resolve_left a) _ ((mem_insert.mp l).resolve_left b) e.1
  have := P83.cost c
  rw [card_range] at this
  omega

theorem tenPaths (s' : Saturates G D C) (h : t ∉ D) (join : ∀ v ∈ C, G.Adj t v)
    (k : Paint G D f (range 5)) :
    ∀ i ∈ range 5, ∀ j ∈ range 5, i ≠ j →
      ∃ u ∈ C, ∃ v ∈ C, f u = i ∧ f v = j ∧ ∃ p' : G.Walk u v,
        p'.IsPath ∧ Odd p'.length ∧ ∀ w ∈ p'.support, w ∈ D ∧ (f w = i ∨ f w = j) :=
  fun _ m _ l ne => pairPins (s'.spokes h join) k (by rw [card_range];decide) m l ne

omit [Fintype V] in
theorem selected (sat : Saturates G S C) :
    ∃ D ⊆ S, Saturates G D C ∧ ∀ z ∈ D, ∃ f, Paint G (D.erase z) f (range 5) ∧
      ∃ i ∈ range 5, i ∉ (D.erase z ∩ C).image f := by
  classical
  obtain ⟨D,k,j⟩ := exists_min_image (S.powerset.filter fun A => Saturates G A C)
    Finset.card ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),sat⟩⟩
  obtain ⟨s',a⟩ := mem_filter.mp k
  refine ⟨D,mem_powerset.mp s',a,?_⟩
  intro v m
  by_contra! all
  exact (card_lt_card (erase_ssubset m)).not_ge (j _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset v D).trans (mem_powerset.mp s')),all⟩))

end E628.P90

namespace E628.P90
open Finset Block Matched Partners P83 P84 P85 P86 P87 P89 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w p q r s : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}


theorem triangleSat (big : rk G W = 8) (s' : ({a,b,x} : Finset V) ⊆ W)
    (ab : G.Adj a b) (ax : G.Adj a x) (bx : G.Adj b x) :
    Saturates G (W \ {a,b,x}) (common G W {a,b,x}) := by
  intro f k
  rw [inter_eq_right.mpr (show common G W {a,b,x} ⊆ W \ {a,b,x} from
    fun _ i => ((commonMem G).mp i).1)]
  exact faceFull (k := 5) big s' ab ax bx k (card_range _)

theorem commonRest (n : ¬ Split G W 6 3) (sw : T ⊆ W) (sub : D ⊆ W \ T)
    (s' : Saturates G D (common G W T)) (k : t ∈ T) :
    rk G (W \ insert t D) ≤ 2 := by
  by_contra! bad
  exact n ⟨_,insert_subset (sw k) (sub.trans sdiff_subset),
    s'.higher (fun _ j => (((commonMem G).mp j).2 t k).symm),bad⟩

theorem compulsory (n : ¬ Split G W 6 3) (sw : T ⊆ W) (sub : D ⊆ W \ T)
    (s' : Saturates G D (common G W T)) (k : t ∈ T) (e : 3 ≤ rk G S)
    (j : S ⊆ W) (out : t ∉ S) : (D ∩ S).Nonempty := by
  by_contra no
  have z' : S ⊆ W \ insert t D := by
    intro w i
    refine mem_sdiff.mpr ⟨j i,?_⟩
    intro u
    rcases mem_insert.mp u with h|h
    · exact out (h ▸ i)
    exact no ⟨w,mem_inter.mpr ⟨h,i⟩⟩
  exact (show 3 > 2 by decide).not_ge (e.trans ((rmono G z').trans (commonRest n sw sub s' k)))

theorem twoRoots (n : ¬ Split G W 6 3) (sw : T ⊆ W) (sub : D ⊆ W \ T)
    (s' : Saturates G D (common G W T)) (z' : v ∈ W \ T)
    (j : a ∈ T) (l : b ∈ T) (ab : G.Adj a b) (va : G.Adj v a) (vb : G.Adj v b)
    (k : t ∈ T) (ta : t ≠ a) (tb : t ≠ b) : v ∈ D := by
  have vt : t ≠ v := fun h => (mem_sdiff.mp z').2 (h ▸ k)
  obtain ⟨w,i⟩ := compulsory n sw sub s' k (show 3 ≤ rk G {v,a,b} by rw [clRank G (tri va vb ab).1,(tri va vb ab).2])
    (insert_subset (mem_sdiff.mp z').1 (insert_subset (sw j) (singleton_subset_iff.mpr (sw l))))
    (by simp [vt,ta,tb])
  obtain ⟨m,h⟩ := mem_inter.mp i
  have u := (mem_sdiff.mp (sub m)).2
  have eq := (mem_insert.mp h).resolve_right (fun g =>
    u ((insert_subset j (singleton_subset_iff.mpr l)) g))
  exact eq ▸ m

theorem threeRoots (big : rk G W = 8) (n : ¬ Split G W 6 3)
    (sw : ({a,b,x} : Finset V) ⊆ W)
    (ab : G.Adj a b) (ax : G.Adj a x) (bx : G.Adj b x) :
    ∃ D ⊆ W \ {a,b,x}, rk G D = 5 ∧ Saturates G D (common G W {a,b,x}) ∧
      (∀ z ∈ D, ¬ Saturates G (D.erase z) (common G W {a,b,x})) ∧
      (∀ t ∈ ({a,b,x} : Finset V), rk G (insert t D) = 6 ∧ rk G (W \ insert t D) ≤ 2) ∧
      (∃ f, Paint G D f (range 5)) := by
  obtain ⟨D,i,s',l⟩ := selected (triangleSat big sw ab ax bx)
  obtain ⟨c,q'⟩ := tri ab ax bx
  have z' := outer (k := 5) big n sw (by rw [clRank G c,q'])
  have t' := rmono G i
  have hi : ∀ t ∈ ({a,b,x} : Finset V), 6 ≤ rk G (insert t D) :=
    fun t j => s'.higher (fun _ k => (((commonMem G).mp k).2 t j).symm)
  have up : ∀ t : V, rk G (insert t D) ≤ 1 + rk G D := by
    intro t
    have y' := runion G {t} D
    rw [singleton_union] at y'
    have m := stableLow G (P := {t}) (by simp [Stable])
    omega
  have h : rk G D = 5 := by
    have := hi a (by simp)
    have := up a
    omega
  refine ⟨D,i,h,s',?_,?_,paletteExists (by rw [card_range,h])⟩
  · intro v j m
    obtain ⟨g,k,z,e,o⟩ := l _ j
    exact o (m g k e)
  intro t j
  exact ⟨le_antisymm ((up t).trans (by omega)) (hi _ j),commonRest n sw i s' j⟩

end E628.P90

namespace E628.P90
open Finset Block Matched Partners P83 P84 P85 P86 P87 P89 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w p q r s : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}


variable {J' : Finset ℕ}

theorem pairCores (big : rk G W = 8) (tr : T.card = 3)
    (k : Paint G (W \ T) f (range 5)) (m : J' ⊆ range 5) (size : J'.card = 2) :
    rk G (W \ strip W T f J') = 6 ∧ (∃ H, Away G W (strip W T f J') H) ∧
      ∀ H, Away G W (strip W T f J') H → T ⊆ H := by
  have low := stripCost k J'
  rw [size] at low
  have lo := stripCost k (range 5 \ J')
  rw [card_sdiff_of_subset m,card_range,size] at lo
  have sub : ∀ K ⊆ W \ strip W T f J',
      rk G K ≤ (K ∩ T).card + 3 := by
    intro L j
    have u : L ⊆ (L ∩ T) ∪ strip W T f (range 5 \ J') := by
      intro v i
      by_cases e : v ∈ T
      · exact mem_union_left _ (mem_inter.mpr ⟨i,e⟩)
      obtain ⟨vw,o⟩ := mem_sdiff.mp (j i)
      have a' := mem_sdiff.mpr ⟨vw,e⟩
      exact mem_union_right _ (mem_filter.mpr ⟨a',mem_sdiff.mpr
        ⟨k.1 _ a',fun h => o (mem_filter.mpr ⟨a',h⟩)⟩⟩)
    exact (P83.cover u).trans (Nat.add_le_add
      (OMA.R_Erdos628_erdos_628_R2_H2_R1.rankSmall G _ (color_minimum G) _) lo)
  obtain ⟨H,l⟩ := awayExists big low
  refine ⟨le_antisymm ((sub _ (Subset.refl _)).trans (Nat.add_le_add_right
    ((card_le_card inter_subset_right).trans tr.le) 3)) (l.2.1.ge.trans (rmono G l.1)),⟨H,l⟩,?_⟩
  intro K p'
  have h := sub K p'.1
  rw [p'.2.1] at h
  have eq : K ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact eq ▸ (inter_subset_left : K ∩ T ⊆ K)

theorem pairForced (big : rk G W = 8) (n : ¬ Split G W 6 3)
    (k : Paint G (W \ T) f (range 5)) (size : J'.card = 2) :
    (∀ H, Away G W (strip W T f J') H → z ∈ H) ↔
    z ∈ W \ strip W T f J' ∧ 3 ≤ rk G (insert z (strip W T f J')) :=
  P85.intersection big n (fun _ j => (mem_sdiff.mp (mem_filter.mp j).1).1)
    ((stripCost k J').trans size.le)

end E628.P90

