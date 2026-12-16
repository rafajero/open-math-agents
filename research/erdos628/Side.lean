import Rigid
import Six

/- Erdős 628 P27. Rafael Jerônimo (@rafajero) with Codex.
   Forced labels at a small separator, using the R3.H2 colour
   interface of @rautej1 in a reduction by @yuka30240. -/
namespace E628.Side
open Finset E628.Block E628.Rigid E628.StableCut
open TihanySeparator (paint)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B S K : Finset V} {f g : V → Fin 2} {i j : Fin 2} {s : V}

/-- The points on S touching the i-th colour class of A. -/
noncomputable def U (A S : Finset V) (f : V → Fin 2) (i : Fin 2) : Finset V := by
  classical
  exact S.filter fun t => ∃ r ∈ A, f r = i ∧ G.Adj r t

omit [Fintype V] [DecidableEq V] in
theorem memU : s ∈ U G A S f i ↔ s ∈ S ∧ ∃ r ∈ A, f r = i ∧ G.Adj r s := by
  classical
  unfold U
  exact mem_filter

omit [Fintype V] [DecidableEq V] in
theorem sub : U G A S f i ⊆ S := fun _ h => ((memU G).mp h).1

omit [Fintype V] in
/-- Every bipartition extending across K gives a single colour to
all the contacts of a fixed side, even if K has other components. -/
theorem same (fx : Fixed G A) (hf : TihanySeparator.Proper G A f) (i : Fin 2)
    (hg : TihanySeparator.Proper G (A ∪ K) g) :
    ∀ u ∈ U G A S f i ∩ K, ∀ v ∈ U G A S f i ∩ K, g u = g v := by
  intro u hu v hv
  obtain ⟨us,uk⟩ := mem_inter.mp hu
  obtain ⟨vs,vk⟩ := mem_inter.mp hv
  obtain ⟨_,x,xa,xi,xu⟩ := (memU G).mp us
  obtain ⟨_,y,ya,yi,yv⟩ := (memU G).mp vs
  have ga := TihanySeparator.restrict G hg subset_union_left
  have eq := (fx f g hf ga x xa y ya).mp (xi.trans yi.symm)
  have a := hg x (mem_union_left _ xa) u (mem_union_right _ uk) xu
  have b := hg y (mem_union_left _ ya) v (mem_union_right _ vk) yv
  omega

theorem separate (ns : ¬ Split G W 6 3) (aw : A ⊆ W) (high : 7 ≤ rk G (W \ A))
    (sx : S ⊆ W \ A) (fx : Fixed G A) (hf : TihanySeparator.Proper G A f)
    (ne : i ≠ j) : Disjoint (U G A S f i) (U G A S f j) := by
  apply disjoint_left.mpr
  intro t ti tj
  obtain ⟨ts,x,xa,xi,xt⟩ := (memU G).mp ti
  obtain ⟨_,y,ya,yj,yt⟩ := (memU G).mp tj
  have st : Stable G {t} := fun _ hu _ hv e =>
    e.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)
  have low := lowAdd G ns sdiff_subset high st
  let H := W \ ((W \ A) \ {t})
  have ah : A ⊆ H := fun _ a =>
    mem_sdiff.mpr ⟨aw a,fun m => (mem_sdiff.mp (mem_sdiff.mp m).1).2 a⟩
  have th : t ∈ H := mem_sdiff.mpr ⟨(mem_sdiff.mp (sx ts)).1,
    fun m => (mem_sdiff.mp m).2 (mem_singleton_self _)⟩
  obtain ⟨h,ph,_,_⟩ := paint G (by decide : 0 < 2) univ
    (S:=H) (by simpa [rk,H] using low)
  have a := ph x (ah xa) t th xt
  have b := ph y (ah ya) t th yt
  have eq := (fx f h hf (TihanySeparator.restrict G ph ah) x xa y ya).mpr (by omega)
  exact ne (xi.symm.trans (eq.trans yj))

omit [Fintype V] in
/-- At most eleven boundary points leave one of the two disjoint
contact sets with at most five points. A missing label on the other
set then leaves two distinct labels for the two sides of A. -/
theorem forceOpposite (rank : rk G W = 8)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) (hf : TihanySeparator.Proper G A f)
    (ij : i ≠ j) (tiny : (U G A (W \ (A ∪ B)) f j).card ≤ 5)
    (p : V → Fin 7) (hp : TihanySeparator.Proper G (W \ A) p) :
    ((U G A (W \ (A ∪ B)) f i).image p).card = 7 := by
  let S := W \ (A ∪ B)
  let L := U G A S f i
  let R := U G A S f j
  change (L.image p).card = 7
  have up := card_le_univ (L.image p)
  rw [Fintype.card_fin] at up
  by_contra bad
  have room : (L.image p).card < (univ : Finset (Fin 7)).card := by
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨c,_,lc⟩ := exists_mem_notMem_of_card_lt_card room
  have room' : (insert c (R.image p)).card < (univ : Finset (Fin 7)).card := by
    have cnt := (card_insert_le c (R.image p)).trans (Nat.add_le_add_right card_image_le 1)
    change R.card ≤ 5 at tiny
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨d,_,rd⟩ := exists_mem_notMem_of_card_lt_card room'
  have dc : d ≠ c := fun e => rd (mem_insert.mpr (Or.inl e))
  let a := fun x => if f x = i then c else d
  have cross {x y : V} (xa : x ∈ A) (yw : y ∈ W) (ya : y ∉ A)
      (e : G.Adj x y) : a x ≠ p y := by
    have ys : y ∈ S := mem_sdiff.mpr ⟨yw,
      fun m => (mem_union.mp m).elim ya (fun yb => anti x xa y yb e)⟩
    unfold a
    split
    · next xi =>
        exact fun eq => lc (mem_image.mpr ⟨y,(memU G).mpr ⟨ys,x,xa,xi,e⟩,eq.symm⟩)
    · have xj : f x = j := by omega
      exact fun eq => rd (mem_insert_of_mem (mem_image.mpr
        ⟨y,(memU G).mpr ⟨ys,x,xa,xj,e⟩,eq.symm⟩))
  have bound : rk G W ≤ 7 := by
    apply TihanySeparator.lower G (f:=fun x => if x ∈ A then a x else p x)
    intro x hx y hy e
    by_cases xa : x ∈ A <;> by_cases ya : y ∈ A
    · have ne := hf x xa y ya e
      simp only [if_pos xa,if_pos ya,a]
      split_ifs <;> omega
    · simpa only [if_pos xa,if_neg ya] using cross xa hy ya e
    · simpa only [if_neg xa,if_pos ya] using (cross ya hx xa e.symm).symm
    · simpa only [if_neg xa,if_neg ya] using
        hp x (mem_sdiff.mpr ⟨hx,xa⟩) y (mem_sdiff.mpr ⟨hy,ya⟩) e
  omega

theorem forced (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (aw : A ⊆ W) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (high : 7 ≤ rk G (W \ A)) (sz : (W \ (A ∪ B)).card ≤ 11)
    (fx : Fixed G A) (hf : TihanySeparator.Proper G A f) :
    ∃ i : Fin 2, ∀ p : V → Fin 7, TihanySeparator.Proper G (W \ A) p →
      ((U G A (W \ (A ∪ B)) f i).image p).card = 7 := by
  let S := W \ (A ∪ B)
  have sx : S ⊆ W \ A := by
    intro z hz
    simp only [S,mem_sdiff,mem_union] at hz ⊢
    tauto
  have d := separate G ns aw high sx fx hf (by decide : (0 : Fin 2) ≠ 1)
  have inc : U G A S f 0 ∪ U G A S f 1 ⊆ S := union_subset (sub G) (sub G)
  have bound := (card_le_card inc).trans sz
  rw [card_union_of_disjoint d] at bound
  by_cases tiny : (U G A S f 0).card ≤ 5
  · exact ⟨1,forceOpposite G rank anti hf (by decide : (1 : Fin 2) ≠ 0) tiny⟩
  · have small : (U G A S f 1).card ≤ 5 := by omega
    exact ⟨0,forceOpposite G rank anti hf (by decide : (0 : Fin 2) ≠ 1) small⟩

#print axioms U
#print axioms memU
#print axioms sub
#print axioms same
#print axioms separate
#print axioms forceOpposite
#print axioms forced
end E628.Side
