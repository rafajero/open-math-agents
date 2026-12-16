import Peel
import Aligned
/- Erdős 628 P54. Rafael Jerônimo (@rafajero) with Codex.
   A boundary version of CoreClass for arbitrary (a,3). -/
namespace E628.Rim
open Finset E628.Block E628.Partners E628.Second
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B H I Q : Finset V} {a d : ℕ} {x y : V}
theorem localClass (rank : rk G W = a + 2) (ha : 2 ≤ a)
    (sa : Stable G A) (sb : Stable G B) (he : H = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ H, ¬ G.Adj u t) (cl : G.IsClique (Q : Set V))
    (bal : Q.card + d = a + 2) (cls : Class G (H \ Q) I d) :
    ∃ z ∈ I, z ∈ common G (layer G B H) Q := by
  let L := layer G B H
  let F := I \ L
  have far : F ⊆ H \ L := sdiff_subset_sdiff (cls.1.trans sdiff_subset) (Subset.refl _)
  have hi := Peel.clean G rank (by omega) sa sb he anti far (fun _ h _ k =>
    cls.2.1 _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp k).1)
  obtain ⟨g,hg,e⟩ := (color_minimum G Q).1
  change (Q.image g).card = rk G Q at e
  rw [clRank G cl] at e
  let J := I ∩ L
  have js : Stable G J := fun _ h _ k =>
    cls.2.1 _ (mem_inter.mp h).1 _ (mem_inter.mp k).1
  have dj : Disjoint Q J := disjoint_left.mpr
    (fun _ h k => (mem_sdiff.mp (cls.1 (mem_inter.mp k).1)).2 h)
  have b := absorb G (g:=g) hg js dj
  by_contra! bad
  have emp : sig G Q J g = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨zj,hit⟩ := (sigMem G).mp hz
    obtain ⟨zi,zl⟩ := mem_inter.mp zj
    apply bad z zi
    rw [← (cliquePalette G (W:=L) cl rfl (g:=g) hg).1]
    exact (sigMem G).mpr ⟨mem_sdiff.mpr ⟨zl,(mem_sdiff.mp (cls.1 zi)).2⟩,hit⟩
  rw [emp,sdiff_empty,e] at b
  have cov : H \ F ⊆ (Q ∪ J) ∪ ((H \ Q) \ I) := by
    intro z hz
    simp only [F,J,mem_sdiff,mem_union,mem_inter] at hz ⊢
    tauto
  have c := (rmono G cov).trans (runion G _ _)
  have d := cls.2.2
  omega
#print axioms localClass

theorem localPalette (rank : rk G W = a + 2) (ha : 2 ≤ a)
    (sa : Stable G A) (sb : Stable G B) (he : H = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ H, ¬ G.Adj u t) (cl : G.IsClique (Q : Set V))
    (bal : Q.card + d = a + 2) {f : V → ℕ} (hf : Proper G (H \ Q) f)
    (few : ((H \ Q).image f).card < d) :
    (H \ Q).image f ⊆ (common G (layer G B H) Q).image f := by
  intro i hi
  obtain ⟨z,hz,zl⟩ := localClass G rank ha sa sb he anti cl bal (colorClass G hf few hi)
  exact mem_image.mpr ⟨z,zl,(mem_filter.mp hz).2⟩

theorem many (rank : rk G W = a + 2) (ha : 2 ≤ a)
    (sa : Stable G A) (sb : Stable G B) (he : H = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ H, ¬ G.Adj u t) (cl : G.IsClique (Q : Set V))
    (low : Q.card + rk G (H \ Q) ≤ a + 1) :
    a + 1 ≤ Q.card + (common G (layer G B H) Q).card := by
  obtain ⟨g,hg,eq⟩ := (color_minimum G (H \ Q)).1
  change ((H \ Q).image g).card = rk G (H \ Q) at eq
  have a := localPalette G rank ha sa sb he anti cl (d:=a + 2 - Q.card) (by omega) (f:=g) hg (by omega)
  have b := (card_le_card a).trans card_image_le
  have rh := Peel.outside G rank (by omega) sa sb he anti
  have sub : H ⊆ Q ∪ (H \ Q) := by
    intro z h
    simp only [mem_union,mem_sdiff]
    tauto
  have c := (rmono G sub).trans (runion G _ _)
  rw [clRank G cl] at c
  omega

#print axioms localPalette
#print axioms many

theorem edge (rank : rk G W = a + 2) (ha : 2 ≤ a)
    (sa : Stable G A) (sb : Stable G B) (he : H = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ H, ¬ G.Adj u t)
    (aw : A ⊆ W) (bw : B ⊆ W) (sync : Aligned.Sync G A B H)
    (ns : ¬ Split G W a 3)
    (xl : x ∈ layer G B H) (yl : y ∈ layer G B H) (xy : G.Adj x y) :
    rk G H = a + 1 ∧ rk G (H \ {x,y}) = a - 1 ∧
      a - 1 ≤ (common G (layer G B H) {x,y}).card := by
  have xh := ((Second.mem G).mp xl).1
  have yh := ((Second.mem G).mp yl).1
  have hw : H ⊆ W := he ▸ sdiff_subset
  have qw : ({x,y} : Finset V) ⊆ W := insert_subset (hw xh) (singleton_subset_iff.mpr (hw yh))
  have cl : G.IsClique (↑({x,y} : Finset V) : Set V) := by
    intro r hr t ht ne
    simp only [mem_coe,mem_insert,mem_singleton] at hr ht
    rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;>
      first | assumption | exact False.elim (ne rfl) | exact xy.symm
  have low := lowOutside G ns (union_subset (union_subset aw bw) qw)
    (Aligned.wall G sync xl yl xy)
  have sub : H \ {x,y} ⊆ W \ ((A ∪ B) ∪ {x,y}) := by
    rw [he]
    intro t ht
    simp only [mem_sdiff,mem_union] at ht ⊢
    tauto
  have dn := (rmono G sub).trans_lt low
  have up := Peel.outside G rank (by omega) sa sb he anti
  have cv : H ⊆ {x,y} ∪ (H \ {x,y}) := by
    intro z hz
    simp only [mem_union,mem_sdiff]
    tauto
  have c := (rmono G cv).trans (runion G _ _)
  rw [clRank G cl,card_pair xy.ne] at c
  have e := many G rank ha sa sb he anti cl (by rw [card_pair xy.ne]; omega)
  rw [card_pair xy.ne] at e
  omega
#print axioms edge
end E628.Rim
