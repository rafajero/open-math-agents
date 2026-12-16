import Linear
/- Erdős 628 P43. Rafael Jerônimo (@rafajero) with Codex.
   Localising critical stable sets inside the second neighbourhood.
   Colour minimum interface of @aptimass. -/
namespace E628.CoreClass
open Finset E628.Block E628.Partners E628.Second
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W S H I J Q C : Finset V} {v x y : V} {a : ℕ}

theorem clean (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (far : I ⊆ H \ layer G S H) (si : Stable G I) :
    7 ≤ rk G (H \ I) := by
  have no : ∀ s ∈ S, ∀ t ∈ I, ¬ G.Adj s t := by
    intro s ss t ti e
    obtain ⟨th,nt⟩ := mem_sdiff.mp (far ti)
    exact nt ((Second.mem G).mpr ⟨th,s,ss,e⟩)
  have both : Stable G (S ∪ I) := by
    intro s ss t tt e
    rcases mem_union.mp ss with p|p <;> rcases mem_union.mp tt with q|q
    · exact st _ p _ q e
    · exact no _ p _ q e
    · exact no _ q _ p e.symm
    · exact si _ p _ q e
  by_contra! bad
  have one : Stable G {v} := fun _ a _ b e =>
    e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
  have up : rk G ((H \ I) ∪ {v}) ≤ 6 :=
    Quiet.spare G (Nat.le_of_lt_succ bad) one (J:=∅) (by
      intro t ht z hz e
      rw [mem_singleton.mp ht] at e
      have zh := (mem_sdiff.mp hz).1
      rw [he] at zh
      exact False.elim ((mem_sdiff.mp zh).2 (mem_insert_of_mem (hs.symm ▸
        ((nbMem G).mpr ⟨(mem_sdiff.mp zh).1,e⟩))))) (by simp)
  have cov : W ⊆ ((H \ I) ∪ {v}) ∪ (S ∪ I) := by
    rw [he]
    intro z hz
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton]
    tauto
  have b := (rmono G cov).trans (runion G _ _)
  have c := stableLow G both
  omega

theorem localClass (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (cl : G.IsClique (Q : Set V))
    (bal : Q.card + a = 8) (cls : Class G (H \ Q) I a) :
    ∃ z ∈ I, z ∈ common G (layer G S H) Q := by
  let L := layer G S H
  let F := I \ L
  have far : F ⊆ H \ L := sdiff_subset_sdiff (cls.1.trans sdiff_subset) (Subset.refl _)
  have hi := clean G rank hs st he far (fun _ h _ k =>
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
#print axioms clean
#print axioms localClass

theorem localPalette (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (cl : G.IsClique (Q : Set V))
    (bal : Q.card + a = 8) {f : V → ℕ} (hf : Proper G (H \ Q) f)
    (few : ((H \ Q).image f).card < a) :
    (H \ Q).image f ⊆ (common G (layer G S H) Q).image f := by
  intro i hi
  obtain ⟨z,hz,zl⟩ := localClass G rank hs st he cl bal (colorClass G hf few hi)
  exact mem_image.mpr ⟨z,zl,(mem_filter.mp hz).2⟩

theorem many (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (rh : rk G H = 7) (cl : G.IsClique (Q : Set V))
    (low : Q.card + rk G (H \ Q) ≤ 7) :
    7 ≤ Q.card + (common G (layer G S H) Q).card := by
  obtain ⟨g,hg,eq⟩ := (color_minimum G (H \ Q)).1
  change ((H \ Q).image g).card = rk G (H \ Q) at eq
  have a := localPalette G rank hs st he cl (a:=8 - Q.card) (by omega) (f:=g) hg (by omega)
  have b := (card_le_card a).trans card_image_le
  have sub : H ⊆ Q ∪ (H \ Q) := by
    intro z h
    simp only [mem_union,mem_sdiff]
    tauto
  have c := (rmono G sub).trans (runion G _ _)
  rw [clRank G cl] at c
  omega

theorem pinned (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (vw : v ∈ W) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (rh : rk G H = 7)
    (xl : x ∈ layer G S H) (xq : x ∈ Q) (ch : C ⊆ H) (rc : 7 ≤ rk G C) :
    common G (layer G S H) Q ⊆ C := by
  intro z hz
  obtain ⟨a,b⟩ := (commonMem G).mp hz
  have d := Second.double G rank ns vw hs st he rh (mem_sdiff.mp a).1 xl (b _ xq)
  exact (Second.locked G ch rc d).1

theorem edge (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (vw : v ∈ W) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (rh : rk G H = 7)
    (xl : x ∈ layer G S H) (yl : y ∈ layer G S H) (xy : G.Adj x y) :
    let P := common G (layer G S H) {x,y}
    5 ≤ P.card ∧ (∀ C ⊆ H, 7 ≤ rk G C → P ⊆ C ∧ rk G (C \ {x,y}) = 5) ∧
    ∀ f : V → ℕ, Proper G (H \ {x,y}) f → ((H \ {x,y}).image f).card ≤ 5 →
        (H \ {x,y}).image f ⊆ P.image f := by
  intro P
  have d := Second.double G rank ns vw hs st he rh xl yl xy
  have cl : G.IsClique (↑({x,y} : Finset V) : Set V) := by
    intro u hu z hz ne
    simp only [mem_coe,mem_insert,mem_singleton] at hu hz
    rcases hu with rfl|rfl <;> rcases hz with rfl|rfl <;>
      first | exact False.elim (ne rfl) | exact xy | exact xy.symm
  have n := card_pair xy.ne
  have m := many G rank hs st he rh cl (by omega)
  refine ⟨by unfold P; omega,?_,fun f hf few =>
    localPalette G rank hs st he cl (a:=6) (by omega) hf (by omega)⟩
  intro C ch rc
  refine ⟨pinned G rank ns vw hs st he rh xl (mem_insert_self x {y}) ch rc,?_⟩
  have up := (rmono G (sdiff_subset_sdiff ch (Subset.refl ({x,y} : Finset V)))).trans_eq d
  have sub : C ⊆ {x,y} ∪ (C \ {x,y}) := by
    intro z h
    simp only [mem_union,mem_sdiff]
    tauto
  have c := (rmono G sub).trans (runion G _ _)
  rw [clRank G cl] at c
  omega

#print axioms localPalette
#print axioms many
#print axioms pinned
#print axioms edge
end E628.CoreClass
