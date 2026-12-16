import CrossCost
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

variable [Fintype V]

/-- Exact projection law. Deleting a subset of one attachment side
preserves six colours precisely when the subset is stable. -/
theorem deletion (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (two : K.card = 2) (kw : K ⊆ W) (ak : a ∈ K)
    (iy : I ⊆ far G W K) (ia : I ⊆ nb G W a) :
    6 ≤ rk G ((W \ K) \ I) ↔ Stable G I := by
  refine ⟨?_,fun s => PinnedEdge.shield G rank two iy s⟩
  intro high y yi z zi yz
  obtain ⟨yw,ay⟩ := (nbMem G).mp (ia yi)
  obtain ⟨zw,az⟩ := (nbMem G).mp (ia zi)
  have hp : z ∈ common G W {a,y} := by
    refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨zw,by simp [az.ne.symm,yz.ne.symm]⟩,?_⟩
    intro v h
    rcases mem_insert.mp h with rfl|j
    · exact az.symm
    rw [mem_singleton.mp j];exact yz.symm
  obtain ⟨sub,r⟩ := PinnedEdge.triple G
    (insert_subset (kw ak) (singleton_subset_iff.mpr yw)) (EdgeHull.pair G ay) (card_pair ay.ne) hp
  have low := lowOutside G ns sub r.ge
  have cov : (W \ K) \ I ⊆ W \ insert z {a,y} := by
    intro x hx
    obtain ⟨xj,xi⟩ := mem_sdiff.mp hx
    obtain ⟨xw,xk⟩ := mem_sdiff.mp xj
    refine mem_sdiff.mpr ⟨xw,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact xi zi
    · exact xk ak
    exact xi yi
  exact low.not_ge (high.trans (rmono G cov))

/-- A point is present in every surviving six-colour subgraph precisely
when it touches the deleted independent set, on the same side. -/
theorem locked (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (two : K.card = 2) (kw : K ⊆ W) (ak : a ∈ K)
    (dy : D ⊆ far G W K) (da : D ⊆ nb G W a)
    (id' : I ⊆ D) (st : Stable G I) (yd : y ∈ D) :
    (∀ C ⊆ (W \ K) \ I, 6 ≤ rk G C → y ∈ C) ↔ (∃ z ∈ I, G.Adj y z) := by
  have sub := insert_subset yd id'
  have h := deletion G rank ns two kw ak (sub.trans dy) (sub.trans da)
  constructor
  · intro all
    by_contra! no
    have s : Stable G (insert y I) := by
      intro p hp q hq e
      rcases mem_insert.mp hp with rfl|pi <;> rcases mem_insert.mp hq with rfl|qi
      · exact e.ne rfl
      · exact no _ qi e
      · exact no _ pi e.symm
      exact st _ pi _ qi e
    have q := all _ (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)) (h.mpr s)
    exact (mem_sdiff.mp q).2 (mem_insert_self _ _)
  rintro ⟨z,zi,yz⟩ C cj c6
  by_contra yn
  have t : C ⊆ (W \ K) \ insert y I := by
    intro x xc
    obtain ⟨xj,xi⟩ := mem_sdiff.mp (cj xc)
    exact mem_sdiff.mpr ⟨xj,fun i => (mem_insert.mp i).elim (fun e => yn (e ▸ xc)) xi⟩
  exact h.mp (c6.trans (rmono G t)) _ (mem_insert_self _ _) _ (mem_insert_of_mem zi) yz

/-- Each stable vertex deletion on a single side leaves at least the
cover number of that side in any six-chromatic subgraph. -/
theorem coreBound (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (two : K.card = 2) (kw : K ⊆ W) (ak : a ∈ K)
    (dy : D ⊆ far G W K) (da : D ⊆ nb G W a)
    (cj : C ⊆ W \ K) (c6 : 6 ≤ rk G C) :
    cost G D ≤ (C ∩ D).card := by
  have inc : C ⊆ (W \ K) \ (D \ C) :=
    fun _ i => mem_sdiff.mpr ⟨cj i,fun e => (mem_sdiff.mp e).2 i⟩
  have s := (deletion G rank ns two kw ak (sdiff_subset.trans dy) (sdiff_subset.trans da)).mp
    (c6.trans (rmono G inc))
  have h := price G sdiff_subset s
  have c := card_sdiff_add_card_inter D C
  rw [inter_comm]
  omega

#print axioms deletion
#print axioms locked
#print axioms coreBound
end E628.Cross
