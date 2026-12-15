import Far

/-!
# The induced nonleaf tree and the high part of a host
LKS-16, @rafajero with Codex. A bridge to average-degree embedding theorems.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving
namespace LKS.Core
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Deleting any set of leaves from a tree leaves a tree if the remainder
is nonempty. Map each missing vertex to its sole neighbor. -/
theorem prune (ht : T.IsTree) {D : Finset (Fin (k+1))} (ne : D.Nonempty)
    (leaf : ∀ w, w ∉ D → T.degree w ≤ 1) :
    (T.induce (D : Set (Fin (k+1)))).IsTree := by
  classical
  let S := (D : Set (Fin (k+1)))
  choose! p mem edge using GrowCut.stop ht ne (fun _ _ w h _ => leaf w h)
  have uniq (w) (hw : w ∉ D) (y) (wy : T.Adj w y) : y = p w := by
    have d := leaf w hw
    rw [← card_neighborFinset_eq_degree] at d
    exact card_le_one.mp d _ ((T.mem_neighborFinset _ _).mpr wy)
      _ ((T.mem_neighborFinset _ _).mpr (edge w hw))
  let r : Fin (k+1) → S := fun i =>
    if h : i ∈ D then ⟨i,h⟩ else ⟨p i, mem i h⟩
  have self (i : S) : r i.val = i := by
    exact dif_pos (show i.val ∈ D from i.property)
  have step (i j) (e : T.Adj i j) : (T.induce S).Reachable (r i) (r j) := by
    by_cases x : i ∈ D
    · by_cases y : j ∈ D
      · apply Adj.reachable
        dsimp only [r]
        rw [dif_pos x, dif_pos y]
        exact e
      have eq : r i = r j := by
        apply Subtype.ext
        simp only [r, dif_pos x, dif_neg y]
        exact uniq j y i e.symm
      rw [eq]
    have y : j ∈ D := (uniq i x j e).symm ▸ mem i x
    have eq : r i = r j := by
      apply Subtype.ext
      simp only [r, dif_neg x, dif_pos y]
      exact (uniq i x j e).symm
    rw [eq]
  have lift {i j} (w : T.Walk i j) : (T.induce S).Reachable (r i) (r j) := by
    induction w with
    | nil => exact Reachable.refl _
    | cons e _ ih => exact (step _ _ e).trans ih
  obtain ⟨v,hv⟩ := ne
  have : Nonempty (D : Set (Fin (k+1))) := ⟨⟨v,hv⟩⟩
  refine ⟨⟨?_⟩,ht.isAcyclic.induce S⟩
  intro i j
  obtain ⟨w⟩ := ht.connected i.val j.val
  simpa only [self] using lift w

/-- The induced nonleaf tree cannot occur entirely on high vertices
if the original tree is absent. -/
theorem lift_copy (ht : T.IsTree) {D : Finset (Fin (k+1))} (ne : D.Nonempty)
    (leaf : ∀ w, w ∉ D → T.degree w ≤ 1)
    {H : Finset (Fin n)} (high : ∀ x ∈ H, k ≤ G.degree x)
    (contains : (T.induce (D : Set (Fin (k+1)))).IsContained
      (G.induce (H : Set (Fin n)))) : Nonempty (T.Copy G) := by
  classical
  obtain ⟨f⟩ := contains
  obtain ⟨r,hr⟩ := id (show D.Nonempty from ne)
  have ne : D.Nonempty := ⟨r,hr⟩
  let g (x : Fin (k+1)) : Fin n := (f (if h : x ∈ D then ⟨x,h⟩ else ⟨r,hr⟩)).val
  have fixed (x) (hx : x ∈ D) : g x = (f ⟨x,hx⟩).val := by simp [g,hx]
  let e : PartEmb T G D := {
    toFun := g
    injOn := by
      intro x hx y hy eq
      rw [fixed _ hx, fixed _ hy] at eq
      exact congrArg Subtype.val (f.injective (Subtype.ext eq))
    mapAdj := by
      intro x hx y hy xy
      rw [fixed _ hx, fixed _ hy]
      exact f.toHom.map_rel (show (T.induce (D : Set (Fin (k+1)))).Adj ⟨x,hx⟩ ⟨y,hy⟩ from xy) }
  apply Far.restore ht ne e (A := D) (X := H) (fun _ _ w h _ => leaf w h) (fun _ h _ => h)
  intro x hx w _ _ low
  have v : e.toFun x ∈ H := by
    change g x ∈ H
    rw [fixed x hx]
    exact (f ⟨x,hx⟩).property
  exact (low.not_ge (high _ v)).elim

/-- Relate the volume used in the peeling arguments to the edge count
of the induced graph. -/
theorem volume (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    vol G H = 2*(G.induce (H : Set (Fin n))).edgeSet.ncard := by
  classical
  let J := G.induce (H : Set (Fin n))
  have d (x : H) : degIn G H x.val = J.degree x := by
    rw [← card_neighborFinset_eq_degree]
    unfold degIn
    symm
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((J.mem_neighborFinset _ _).mp hy),y.property⟩
    · intro y _ z _ e
      exact Subtype.ext e
    · intro z hz
      obtain ⟨adj,mem⟩ := mem_inter.mp hz
      exact ⟨⟨z,mem⟩,(J.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj),rfl⟩
  unfold vol
  rw [← sum_attach]
  change (∑ x ∈ H.attach, degIn G H x.val) = 2*J.edgeSet.ncard
  rw [sum_congr rfl (fun x _ => d x)]
  change (∑ x, J.degree x) = _
  rw [J.sum_degrees_eq_twice_card_edges,edgeFinset_card, ← Nat.card_eq_fintype_card]
  rfl

end LKS.Core
