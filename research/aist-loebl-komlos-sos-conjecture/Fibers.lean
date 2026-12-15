import Color

/-!
# From reserved leaf images to an embedding of the whole tree
LKS-17, @rafajero with Codex. The last step uses the leaf extension in
@PhantasticUniverse's proof of R1.H2. The parents can be arbitrary.
-/
open SimpleGraph Finset LKS_H2
namespace LKS.Demand

/-- An injection with disjoint prescribed images for each fiber. -/
theorem allocate {I J V : Type} [DecidableEq J] [Nonempty V]
    (S : Finset I) (p : I → J) (W : J → Finset V)
    (size : ∀ i, (S.filter fun v => p v = i).card = (W i).card)
    (apart : ∀ i j, i ≠ j → Disjoint (W i) (W j)) :
    ∃ f : I → V, Set.InjOn f S ∧ ∀ v ∈ S, f v ∈ W (p v) := by
  classical
  let B (i : J) := S.filter fun v => p v = i
  let e (i : J) : ↥(B i) ≃ ↥(W i) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using size i)
  let u (v : I) (h : v ∈ S) : ↥(B (p v)) := ⟨v,mem_filter.mpr ⟨h,rfl⟩⟩
  let f (v : I) := if h : v ∈ S then (e (p v) (u v h)).val else Classical.arbitrary V
  have val (v) (hv : v ∈ S) : f v = (e (p v) (u v hv)).val := dif_pos hv
  have mem (v) (hv : v ∈ S) : f v ∈ W (p v) := by
    rw [val v hv]; exact (e (p v) (u v hv)).property
  refine ⟨f,?_,mem⟩
  intro x hx y hy eq
  have same : p x = p y := by
    by_contra ne
    exact disjoint_left.mp (apart _ _ ne) (mem x hx) (eq.symm ▸ mem y hy)
  have rep (i) (v) (hv : v ∈ S) (hi : p v = i) :
      f v = (e i ⟨v,mem_filter.mpr ⟨hv,hi⟩⟩).val := by
    subst i; exact val v hv
  rw [rep _ _ hx same,rep _ _ hy rfl] at eq
  exact congrArg Subtype.val ((e (p y)).injective (Subtype.ext eq))

variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- A parent map into the retained set after deleting any set of leaves. -/
theorem parent (ht : T.IsTree) {D : Finset (Fin (k+1))} (ne : D.Nonempty)
    (leaf : ∀ w, w ∉ D → T.degree w ≤ 1) :
    ∃ p : Fin (k+1) → (D : Set (Fin (k+1))), ∀ w, w ∉ D →
      T.Adj w (p w).val ∧ ∀ y, T.Adj w y → y = (p w).val := by
  classical
  choose! p mem edge using GrowCut.stop ht ne (fun _ _ w hw _ => leaf w hw)
  obtain ⟨r,hr⟩ := ne
  let q (w : Fin (k+1)) : (D : Set (Fin (k+1))) :=
    if h : w ∉ D then ⟨p w,mem w h⟩ else ⟨r,hr⟩
  refine ⟨q,?_⟩
  intro w hw
  have hq : (q w).val = p w := by simp [q,hw]
  rw [hq]
  refine ⟨edge w hw,?_⟩
  intro y wy
  have h := leaf w hw
  rw [← card_neighborFinset_eq_degree] at h
  exact card_le_one.mp h _ ((T.mem_neighborFinset _ _).mpr wy)
    _ ((T.mem_neighborFinset _ _).mpr (edge w hw))


/-- For each parent with a low image, reserve the right number of new
neighbors. The reserved sets are disjoint and avoid the given copy. -/
theorem complete {D : Finset (Fin (k+1))}
    (p : Fin (k+1) → (D : Set (Fin (k+1))))
    (uniq : ∀ w, w ∉ D → ∀ y, T.Adj w y → y = (p w).val)
    (f : (T.induce (D : Set (Fin (k+1)))).Copy G)
    (B : Finset (Fin (k+1))) (out : ∀ w ∈ B, w ∉ D)
    (paid : ∀ w, w ∉ D → w ∉ B → k ≤ G.degree (f (p w)))
    (W : ↥(D : Set (Fin (k+1))) → Finset (Fin n))
    (size : ∀ i, (B.filter fun w => p w = i).card = (W i).card)
    (ok : ∀ i, ∀ v ∈ W i, G.Adj (f i) v ∧ ∀ j, v ≠ f j)
    (apart : ∀ i j, i ≠ j → Disjoint (W i) (W j)) :
    Nonempty (T.Copy G) := by
  classical
  have : Nonempty (Fin n) := ⟨f (p 0)⟩
  obtain ⟨g,inj,mem⟩ := allocate B p W size apart
  let h (v : Fin (k+1)) : Fin n := if hv : v ∈ D then f ⟨v,hv⟩ else g v
  have old (v) (hv : v ∈ D) : h v = f ⟨v,hv⟩ := dif_pos hv
  have new (v) (hv : v ∈ B) : h v = g v := dif_neg (out v hv)
  have hit (v) (hv : v ∈ B) := ok _ _ (mem v hv)
  have use (v) (hv : v ∈ D ∪ B) (nv : v ∉ D) : v ∈ B := (mem_union.mp hv).resolve_left nv
  have ext : Set.InjOn h (↑(D ∪ B : Finset _)) := by
    intro x hx y hy eq
    by_cases dx : x ∈ D
    · rw [old _ dx] at eq
      by_cases dy : y ∈ D
      · rw [old _ dy] at eq
        exact congrArg Subtype.val (f.injective eq)
      have by' := use _ hy dy
      rw [new _ by'] at eq
      exact ((hit _ by').2 _ eq.symm).elim
    have bx := use _ hx dx
    rw [new _ bx] at eq
    by_cases dy : y ∈ D
    · rw [old _ dy] at eq
      exact ((hit _ bx).2 _ eq).elim
    have by' := use _ hy dy
    rw [new _ by'] at eq
    exact inj bx by' eq
  have cross (x) (bx : x ∈ B) y (xy : T.Adj x y) : G.Adj (h x) (h y) := by
    rw [new x bx,uniq x (out x bx) y xy,old _ (p x).property]
    exact (hit x bx).1.symm
  let e : PartEmb T G (D ∪ B) := {
    toFun := h
    injOn := ext
    mapAdj := by
      intro x hx y hy xy
      rcases mem_union.mp hx with dx|bx
      · rcases mem_union.mp hy with dy|by'
        · rw [old x dx,old y dy]
          exact f.toHom.map_rel (show (T.induce (D : Set (Fin (k+1)))).Adj ⟨x,dx⟩ ⟨y,dy⟩ from xy)
        exact (cross y by' x xy.symm).symm
      exact cross x bx y xy }
  apply e.extendLeaves (fun w => (p w).val) (fun w _ => mem_union_left _ (p w).property)
    (fun w hw => uniq w (fun hd => hw (mem_union_left _ hd)))
  intro w hw
  change k ≤ G.degree (h (p w).val)
  rw [old _ (p w).property]
  exact paid w (fun hd => hw (mem_union_left _ hd)) (fun hb => hw (mem_union_right _ hb))

end LKS.Demand
