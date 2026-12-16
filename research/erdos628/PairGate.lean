import PairedFour
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   A test using the shared four-colour graph. The two five-colourings
   may be relabelled independently before applying the test. -/
namespace E628.PairGate
open Finset E628.Block E628.Partners E628.EdgeHull E628.PinnedEdge E628.PairedFour
open E628.ExchangeRoute
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K J L D : Finset V} {u v : V} {f g : V → Fin 5}

omit [Fintype V] in
/-- Agreement on D outside L confines every conflict chain to the
two marked classes. If those classes are separated there, one can glue. -/
theorem splice (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (agree : ∀ x ∈ left J u v f g, x ∉ L → f x = g x)
    (P : V → Prop) (pu : P u) (pv : ¬ P v)
    (sep : ∀ x ∈ both J u v f g, x ∉ L → ∀ y ∈ both J u v f g, y ∉ L →
      G.Adj x y → P x → P y) (uj : u ∈ J) (vj : v ∈ J) :
    rk G (J \ L) ≤ 5 := by
  have ne : u ≠ v := fun e => pv (e ▸ pu)
  have a := (side G vj ne.symm hf).1
  have b := (side G uj ne hg).1
  apply glue G sdiff_subset hf hg
  intro path
  apply pv
  have reach : ∀ y, Relation.ReflTransGen (Step G (J \ L) u v f g) u y → P y := by
    intro y h
    induction h with
    | refl => exact pu
    | @tail i j _ step ih =>
      obtain ⟨di,dj,_,_,ij,_,s,t⟩ := step
      obtain ⟨m,n⟩ := mem_sdiff.mp di
      obtain ⟨r,w⟩ := mem_sdiff.mp dj
      have bi : i ∈ both J u v f g := by
        by_contra bad
        rcases s with eq|off
        · exact bad (mem_union_right _ (eq.symm ▸ b))
        · exact off (agree i (mem_sdiff.mpr ⟨m,bad⟩) n)
      have bj : j ∈ both J u v f g := by
        by_contra bad
        rcases t with eq|off
        · exact bad (mem_union_left _ (eq.symm ▸ a))
        · exact off (agree j (mem_sdiff.mpr ⟨r,bad⟩) w)
      exact sep i bi n j bj w ij ih
  exact reach v path

omit [Fintype V] in
/-- Use a two-colouring with u and v on the same side. On each
marked class, agreement with that class's side is constant across edges. -/
theorem equalSide (uj : u ∈ J) (vj : v ∈ J) (ne : u ≠ v)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (agree : ∀ x ∈ left J u v f g, x ∉ L → f x = g x)
    (c : V → Prop) (cu : c u) (cv : c v)
    (diff : ∀ x ∈ both J u v f g, x ∉ L → ∀ y ∈ both J u v f g, y ∉ L →
      G.Adj x y → (c x ↔ ¬ c y)) : rk G (J \ L) ≤ 5 := by
  have sa := (side G vj ne.symm hf).2
  have sb := (side G uj ne hg).2
  let P := fun x => (x ∈ block J v u g ↔ c x)
  have pu : P u := iff_of_true (side G uj ne hg).1 cu
  have pv : ¬ P v := fun p => (mem_erase.mp (mem_filter.mp (p.mpr cv)).1).1 rfl
  apply splice G hf hg agree P pu pv _ uj vj
  intro x hx nx y hy ny xy px
  have rev := diff x hx nx y hy ny xy
  have h : x ∈ block J v u g ↔ y ∉ block J v u g := by
    refine ⟨fun k l => sb x k y l xy,?_⟩
    intro k
    exact (mem_union.mp hx).resolve_left
      (fun m => sa x m y ((mem_union.mp hy).resolve_right k) xy)
  exact not_iff_not.mp (h.symm.trans (px.trans rev))

/-- If the two remaining four-colourings agree, and u,v can be on the
same side in R, the exterior pieces of the two marked classes together
with K must already contain an odd cycle. -/
theorem cost (rank : rk G W = 8)
    (ur : u ∈ common G W K) (vr : v ∈ common G W K) (ne : u ≠ v)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (hg : TihanySeparator.Proper G ((W \ K).erase v) g)
    (agree : ∀ x ∈ left (W \ K) u v f g, f x = g x)
    (c : V → Prop) (cu : c u) (cv : c v)
    (diff : ∀ x ∈ common G W K, ∀ y ∈ common G W K, G.Adj x y → (c x ↔ ¬ c y)) :
    3 ≤ rk G (K ∪ (both (W \ K) u v f g ∩ far G W K)) := by
  let L := both (W \ K) u v f g ∩ far G W K
  have r : ∀ x ∈ both (W \ K) u v f g, x ∉ L → x ∈ common G W K := by
    intro x hx nx
    by_contra bad
    have j : x ∈ W \ K := by
      rcases mem_union.mp hx with a|b
      · exact (mem_erase.mp (mem_filter.mp a).1).2
      · exact (mem_erase.mp (mem_filter.mp b).1).2
    exact nx (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨j,bad⟩⟩)
  have s := equalSide G (L:=L) ((commonMem G).mp ur).1 ((commonMem G).mp vr).1 ne hf hg
    (fun x h _ => agree x h) c cu cv
    (fun x h n y i m => diff _ (r x h n) _ (r y i m))
  have sub : W ⊆ ((W \ K) \ L) ∪ (K ∪ L) := by
    intro x hx
    simp only [mem_union,mem_sdiff]
    tauto
  have q := (rmono G sub).trans (runion G _ _)
  change 3 ≤ rk G (K ∪ L)
  omega
#print axioms splice
#print axioms equalSide
#print axioms cost
end E628.PairGate
