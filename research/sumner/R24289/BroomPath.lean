import FanReservoir
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Permutation

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.FanReservoir

variable {V : Type} (R : V → V → Prop) [DecidableRel R]

/-- Number of arcs oriented from an earlier vertex to a later vertex. -/
private def forwardArcs : List V → ℕ
  | [] => 0
  | x :: xs => xs.countP (R x) + forwardArcs xs

private theorem exists_max_forwardArcs [DecidableEq V] (S : Finset V) :
    ∃ l : List V, l.Perm S.toList ∧
      ∀ l' : List V, l'.Perm l → forwardArcs R l' ≤ forwardArcs R l := by
  let orders := S.toList.permutations.toFinset
  have hmem {l : List V} : l ∈ orders ↔ l.Perm S.toList :=
    List.mem_toFinset.trans List.mem_permutations
  obtain ⟨l, hl, maximal⟩ := exists_max_image orders (forwardArcs R)
    ⟨S.toList, hmem.mpr (.refl _)⟩
  exact ⟨l, hmem.mp hl, fun l' hp => maximal l' (hmem.mpr (hp.trans (hmem.mp hl)))⟩

/-- Permuting a suffix leaves all contributions from the prefix unchanged. -/
private theorem forwardArcs_prefix (p : List V) {a b : List V} (h : a.Perm b) :
    forwardArcs R (p ++ a) + forwardArcs R b =
      forwardArcs R (p ++ b) + forwardArcs R a := by
  induction p with
  | nil => simp [Nat.add_comm]
  | cons x xs ih =>
    simp only [List.cons_append, forwardArcs, List.countP_append]
    rw [h.countP_eq (R x)]
    omega

/-- Moving the first vertex of a segment to its end exchanges its outgoing
and incoming arcs within the segment. -/
private theorem forwardArcs_move (x : V) (b c : List V) :
    forwardArcs R (x :: (b ++ c)) + b.countP (fun y => R y x) =
      forwardArcs R (b ++ x :: c) + b.countP (R x) := by
  induction b with
  | nil => simp
  | cons y ys ih =>
    simp only [List.cons_append, forwardArcs, List.countP_append, List.countP_cons]
    simp only [List.countP_append, forwardArcs] at ih
    omega

private theorem countP_in_le_out_of_max {l : List V}
    (maximal : ∀ l' : List V, l'.Perm l → forwardArcs R l' ≤ forwardArcs R l)
    {p b c : List V} {x : V} (shape : l = p ++ x :: (b ++ c)) :
    b.countP (fun y => R y x) ≤ b.countP (R x) := by
  have perm : (b ++ x :: c).Perm (x :: (b ++ c)) := List.perm_middle
  have bound := maximal _ (shape.symm ▸ perm.append_left p)
  rw [shape] at bound
  have samePrefix := forwardArcs_prefix R p perm
  have moved := forwardArcs_move R x b c
  omega

private theorem isChain_of_max (tour : Degrees.Tour R) {l : List V} (nodup : l.Nodup)
    (maximal : ∀ l' : List V, l'.Perm l → forwardArcs R l' ≤ forwardArcs R l) :
    l.IsChain R := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro x y p c shape
  have h := countP_in_le_out_of_max R maximal (b := [y]) (by simpa using shape)
  have ne : x ≠ y := by
    intro eq
    have tailNodup := (List.nodup_append.mp (shape ▸ nodup)).2.1
    exact (List.nodup_cons.mp tailNodup).1 (by simp [eq])
  by_contra hxy
  have hyx := (tour.2 y x ne.symm).mpr hxy
  simp [hyx, hxy] at h

private theorem length_suffix_le_twice_out_add_one [DecidableEq V] (tour : Degrees.Tour R)
    {l : List V} (nodup : l.Nodup)
    (maximal : ∀ l' : List V, l'.Perm l → forwardArcs R l' ≤ forwardArcs R l)
    {p b : List V} {x : V} (shape : l = p ++ x :: b) :
    (x :: b).length ≤ 2 * #(Degrees.out R (x :: b).toFinset x) + 1 := by
  have half := countP_in_le_out_of_max R maximal (c := []) (by simpa using shape)
  have suffixNodup : (x :: b).Nodup := (List.nodup_append.mp (shape ▸ nodup)).2.1
  have outgoing : #(Degrees.out R (x :: b).toFinset x) = b.countP (R x) := by
    rw [Degrees.out, suffixNodup.card_eq_countP]
    simp [tour.1 x]
  have incoming : #(Degrees.inc R (x :: b).toFinset x) = b.countP (fun y => R y x) := by
    rw [Degrees.inc, suffixNodup.card_eq_countP]
    simp [tour.1 x]
  have split := Degrees.split R tour (show x ∈ (x :: b).toFinset by simp)
  rw [outgoing, incoming, List.toFinset_card_of_nodup suffixNodup] at split
  rw [outgoing]
  omega

/-- A pool of at least `r + 2*k - 1` vertices contains a directed path on
`r` vertices whose last vertex beats at least `k` vertices of the pool
outside the path. Its first vertex beats at least half of the other vertices
of the pool. -/
theorem exists_broom_path_with_initial_degree [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj]
    (tour : G.IsTournament) (S : Finset V) {r k : ℕ}
    (hr : 0 < r) (hk : 0 < k) (size : r + 2*k - 1 ≤ S.card) :
    ∃ f : Fin r → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      (∀ i j, i.val + 1 = j.val → G.Adj (f i) (f j)) ∧
      S.card ≤ 2 * #(Degrees.out G.Adj S (f ⟨0,hr⟩)) + 1 ∧
      k ≤ #(Degrees.out G.Adj (S \ Finset.univ.image f) (f ⟨r-1, by omega⟩)) := by
  obtain ⟨l, perm, maximal⟩ := exists_max_forwardArcs G.Adj S
  have nodup : l.Nodup := perm.nodup_iff.mpr S.nodup_toList
  have hlen : l.length = S.card := perm.length_eq.trans S.length_toList
  have chain := isChain_of_max G.Adj tour nodup maximal
  have fits : r ≤ l.length := by omega
  let f : Fin r → V := fun i => l.get ⟨i.val, i.isLt.trans_le fits⟩
  let start := f ⟨0,hr⟩
  have firstShape : l = start :: l.drop 1 := by
    change l = l[0]'(by omega) :: l.drop 1
    simpa only [List.drop_zero, Nat.zero_add] using
      List.drop_eq_getElem_cons (by omega : 0 < l.length)
  have allVertices : (start :: l.drop 1).toFinset = S := by
    rw [← firstShape]
    ext y
    exact List.mem_toFinset.trans (perm.mem_iff.trans mem_toList)
  have firstDegree := length_suffix_le_twice_out_add_one G.Adj tour nodup maximal
    (p := []) (by simpa only [List.nil_append] using firstShape)
  rw [allVertices, ← firstShape, hlen] at firstDegree
  refine ⟨f, ?_, ?_, ?_, firstDegree, ?_⟩
  · exact nodup.injective_get.comp (Fin.castLEEmb fits).injective
  · intro i
    exact mem_toList.mp (perm.mem_iff.mp (List.get_mem _ _))
  · intro i j hij
    obtain ⟨j, hj⟩ := j
    change i.val + 1 = j at hij
    subst j
    exact List.isChain_iff_getElem.mp chain i.val (hj.trans_le fits)
  let p := l.take (r-1)
  let x := f ⟨r-1, by omega⟩
  let b := l.drop r
  have shape : l = p ++ x :: b := by
    have split := (List.take_append_drop (r-1) l).symm
    rw [List.drop_eq_getElem_cons (by omega : r-1 < l.length),
      show r-1+1 = r by omega] at split
    exact split
  have lastDegree := length_suffix_le_twice_out_add_one G.Adj tour nodup maximal shape
  have sameLeaves : Degrees.out G.Adj (x :: b).toFinset x = Degrees.out G.Adj b.toFinset x := by
    simp [Degrees.out, filter_insert, tour.1 x]
  rw [sameLeaves, List.length_cons] at lastDegree
  have long : 2*k - 1 ≤ b.length := by
    simp only [b, List.length_drop]
    omega
  have leafCount : k ≤ #(Degrees.out G.Adj b.toFinset x) := by
    omega
  refine leafCount.trans (card_le_card (filter_subset_filter _ ?_))
  intro y hy
  apply mem_sdiff.mpr
  have hyb : y ∈ b := List.mem_toFinset.mp hy
  have partition : l.take r ++ b = l := List.take_append_drop r l
  refine ⟨mem_toList.mp (perm.mem_iff.mp (partition ▸ List.mem_append_right _ hyb)), ?_⟩
  intro pathMem
  obtain ⟨i, _, iy⟩ := mem_image.mp pathMem
  have hpath : f i ∈ l.take r := by
    have hi : i.val < (l.take r).length := by simp [List.length_take, min_eq_left fits]
    simpa [f, List.getElem_take] using List.getElem_mem (l := l.take r) hi
  have disj := (List.nodup_append'.mp (partition.symm ▸ nodup)).2.2
  exact List.disjoint_left.mp disj (iy ▸ hpath) hyb

/-- A directed path with at least `k` additional out-neighbors at its last vertex. -/
theorem exists_broom_path [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (tour : G.IsTournament) (S : Finset V) {r k : ℕ}
    (hr : 0 < r) (hk : 0 < k) (size : r + 2*k - 1 ≤ S.card) :
    ∃ f : Fin r → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      (∀ i j, i.val + 1 = j.val → G.Adj (f i) (f j)) ∧
      k ≤ #(Degrees.out G.Adj (S \ Finset.univ.image f) (f ⟨r-1, by omega⟩)) := by
  obtain ⟨f, injective, inside, directed, _, leaves⟩ :=
    exists_broom_path_with_initial_degree tour S hr hk size
  exact ⟨f, injective, inside, directed, leaves⟩

#print axioms exists_max_forwardArcs
#print axioms forwardArcs_prefix
#print axioms forwardArcs_move
#print axioms countP_in_le_out_of_max
#print axioms isChain_of_max
#print axioms length_suffix_le_twice_out_add_one
#print axioms exists_broom_path_with_initial_degree
#print axioms exists_broom_path

end SumnerLowDegree.FanReservoir
