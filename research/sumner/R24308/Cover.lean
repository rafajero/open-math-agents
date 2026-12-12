import Both
open Finset
namespace SumnerLowDegree.Sparse
open Degrees

/-- Integer certificate tracking the current uncovered mass. -/
def Safe (d e b : ℕ) : ℕ → ℕ → Prop
  | 0, a => a ≤ b
  | t+1, a => ∀ u ≤ a, a*(a+1) ≤ 2*e*a+2*d*(a-u) → Safe d e b t u

variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem cross (T : Tour R) (S : Finset V) (y : V) (hy : y ∈ S)
    (top : ∀ x ∈ S, (out R S x).card ≤ (out R S y).card)
    (G A : Finset V) (good : G ⊆ out R S y) (sub : A ⊆ inc R S y)
    (e : ℕ) (bad : (out R S y).card ≤ G.card+e) :
    A.card*(A.card+1) ≤ 2*e*A.card+2*(∑ x ∈ G, (out R A x).card) := by
  let W := out R S y
  have bound (x : V) (hx : x ∈ A) : (out R A x).card + 1 ≤ (inc R G x).card + e := by
    obtain ⟨xs,xy⟩ := mem_filter.mp (sub hx)
    have incs : insert y (out R A x ∪ out R G x) ⊆ out R S x := by
      intro z hz
      rcases mem_insert.mp hz with rfl|m
      · exact mem_filter.mpr ⟨hy,xy⟩
      rcases mem_union.mp m with a|a
      · exact filter_subset_filter _ (sub.trans (filter_subset _ _)) a
      exact filter_subset_filter _ (good.trans (filter_subset _ _)) a
    have apart : Disjoint A G := by
      apply disjoint_left.mpr
      intro z m k
      have zy := (mem_filter.mp (sub m)).2
      exact (T.2 z y (by rintro rfl; exact T.1 _ zy)).mp zy (mem_filter.mp (good k)).2
    have no : y ∉ out R A x ∪ out R G x := by
      intro m
      rcases mem_union.mp m with h|h
      · exact T.1 y (mem_filter.mp (sub (mem_filter.mp h).1)).2
      exact T.1 y (mem_filter.mp (good (mem_filter.mp h).1)).2
    have c := (card_le_card incs).trans (top x xs)
    rw [card_insert_of_notMem no,card_union_of_disjoint
      (show Disjoint (out R A x) (out R G x) from apart.mono (filter_subset _ _) (filter_subset _ _))] at c
    have cover : G ⊆ out R G x ∪ inc R G x := by
      intro z hz
      have ne : x ≠ z := fun eq => disjoint_left.mp apart hx (eq.symm ▸ hz)
      by_cases arc : R x z
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,arc⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,(T.2 z x ne.symm).mpr arc⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    omega
  have h := sum_le_sum bound
  have bal : (∑ x ∈ A, (inc R G x).card) = ∑ x ∈ G, (out R A x).card := by
    simp only [out,inc,card_filter]
    exact sum_comm
  rw [sum_add_distrib,sum_add_distrib,bal,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  have t := Weighted.total R T A
  grind

theorem outer (T : Tour R) (S : Finset V) (y : V) (hy : y ∈ S)
    (top : ∀ x ∈ S, (out R S x).card ≤ (out R S y).card)
    (G : Finset V) (good : G ⊆ out R S y) (pos : G.Nonempty)
    (e : ℕ) (bad : (out R S y).card ≤ G.card+e)
    (b t : ℕ) (A : Finset V) (sub : A ⊆ inc R S y)
    (ok : Safe G.card e b t A.card) :
    ∃ C ⊆ G, C.card ≤ t ∧ ∃ L ⊆ A, L.card ≤ b ∧ ∀ z ∈ A, z ∉ L → ∃ r ∈ C, R r z := by
  induction t generalizing A with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,A,Subset.rfl,ok,fun z hz h => (h hz).elim⟩
  | succ t ih =>
    obtain ⟨r,hr,high⟩ := exists_max_image G (fun x => (out R A x).card) pos
    let M := A \ out R A r
    have count := cross R T S y hy top G A good sub e bad
    have ub := sum_le_card_nsmul G (fun x => (out R A x).card) _ high
    rw [smul_eq_mul] at ub
    have eq : M.card + (out R A r).card=A.card := by
      rw [show M=A \ out R A r from rfl,card_sdiff_of_subset (show out R A r ⊆ A from filter_subset _ _),
        Nat.sub_add_cancel (card_le_card (show out R A r ⊆ A from filter_subset _ _))]
    have step : Safe G.card e b t M.card := by
      rw [Safe] at ok
      apply ok _ (by omega)
      rw [show A.card-M.card=(out R A r).card by omega,Nat.mul_assoc 2 G.card]
      omega
    obtain ⟨C,hc,c,L,hl,l,hit⟩ := ih M (sdiff_subset.trans sub) step
    refine ⟨insert r C,insert_subset hr hc,by have := card_insert_le r C; omega,
      L,hl.trans sdiff_subset,l,?_⟩
    intro z hz free
    by_cases rz : R r z
    · exact ⟨r,mem_insert_self _ _,rz⟩
    obtain ⟨x,hx,k⟩ := hit z (mem_sdiff.mpr ⟨hz,fun m => rz (mem_filter.mp m).2⟩) free
    exact ⟨x,mem_insert_of_mem hx,k⟩

theorem inner (T : Tour R) (G : Finset V) (h : ℕ) :
    ∃ C ⊆ G, C.card ≤ h ∧ ∃ L ⊆ G, 2^h*L.card ≤ G.card ∧
      ∀ z ∈ G, z ∉ L → z ∉ C → ∃ r ∈ C, R r z := by
  induction h generalizing G with
  | zero => exact ⟨∅,empty_subset _,by simp,G,Subset.rfl,by simp,fun z hz m => (m hz).elim⟩
  | succ h ih =>
    rcases eq_empty_or_nonempty G with e|p
    · subst G
      exact ⟨∅,Subset.rfl,by simp,∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨r,hr,best⟩ := exists_max_image G (fun x => (out R G x).card) p
    have many : G.card ≤ 2*(out R G r).card+1 := by
      apply le_trans _ (Terminal.low R T G _)
      exact card_le_card fun x hx => mem_filter.mpr ⟨hx,best x hx⟩
    have sp := Degrees.split R T hr
    have sub : inc R G r ⊆ G := filter_subset _ _
    obtain ⟨C,hc,c,L,hl,l,hit⟩ := ih (inc R G r)
    refine ⟨insert r C,insert_subset hr (hc.trans sub),by have := card_insert_le r C; omega,
       L,hl.trans sub,?_,?_⟩
    · rw [pow_succ',Nat.mul_assoc]; omega
    intro z hz free no
    by_cases k : R r z
    · exact ⟨r,mem_insert_self _ _,k⟩
    have ne : z ≠ r := fun eq => no (mem_insert.mpr (Or.inl eq))
    obtain ⟨x,hx,u⟩ := hit z (mem_filter.mpr ⟨hz,(T.2 _ _ ne).mpr k⟩)
      free (fun a => no (mem_insert_of_mem a))
    exact ⟨x,mem_insert_of_mem hx,u⟩

#print axioms cross
#print axioms outer
#print axioms inner
end SumnerLowDegree.Sparse
