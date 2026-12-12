import FanReservoir
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.GreedyPool
open Degrees FanReservoir
variable {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem half_vertex (tour : G.IsTournament) (S : Finset V) (pos : 0 < S.card) :
    ∃ x ∈ S, S.card ≤ 2 * (out G.Adj S x).card + 1 := by
  by_contra! h
  have hp : 0 < S.card / 2 := by
    obtain ⟨x,hx⟩ := card_pos.mp pos
    have := h x hx
    omega
  have bound := low_score_card_lt_on G.Adj tour S hp
  rw [filter_true_of_mem (fun x hx => show (out G.Adj S x).card < S.card / 2 by
    have := h x hx
    omega)] at bound
  omega

/-- The last chosen vertex of each nonempty P wins at least half
the later vertices, including the entire untouched suffix in the pool. -/
theorem exists_prefix (tour : G.IsTournament) (S : Finset V) (r : ℕ) (fit : r ≤ S.card) :
    ∃ U ⊆ S, U.card = r ∧ ∀ P ⊆ U, P.Nonempty →
      ∃ x ∈ P, ∃ Y : Finset V, S \ U ⊆ Y ∧ Y ⊆ S \ P ∧ Y.card ≤ 2 * (out G.Adj Y x).card := by
  induction r generalizing S with
  | zero =>
    refine ⟨∅,empty_subset _,rfl,?_⟩
    rintro P h ⟨x,hx⟩
    exact (notMem_empty x (h hx)).elim
  | succ r ih =>
    obtain ⟨a,ha,half⟩ := half_vertex tour S (by omega)
    obtain ⟨B,bs,bc,good⟩ := ih (S.erase a) (by rw [card_erase_of_mem ha]; omega)
    have na : a ∉ B := fun h => notMem_erase _ _ (bs h)
    refine ⟨insert a B,insert_subset ha (bs.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem na,bc],?_⟩
    intro P sub ne
    have ps : P.erase a ⊆ B := by
      intro y hy
      obtain ⟨n,m⟩ := mem_erase.mp hy
      exact (mem_insert.mp (sub m)).resolve_left n
    by_cases has : (P.erase a).Nonempty
    · obtain ⟨x,hx,Y,sy,yp,card⟩ := good _ ps has
      refine ⟨x,(mem_erase.mp hx).2,Y,?_,?_,card⟩
      · intro y hy
        simp only [mem_sdiff,mem_insert,not_or] at hy
        exact sy (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy.2.1,hy.1⟩,hy.2.2⟩)
      · intro y hy
        obtain ⟨h1,h2⟩ := mem_sdiff.mp (yp hy)
        obtain ⟨n,m⟩ := mem_erase.mp h1
        exact mem_sdiff.mpr ⟨m,fun p => h2 (mem_erase.mpr ⟨n,p⟩)⟩
    · have eq (x : V) (hx : x ∈ P) : x = a := by
        by_contra n
        exact has ⟨x,mem_erase.mpr ⟨n,hx⟩⟩
      obtain ⟨x,hx⟩ := ne
      refine ⟨a,eq x hx ▸ hx,S.erase a,?_,?_,?_⟩
      · intro y hy
        simp only [mem_sdiff,mem_insert,not_or] at hy
        exact mem_erase.mpr ⟨hy.2.1,hy.1⟩
      · intro y hy
        obtain ⟨n,m⟩ := mem_erase.mp hy
        exact mem_sdiff.mpr ⟨m,fun p => n (eq y p)⟩
      · have same : out G.Adj (S.erase a) a = out G.Adj S a := by
          ext y
          simp only [out,mem_filter,mem_erase]
          by_cases h : y = a
          · simp [h,tour.1 a]
          · simp [h]
        rw [same,card_erase_of_mem ha]
        omega

variable [Fintype V]
theorem reserve (tour : G.IsTournament) (r : ℕ) (fit : r ≤ Fintype.card V) :
    ∃ U : Finset V, U.card = r ∧ ∀ C ⊆ U, ∀ P ⊆ C, P.Nonempty →
      ∃ x ∈ P, Fintype.card V + P.card ≤
        r + C.card + 2 * (out G.Adj Cᶜ x).card := by
  obtain ⟨U,_,uc,good⟩ := exists_prefix tour univ r (by simpa)
  refine ⟨U,uc,?_⟩
  intro C cu P pc ne
  obtain ⟨x,hx,Y,sy,yp,cap⟩ := good _ (pc.trans cu) ne
  refine ⟨x,hx,?_⟩
  have low := card_le_card (show Uᶜ ⊆ Y \ C from by
    intro y hy
    exact mem_sdiff.mpr ⟨sy (mem_sdiff.mpr ⟨mem_univ _,mem_compl.mp hy⟩),
      fun h => mem_compl.mp hy (cu h)⟩)
  rw [card_compl,uc] at low
  have up := card_le_card (show Y ∩ C ⊆ C \ P from by
    intro y hy
    obtain ⟨u,v⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨v,(mem_sdiff.mp (yp u)).2⟩)
  rw [card_sdiff_of_subset pc] at up
  have wins := card_le_card (show out G.Adj Y x ⊆ out G.Adj Cᶜ x ∪ (Y ∩ C) from by
    intro y hy
    obtain ⟨u,v⟩ := mem_filter.mp hy
    by_cases h : y ∈ C
    · exact mem_union_right _ (mem_inter.mpr ⟨u,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr h,v⟩))
  have := card_union_le (out G.Adj Cᶜ x) (Y ∩ C)
  have := card_sdiff_add_card_inter Y C
  have := card_le_card pc
  omega
#print axioms half_vertex
#print axioms exists_prefix
#print axioms reserve
end SumnerLowDegree.GreedyPool
