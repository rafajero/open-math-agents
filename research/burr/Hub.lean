import Reservoir
/- Remove the surjectivity assumption: branches with zero private leaves
are precisely the extra leaves attached to the hub. Assign active roles
first, each time selecting a funded position in the remaining pool. -/
namespace BurrP1.Batch.Reservoir
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open scoped Classical
variable {V : Type} [Fintype V] (D : Digraph V) (b : Bool) {h t k : ℕ}

noncomputable def slots (q : V) (p : Fin h ↪ V) (i : Fin h) :=
  (out D b (p i)).filter fun v => v ≠ q ∧ ∀ u, v ≠ p u

theorem enough (q : V) (p : Fin h ↪ V) (fund : Fund D b t p)
    (P : Finset (Fin h)) (ne : P.Nonempty) :
    ∃ i ∈ P, t ≤ (slots D b q p i).card + (h-P.card) := by
  classical
  obtain ⟨i,hi,gt⟩ := fund P ne
  refine ⟨i,hi,?_⟩
  let R := (univ \ P).image p
  have sub : out D b (p i) \ P.image p ⊆ insert q (slots D b q p i ∪ R) := by
    intro y hy
    obtain ⟨yo,avoid⟩ := mem_sdiff.mp hy
    by_cases eq : y=q
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert.mpr
    right
    apply mem_union.mpr
    by_cases occ : ∃ u, y = p u
    · obtain ⟨u,rfl⟩ := occ
      have miss : u ∉ P := fun hu => avoid (mem_image_of_mem p hu)
      exact .inr (mem_image.mpr ⟨u,mem_sdiff.mpr ⟨mem_univ _,miss⟩,rfl⟩)
    exact .inl (mem_filter.mpr ⟨yo,eq,not_exists.mp occ⟩)
  have rc : R.card ≤ h-P.card := by
    apply card_image_le.trans
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have := card_le_card sub
  have := card_insert_le q (slots D b q p i ∪ R)
  have := card_union_le (slots D b q p i) R
  omega

/-- Every nonempty request has one parent with at least that many
available positions. Earlier choices consumed at least one leaf each. -/
theorem orderRoles (a : Fin t → Fin h) (q : V) (p : Fin h ↪ V)
    (fund : Fund D b t p) (I P : Finset (Fin h)) (sz : I.card = P.card)
    (paid : ∀ J : Finset (Fin t), (∀ j ∈ J, a j ∈ I) → J.card + (h-P.card) ≤ t ∨ J = ∅) :
    ∃ f : Fin h → Fin h, Set.InjOn f ↑I ∧ Set.MapsTo f ↑I ↑P ∧
      ∀ J : Finset (Fin t), J.Nonempty → (∀ j ∈ J, a j ∈ I) →
        ∃ j ∈ J, J.card ≤ (slots D b q p (f (a j))).card := by
  classical
  by_cases act : ∃ j, a j ∈ I
  · obtain ⟨j,hj⟩ := act
    have ne : P.Nonempty := card_pos.mp (by rw [← sz]; exact card_pos.mpr ⟨_,hj⟩)
    obtain ⟨i,hi,cap⟩ := enough D b q p fund P ne
    have ci := card_erase_add_one hi
    have cj := card_erase_add_one hj
    have ph : P.card ≤ h := by simpa using card_le_univ P
    obtain ⟨g,inj,mp,res⟩ := orderRoles a q p fund (I.erase (a j)) (P.erase i) (by omega) (by
      intro J sub
      have miss : j ∉ J := fun e => (mem_erase.mp (sub _ e)).1 rfl
      have l := (paid (insert j J) (by
        intro z hz
        rcases mem_insert.mp hz with rfl|h
        · exact hj
        exact (mem_erase.mp (sub _ h)).2)).resolve_right (insert_nonempty _ _).ne_empty
      rw [card_insert_of_notMem miss] at l
      left; omega)
    let f (u : Fin h) := if u=a j then i else g u
    have old (u) (hu : u ∈ I) (n : u ≠ a j) : g u ∈ (P.erase i) :=
      mp (mem_erase.mpr ⟨n,hu⟩)
    refine ⟨f,?_,?_,?_⟩
    · intro u hu v hv eq
      change u ∈ I at hu
      change v ∈ I at hv
      unfold f at eq
      split at eq <;> rename_i m <;> split at eq <;> rename_i n
      · exact m.trans n.symm
      · exact ((mem_erase.mp (old v hv n)).1 eq.symm).elim
      · exact ((mem_erase.mp (old u hu m)).1 eq).elim
      · exact inj (mem_erase.mpr ⟨m,hu⟩) (mem_erase.mpr ⟨n,hv⟩) eq
    · intro u hu
      change f u ∈ P
      unfold f
      split
      · exact hi
      · rename_i n; exact (mem_erase.mp (old _ hu n)).2
    · intro J pos sub
      by_cases some : ∃ l ∈ J, a l = a j
      · obtain ⟨l,hl,eq⟩ := some
        refine ⟨l,hl,?_⟩
        simp only [f,eq,if_true]
        have := (paid J sub).resolve_right pos.ne_empty
        omega
      push Not at some
      obtain ⟨l,hl,lim⟩ := res J pos (fun z hz => mem_erase.mpr ⟨some _ hz,sub _ hz⟩)
      exact ⟨l,hl,by simpa only [f,if_neg (some _ hl)] using lim⟩
  · let e := equivOfCardEq sz
    let f (i : Fin h) := if hi : i ∈ I then (e ⟨i,hi⟩).val else i
    refine ⟨f,?_,?_,?_⟩
    · intro i hi j hj eq
      change i ∈ I at hi
      change j ∈ I at hj
      simp only [f,dif_pos hi,dif_pos hj] at eq
      exact congrArg Subtype.val (e.injective (Subtype.ext eq))
    · intro i hi
      change i ∈ I at hi
      change f i ∈ P
      simp only [f,dif_pos hi]
      exact (e ⟨i,hi⟩).property
    · rintro J ⟨j,hj⟩ sub
      exact (act ⟨j,sub j hj⟩).elim
termination_by I.card
decreasing_by exact card_erase_lt_of_mem hj

/-- Burr for every antidirected tree of radius at most two, encoded by
a hub, its h neighbours and an arbitrary map assigning the t remaining
vertices to those neighbours. Either global polarity is permitted. -/
theorem hubBound (T : Digraph (Fin k)) (hh : 0 < h) (a : Fin t → Fin h)
    (e : Fin k ≃ Shape h t)
    (shape : ∀ i j, arc T b i j → Link a (e i) (e j))
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have eq : k = 1 + (h+t) := by simpa [Shape] using Fintype.card_congr e
  obtain ⟨E,ori,sub,same⟩ := orientHost D
  have ch : ((2*(t+h) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rwa [same,show 2*(t+h)=2*k-2 by omega]
  have irr (x) : ¬arc E b x x := by intro r; cases b <;> exact ori _ _ r r
  obtain ⟨q,p,hit,fund⟩ := select E b hh irr ch
  obtain ⟨f,inj,_,good⟩ := orderRoles E b a q p fund univ univ rfl (by
    intro J _
    left; simpa using card_le_univ J)
  let r : Fin h ↪ V := ⟨p ∘ f,fun i j h => inj (mem_univ _) (mem_univ _) (p.injective h)⟩
  have pq (i) : r i ≠ q := by
    intro he
    have v : arc E b (r i) q := hit (f i)
    rw [he] at v
    exact irr _ v
  let L (j : Fin t) := slots E b q p (f (a j))
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨j,hj,cap⟩ := good J ne (fun _ _ => mem_univ _)
      exact cap.trans (card_le_card (show L j ⊆ J.biUnion L from
        fun _ m => mem_biUnion.mpr ⟨j,hj,m⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  obtain ⟨u,ui,ue⟩ := realize E b a q r pq (fun i => hit (f i)) g gi (by
    intro j
    obtain ⟨outj,nq,np⟩ := mem_filter.mp (gl j)
    exact ⟨nq,fun i => np (f i),(mem_filter.mp outj).2⟩)
  refine ⟨u ∘ e,ui.comp e.injective,?_⟩
  have pres (i j) (v : arc T b i j) := ue _ _ (shape i j v)
  intro i j v
  cases b
  · exact sub _ _ (pres j i v)
  · exact sub _ _ (pres i j v)

#print axioms enough
#print axioms orderRoles
#print axioms hubBound
end BurrP1.Batch.Reservoir
