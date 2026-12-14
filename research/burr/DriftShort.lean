import RelayBlock
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] {a d r : ℕ}

-- The search for a new first vertex can stop at d+p positions.
-- Here p is an integer upper bound on the loss before the window.
set_option maxHeartbeats 1700000 in
theorem short (P : ℕ → Prop) [DecidablePred P] (a d p : ℕ)
    (_pos : 0<a) (fit : d+p ≤ a) (zero : P 0) :
    ∃ b ≤ d+p-1, P b ∧
      (d ≤ ((range b).filter P).card ∨ ((Ico b (b+a)).filter P).card+p ≤ a) := by
  let S := (Ico 0 (0+a)).filter P
  by_cases g : S.card+p ≤ a
  · exact ⟨0,by omega,zero,.inr g⟩
  let T := (range (d+p)).filter P
  have sub : S ⊆ T ∪ Ico (d+p) a := by
    intro i hi
    obtain ⟨x,y⟩ := mem_filter.mp hi
    have := mem_Ico.mp x
    by_cases l : i<d+p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr l,y⟩)
    exact mem_union_right _ (mem_Ico.mpr (by omega))
  have sz := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at sz
  obtain ⟨b,hb,mx⟩ := T.exists_max_image id (card_pos.mp (by omega))
  have lt := mem_range.mp (mem_filter.mp hb).1
  refine ⟨b,by omega,(mem_filter.mp hb).2,.inl ?_⟩
  have sub' : T.erase b ⊆ (range b).filter P := by
    intro j h
    obtain ⟨ne,m⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne (mx j m) ne),(mem_filter.mp m).2⟩
  have := card_le_card sub'
  have := card_erase_add_one hb
  omega
#print axioms short

set_option maxHeartbeats 1500000 in
theorem choose (B : Finset V) (x : V) (q : ℕ → V)
    (pos : 0<a) (fit : d+r ≤ a)
    (start : A (q 0) x) (free : ∀ n < a+(d+r-1), q n ∉ B)
    (inj : ∀ i j, i < a+(d+r-1) → j < a+(d+r-1) → q i=q j → i=j)
    (supply : a+d ≤ (inc A univ x \ B).card+r) :
    ∃ b ≤ d+r-1, A (q b) x ∧ d ≤ (inc A univ x \ (B ∪ (Ico b (b+a)).image q)).card := by
  let P := fun i => A (q i) x
  obtain ⟨b,cap,e,alt⟩ := short P a d r pos fit start
  refine ⟨b,cap,e,?_⟩
  let U := inc A univ x \ B
  let W := Ico b (b+a)
  let M := W.image q
  rw [show inc A univ x \ (B ∪ (Ico b (b+a)).image q) = U \ M by ext; simp [U,M,W];tauto]
  change d ≤ (U \ M).card
  rcases alt with le|sm
  · let T := (range b).filter P
    have sub : T.image q ⊆ U \ M := by
      intro z h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨u,g⟩ := mem_filter.mp hi
      have := mem_range.mp u
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,g⟩,free _ (by omega)⟩,?_⟩
      intro a'
      obtain ⟨j,hj,s⟩ := mem_image.mp a'
      have := mem_Ico.mp hj
      have := inj j i (by omega) (by omega) s
      omega
    have H := card_le_card sub
    have fi : Set.InjOn q T := by
      intro i hi j hj eq
      have := mem_range.mp (mem_filter.mp hi).1
      have := mem_range.mp (mem_filter.mp hj).1
      exact inj i j (by omega) (by omega) eq
    rw [card_image_of_injOn fi] at H
    exact le.trans H
  have sub : U ∩ M ⊆ (W.filter P).image q := by
    intro z h
    obtain ⟨g,k⟩ := mem_inter.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp k
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(mem_filter.mp (mem_sdiff.mp g).1).2⟩,rfl⟩
  have := (card_le_card sub).trans card_image_le
  have := card_sdiff_add_card_inter U M
  change a+d ≤ U.card+r at supply
  change (W.filter P).card+r ≤ a at sm
  omega
#print axioms choose
end BurrP1.Twin.Spine.Drift
