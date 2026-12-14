import JumpSlots
namespace BurrP1.Twin.Spine.Jump
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] {a d r : ℕ}

def Room (r a d : ℕ) : Prop :=
  r ≤ 1 ∨ (2 ≤ a ∧ 2*(r/2) ≤ a+1) ∨ d+r/2 ≤ a

theorem small (P : ℕ → Prop) [DecidablePred P] (a d r : ℕ)
    (fit : d+r/2 ≤ a) (zero : 0 < a → P 0) :
    ∃ b ≤ a+2*d, (0 < a → P b) ∧
      (d ≤ ((range b).filter P).card ∨ ((Ico b (b+a)).filter P).card+r/2 ≤ a) := by
  let S := (Ico 0 (0+a)).filter P
  by_cases g : S.card+r/2 ≤ a
  · exact ⟨0,by omega,zero,.inr g⟩
  obtain ⟨b,hb,mx⟩ := S.exists_max_image id (card_pos.mp (by omega))
  have lt := (mem_Ico.mp (mem_filter.mp hb).1).2
  refine ⟨b,by omega,fun _ => (mem_filter.mp hb).2,.inl ?_⟩
  have sub : S.erase b ⊆ (range b).filter P := by
    intro j h
    obtain ⟨ne,m⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne (mx j m) ne),(mem_filter.mp m).2⟩
  have := card_le_card sub
  have := card_erase_add_one hb
  omega
#print axioms small

set_option maxHeartbeats 1500000 in
theorem choose (B : Finset V) (x : V) (q : ℕ → V)
    (fit : Room r a d)
    (start : 0 < a → A (q 0) x) (free : ∀ n < 2*a+2*d, q n ∉ B)
    (inj : ∀ i j, i < 2*a+2*d → j < 2*a+2*d → q i=q j → i=j)
    (supply : 2*(a+d) ≤ 2*(inc A univ x \ B).card+r) :
    ∃ b ≤ a+2*d, (0 < a → A (q b) x) ∧ d ≤ (inc A univ x \ (B ∪ (Ico b (b+a)).image q)).card := by
  let P := fun i => A (q i) x
  have win : ∃ b ≤ a+2*d, (0 < a → P b) ∧
      (d ≤ ((range b).filter P).card ∨ ((Ico b (b+a)).filter P).card+r/2 ≤ a) := by
    rcases fit with lo|⟨long,cost⟩|en
    · refine ⟨0,by omega,start,.inr ?_⟩
      have := card_filter_le (Ico 0 (0+a)) P
      rw [Nat.card_Ico] at this;omega
    · obtain ⟨b,hb,e,alt⟩ := window P a d long (start (by omega))
      exact ⟨b,hb,fun _ => e,by omega⟩
    exact small P a d r en start
  obtain ⟨b,cap,e,alt⟩ := win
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
  change 2*(a+d) ≤ 2*U.card+r at supply
  change (W.filter P).card+r/2 ≤ a at sm
  omega
#print axioms choose
end BurrP1.Twin.Spine.Jump
