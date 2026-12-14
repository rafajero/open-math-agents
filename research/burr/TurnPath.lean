import SharedLimit
namespace BurrP1.Twin.Spine
open Finset
open scoped Classical
variable {c d : ℕ}

/-- Send the cut a to position zero, keeping cyclic order. -/
def turn (a i : Fin c) : Fin c :=
  ⟨if a.val ≤ i.val then i.val-a.val else c+i.val-a.val, by split <;> omega⟩

theorem turnInj (a : Fin c) : Function.Injective (turn a) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [turn] at e
  apply Fin.ext
  split_ifs at e <;> omega

theorem turnEdge (a i j : Fin c) (h : i.val+1=j.val) :
    (turn a i).val+1=(turn a j).val ∨
    ((turn a i).val+1=c ∧ (turn a j).val=0) := by
  simp only [turn];split_ifs <;> omega

/-- A cut chosen by maximizing index plus twice the remaining demand.
    Positions with repeated requests count with multiplicity. -/
theorem turnSpacing (u : Fin d → Fin c) (hc : 0 < c) (bulk : c ≤ 2*d+3) :
    ∃ a : Fin c, Spacing (turn a ∘ u) := by
  let T (i : Fin c) := univ.filter fun z => i.val ≤ (u z).val
  let score := fun i : Fin c => i.val+2*(T i).card
  obtain ⟨b,hb,top⟩ := univ.exists_max_image score ⟨⟨0,hc⟩,mem_univ _⟩
  let M := univ.filter fun j => score j = score b
  obtain ⟨a,ha,first⟩ := M.exists_min_image Fin.val ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
  have eq : score a = score b := (mem_filter.mp ha).2
  refine ⟨a,?_⟩
  intro z
  let i := u z
  let R := univ.filter fun w => (turn a i).val ≤ (turn a (u w)).val
  change 2*R.card+(turn a i).val ≤ 2*d+2
  have cmp : i.val+2*(T i).card ≤ a.val+2*(T a).card  :=
    (top i (mem_univ _)).trans_eq eq.symm
  have bound (w) (h : w ∈ R) : (turn a i).val ≤ (turn a (u w)).val := (mem_filter.mp h).2
  by_cases pos : a.val ≤ i.val
  · have sub : R ⊆ T i ∪ (univ \ T a) := by
      intro w hw
      by_cases b : a.val ≤ (u w).val
      · have t := bound w hw
        simp only [turn,if_pos pos,if_pos b] at t
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,fun h => b (mem_filter.mp h).2⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have sz := card_sdiff_add_card_eq_card (subset_univ (T a))
    rw [card_univ,Fintype.card_fin] at sz
    simp only [turn,if_pos pos]
    omega
  have neq : i.val+2*(T i).card ≠ a.val+2*(T a).card := by
    intro e
    have same : score i = score a := e
    exact pos (first i (mem_filter.mpr ⟨mem_univ _,same.trans eq⟩))
  have sub : R ⊆ T i \ T a := by
    intro w hw
    have t := bound w hw
    simp only [turn,if_neg pos] at t
    split at t
    · omega
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,fun h => by
      have := (mem_filter.mp h).2
      omega⟩
  have ta : T a ⊆ T i := by
    intro w hw
    have := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have := card_le_card sub
  have := card_sdiff_add_card_eq_card ta
  simp only [turn,if_neg pos]
  omega

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
include ori in
theorem closeTurn (u : Fin d → Fin c) (p : Fin c → V)
    (pi : Function.Injective p) (edge : ∀ i j, i.val+1=j.val → A (p j) (p i))
    (rank : ∀ i : Fin c, 2*(c+d) ≤ 2*(inc A univ (p i)).card+i.val+3)
    (wrap : ∀ i j : Fin c, i.val+1=c → j.val=0 → A (p j) (p i))
    (a : Fin c) (sp : Spacing (turn a ∘ u)) :
    ∃ g : Fin d → V, Function.Injective (Sum.elim (p ∘ turn a) g) ∧
      (∀ i j : Fin c, i.val+1=j.val → A (p (turn a j)) (p (turn a i))) ∧
      ∀ z, A (g z) (p (turn a (u z))) := by
  have test : JointTest (turn a ∘ u) :=
    (tails _).mp (fun z => .inl (by have := sp z;omega))
  let L := fun z => inc A univ (p (turn a (u z))) \ univ.image p
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card :=
    jointly A ori _ test p pi edge rank J
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have sep (i z) : (p ∘ turn a) i ≠ g z := fun v => (mem_sdiff.mp (gl z)).2
    (mem_image.mpr ⟨turn a i,mem_univ _,v⟩)
  refine ⟨g,Thirteen.joinInj (pi.comp (turnInj a)) gi sep,?_,
    fun z => (mem_filter.mp (mem_sdiff.mp (gl z)).1).2⟩
  intro i j h
  rcases turnEdge a i j h with e|⟨t,v⟩
  · exact edge _ _ e
  exact wrap _ _ t v
#print axioms turnInj
#print axioms turnEdge
#print axioms turnSpacing
#print axioms closeTurn
end BurrP1.Twin.Spine
