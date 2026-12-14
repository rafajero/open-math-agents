import ArmSlide
namespace BurrP1.Twin.Spine.Arm
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {a c n d h m s L : ℕ}

-- Reserve the leaves first. Any predecessor of the upper endpoint outside
-- both the reservation and the old tree adds one more edge to the path.
set_option maxHeartbeats 1700000 in
theorem extend (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (R K : Fin n) (same : R.val=r.val)
    (len : c=n+1) (last : K.val+1=n) (long : n=R.val+1+L)
    (g : Fin n → V) (w : V) (gi : Function.Injective g) (sep : ∀ j, g j ≠ w)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i)) (branch : A (g R) w)
    (size : L+d ≤ (inc A univ (g R) \ core R g w).card)
    (extra : d+1 ≤ (inc A univ (g K) \ insert w (univ.image g)).card) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ j, p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      d ≤ (inc A univ (p r) \ insert w (univ.image p)).card := by
  let B := insert w (univ.image g)
  let D := univ.filter fun i : Fin n => R.val < i.val
  let U := inc A univ (g R) \ B
  let T := inc A univ (g K) \ B
  have sub : inc A univ (g R) \ core R g w ⊆ U ∪ D.image g := by
    intro v hv
    obtain ⟨mem,out⟩ := mem_sdiff.mp hv
    by_cases b : v ∈ B
    · rcases mem_insert.mp b with e|e
      · subst v;exact False.elim (out (mem_insert_self _ _))
      obtain ⟨j,hj,rfl⟩ := mem_image.mp e
      have l : R.val < j.val := by
        by_contra! no
        exact out (mem_insert_of_mem (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,no⟩,rfl⟩))
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,l⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem,b⟩)
  have dc : D.image Fin.val ⊆ Ico (R.val+1) n := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact mem_Ico.mpr ⟨(mem_filter.mp hj).2,j.isLt⟩
  have ct := card_le_card dc
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at ct
  have cd : (D.image g).card ≤ D.card := card_image_le
  have sum := size.trans ((card_le_card sub).trans (card_union_le _ _))
  obtain ⟨F,st,sz⟩ := exists_subset_card_eq (show d ≤ U.card by omega)
  change d+1 ≤ T.card at extra
  obtain ⟨z,hz,out⟩ : ∃ z ∈ T, z ∉ F := by
    by_contra! no
    have := card_le_card (show T ⊆ F from fun _ a => no _ a)
    omega
  obtain ⟨edge,dis⟩ := mem_sdiff.mp hz
  have ne (j) : g j ≠ z := fun h' => dis (mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,h'⟩))
  let p := fun j : Fin c => if h : j.val < n then g ⟨j.val,h⟩ else z
  have eq : p r=g R := by
    dsimp [p];rw [dif_pos (by omega)];exact congrArg g (Fin.ext same.symm)
  refine ⟨p,w,?_,?_,?_,by rw [eq];exact branch,?_⟩
  · intro i j e
    unfold p at e
    split_ifs at e with l b b
    · exact Fin.ext (congrArg (@Fin.val n) (gi e))
    · exact False.elim (ne _ e)
    · exact False.elim (ne _ e.symm)
    exact Fin.ext (by omega)
  · intro i
    unfold p;split
    · exact sep _
    exact fun e => dis (mem_insert.mpr (.inl e))
  · intro i j v
    have l : i.val < n := by omega
    unfold p;rw [dif_pos l];split
    · exact path _ _ v
    rw [show (⟨i.val,l⟩ : Fin n)=K by apply Fin.ext;dsimp;omega]
    exact (mem_filter.mp edge).2
  rw [eq,← sz]
  apply card_le_card
  intro v hv
  obtain ⟨a,b⟩ := mem_sdiff.mp (st hv)
  refine mem_sdiff.mpr ⟨a,?_⟩
  intro bad
  rcases mem_insert.mp bad with e|e
  · exact b (mem_insert.mpr (.inl e))
  obtain ⟨j,_,rfl⟩ := mem_image.mp e
  unfold p at hv b
  split at hv
  next l =>
    rw [dif_pos l] at b
    exact b (mem_insert_of_mem (mem_image_of_mem g (mem_univ _)))
  exact out hv
#print axioms extend
end BurrP1.Twin.Spine.Arm
