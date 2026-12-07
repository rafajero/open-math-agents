import Pivots

namespace Sumner.Seven.Repair
variable {V : Type}

/-- For a deficient set of five leaves at most four external vertices are
available. The three parents of one sign must form a cyclic module of the
whole host. R is the direction opposite to the leaf edges at those parents. -/
theorem hallTriangle (R : V → V → Bool)
    (opp : ∀ x y, x≠y → R x y = !(R y x))
    (used free union : List V) (nf : free.Nodup)
    (partition : ∀ x, x∈used ∨ x∈free) (small : union.length≤4)
    (a b c : V) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (inside : ∀ x, (x=a ∨ x=b ∨ x=c) → x∈used)
    (lower : ∀ x, (x=a ∨ x=b ∨ x=c) →
      3+used.countP (R x) ≤ free.countP (fun y => R y x))
    (choices : ∀ x, (x=a ∨ x=b ∨ x=c) →
      free.filter (fun y => R y x) ⊆ union) :
    Bad (fun x y => R x y=true) a b c := by
  classical
  let mark (x : V) := x=a ∨ x=b ∨ x=c
  let C (x : V) := free.filter (fun y => R y x)
  have size (x) (hx : mark x) : (C x).length ≤ union.length :=
    (List.filter_sublist.nodup nf).length_le_of_subset (choices x hx)
  have bounds (x) (hx : mark x) : used.countP (R x)≤1 := by
    have h := lower x hx
    rw [List.countP_eq_length_filter (p:=fun y => R y x)] at h
    have := size x hx
    change _ ≤ (C x).length at h
    omega
  let T := {w : V // w∈used}
  let A : T := ⟨a,inside _ (Or.inl rfl)⟩
  let B : T := ⟨b,inside _ (Or.inr (Or.inl rfl))⟩
  let D : T := ⟨c,inside _ (Or.inr (Or.inr rfl))⟩
  have ne₁ : A≠B := fun h => ab (congrArg Subtype.val h)
  have ne₂ : A≠D := fun h => ac (congrArg Subtype.val h)
  have ne₃ : B≠D := fun h => bc (congrArg Subtype.val h)
  have tour (x y : T) (h : x≠y) : R x.val y.val=true ∨ R y.val x.val=true := by
    rw [opp _ _ (fun e => h (Subtype.ext e))]; cases R y.val x.val <;> decide
  have hmark (x : T) (h : x=A ∨ x=B ∨ x=D) : mark x.val := by
    rcases h with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have unique (x : T) (h : x=A ∨ x=B ∨ x=D) (y z : T) (ey : R x.val y.val=true)
      (ez : R x.val z.val=true) : y=z := by
    apply Classical.byContradiction; intro neq
    have nd : [y.val,z.val].Nodup := by simp [show y.val≠z.val from fun e => neq (Subtype.ext e)]
    have sub : [y.val,z.val] ⊆ used.filter (R x.val) := by
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl
      · exact List.mem_filter.mpr ⟨y.property,ey⟩
      · exact List.mem_filter.mpr ⟨z.property,ez⟩
    have le := nd.length_le_of_subset sub
    have cap := bounds x.val (hmark x h)
    rw [List.countP_eq_length_filter] at cap
    change 2≤_ at le; omega
  obtain ⟨cyc,closed⟩ := tightTriple (fun x y : T => R x.val y.val=true) A B D ne₁ ne₂ ne₃ tour unique
  have active (x : T) (h : x=A ∨ x=B ∨ x=D) : ∃ y : T, R x.val y.val=true := by
    rcases h with rfl|rfl|rfl <;> rcases cyc with ⟨e,f,g⟩|⟨e,f,g⟩ <;>
      first | exact ⟨_,e⟩ | exact ⟨_,f⟩ | exact ⟨_,g⟩
  have equal (x : T) (h : x=A ∨ x=B ∨ x=D) (z : V) (hz : z∈free) :
      R z x.val=true ↔ z∈union := by
    constructor
    · intro e; exact choices _ (hmark x h) (List.mem_filter.mpr ⟨hz,e⟩)
    intro huz
    apply Classical.byContradiction; intro lack
    have missing : z ∉ C x.val := fun h => lack (List.mem_filter.mp h).2
    have nd := List.nodup_cons.mpr ⟨missing,List.filter_sublist.nodup nf⟩
    have sub : z::C x.val ⊆ union := by
      intro w hw; rcases List.mem_cons.mp hw with rfl|hh
      · exact huz
      · exact choices _ (hmark x h) hh
    have lt := nd.length_le_of_subset sub
    obtain ⟨y,ey⟩ := active x h
    have pos := List.length_pos_iff_exists_mem.mpr ⟨y.val,List.mem_filter.mpr ⟨y.property,ey⟩⟩
    have lb := lower _ (hmark x h)
    simp only [List.countP_eq_length_filter] at lb
    change 0 < (used.filter (R x.val)).length at pos
    change 3+_ ≤ (C x.val).length at lb
    rw [List.length_cons] at lt; omega
  refine ⟨ab,ac,bc,cyc,?_⟩
  intro z za zb zc
  rcases partition z with hz|hz
  · have ext (x : T) (h : x=A ∨ x=B ∨ x=D) : R z x.val=true := by
      have ne : z≠x.val := by rcases h with rfl|rfl|rfl <;> assumption
      rw [opp _ _ ne]
      cases e : R x.val z
      · rfl
      · rcases closed x h ⟨z,hz⟩ e with f|f|f
        · exact False.elim (za (congrArg Subtype.val f))
        · exact False.elim (zb (congrArg Subtype.val f))
        · exact False.elim (zc (congrArg Subtype.val f))
    have ea := ext A (Or.inl rfl)
    have eb := ext B (Or.inr (Or.inl rfl))
    have ec := ext D (Or.inr (Or.inr rfl))
    exact ⟨⟨fun _ => eb,fun _ => ea⟩,⟨fun _ => ec,fun _ => ea⟩⟩
  · have ea := equal A (Or.inl rfl) z hz
    have eb := equal B (Or.inr (Or.inl rfl)) z hz
    have ec := equal D (Or.inr (Or.inr rfl)) z hz
    exact ⟨ea.trans eb.symm,ea.trans ec.symm⟩
#print axioms hallTriangle
end Sumner.Seven.Repair
