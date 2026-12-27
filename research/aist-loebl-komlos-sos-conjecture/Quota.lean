import Init
/-!
# Mixed rows for a balanced planting
Rafael Jerônimo de Lima e Silva with Codex. Erdős 580.
Outer rows have distinct labels from the inner rows. The two predicates on
the degrees stand for the column quota and the number of available doors.
This module constructs row lists. It assumes no embedding theorem.
-/
namespace RowQuota
variable {α : Type}

theorem choose (A B : List α) (inA inB : α → Prop) (q d : Nat)
    (ha : ∀ x ∈ A, inA x) (hb : ∀ x ∈ B, inB x)
    (supply : q ≤ A.length + min d B.length) :
    ∃ X F : List α, (∀ x ∈ X, inA x) ∧ (∀ x ∈ F, inB x) ∧
      X.length + F.length = q ∧ F.length ≤ d ∧
      (∀ x ∈ X, x ∈ A) ∧ (∀ x ∈ F, x ∈ B) ∧
      X = A.take q ∧ F = B.take (q - A.length) := by
  refine ⟨A.take q, B.take (q - A.length), ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · exact fun x hx => ha x (List.mem_of_mem_take hx)
  · exact fun x hx => hb x (List.mem_of_mem_take hx)
  · rw [List.length_take, List.length_take]
    omega
  · rw [List.length_take]
    omega
  · exact fun _ hx => List.mem_of_mem_take hx
  · exact fun _ hx => List.mem_of_mem_take hx

theorem mixed (A B : List α) (allowed : α → Prop) (y back : α → Nat)
    (p b m t i j d : Nat)
    (ha : ∀ x ∈ A, allowed x ∧ p ≤ y x ∧ b + d ≤ back x)
    (hb : ∀ x ∈ B, allowed x ∧ p ≤ y x)
    (room : m + d ≤ t + 1)
    (supply : i + j ≤ A.length + min d B.length) :
    ∃ X F : List α, (∀ x ∈ X, allowed x ∧ p ≤ y x ∧ b + F.length ≤ back x) ∧
      (∀ x ∈ F, allowed x ∧ p ≤ y x) ∧
      X.length + F.length = i + j ∧ m + F.length ≤ t + 1 ∧
      X = A.take (i+j) ∧ F = B.take (i+j - A.length) := by
  obtain ⟨X,F,ax,bf,eq,le,_,_,ex,ef⟩ := choose A B _ _ (i+j) d ha hb supply
  refine ⟨X,F,?_,bf,eq,by omega,ex,ef⟩
  intro x hx
  obtain ⟨ok,deg,door⟩ := ax x hx
  exact ⟨ok,deg,by omega⟩

theorem from_average (scores : List Nat) (q : Nat)
    (win : (q-1) * scores.length < scores.sum) :
    ∃ a ∈ scores, q ≤ a := by
  induction scores with
  | nil => simp at win
  | cons x xs ih =>
    by_cases h : q ≤ x
    · exact ⟨x, List.mem_cons_self, h⟩
    rw [List.length_cons, List.sum_cons, Nat.mul_succ] at win
    obtain ⟨a,ha,ge⟩ := ih (by omega)
    exact ⟨a,List.mem_cons_of_mem _ ha,ge⟩

/-- The largest subset of the permitted vertices meeting the degree threshold. -/
def Core (degree : (α → Prop) → α → Nat) (allowed : α → Prop) (t : Nat) (x : α) : Prop :=
  ∃ S : α → Prop, S x ∧ ∀ y, S y → allowed y ∧ t ≤ degree S y

theorem stable (degree : (α → Prop) → α → Nat)
    (mono : ∀ S T : α → Prop, (∀ x, S x → T x) → ∀ x, degree S x ≤ degree T x)
    (allowed : α → Prop) (t : Nat) (x : α) (hx : Core degree allowed t x) :
    allowed x ∧ t ≤ degree (Core degree allowed t) x := by
  obtain ⟨S,sx,good⟩ := hx
  have inc : ∀ y, S y → Core degree allowed t y := fun _ h => ⟨S,h,good⟩
  exact ⟨(good x sx).1, Nat.le_trans (good x sx).2 (mono _ _ inc x)⟩

/-- Exclude the selected columns and exterior rows from the permitted set.
For two fixed lists of rows a single largest core suffices. -/
theorem pinned_iff (degree : (α → Prop) → α → Nat)
    (mono : ∀ S T : α → Prop, (∀ x, S x → T x) → ∀ x, degree S x ≤ degree T x)
    (allowed : α → Prop) (t cost : Nat) (X F : List α) :
    (∃ S : α → Prop, (∃ x, S x) ∧ (∀ y, S y → allowed y ∧ t ≤ degree S y) ∧
       (∀ x ∈ F, S x) ∧ (∀ x ∈ X, cost ≤ degree S x)) ↔
    (∃ x, Core degree allowed t x) ∧ (∀ x ∈ F, Core degree allowed t x) ∧
      (∀ x ∈ X, cost ≤ degree (Core degree allowed t) x) := by
  constructor
  · rintro ⟨S,⟨z,hz⟩,good,inside,doors⟩
    have inc : ∀ y, S y → Core degree allowed t y := fun _ h => ⟨S,h,good⟩
    exact ⟨⟨z,inc z hz⟩, fun x hx => inc x (inside x hx),
      fun x hx => Nat.le_trans (doors x hx) (mono _ _ inc x)⟩
  · rintro ⟨hne,inside,doors⟩
    exact ⟨_,hne,stable degree mono allowed t,inside,doors⟩

/-- Every admissible core survives each round of simultaneous deletion. -/
theorem peel (degree : (α → Prop) → α → Nat)
    (mono : ∀ S T : α → Prop, (∀ x, S x → T x) → ∀ x, degree S x ≤ degree T x)
    (allowed R : α → Prop) (t : Nat)
    (keep : ∀ x, Core degree allowed t x → R x) :
    ∀ x, Core degree allowed t x → R x ∧ t ≤ degree R x := by
  intro x hx
  exact ⟨keep x hx, Nat.le_trans (stable degree mono allowed t x hx).2 (mono _ _ keep x)⟩

end RowQuota
