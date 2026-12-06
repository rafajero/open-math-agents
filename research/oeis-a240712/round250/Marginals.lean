import Std
namespace A240712.Round250
abbrev Row := Nat → Bool
def deg (ns : List Nat) (a : Row) := ns.countP a
def both (ns : List Nat) (a b : Row) := ns.countP fun n => a n && b n

theorem overlap_le (ns : List Nat) (a b : Row) : both ns a b ≤ min (deg ns a) (deg ns b) := by
  unfold both deg
  induction ns with
  | nil => simp
  | cons n ns ih =>
    cases A : a n <;> cases B : b n <;> simp [A,B] <;> omega

theorem nested_eq (ns : List Nat) (a b : Row) (h : ∀ n∈ns, b n=true → a n=true) :
    both ns a b = deg ns b := by
  unfold both deg
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have t := ih (fun k hk => h k (by simp [hk]))
    have u := h n (by simp)
    cases A : a n <;> cases B : b n <;> simp_all

def pairs (f : Row → Row → Nat) : List Row → Nat
  | [] => 0
  | a::rs => (rs.map (f a)).sum + pairs f rs

private theorem map_le (xs : List Row) (f g : Row → Nat) (h : ∀ b∈xs, f b≤g b) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem collision_cap (ns : List Nat) (rs : List Row) :
    pairs (both ns) rs ≤ pairs (fun a b => min (deg ns a) (deg ns b)) rs := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons a rs ih => exact Nat.add_le_add (map_le _ _ _ (fun b _ => overlap_le ns a b)) ih

theorem sharp_chain (ns : List Nat) (rs : List Row)
    (chain : rs.Pairwise (fun a b => ∀ n∈ns, b n=true → a n=true)) :
    pairs (both ns) rs = pairs (fun a b => min (deg ns a) (deg ns b)) rs := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨one,rest⟩ := List.pairwise_cons.mp chain
    have same : ∀ b∈rs, both ns a b = min (deg ns a) (deg ns b) := by
      intro b hb
      have e := nested_eq ns a b (one b hb)
      have le := overlap_le ns a b
      omega
    simp only [pairs,ih rest]
    congr 1
    exact congrArg List.sum (List.map_congr_left same)

theorem enclosure (ns : List Nat) (must actual may : Row)
    (h : ∀ n∈ns, must n=true → actual n=true)
    (k : ∀ n∈ns, actual n=true → may n=true) :
    deg ns must ≤ deg ns actual ∧ deg ns actual ≤ deg ns may := by
  have e := nested_eq ns actual must h
  have f := nested_eq ns may actual k
  have x := overlap_le ns actual must
  have y := overlap_le ns may actual
  omega

theorem envelope_overlap (ns : List Nat) (a b A B : Row)
    (ha : ∀ n∈ns, a n=true → A n=true) (hb : ∀ n∈ns, b n=true → B n=true) :
    both ns a b ≤ both ns A B := by
  apply (enclosure ns (fun n => a n && b n) (fun n => A n && B n)
    (fun n => A n && B n) ?_ (by simp)).1
  intro n hn h
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
  simp [ha n hn x,hb n hn y]

#print axioms enclosure
#print axioms envelope_overlap
private def positions (width mask : Nat) :=
  (List.range width).filter fun j => mask.testBit j
private def summary (xs : List Nat) := (xs.length, xs.take 2, xs.reverse.take 2)

/-- Two ranks from each end and the cardinality recover a five-place row. -/
theorem five_slots : ∀ a b : Fin 32,
    summary (positions 5 a.val) = summary (positions 5 b.val) → a=b := by decide

/-- On six places the five-element rows missing slot two or three collide. -/
theorem six_slots : summary (positions 6 59) = summary (positions 6 55) ∧
    positions 6 59 ≠ positions 6 55 := by decide

#print axioms five_slots
#print axioms six_slots
#print axioms overlap_le
#print axioms nested_eq
#print axioms collision_cap
#print axioms sharp_chain
end A240712.Round250
