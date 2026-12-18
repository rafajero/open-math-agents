import Mathlib

/-!
# Cyclic transfers in path decompositions
Erdős 743 BF05, Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The transfer lemma is conditional on the absence of a repeated site in each
receiving path. Link and Used are the definitions from BF04.
-/
namespace E743.Exchange
variable {V : Type}

/-- The unordered edge between two vertices, as a symmetric relation. -/
def Link (a b x y : V) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def Used : List V → V → V → Prop
 | [] => fun _ _ => False
 | [_] => fun _ _ => False
 | a::b::l => fun x y => Link a b x y ∨ Used (b::l) x y

variable {I : Type}

/-- Pair i has short path a i :: P i and donor c i :: d i :: Q i.
The donor feeds the receiver at σ i. Every moved edge is accounted for. -/
theorem transfer (σ : Equiv.Perm I) (a c d : I → V) (P Q : I → List V)
    (tip : ∀ i, c i = a (σ i))
    (hp : ∀ i, (a i :: P i).Nodup)
    (hq : ∀ i, (c i :: d i :: Q i).Nodup)
    (sizes : ∀ i, (P i).length = (Q i).length)
    (ok : ∀ i, d i ∉ a (σ i) :: P (σ i)) :
    (∀ i, (d (σ.symm i) :: a i :: P i).Nodup ∧ (d i :: Q i).Nodup ∧
       (d (σ.symm i) :: a i :: P i).length = (c i :: d i :: Q i).length ∧
       (d i :: Q i).length = (a i :: P i).length) ∧
    ∀ x y, (∃ i, Used (a i :: P i) x y ∨ Used (c i :: d i :: Q i) x y) ↔
      ∃ i, Used (d (σ.symm i) :: a i :: P i) x y ∨ Used (d i :: Q i) x y := by
  constructor
  · intro i
    have h := ok (σ.symm i)
    rw [σ.apply_symm_apply] at h
    exact ⟨List.nodup_cons.mpr ⟨h,hp i⟩,(List.nodup_cons.mp (hq i)).2,
      by simp [sizes],by simp [sizes]⟩
  intro x y
  have link (i : I) : Link (c i) (d i) x y ↔ Link (d i) (a (σ i)) x y := by
    rw [tip]; exact or_comm
  simp only [Used]
  constructor
  · rintro ⟨i,h|h|h⟩
    · exact ⟨i,.inl (.inr h)⟩
    · exact ⟨σ i,.inl (.inl (by simpa using (link i).mp h))⟩
    · exact ⟨i,.inr h⟩
  · rintro ⟨i,(h|h)|h⟩
    · exact ⟨σ.symm i,.inr (.inl ((link _).mpr (by simpa using h)))⟩
    · exact ⟨i,.inl h⟩
    · exact ⟨i,.inr (.inr h)⟩

open Finset
theorem selectPartner (J : Finset I) (left right : I → Prop)
    (m n : ℕ) [DecidablePred left] [DecidablePred right]
    (l : (J.filter left).card ≤ m) (r : (J.filter right).card ≤ n)
    (room : m+n < J.card) : ∃ j ∈ J, ¬ left j ∧ ¬ right j := by
  classical
  by_contra! h
  have sub : J ⊆ J.filter left ∪ J.filter right := by
    intro j hj
    by_cases v : left j
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,v⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,h j hj v⟩)
  exact (not_lt_of_ge ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add l r)))) room

theorem collision (J : Finset I) (bad : I → Prop) [DecidablePred bad]
    (sites : Finset V) (charge : I → V)
    (hit : ∀ i ∈ J, bad i → charge i ∈ sites)
    (unique : ∀ i ∈ J, ∀ j ∈ J, bad i → bad j → charge i = charge j → i = j) :
    (J.filter bad).card ≤ sites.card := by
  apply card_le_card_of_injOn charge
  · intro i hi
    obtain ⟨m,t⟩ := mem_filter.mp hi
    exact hit i m t
  · intro i hi j hj
    obtain ⟨m,t⟩ := mem_filter.mp hi
    obtain ⟨n,u⟩ := mem_filter.mp hj
    exact unique i m j n t u

theorem scale (i j L K : ℕ) (ij : i < j) (js : j < 2*L)
    (size : 100 ≤ L) (gap : 1000*L ≤ K) : i+j+4 < K/100 := by omega

theorem reserve (N s clean i used : ℕ) (big : 150 ≤ N) (few : s ≤ 11)
    (many : N ≤ clean + 10 + 3*s) (early : i + clean ≤ N + used)
    (u : used ≤ 6) : 2*i+1 < clean-used-1 ∧ 7 ≤ clean-8 := by omega

theorem eleven (loops pairs triples acyclic : ℕ)
    (all : 11 ≤ loops + pairs + triples + acyclic)
    (l : loops ≤ 3) (p : pairs ≤ 3) (t : triples ≤ 4) :
    1 ≤ acyclic := by omega

/-- Count occupied ranks in a segment. h bounds the final rank. -/
theorem segment (w r : ℕ → ℕ) (n : ℕ) (first : w 0 ≤ r 0)
    (up : ∀ k < n, r k + w (k+1) ≤ r (k+1)) (h : r n ≤ 3) :
    (∑ k ∈ range (n+1), w k) ≤ 3 := by
  suffices aux : (∑ k ∈ range (n+1), w k) ≤ r n from aux.trans h
  clear h
  induction n with
  | zero => simpa using first
  | succ n ih =>
    rw [sum_range_succ]
    exact (Nat.add_le_add_right (ih (fun k hk => up k (by omega))) _).trans
      (up n (by omega))

theorem holes (L empty extra rare runs : ℕ)
    (mass : L+1+extra ≤ empty + 3*runs)
    (split : runs ≤ empty + rare + 1)
    (loss : 100*rare ≤ 9*L) : 73*L+100*extra ≤ 400*empty+200 := by omega


/-- A third path can store the incoming spoke of one of two consecutive
paths and pass its own terminal edge to the other. -/
theorem buffer {a x v : V} {P Q R : List V}
    (p : (x::a::P).Nodup) (q : (a::Q).Nodup) (r : (a::v::R).Nodup)
    (vx : v ∉ a::P) (xq : x ∉ a::Q) (size : Q.length = R.length) :
    (v::a::P).Nodup ∧ (x::a::Q).Nodup ∧ (v::R).Nodup ∧
    (v::a::P).length = (x::a::P).length ∧
    (x::a::Q).length = (a::v::R).length ∧ (v::R).length = (a::Q).length ∧
    ∀ u w, (Used (x::a::P) u w ∨ Used (a::Q) u w ∨ Used (a::v::R) u w) ↔
      (Used (v::a::P) u w ∨ Used (x::a::Q) u w ∨ Used (v::R) u w) := by
  refine ⟨List.nodup_cons.mpr ⟨vx,(List.nodup_cons.mp p).2⟩,
    List.nodup_cons.mpr ⟨xq,q⟩,(List.nodup_cons.mp r).2,rfl,by simp [size],
    by simp [size],?_⟩
  intro u w
  have f : Link a v u w ↔ Link v a u w := or_comm
  simp only [Used,f]
  tauto

end E743.Exchange
