import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.Hall.Finite

/- Rafael Jerônimo de Lima e Silva with Codex. Segment transfer in simple paths.
   A path rooted at x is represented by two outward arms. -/
namespace Segment
variable {V : Type}

def edges (x : V) : List V → List (Sym2 V)
  | [] => []
  | y :: l => s(x,y) :: edges y l

def weave : List (V × V) → List V
  | [] => []
  | (v,y) :: l => v :: y :: weave l

theorem expand (x : V) (p : List (V × V)) (t : List V) :
    edges x (weave p ++ t) = edges x (weave p) ++
      (edges x (p.map Prod.snd ++ t)).drop p.length ∧
    edges x (p.map Prod.snd ++ t) = edges x (p.map Prod.snd) ++
      (edges x (p.map Prod.snd ++ t)).drop p.length := by
  induction p generalizing x with
  | nil => simp [weave, edges]
  | cons a p ih =>
    obtain ⟨v,y⟩ := a
    simpa [weave, edges] using ih y

theorem simple (x : V) (a t : List V) (p : List (V × V))
    (h : (x :: (a ++ p.map Prod.snd ++ t ++ p.map Prod.fst)).Nodup) :
    (x :: (a ++ weave p ++ t)).Nodup ∧
    (a ++ weave p ++ t).length = (a ++ p.map Prod.snd ++ t).length + p.length := by
  have hp : (weave p).Perm (p.map Prod.snd ++ p.map Prod.fst) := by
    clear h
    induction p with
    | nil => simp [weave]
    | cons z p ih =>
      obtain ⟨v,y⟩ := z
      simp only [weave, List.map_cons, List.cons_append]
      exact ((ih.cons y).cons v).trans (List.perm_middle (a := v)
        (l₁ := y :: p.map Prod.snd) (l₂ := p.map Prod.fst)).symm
  constructor
  · apply (List.Perm.nodup_iff ((hp.append_left a).append_right t |>.cons x)).mpr
    simp only [List.append_assoc] at h ⊢
    exact ((List.perm_append_comm.append_left (p.map Prod.snd)).append_left a
      |>.cons x).nodup_iff.mp h
  · have := hp.length_eq
    simp only [List.length_append, List.length_map] at this ⊢
    omega

/-- The two lists of physical edges after the move are a permutation
of all ordinary edges and the inserted rays, even for adjacent cuts. -/
theorem transfer (x : V) (a b t : List V) (p : List (V × V))
    (ha : (x :: (a ++ p.map Prod.snd ++ t ++ p.map Prod.fst)).Nodup)
    (hb : (x :: (b ++ p.map Prod.snd)).Nodup) :
    (x :: (a ++ weave p ++ t)).Nodup ∧
    (x :: (b ++ p.map Prod.snd)).Nodup ∧
    (a ++ weave p ++ t).length = (a ++ p.map Prod.snd ++ t).length + p.length ∧
    (b ++ p.map Prod.snd).length = b.length + p.length ∧
    (edges x a ++ edges x (weave p ++ t) ++ (edges x b ++ edges x (p.map Prod.snd))).Perm
      (edges x a ++ edges x (p.map Prod.snd ++ t) ++ edges x b ++ edges x (weave p)) := by
  obtain ⟨h,l⟩ := simple x a t p ha
  refine ⟨h,hb,l,by simp,?_⟩
  obtain ⟨u,v⟩ := expand x p t
  rw [v, u]
  simp only [List.append_assoc]
  apply List.Perm.append_left
  generalize edges x (weave p) = w
  generalize edges x (p.map Prod.snd) = s
  generalize (edges x (p.map Prod.snd ++ t)).drop p.length = d
  generalize edges x b = e
  have h₁ := (List.perm_append_comm (l₁ := w) (l₂ := d ++ e ++ s))
  have h₂ := (List.perm_append_comm (l₁ := d ++ e) (l₂ := s)).append_right w
  simp only [List.append_assoc] at h₁ h₂
  exact h₁.trans h₂

theorem batch {I : Type} (before after : I → List (Sym2 V))
    (move : ∀ i, (after i).Perm (before i)) (rows : List I)
    (fresh : (rows.flatMap before).Nodup) :
    (rows.flatMap after).Nodup ∧ (rows.flatMap after).Perm (rows.flatMap before) := by
  have hp : (rows.flatMap after).Perm (rows.flatMap before) := by
    clear fresh
    induction rows with
    | nil => exact .nil
    | cons i l ih => exact (move i).append ih
  exact ⟨hp.nodup_iff.mpr fresh,hp⟩

open Finset
open scoped Classical

variable {I C : Type} [Fintype I]

def Good (A : I → C → Prop) (R : I → I → Prop) (f : I → C) (i : I) : Prop :=
  A i (f i) ∧ ∀ j, R i j → f i ≠ f j

/-- Exact quotas via ticket transpositions. R means positions that
share a donor or an ordinary end. -/
theorem quotas (A : I → C → Prop) (R : I → I → Prop)
    (sym : ∀ i j, R i j → R j i) (irr : ∀ i, ¬R i i) (ticket : I → C)
    (room : ∀ (p : Equiv.Perm I) (i : I), ∃ j, ticket (p i) ≠ ticket (p j) ∧
      A i (ticket (p j)) ∧ A j (ticket (p i)) ∧
      (∀ k, R i k → ticket (p j) ≠ ticket (p k)) ∧
      (∀ k, R j k → ticket (p i) ≠ ticket (p k))) :
    ∃ p : Equiv.Perm I, ∀ i, Good A R (ticket ∘ p) i := by
  suffices h : ∀ s : Finset I, ∃ p : Equiv.Perm I, ∀ i ∈ s, Good A R (ticket ∘ p) i by
    obtain ⟨p,hp⟩ := h univ
    exact ⟨p,fun i => hp i (mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl I, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨j,d,a,b,u,v⟩ := room p i
    let q := (Equiv.swap i j).trans p
    have qi : (ticket ∘ q) i = ticket (p j) := by simp [q]
    have qj : (ticket ∘ q) j = ticket (p i) := by simp [q]
    have rest : ∀ k, k ≠ i → k ≠ j → (ticket ∘ q) k = ticket (p k) := by
      intro k e f
      simp [q,Equiv.swap_apply_of_ne_of_ne e f]
    have gi : Good A R (ticket ∘ q) i := by
      refine ⟨qi.symm ▸ a,?_⟩
      intro k r
      rw [qi]
      by_cases h : k = j
      · rw [h,qj]
        exact d.symm
      rw [rest k (fun e => irr i (e ▸ r)) h]
      exact u k r
    have gj : Good A R (ticket ∘ q) j := by
      refine ⟨qj.symm ▸ b,?_⟩
      intro k r
      rw [qj]
      by_cases h : k = i
      · rw [h,qi]
        exact d
      rw [rest k h (fun e => irr j (e ▸ r))]
      exact v k r
    refine ⟨q,?_⟩
    intro k hk
    by_cases e : k = i
    · exact e.symm ▸ gi
    by_cases f : k = j
    · exact f.symm ▸ gj
    have old := hp k ((mem_insert.mp hk).resolve_left e)
    refine ⟨by rw [rest k e f]; exact old.1,?_⟩
    intro l r
    by_cases m : l = i
    · subst l
      exact (gi.2 k (sym k i r)).symm
    by_cases n : l = j
    · subst l
      exact (gj.2 k (sym k j r)).symm
    rw [rest k e f, rest l m n]
    exact old.2 l r

omit [Fintype I] in
private theorem unionBound (s : Finset I) (t : I → Finset I) (a b : ℕ)
    (h : s.card ≤ a) (ht : ∀ i, (t i).card ≤ b) :
    (s.biUnion t).card ≤ a * b := by
  calc
    _ ≤ ∑ i ∈ s, (t i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ s, b := sum_le_sum fun i _ => ht i
    _ = s.card * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right b h

theorem bounded (A : I → C → Prop) (R : I → I → Prop)
    (sym : ∀ i j, R i j → R j i) (irr : ∀ i, ¬R i i) (ticket : I → C)
    (d b f g : ℕ)
    (degree : ∀ i, (univ.filter (R i)).card ≤ d)
    (cap : ∀ c, (univ.filter fun j => ticket j = c).card ≤ b)
    (bad : ∀ i, (univ.filter fun j => ¬ A i (ticket j)).card ≤ f)
    (miss : ∀ c, (univ.filter fun j => ¬ A j c).card ≤ g)
    (slack : b + f + g + d*b + b*d < Fintype.card I) :
    ∃ p : Equiv.Perm I, ∀ i, Good A R (ticket ∘ p) i := by
  apply quotas A R sym irr ticket
  intro p i
  let N := fun j => univ.filter (R j)
  let T := fun k => (univ.filter fun j => ticket j = ticket (p k)).image p.symm
  let F := (univ.filter fun j => ¬ A i (ticket j)).image p.symm
  let G := univ.filter fun j => ¬ A j (ticket (p i))
  have ht : ∀ k, (T k).card ≤ b := fun k => card_image_le.trans (cap _)
  have hf : F.card ≤ f := card_image_le.trans (bad i)
  have hg : G.card ≤ g := miss _
  have h₁ := unionBound (N i) T d b (degree i) ht
  have h₂ := unionBound (T i) N b d (ht i) degree
  let U := T i ∪ F ∪ G ∪ (N i).biUnion T ∪ (T i).biUnion N
  have hu : U.card < (univ : Finset I).card := by
    rw [card_univ]
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add (ht i) hf)) hg)) h₁)) h₂)) slack
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hu
  have mem : ∀ k l, ticket (p l) = ticket (p k) → l ∈ T k :=
    fun k l h => mem_image.mpr ⟨p l,mem_filter.mpr ⟨mem_univ _,h⟩,p.symm_apply_apply _⟩
  simp only [U, mem_union, not_or] at hj
  refine ⟨j,fun e => hj.1.1.1.1 (mem i j e.symm),?_,?_,?_,?_⟩
  · by_contra h
    exact hj.1.1.1.2 (mem_image.mpr ⟨p j,mem_filter.mpr ⟨mem_univ _,h⟩,p.symm_apply_apply _⟩)
  · by_contra h
    exact hj.1.1.2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  · intro k r e
    exact hj.1.2 (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,r⟩,mem k j e⟩)
  · intro k r e
    exact hj.2 (mem_biUnion.mpr ⟨k,mem i k e.symm,mem_filter.mpr ⟨mem_univ _,sym j k r⟩⟩)

end Segment
