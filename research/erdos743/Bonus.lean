import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/- Rafael Jerônimo de Lima e Silva with Codex. Finite unit bonuses for tree packing. -/
namespace Bonus
open Finset
open scoped Classical
variable {D E S V I : Type} [Fintype D] [Fintype E] [Fintype S]

noncomputable def req (v : D → V) (J : Finset V) := univ.filter fun d => v d ∈ J
noncomputable def supply (s : S → I) (A : Finset I) := univ.filter fun z => s z ∈ A
noncomputable def cross (w : E → V) (r : E → I) (J : Finset V) (A : Finset I) :=
  univ.filter fun e => w e ∈ J ∧ r e ∉ A

def feasible (v : D → V) (w : E → V) (r : E → I) (s : S → I) :=
  ∃ (f : D → E) (g : D → S), Function.Injective f ∧ Function.Injective g ∧
    ∀ d, w (f d) = v d ∧ s (g d) = r (f d)

theorem exact (v : D → V) (w : E → V) (r : E → I) (s : S → I) :
    feasible v w r s ↔ ∀ (J : Finset V) (A : Finset I),
    (req v J).card ≤ (cross w r J A).card + (supply s A).card := by
  constructor
  · rintro ⟨f,g,hf,hg,he⟩ J A
    let P := (req v J).filter fun d => r (f d) ∉ A
    let Q := (req v J).filter fun d => r (f d) ∈ A
    have p : P.image f ⊆ cross w r J A := by
      intro e h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_univ _, (he d).1.symm ▸ (mem_filter.mp h₁).2,h₂⟩
    have q : Q.image g ⊆ supply s A := by
      intro e h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _, (he d).2.symm ▸ (mem_filter.mp hd).2⟩
    have a := card_le_card p
    have b := card_le_card q
    rw [card_image_of_injective _ hf] at a
    rw [card_image_of_injective _ hg] at b
    have c : Q.card + P.card = (req v J).card :=
      card_filter_add_card_filter_not (fun d => r (f d) ∈ A)
    omega
  intro cut
  let R : D ⊕ E → Finset (E ⊕ S) := Sum.elim
    (fun d => (univ.filter fun e => w e = v d).image Sum.inl)
    (fun e => insert (.inl e) ((univ.filter fun z => s z = r e).image Sum.inr))
  have hall : ∀ X : Finset (D ⊕ E), X.card ≤ (X.biUnion R).card := by
    intro X
    let F := univ.filter fun d => Sum.inl d ∈ X
    let G := univ.filter fun e => Sum.inr e ∈ X
    let J := F.image v
    let A := G.image r
    let H := cross w r J A
    let K := supply s A
    have sub : ((G ∪ H).image Sum.inl ∪ K.image Sum.inr : Finset (E ⊕ S)) ⊆ X.biUnion R := by
      intro t ht
      rcases mem_union.mp ht with l|k
      · obtain ⟨e,he,rfl⟩ := mem_image.mp l
        rcases mem_union.mp he with g|h
        · exact mem_biUnion.mpr ⟨.inr e,(mem_filter.mp g).2,mem_insert_self _ _⟩
        obtain ⟨d,hd,eq⟩ := mem_image.mp (mem_filter.mp h).2.1
        exact mem_biUnion.mpr ⟨.inl d,(mem_filter.mp hd).2,mem_image.mpr
          ⟨e,mem_filter.mpr ⟨mem_univ _,eq.symm⟩,rfl⟩⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp k
      obtain ⟨e,he,eq⟩ := mem_image.mp (mem_filter.mp hz).2
      exact mem_biUnion.mpr ⟨.inr e,(mem_filter.mp he).2,mem_insert_of_mem
        (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,eq.symm⟩,rfl⟩)⟩
    have dis : Disjoint G H := by
      exact disjoint_left.mpr fun e ge he => (mem_filter.mp he).2.2 (mem_image_of_mem r ge)
    have d2 : Disjoint ((G ∪ H).image Sum.inl : Finset (E ⊕ S)) (K.image Sum.inr) := by
      simp [disjoint_left]
    have b := card_le_card sub
    rw [card_union_of_disjoint d2,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective,card_union_of_disjoint dis] at b
    have a : X ⊆ F.image Sum.inl ∪ G.image Sum.inr := by
      rintro (d|e) h
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have c := (card_le_card a).trans (card_union_le _ _)
    rw [card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ Sum.inr_injective] at c
    have e : F.card ≤ H.card + K.card := (card_le_card (show F ⊆ req v J from
      fun d h => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ h⟩)).trans (cut J A)
    omega
  obtain ⟨m,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hall
  have z (d : D) : ∃ e, w e = v d ∧ Sum.inl e = m (.inl d) := by
    simpa [R] using ok (.inl d)
  choose f hf ef using z
  have z' (d : D) : ∃ t, s t = r (f d) ∧ Sum.inr t = m (.inr (f d)) := by
    have a := ok (.inr (f d))
    have ne : m (.inr (f d)) ≠ Sum.inl (f d) := by
      rw [ef]
      exact fun h => Sum.inr_ne_inl (inj h)
    simpa [R,ne] using a
  choose g hg eg using z'
  have fi : Function.Injective f := by
    intro a b h
    exact Sum.inl.inj (inj ((ef a).symm.trans ((congrArg Sum.inl h).trans (ef b))))
  exact ⟨f,g,fi,fun _ _ h => fi (Sum.inr.inj (inj
    ((eg _).symm.trans ((congrArg Sum.inr h).trans (eg _))))),fun d => ⟨hf d,hg d⟩⟩
end Bonus

namespace Bonus
open Finset
open scoped Classical

theorem net (a x e c b : ℤ) : a - x + e ≤ b ↔ a - c ≤ x - e + b - c := by omega

theorem unitGain (a x e c b : ℕ) (no : x + b ≤ c + e)
    (deficit : c < a) : b + x < a + e := by omega

/-- A cut on removed vertices. Each completed path pays at most two per vertex.
The other rows are split into a head and a tail with a total bound. -/
theorem pathCut {V I : Type} (J : Finset V) (P H T : Finset I)
    (pay : I → V → ℕ) (n K : ℕ)
    (paths : ∀ i ∈ P, ∀ v ∈ J, pay i v ≤ 2)
    (head : ∀ i ∈ H, ∑ v ∈ J, pay i v ≤ n)
    (tail : ∑ i ∈ T, ∑ v ∈ J, pay i v ≤ K)
    (full : ∀ v ∈ J, n ≤ (∑ i ∈ P, pay i v) + (∑ i ∈ H, pay i v) + ∑ i ∈ T, pay i v) :
    J.card * n ≤ 2 * P.card * J.card + H.card * n + K := by
  have a := sum_le_sum full
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s := J) (t := P),
      sum_comm (s := J) (t := H),sum_comm (s := J) (t := T),sum_const,smul_eq_mul] at a
  have b : ∑ i ∈ P, ∑ v ∈ J, pay i v ≤ 2 * P.card * J.card := by
    have h := sum_le_sum (s:=P) fun i hi => sum_le_sum (paths i hi)
    simpa [sum_const,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using h
  have d := sum_le_sum head
  rw [sum_const,smul_eq_mul] at d
  omega

theorem staircase (s m h : ℕ) (big : m ≤ s * 2^h) (k : ℕ) :
    ∑ j ∈ range k, min ((1 : ℚ)) ((m : ℚ) / (s * 2^j)) ≤ (h : ℚ) + 2 := by
  have step (l : ℕ) :
      (∑ j ∈ range l, min ((1 : ℚ)) ((m : ℚ) / (s * 2^(h+j)))) +
      2 * ((m : ℚ) / (s * 2^(h+l))) ≤ 2 * ((m : ℚ) / (s * 2^h)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,← Nat.add_assoc,pow_succ (2 : ℚ) (h+l),← mul_assoc,← div_div (m : ℚ) ((s : ℚ) * 2^(h+l)) 2]
      linarith [min_le_right (1 : ℚ) ((m : ℚ) / (s * 2^(h+l)))]
  have b : (m : ℚ) / (s * 2^h) ≤ 1 := by
    by_cases hs : s = 0
    · simp [hs]
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < s * 2^h)).mpr
    rw [one_mul]
    exact_mod_cast big
  have z := step k
  have r : (0 : ℚ) ≤ (m : ℚ) / (s * 2^(h+k)) := by exact div_nonneg (by positivity) (by positivity)
  let f := fun j : ℕ => min ((1 : ℚ)) ((m : ℚ) / (s * 2^j))
  have sub : ∑ j ∈ range k, f j ≤ ∑ j ∈ range (h+k), f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; unfold f; exact le_min (by norm_num) (div_nonneg (by positivity) (by positivity)))
  rw [sum_range_add] at sub
  have u : ∑ j ∈ range h, f j ≤ (h : ℚ) := by
    simpa using sum_le_sum (s:=range h) fun j _ => min_le_left (1 : ℚ) ((m : ℚ) / (s * 2^j))
  unfold f at sub u
  linarith

end Bonus

namespace Bonus
open Finset
open scoped Classical
variable {D E S V I : Type} [Fintype D] [Fintype E] [Fintype S]

theorem pay (v : D → V) (w : E → V) (r : E → I) (s : S → I)
    (simple : Function.Injective fun e => (w e, r e))
    (cut : ∀ (J : Finset V) (A : Finset I),
      (req v J).card ≤ (cross w r J A).card + (supply s A).card)
    (debt cost base extra : V → ℕ)
    (budget : ∀ x, debt x + cost x ≤ base x + (req v {x}).card * extra x) :
    ∃ g : D → S, Function.Injective g ∧
      Function.Injective (fun d => (v d, s (g d))) ∧
      (∀ d, ∃ e, w e = v d ∧ r e = s (g d)) ∧
      ∀ x, debt x + cost x ≤ base x + ((req v {x}).image g).card * extra x := by
  obtain ⟨f,g,hf,hg,h⟩ := (Bonus.exact v w r s).mpr cut
  refine ⟨g,hg,?_,fun d => ⟨f d,(h d).1,(h d).2.symm⟩,?_⟩
  · intro a b eq
    apply hf
    apply simple
    change (w (f a), r (f a)) = (w (f b), r (f b))
    rw [(h a).1,(h b).1,← (h a).2,← (h b).2]
    exact eq
  intro x
  rw [card_image_of_injective _ hg]
  exact budget x

theorem replaceEdges {A : Type} (body old rays : Finset A)
    (sub : old ⊆ body) (fresh : Disjoint rays (body \ old))
    (two : rays.card = 2 * old.card) :
    ((body \ old) ∪ rays).card = body.card + old.card := by
  rw [card_union_of_disjoint fresh.symm,card_sdiff_of_subset sub]
  have := card_le_card sub
  omega
end Bonus
