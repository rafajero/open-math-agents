import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

/-!
# Multilevel placement, exchangeable sites and parity in common pruning
Rafael Jerônimo de Lima e Silva (@rafajero) with OpenAI Codex.

Auxiliary results motivated by the tree packing conjecture.
Each row can permute the integer weights in each class independently.
The column capacities and the weight gaps can be arbitrary.
Theorem bandsAG uses finite Hall to characterize placement by threshold
counts of a matrix of upper bounds. Finding these bounds is a separate
integer problem. Profile equality recovers prescribed weights exactly.
Equal open neighbourhoods give simultaneous automorphisms of a pruned core.
The gluing lemma requires scopes admitting single-site elimination.
The two-triangle obstruction concerns abstract capacities, without a tree claim.

For pruningAG, each surviving original degree is a core degree plus the
number of deleted leaves at the site. The hypothesis partition records the
degrees of a complete graph, and each row restores N leaves. The parity
test is necessary under these hypotheses. No general packing is asserted.
-/
namespace E743.Three
open Finset
variable {I J C : Type} [Fintype J] [DecidableEq J] [DecidableEq C]
def aboveAG (g : J → C) (w : J → ℕ) (c : C) (t : ℕ) :=
  univ.filter (fun j => g j = c ∧ t ≤ w j)
def ThresholdAG (g : J → C) (w u : J → ℕ) :=
  ∀ c t, (aboveAG g w c t).card ≤ (aboveAG g u c t).card

theorem thresholdAG (g : J → C) (w u : J → ℕ) :
    ThresholdAG g w u ↔
      ∃ p : Equiv.Perm J, ∀ x, g (p x) = g x ∧ w x ≤ u (p x) := by
  constructor
  · intro h
    let N (x : J) := aboveAG g u (g x) (w x)
    have hall (S : Finset J) : S.card ≤ (S.biUnion N).card := by
      let T := S.image g
      have l : S.card = ∑ c ∈ T, (S.filter fun x => g x = c).card :=
        card_eq_sum_card_fiberwise (f := g) (fun x hx => mem_image_of_mem g hx)
      have r : (S.biUnion N).card =
          ∑ c ∈ T, ((S.biUnion N).filter fun x => g x = c).card := by
        apply card_eq_sum_card_fiberwise
        intro x hx
        obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
        rw [(mem_filter.mp hxy).2.1]
        exact mem_image_of_mem g hy
      rw [l,r]
      apply sum_le_sum
      intro c hc
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
      obtain ⟨x,hx,least⟩ := exists_min_image (S.filter fun j => g j = g a) w
        ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
      have gx := (mem_filter.mp hx).2
      refine le_trans ?_ ((h (g a) (w x)).trans ?_)
      · apply card_le_card
        intro y hy
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2,least y hy⟩
      apply card_le_card
      intro y hy
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,?_⟩,(mem_filter.mp hy).2.1⟩
      unfold N
      rwa [gx]
    obtain ⟨p,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),
      fun x => (mem_filter.mp (ok x)).2⟩
  rintro ⟨p,h⟩ c t
  apply card_le_card_of_injOn p _ p.injective.injOn
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(h x).1.trans (mem_filter.mp hx).2.1,
    (mem_filter.mp hx).2.2.trans (h x).2⟩
end E743.Three
namespace E743.Three
open Finset
variable {I J C : Type} [Fintype J] [DecidableEq J] [DecidableEq C]
def ProfileAG (g : J → C) (w u : J → ℕ) :=
  ∀ c t, (aboveAG g w c t).card = (aboveAG g u c t).card

theorem profileAG (g : J → C) (w u : J → ℕ) :
    ProfileAG g w u ↔
      ∃ p : Equiv.Perm J, ∀ x, g (p x) = g x ∧ w x = u (p x) := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (thresholdAG g w u).mp (fun c t => (h c t).le)
    obtain ⟨q,hq⟩ := (thresholdAG g u w).mp (fun c t => (h c t).ge)
    have bound : ∑ x, u (p x) ≤ ∑ x, w x := by
      rw [Equiv.sum_comp p u]
      exact (sum_le_sum (s := univ) (fun x _ => (hq x).2)).trans_eq (Equiv.sum_comp q w)
    refine ⟨p,fun x => ⟨(hp x).1,?_⟩⟩
    by_contra ne
    exact bound.not_gt (sum_lt_sum (fun y _ => (hp y).2)
      ⟨x,mem_univ _,lt_of_le_of_ne (hp x).2 ne⟩)
  rintro ⟨p,h⟩ c t
  apply le_antisymm
  · exact (thresholdAG g w u).mpr ⟨p,fun x => ⟨(h x).1,(h x).2.le⟩⟩ c t
  apply (thresholdAG g u w).mpr _ c t
  refine ⟨p.symm,fun x => ?_⟩
  simpa using And.intro (h (p.symm x)).1.symm (h (p.symm x)).2.ge

variable [Fintype I]
def BandsAG (g : I → J → C) (w : I → J → ℕ) (c : J → ℕ) :=
  ∃ U : I → J → ℕ, (∀ i, ThresholdAG (g i) (w i) (U i)) ∧ ∀ j, ∑ i, U i j ≤ c j

theorem bandsAG (g : I → J → C) (w : I → J → ℕ) (c : J → ℕ) :
    BandsAG g w c ↔
    ∃ p : I → Equiv.Perm J, (∀ i x, g i (p i x) = g i x) ∧
      ∀ j, ∑ i, w i ((p i).symm j) ≤ c j := by
  constructor
  · rintro ⟨U,h,cap⟩
    choose p hp using fun i => (thresholdAG _ _ _).mp (h i)
    refine ⟨p,fun i x => (hp i x).1,fun j => le_trans ?_ (cap j)⟩
    apply sum_le_sum
    intro i _
    simpa using (hp i ((p i).symm j)).2
  rintro ⟨p,h,cap⟩
  refine ⟨fun i j => w i ((p i).symm j),fun i => ?_,cap⟩
  exact (thresholdAG _ _ _).mpr ⟨p i,fun x => ⟨h i x,by simp⟩⟩
end E743.Three
namespace E743.Three
variable {J : Type}
def twinAG (H : Sym2 J → Prop) (x : J) : Set J := {y | H s(x,y)}

theorem twinTransportAG (H : Sym2 J → Prop) (p : Equiv.Perm J)
    (h : ∀ x, twinAG H (p x) = twinAG H x) (e : Sym2 J) :
    H e ↔ H (e.map p) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    change H s(x,y) ↔ H s(p x,p y)
    have a (u v : J) : H s(u,v) ↔ H s(p u,v) := by
      change v ∈ twinAG H u ↔ v ∈ twinAG H (p u)
      rw [h]
    exact (a x y).trans (by rw [Sym2.eq_swap,(show s(p x,p y) = s(p y,p x) from Sym2.eq_swap)];exact a y (p x))

theorem swapTestAG [DecidableEq J] (H : Sym2 J → Prop) (x y : J)
    (free : ¬ H s(x,y)) (ir : ∀ z, ¬ H s(z,z)) :
    (∀ e, H e ↔ H (e.map (Equiv.swap x y))) ↔ twinAG H x = twinAG H y := by
  constructor
  · intro h
    ext z
    change H s(x,z) ↔ H s(y,z)
    by_cases a : z = x
    · subst z
      rw [(show s(y,x) = s(x,y) from Sym2.eq_swap)]
      exact iff_of_false (ir x) free
    by_cases b : z = y
    · subst z
      exact iff_of_false free (ir y)
    have f := h s(x,z)
    change H s(x,z) ↔ H s(Equiv.swap x y x,Equiv.swap x y z) at f
    rwa [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne a b] at f
  intro h
  apply twinTransportAG
  intro z
  by_cases a : z = x
  · subst z
    rw [Equiv.swap_apply_left,h]
  by_cases b : z = y
  · subst z
    rw [Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne a b]

end E743.Three
namespace E743.Three
open Finset
variable {I J : Type} [DecidableEq I] [DecidableEq J]
def LeafAG (A : I → Finset J) (S : Finset I) (i : I) :=
  Set.Subsingleton {j | j ∈ A i ∧ ∃ b ∈ S, b ≠ i ∧ j ∈ A b}

def ForestAG (A : I → Finset J) (S : Finset I) :=
  ∀ T ⊆ S, T.Nonempty → ∃ i ∈ T, LeafAG A T i

omit [DecidableEq I] in
theorem glueAG (A : I → Finset J) (ok : I → (J → ℕ) → Prop)
    (depends : ∀ i x y, (∀ j ∈ A i, x j = y j) → ok i x → ok i y)
    (D : J → Set ℕ) (start : ∀ j, (D j).Nonempty)
    (point : ∀ i, ∃ x, ok i x ∧ ∀ j ∈ A i, x j ∈ D j)
    (ext : ∀ i j, j ∈ A i → ∀ u ∈ D j, ∃ x, ok i x ∧ x j = u ∧ ∀ l ∈ A i, x l ∈ D l)
    (S : Finset I) (forest : ForestAG A S) :
    ∃ x : J → ℕ, (∀ j, x j ∈ D j) ∧ ∀ i ∈ S, ok i x := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with eq|ne
    · choose x hx using start
      exact ⟨x,hx,by simp [eq]⟩
    obtain ⟨i,hi,leaf⟩ := forest S (Subset.rfl) ne
    have sub : ForestAG A (S.erase i) := fun T h => forest T (h.trans (erase_subset _ _))
    obtain ⟨x,hx,valid⟩ := ih _ (erase_ssubset hi) sub
    let shared := {j | j ∈ A i ∧ ∃ b ∈ S, b ≠ i ∧ j ∈ A b}
    have attach : ∃ y, ok i y ∧ (∀ j ∈ A i, y j ∈ D j) ∧ ∀ j ∈ shared, y j = x j := by
      by_cases h : shared.Nonempty
      · obtain ⟨j,hj⟩ := h
        obtain ⟨y,v,a,d⟩ := ext i j hj.1 _ (hx j)
        exact ⟨y,v,d,fun l hl => by rw [leaf hl hj,a]⟩
      obtain ⟨y,v,d⟩ := point i
      exact ⟨y,v,d,fun j hj => (h ⟨j,hj⟩).elim⟩
    obtain ⟨y,v,d,a⟩ := attach
    refine ⟨fun j => if j ∈ A i then y j else x j,?_,?_⟩
    · intro j
      dsimp only
      split
      · exact d _ (by assumption)
      · exact hx j
    intro b hb
    by_cases e : b = i
    · subst b
      exact depends i y _ (fun j hj => (if_pos hj).symm) v
    refine depends b x _ ?_ (valid b (mem_erase.mpr ⟨e,hb⟩))
    intro j hj
    split
    · next h => exact (a j ⟨h,b,hb,e,hj⟩).symm
    · rfl

theorem oddTriangleAG (x y z : ℕ) (a b c : ℕ)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ha : x+(1-z)+2*a ≤ 2) (hb : y+(1-x)+2*b ≤ 2) (hc : z+(1-y)+2*c ≤ 2) :
    a+b+c ≤ 1 := by omega

theorem twoTrianglesAG (x y z u v w a b c : ℕ)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (h1 : x+(1-z)+2*a ≤ 2) (h2 : y+(1-x)+2*b ≤ 2) (h3 : z+(1-y)+2*c ≤ 2)
    (h4 : u+(1-w)+2*(1-a) ≤ 2) (h5 : v+(1-u)+2*(1-b) ≤ 2) (h6 : w+(1-v)+2*(1-c) ≤ 2) :
    False := by
  have := oddTriangleAG _ _ _ _ _ _ hx hy hz h1 h2 h3
  have := oddTriangleAG _ _ _ _ _ _ hu hv hw h4 h5 h6
  omega
end E743.Three
namespace E743.Three
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype J] in
theorem degreeSumAG (core fee deg : I → J → ℕ) (m : ℕ)
    (split : ∀ i j, core i j + fee i j = deg i j)
    (partition : ∀ j, (∑ i, core i j) + 1 = m) (j : J) :
    (∑ i, deg i j) + 1 = m + ∑ i, fee i j := by
  simp only [← split,sum_add_distrib]
  have := partition j
  omega

theorem slackAG (m N : ℕ) (L : J → ℕ) (size : Fintype.card J = m)
    (mass : (∑ j, L j) + N = m* N) (cap : ∀ j, L j ≤ N) :
    ∑ j, (N-L j) = N := by
  have e : (∑ j, (N-L j)) + ∑ j, L j = m* N := by
    rw [← sum_add_distrib]
    simp only [Nat.sub_add_cancel (cap _),sum_const,smul_eq_mul,card_univ,size]
  omega

theorem parityAG (m N : ℕ) (L deg : J → ℕ)
    (size : Fintype.card J = m) (mass : (∑ j, L j) + N = m* N)
    (cap : ∀ j, L j ≤ N) (balance : ∀ j, deg j + 1 = m + L j) :
    (univ.filter fun j => (deg j + 1)%2 ≠ (m+N)%2).card ≤ N := by
  have s := slackAG m N L size mass cap
  rw [card_filter]
  refine le_trans ?_ s.le
  apply sum_le_sum
  intro j _
  have h := balance j
  have := cap j
  split <;> omega

theorem pruningAG (N : ℕ) (core fee deg : I → J → ℕ)
    (count : Fintype.card I + 1 = Fintype.card J)
    (split : ∀ i j, core i j + fee i j = deg i j)
    (partition : ∀ j, (∑ i, core i j) + 1 = Fintype.card J)
    (rows : ∀ i, ∑ j, fee i j = N) (cap : ∀ j, ∑ i, fee i j ≤ N) :
    (univ.filter fun j => ((∑ i, deg i j) + 1)%2 ≠ (Fintype.card J+N)%2).card ≤ N := by
  apply parityAG _ _ (fun j => ∑ i, fee i j) (fun j => ∑ i, deg i j) rfl _ cap
    (degreeSumAG core fee deg _ split partition)
  rw [sum_comm]
  simp only [rows,sum_const,smul_eq_mul,card_univ,← count,Nat.add_mul,one_mul]

theorem pathTopAG (m : ℕ) (L top other : J → ℕ) (size : Fintype.card J = m)
    (mass : (∑ j, L j) + 2 = m*2) (cap : ∀ j, L j ≤ 2)
    (balance : ∀ j, top j + 2 * other j + 1 = m + L j) :
    (univ.filter fun j => (top j + 1)%2 ≠ (m+2)%2).card ≤ 2 := by
  have h := parityAG m 2 L (fun j => top j + 2 * other j) size mass cap balance
  refine le_trans (card_le_card ?_) h
  intro j hj
  obtain ⟨mem,ne⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem,by dsimp;omega⟩
end E743.Three
