import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-!
# Occupied connectors and variable cuts in the tree embedding problem
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The inputs to the two counting arguments are explicit. No tree embedding is assumed.
-/
open Finset
namespace Joint
variable {I V : Type} [DecidableEq V]

theorem combine (A : I → Finset V) [DecidableEq I]
    (hall : ∀ S : Finset I, S.card ≤ (S.biUnion A).card)
    (S T : Finset I) (hs : (S.biUnion A).card = S.card)
    (ht : (T.biUnion A).card = T.card) :
    ((S ∪ T).biUnion A).card = (S ∪ T).card := by
  have sub : (S ∩ T).biUnion A ⊆ S.biUnion A ∩ T.biUnion A := by
    intro v hv
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hv
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,h⟩,
      mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,h⟩⟩
  have l := (hall _).trans (card_le_card sub)
  have m := hall (S ∪ T)
  have r := card_union_add_card_inter S T
  have w := card_union_add_card_inter (S.biUnion A) (T.biUnion A)
  rw [union_biUnion] at m ⊢
  omega

theorem block [Finite I] (A : I → Finset V) (D : Finset V)
    (base : ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ A i)
    (forced : ∀ y ∈ D, ¬ ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ (A i).erase y) :
    ∃ S : Finset I, (S.biUnion A).card = S.card ∧ D ⊆ S.biUnion A := by
  classical
  have hall := (all_card_le_biUnion_card_iff_existsInjective' A).mpr base
  induction D using Finset.induction_on with
  | empty => exact ⟨∅,by simp, empty_subset _⟩
  | @insert y D _ ih =>
    obtain ⟨T,ht,dt⟩ := ih (fun z hz => forced z (mem_insert_of_mem hz))
    have no := forced y (mem_insert_self _ _)
    rw [← all_card_le_biUnion_card_iff_existsInjective'] at no
    push Not at no
    obtain ⟨S,h⟩ := no
    have eq : S.biUnion (fun i => (A i).erase y) = (S.biUnion A).erase y := by
      ext z
      simp only [mem_biUnion,mem_erase]
      constructor
      · rintro ⟨i,hi,ne,a⟩
        exact ⟨ne,i,hi,a⟩
      rintro ⟨ne,i,hi,a⟩
      exact ⟨i,hi,ne,a⟩
    rw [eq] at h
    have ha := hall S
    have hy : y ∈ S.biUnion A := by
      by_contra hn
      rw [erase_eq_of_notMem hn] at h
      omega
    have e := card_erase_add_one hy
    refine ⟨S ∪ T,combine A hall S T (by omega) ht,?_⟩
    rw [union_biUnion]
    exact insert_subset (mem_union_left _ hy) (dt.trans subset_union_right)

theorem charge (C J N R : Finset V) (d : ℕ) (inside : R ⊆ C)
    (miss : (C \ N).card ≤ d) (release : R ∩ N ⊆ J) :
    R.card ≤ d + J.card := by
  have u := card_le_card (show R \ N ⊆ C \ N from fun x hx =>
    mem_sdiff.mpr ⟨inside (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)
  have v := card_le_card release
  have w := card_sdiff_add_card_inter R N
  omega

theorem joint [Finite I] (A : I → Finset V) (C B N : Finset V) (d : ℕ)
    (base : ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ A i)
    (inside : B ⊆ C) (miss : (C \ N).card ≤ d)
    (repair : ∀ y ∈ B ∩ N, ¬ ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ (A i).erase y) :
    ∃ S : Finset I, (S.biUnion A).card = S.card ∧ B ∩ N ⊆ S.biUnion A ∧
      B.card ≤ d + S.card := by
  obtain ⟨S,e,h⟩ := block A _ base repair
  exact ⟨S,e,h,by simpa only [e] using charge C (S.biUnion A) N B d inside miss h⟩

theorem budget (a t b k q z p j n K μ : ℕ) (small : 3*t < a-1)
    (size : q+t = a) (edges : k+1+2*t = a) (host : n+μ = 2*K)
    (ok : 2*a+b ≤ μ+z+p+j+3*t+3) :
    q ≤ 2*k+1 ∧ n+q+k+b ≤ 2*K+z+p+j+2 := by omega

theorem pair (L M W : Finset V) (sub : L ⊆ W) (sub' : M ⊆ W)
    (k b q K z p j n : ℕ) (l : K+1 ≤ L.card+q) (m : K+1 ≤ M.card+q)
    (cap : W.card+z+p+j+q ≤ n) (ok : n+q+k+b ≤ 2*K+z+p+j+2) :
    k+b ≤ (L ∩ M).card := by
  have h := card_le_card (union_subset sub sub')
  have e := card_union_add_card_inter L M
  omega

theorem credit (a f m z p j K μ t α β r δ : ℕ)
    (order : K+5+α+β = 3*a) (cols : m+2+β = a) (rows : f+1 ≤ a)
    (slack : z+f+m = K+1+δ) (rel : r ≤ δ+j)
    (gain : a+α+β ≤ 3*t+μ+p+max δ r+2) :
    2*a+β ≤ μ+z+p+j+3*t+3 := by omega

omit [DecidableEq V] in
theorem tails (Y : Finset V) (d : V → ℕ) (b cost : ℕ)
    (cap : ∀ Z ⊆ Y, ∑ y ∈ Z, d y ≤ cost + b*Z.card) :
    ∑ y ∈ Y, (d y-b) ≤ cost := by
  let Z := Y.filter fun y => b ≤ d y
  have e : ∑ y ∈ Z, (d y-b) = ∑ y ∈ Y, (d y-b) := by
    apply sum_subset (filter_subset _ _)
    intro y hy hn
    have h : ¬ b ≤ d y := fun he => hn (mem_filter.mpr ⟨hy,he⟩)
    omega
  have h := cap Z (filter_subset _ _)
  have u : ∑ y ∈ Z, d y = (∑ y ∈ Z, (d y-b)) + b*Z.card := by
    rw [show b*Z.card = ∑ _ ∈ Z, b by simp [Nat.mul_comm], ← sum_add_distrib]
    exact sum_congr rfl fun _ hy => (Nat.sub_add_cancel (mem_filter.mp hy).2).symm
  omega

theorem cut (a K r n w s β e : ℕ) (pos : 1 ≤ s) (room : r+w ≤ n)
    (floor₁ : r*(a-2) ≤ e) (floor₂ : r*(K+1) ≤ e+r*r)
    (cap : e ≤ (s-1)*r+(s+β)*(n-w-r)) (ha : 2 ≤ a) :
    r*max (a-1+β) (K+2+β-r) ≤ (n-w)*(s+β) := by
  have h₂ := congrArg (fun x => r*x) (show s-1+1 = s by omega)
  have h₃ := congrArg (fun x => x*(s+β)) (show n-w-r+r = n-w by omega)
  have h₄ := congrArg (fun x => r*x) (show a-1+β = a-2+1+β by omega)
  rw [← Nat.mul_max_mul_left]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at h₂ h₃ h₄
  rw [Nat.mul_comm (s-1),Nat.mul_comm (s+β),Nat.mul_add (n-w-r)] at cap
  apply max_le
  · simp only [Nat.mul_add]
    omega
  by_cases t : r ≤ K+2+β
  · have h₅ := congrArg (fun x => r*x) (show K+2+β-r+r = K+1+1+β by omega)
    simp only [Nat.mul_add,Nat.mul_one] at h₅ floor₂ ⊢
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : K+2+β ≤ r),Nat.mul_zero]
  exact Nat.zero_le _
end Joint
