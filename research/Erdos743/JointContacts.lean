import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Order.Basic

/-!
# Selecting a source for two prescribed attachments

Erdős 743, AD96. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
A request is on the pair of lengths 2t+2 and 2m-2t-1. Its three offsets
are t, x, y. A reserved row rules out at most one candidate per offset
on a fixed parity class. The theorem selects the source and the three
distinct rows that originally own its contacts. The Walecki path realization and the finite cases are separate.
-/

namespace E743.JointContacts

/-- For contacts in [-m,2m), wrap once and take the row number. -/
def owner (m z : ℤ) : ℤ := if z < 0 then (z + 2*m) / 2 else z / 2

def src (e : ℤ) (k : ℕ) : ℤ := 2*(k : ℤ) + e

def offset (i : ℤ) : ℤ := if i%2 = 0 then i/2 else -(i+1)/2

/-- The two arms occupy opposite sides of the cut. Only one point
can be the cut itself. The even tree uses an odd index. -/
theorem offsets (m t i j : ℤ) (ht : 1 ≤ t) (hu : t ≤ m-2)
    (hi : 1 ≤ i) (he : i%2 = 1) (hc : i ≤ 2*t+1)
    (hj : 2*t+1 ≤ j) (hd : j ≤ 2*m-2) (lt : i < j) :
    (-t-1 ≤ offset i ∧ offset i ≤ -1) ∧
    ((-m+1 ≤ offset j ∧ offset j ≤ -t-1 ∧ offset j < offset i) ∨
     (t+1 ≤ offset j ∧ offset j ≤ m-1)) := by
  unfold offset
  split_ifs <;> omega

/-- A fixed parity separates the only possible pair of adjacent coordinates. -/
def phase (x y : ℤ) : ℤ :=
  if (if y < 0 then x else y) % 2 = 0 then 2 else 1

theorem phaseBounds (x y : ℤ) : 1 ≤ phase x y ∧ phase x y ≤ 2 := by
  unfold phase
  split <;> omega

theorem separate {m t x y : ℤ} (ht : 1 ≤ t) (hu : t ≤ m-2)
    (hx : -t-1 ≤ x ∧ x ≤ -1)
    (hy : (-m+1 ≤ y ∧ y ≤ -t-1 ∧ y < x) ∨ (t+1 ≤ y ∧ y ≤ m-1))
    (k : ℕ) :
    let s := src (phase x y) k
    owner m (s+t) ≠ owner m (s+x) ∧ owner m (s+t) ≠ owner m (s+y) ∧
    owner m (s+x) ≠ owner m (s+y) := by
  dsimp only [src,phase,owner]
  rcases hy with h|h
  · rw [if_pos (show y < 0 by omega)]
    split_ifs <;> omega
  · rw [if_neg (show ¬y < 0 by omega)]
    split_ifs <;> omega

theorem injectiveOwner {m : ℕ} {x e : ℤ} (i j : ℕ)
    (hi : i < m/3) (hj : j < m/3)
    (eq : owner m (src e i + x) = owner m (src e j + x)) : i = j := by
  unfold owner src at eq
  split_ifs at eq <;> omega

theorem fixedOwner {m : ℕ} {x e : ℤ} (i j : ℕ)
    (hi : i < m/3) (hj : j < m/3)
    (a : owner m (src e i + x) = src e i)
    (b : owner m (src e j + x) = src e j) : i = j := by
  unfold owner src at a b
  split_ifs at a b <;> omega

/-- Indices for which an offset either lands on a protected row or
pays the same row as the moving source. -/
def bad (m : ℕ) (e x : ℤ) (F : Finset ℤ) : Finset ℕ :=
  ((Finset.range (m/3)).filter fun k => owner m (src e k + x) ∈ F) ∪
  ((Finset.range (m/3)).filter fun k => owner m (src e k + x) = src e k)

theorem badBound (m : ℕ) (e x : ℤ) (F : Finset ℤ) :
    (bad m e x F).card ≤ F.card + 1 := by
  unfold bad
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · apply Finset.card_le_card_of_injOn (fun k => owner m (src e k + x))
    · exact fun _ h => (Finset.mem_filter.mp h).2
    · intro a ha b hb eq
      exact injectiveOwner a b (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) eq
  · rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp ha
    obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hb
    exact fixedOwner a b (Finset.mem_range.mp h1) (Finset.mem_range.mp h3) h2 h4

theorem sourceBudget {m p d b : ℕ} (hp : 1 ≤ p) (hb : b ≤ 7*p-4+d)
    (hm : 84*p+12*d-6 ≤ m) : 4*b+13 < m/3 := by
  omega

/-- A single transposition handles the prescribed even and odd attachments.
The two extra sets consist of the five free rows at the appropriate end
for each of the two incoming contacts. -/
theorem selectSource (m : ℕ) (t x y : ℤ) (F U V : Finset ℤ)
    (ht : 1 ≤ t) (hu : t ≤ (m : ℤ)-2)
    (hx : -t-1 ≤ x ∧ x ≤ -1)
    (hy : (-(m : ℤ)+1 ≤ y ∧ y ≤ -t-1 ∧ y < x) ∨ (t+1 ≤ y ∧ y ≤ (m : ℤ)-1))
    (hU : U.card ≤ 5) (hV : V.card ≤ 5)
    (room : 4*F.card+13 < m/3) :
    ∃ s : ℤ, 1 ≤ s ∧ 3*s ≤ 2*(m : ℤ) ∧ (s-phase x y) % 2 = 0 ∧
      s ∉ F ∧ owner m (s+t) ∉ F ∧ owner m (s+x) ∉ F ∪ U ∧ owner m (s+y) ∉ F ∪ V ∧
      owner m (s+t) ≠ s ∧ owner m (s+x) ≠ s ∧ owner m (s+y) ≠ s ∧
      owner m (s+t) ≠ owner m (s+x) ∧ owner m (s+t) ≠ owner m (s+y) ∧
      owner m (s+x) ≠ owner m (s+y) := by
  let e := phase x y
  let R := Finset.range (m/3)
  let S := R.filter (fun k => src e k ∈ F)
  have hs : S.card ≤ F.card := by
    apply Finset.card_le_card_of_injOn (src e)
    · exact fun _ h => (Finset.mem_filter.mp h).2
    · intro i _ j _ he
      unfold src at he
      omega
  let A := bad m e t F
  let B := bad m e x (F ∪ U)
  let C := bad m e y (F ∪ V)
  have ha : A.card ≤ F.card + 1 := badBound _ _ _ _
  have hb : B.card ≤ F.card + 6 :=
    (badBound _ _ _ _).trans (by have := Finset.card_union_le F U; omega)
  have hc : C.card ≤ F.card + 6 :=
    (badBound _ _ _ _).trans (by have := Finset.card_union_le F V; omega)
  have bound : (S ∪ A ∪ B ∪ C).card < R.card := by
    have h1 := Finset.card_union_le S A
    have h2 := Finset.card_union_le (S ∪ A) B
    have h3 := Finset.card_union_le (S ∪ A ∪ B) C
    rw [show R.card = m/3 from Finset.card_range _]
    omega
  obtain ⟨k,hk,good⟩ := Finset.exists_mem_notMem_of_card_lt_card bound
  have hk' := Finset.mem_range.mp hk
  have eh : 1 ≤ e ∧ e ≤ 2 := phaseBounds _ _
  have outside : src e k ∉ F :=
    fun h => good (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
      (.inl (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hk,h⟩)))))))
  have clean (z : ℤ) (L : Finset ℤ) (h : k ∉ bad m e z L) :
      owner m (src e k + z) ∉ L ∧ owner m (src e k + z) ≠ src e k :=
    ⟨fun a => h (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hk,a⟩))),
     fun a => h (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hk,a⟩)))⟩
  have a := clean t F (fun h => good (Finset.mem_union.mpr (.inl
    (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h)))))))
  have b := clean x (F ∪ U) (fun h => good (Finset.mem_union.mpr
    (.inl (Finset.mem_union.mpr (.inr h)))))
  have c := clean y (F ∪ V) (fun h => good (Finset.mem_union.mpr (.inr h)))
  refine ⟨src e k, ?_, ?_, ?_, outside, a.1, b.1, c.1, a.2, b.2, c.2,
    separate ht hu hx hy k⟩
  · unfold src
    omega
  · unfold src
    omega
  · change (src e k - e) % 2 = 0
    unfold src
    omega

/-- The side of the incoming contact determines which rows can pay it. -/
def side (P : Finset ℤ) (z q : ℤ) : Finset ℤ :=
  if z % 2 = 0 then P.filter (fun h => h < q) else P.filter (fun h => q < h)

def fringe (P : Finset ℤ) (z : ℤ) : Finset ℤ :=
  P.filter (fun q => (side P z q).card < 5)

theorem fringeBound (P : Finset ℤ) (z : ℤ) : (fringe P z).card ≤ 5 := by
  let A := fringe P z
  by_cases h : A.Nonempty
  · have bound (w : ℤ) (hw : w ∈ A) (sub : A ⊆ insert w (side P z w)) :
        A.card ≤ 5 := by
      have a := (Finset.mem_filter.mp hw).2
      have b := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
      omega
    by_cases hz : z % 2 = 0
    · apply bound _ (Finset.max'_mem A h)
      intro v hv
      apply Finset.mem_insert.mpr
      rw [side,if_pos hz,Finset.mem_filter]
      have hv' : v ≤ A.max' h := Finset.le_max' A v hv
      exact or_iff_not_imp_left.mpr fun h' => ⟨(Finset.mem_filter.mp hv).1,by omega⟩
    · apply bound _ (Finset.min'_mem A h)
      intro v hv
      apply Finset.mem_insert.mpr
      rw [side,if_neg hz,Finset.mem_filter]
      have hv' : A.min' h ≤ v := Finset.min'_le A v hv
      exact or_iff_not_imp_left.mpr fun h' => ⟨(Finset.mem_filter.mp hv).1,by omega⟩
  · change A.card ≤ 5
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    omega

theorem ownerRange (m : ℕ) (z : ℤ) (a : -(m : ℤ) ≤ z) (b : z < 2*(m : ℤ)) :
    0 ≤ owner m z ∧ owner m z < (m : ℤ) := by
  unfold owner
  split <;> omega

theorem sideEnough {P : Finset ℤ} {z z' q : ℤ} (h : z%2 = z'%2)
    (hq : q ∈ P) (good : q ∉ fringe P z') :
    5 ≤ (side P z q).card := by
  have g : ¬(side P z' q).card < 5 :=
    fun e => good (Finset.mem_filter.mpr ⟨hq,e⟩)
  rw [show side P z q = side P z' q from by unfold side; rw [h]]
  omega

/-- Two independent payments, excluding the other owner and the two
other occupied rows. Strict inequalities already exclude the owner itself. -/
theorem twoRelays {P : Finset ℤ} (s u q r x y : ℤ)
    (hx : 5 ≤ (side P x q).card) (hy : 5 ≤ (side P y r).card) :
    ∃ a ∈ side P x q, a ∉ ({s,u,r} : Finset ℤ) ∧
    ∃ b ∈ side P y r, b ∉ ({s,u,q,a} : Finset ℤ) := by
  have small (i : ℤ) : ({s,u,i} : Finset ℤ).card ≤ 3 := by
    have h := Finset.card_insert_le s ({u,i} : Finset ℤ)
    have g := Finset.card_insert_le u ({i} : Finset ℤ)
    rw [Finset.card_singleton] at g
    exact h.trans (Nat.succ_le_succ g)
  obtain ⟨a,ha,na⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({s,u,r} : Finset ℤ).card < (side P x q).card from
      lt_of_le_of_lt (small r) (by omega))
  have bound : ({s,u,q,a} : Finset ℤ).card ≤ 4 := by
    have h := Finset.card_insert_le s ({u,q,a} : Finset ℤ)
    have i := Finset.card_insert_le u ({q,a} : Finset ℤ)
    have j := Finset.card_insert_le q ({a} : Finset ℤ)
    rw [Finset.card_singleton] at j
    exact h.trans (Nat.succ_le_succ (i.trans (Nat.succ_le_succ j)))
  exact ⟨a,ha,na,Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt bound (by omega))⟩

/-- A simultaneous source, three contact owners and two available relays.
P is the pool of free indices, complementary to F inside the row interval. -/
theorem jointSelection (m p d : ℕ) (t x y : ℤ) (F P : Finset ℤ)
    (hp : 1 ≤ p) (hf : F.card ≤ 7*p-4+d) (hm : 84*p+12*d-6 ≤ m)
    (pool : ∀ w : ℤ, w ∈ P ↔ 0 ≤ w ∧ w < (m : ℤ) ∧ w ∉ F)
    (ht : 1 ≤ t) (hu : t ≤ (m : ℤ)-2)
    (hx : -t-1 ≤ x ∧ x ≤ -1)
    (hy : (-(m : ℤ)+1 ≤ y ∧ y ≤ -t-1 ∧ y < x) ∨ (t+1 ≤ y ∧ y ≤ (m : ℤ)-1)) :
    ∃ s : ℤ, let u := owner m (s+t); let q := owner m (s+x); let r := owner m (s+y)
      1 ≤ s ∧ 3*s ≤ 2*(m : ℤ) ∧ s ∈ P ∧ u ∈ P ∧ q ∈ P ∧ r ∈ P ∧
      u ≠ s ∧ q ≠ s ∧ r ≠ s ∧ u ≠ q ∧ u ≠ r ∧ q ≠ r ∧
      ∃ a ∈ side P (s+x) q, a ∉ ({s,u,r} : Finset ℤ) ∧
      ∃ b ∈ side P (s+y) r, b ∉ ({s,u,q,a} : Finset ℤ) := by
  let e := phase x y
  obtain ⟨s,hs,ls,hsmod,ns,nu,nq,nr,us,qs,rs,uq,ur,qr⟩ :=
    selectSource m t x y F (fringe P (e+x)) (fringe P (e+y))
      ht hu hx hy (fringeBound _ _) (fringeBound _ _) (sourceBudget hp hf hm)
  rw [Finset.mem_union, not_or] at nq nr
  have inP (z : ℤ) (lo : -(m : ℤ) ≤ z) (hi : z < (m : ℤ))
      (ng : owner m (s+z) ∉ F) : owner m (s+z) ∈ P := by
    have w := ownerRange m (s+z) (by omega) (by omega)
    exact (pool _).mpr ⟨w.1,w.2,ng⟩
  have a := inP t (by omega) (by omega) nu
  have b := inP x (by omega) (by omega) nq.1
  have c := inP y (by omega) (by omega) nr.1
  have sm : s ∈ P := (pool _).mpr ⟨by omega,by omega,ns⟩
  change (s-e)%2 = 0 at hsmod
  exact ⟨s,hs,ls,sm,a,b,c,us,qs,rs,uq,ur,qr,
    twoRelays _ _ _ _ _ _ (sideEnough (by omega) b nq.2) (sideEnough (by omega) c nr.2)⟩

/-- On the swapped row the larger spare contact is outside the finite prefix. -/
theorem lowPayment (m s t : ℤ) (ht : 1 ≤ t) (hu : t ≤ m-2)
    (h : 3*s ≤ 2*m) (ne : s ≠ t) :
    s+t < 2 * max s t ∧ 2 * max s t < 2*m+t-s := by
  omega

/-- A relay at h uses its low contact for a larger payment, high for smaller.
The other contact goes to the row q on the prescribed side of h. -/
theorem relayPayment (q h w : ℤ) (avoid : w ≠ 2*h ∧ w ≠ 2*h+1)
    (z : ℤ) (dir : if z%2 = 0 then h < q else q < h) :
    let give := if w < 2*h then 2*h else 2*h+1
    (w < 2*h ∨ 2*h+1 < w) ∧
    (if z%2 = 0 then give < 2*q else 2*q+1 < give) := by
  dsimp only
  split_ifs at * <;> omega

end E743.JointContacts
