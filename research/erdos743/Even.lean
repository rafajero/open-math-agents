import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union

/-!
# Local certificates for even Walecki constructions
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Coordinates are zero-based. Full graph decompositions are separate.
-/
namespace E743.Even

def zig (t : ℤ) : ℤ := if t % 2 = 0 then t / 2 else -(t / 2) - 1

theorem zig_inj : Function.Injective (fun t : ℕ => zig t) := by
  intro x y h
  simp only [zig] at h
  split_ifs at h <;> omega

theorem step (s : ℤ) : zig s - zig (s-1) = if s % 2 = 0 then s else -s := by
  unfold zig
  split_ifs <;> omega

def delta (n s : ℤ) := if s % 2 = 0 then s else n-s

theorem forced (m s : ℤ) (hs : 1 ≤ s) (he : s < 2*m) :
    (zig s - zig (s-1)) % (2*m) = delta (2*m) s := by
  rw [step]
  unfold delta
  split
  · exact Int.emod_eq_of_lt (by omega) he
  · have h := Int.emod_eq_of_lt (a := -s + 2*m) (b := 2*m) (by omega) (by omega)
    rw [Int.add_emod_right] at h
    omega

theorem recover (m s : ℤ) : delta (2*m) (delta (2*m) s) = s := by
  unfold delta
  split_ifs <;> omega

theorem reverseCut (n s : ℤ) (h : 1 < s) (k : s < n) :
    0 < s-1 ∧ 0 < n-s ∧ s-1 + (n-s) = n-1 := by omega

/-- In a punctured cycle r is the position of infinity, m is the half order.
Use only at finite positions. -/
def coord (m r t : ℤ) : ℤ :=
  if t < r then zig (r-1-t) - zig r else m + zig (t-r-1) - zig r

def same (m r t R u : ℤ) : Prop :=
  (t = r ∧ u = R) ∨ (t ≠ r ∧ u ≠ R ∧
  (coord m r t = coord m R u ∨ coord m r t = coord m R u + 2*m ∨
   coord m r t + 2*m = coord m R u))


set_option maxHeartbeats 4000000 in
/-- Equal arms 2a+1. Source and donor agree at the chord and the
displaced vertex is the very first vertex of the donor. -/
theorem balanced (a : ℤ) (h : 1 ≤ a) :
    let m := 3*a+2
    let r := 3*a+1
    let R := 5*a+3
    same m r (2*a+1) R (2*a+1) ∧ same m r (4*a+3) R (2*a+2) ∧
    same m r (4*a+2) R 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> unfold same coord zig <;>
    (split_ifs <;> omega)

/-- With infinity at the second endpoint of the chord, donor suffix
length and forbidden index are read from two zigzag inverses. -/
def idx (m a : ℤ) : ℤ := if a < 0 then 2*m+2*a else 2*m-2*a-1

def feasible (m f q : ℤ) : Prop :=
  let t := idx m (zig (f+q+1)-zig q)
  let j := idx m (-zig q)
  0 ≤ t ∧ t+1 < 2*m-1 ∧ t ≤ j

set_option maxHeartbeats 4000000 in
theorem oddLong (m f q g : ℤ) (h : f+q+g = 2*m-1)
    (p : f % 2 = 1) (u : 0 < q) (v : 0 < g) (w : q < f ∨ (q % 2 = 0 ∧ q ≤ f+1)) :
    feasible m f q := by
  unfold feasible
  dsimp only
  unfold idx zig
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem shortOdd (m f q g : ℤ) (h : f+q+g = 2*m-1)
    (p : f % 2 = 0) (l : q % 2 = 1) (u : 0 < q) (v : 0 < f) (w : q+2 ≤ g) :
    feasible m f q := by
  unfold feasible
  dsimp only
  unfold idx zig
  split_ifs <;> omega

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]

/-- A residual index for T2 turns simultaneous restoration into a bijection. -/
theorem restore (D : I → Finset V) (size : Fintype.card V = Fintype.card I + 1) :
    (∀ S : Finset I, S.card ≤ (S.biUnion D).card) ↔
      ∃ f : Option I ≃ V, ∀ i, f (some i) ∈ D i := by
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨g,hg,h⟩
    have ns : ¬ Function.Surjective g := by
      intro he
      have := Fintype.card_le_of_surjective g he
      omega
    unfold Function.Surjective at ns
    obtain ⟨v,hv⟩ := not_forall.mp ns
    let f : Option I → V := fun i => i.elim v g
    have hi : Function.Injective f := by
      rintro (_|i) (_|j) eq
      · rfl
      · exact (hv ⟨j,eq.symm⟩).elim
      · exact (hv ⟨i,eq⟩).elim
      · exact congrArg some (hg eq)
    have b : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,by simp [size]⟩
    exact ⟨Equiv.ofBijective f b,h⟩
  · rintro ⟨f,h⟩
    exact ⟨fun i => f (some i),fun _ _ e => Option.some.inj (f.injective e),h⟩

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem pairParents (a b : I → V) (dist : ∀ i, a i ≠ b i) :
    (∃ f : I × Bool ↪ V, ∀ i j, f (i,j) = a i ∨ f (i,j) = b i) ↔
    ∀ i k, i ≠ k → a i ≠ a k ∧ a i ≠ b k ∧ b i ≠ a k ∧ b i ≠ b k := by
  constructor
  · rintro ⟨f,h⟩ i k ne
    have hit (l : I) : (∃ j, f (l,j) = a l) ∧ (∃ j, f (l,j) = b l) := by
      have hd : f (l,true) ≠ f (l,false) := fun e => by simp at e
      rcases h l true with h1|h1 <;> rcases h l false with h2|h2
      · exact (hd (h1.trans h2.symm)).elim
      · exact ⟨⟨_, h1⟩,⟨_,h2⟩⟩
      · exact ⟨⟨_, h2⟩,⟨_,h1⟩⟩
      · exact (hd (h1.trans h2.symm)).elim
    obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := hit i
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hit k
    simp [← hs,← ht,← hu,← hv,ne]
  · intro h
    let f : I × Bool → V := fun (i,j) => if j then a i else b i
    have hi : Function.Injective f := by
      rintro ⟨i,s⟩ ⟨k,t⟩ e
      by_cases w : i = k
      · subst k
        cases s <;> cases t <;> simp [f,dist,Ne.symm (dist i)] at *
      · obtain ⟨aa,ab,ba,bb⟩ := h i k w
        cases s <;> cases t <;> simp [f,aa,ab,ba,bb] at e
    exact ⟨⟨f,hi⟩,fun i j => by cases j <;> simp [f]⟩


set_option maxHeartbeats 4000000 in
/-- A general jump from vertex f to vertex f+q+1, for q=2 modulo 4.
The removed parent is strictly before the forced cut on the donor. -/
theorem jump (m f q : ℤ) (p : 0 ≤ f) (h : 0 < q) (hq : q % 4 = 2)
    (bound : f + q/2 + q + 2 ≤ 2*m) :
    let r := f+q/2+1
    let s := 2*m-r
    let i := zig f - zig (s-1)
    1 < s ∧ s < 2*m ∧ 0 ≤ s-q-1 ∧ s-q-1 < s-1 ∧
    (i + zig s = zig (f+q+1) + 2*m ∨ i + zig s = zig (f+q+1) - 2*m) ∧
    i + zig (s-q-1) = zig (f+q) := by
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩ <;>
    unfold zig <;> split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem longProfile (m c : ℤ) (h : 5 ≤ c) (p : c % 4 = 1)
    (n : 3*c-2 < 2*m) :
    let R := (3*c+7)/2
    let r := c+2
    let s := c+4
    1 < s ∧ s < 2*m ∧ 0 ≤ R ∧ R < 2*m ∧
    same m r 0 R (s-1) ∧ same m r (c-1) R s ∧ same m r c R c := by
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_⟩ <;>
    unfold same coord zig <;> split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem shortProfile (m c : ℤ) (h : 5 ≤ c) (p : c % 4 = 1)
    (n : 2*m ≤ 3*c-2) (u : c ≤ 2*m-2) :
    same m 0 0 (c-1) (c-1) ∧ same m 0 (c-1) (c-1) c ∧
    2*m-c ≤ (if c-1 < m then 2*(c-1) else 2*(2*m-c+1)-1) := by
  refine ⟨Or.inl ⟨rfl,rfl⟩,?_,?_⟩
  · unfold same coord zig
    split_ifs <;> omega
  · split <;> omega

set_option maxHeartbeats 4000000 in
theorem evenProfile (m c : ℤ) (h : 6 ≤ c) (p : c % 4 = 2)
    (u : c ≤ 2*m-2) (l : 5 ≤ m) :
    let r := if m % 2 = 0 then 1 else 2
    let R := m+c/2-2*r-1
    let s := 2*m-2*r+1
    0 ≤ R ∧ R < 2*m ∧ 1 < s ∧ s < 2*m ∧
    same m r 0 R (s-1) ∧ same m r (c-1) R s ∧
    ∀ j : ℤ, s ≤ j → j < 2*m → ¬ same m r c R j := by
  dsimp only
  refine ⟨by split <;> omega,by split <;> omega,by split <;> omega,
    by split <;> omega,?_,?_,?_⟩
  · unfold same coord zig
    split_ifs <;> omega
  · unfold same coord zig
    split_ifs <;> omega
  · intro j hj he
    unfold same coord zig
    split_ifs <;> omega

end E743.Even
