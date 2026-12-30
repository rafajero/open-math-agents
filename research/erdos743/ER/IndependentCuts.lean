import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic

/-!
# Independent choices in marked path decompositions

Rafael Jerônimo de Lima e Silva with OpenAI Codex. Erdős 743, ER22.
Weighted edge identities (specialize to the indicator of any unordered edge),
cut coordinates and selection arithmetic. The graph realization is separate.
-/

namespace E743.ER22

variable {V : Type} (w : V → V → ℕ)

/-- Cost of the walk from x to y through the intermediate vertices in order. -/
def cost (x : V) : List V → V → ℕ
  | [], y => w x y
  | z :: zs, y => w x z + cost z zs y

theorem cutAt (x z y : V) (p q : List V) :
    cost w x (p ++ z :: q) y = cost w x p z + cost w z q y := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih => simp only [List.cons_append, cost, ih, Nat.add_assoc]

theorem reverseCost (sym : ∀ x y, w x y = w y x) (x y : V) (p : List V) :
    cost w y p.reverse x = cost w x p y := by
  induction p generalizing x with
  | nil => exact sym y x
  | cons a p ih =>
    rw [List.reverse_cons, cutAt, ih, cost, cost, sym a x, Nat.add_comm]

/-- Exchange the terminal edge of the first path with an internal edge of the
second and reverse the final segment. The first path now ends at t, as does
the second. The other two ends stay at a and b. -/
theorem terminalExchange (sym : ∀ x y, w x y = w y x)
    (a b e t z : V) (p q r : List V) :
    cost w a (p ++ [z]) e + cost w b (q ++ z :: t :: r) e =
    cost w a (p ++ [z]) t + cost w b (q ++ z :: e :: r.reverse) t := by
  rw [cutAt, cutAt, cutAt w a z t, cutAt w b z t]
  simp only [cost, reverseCost w sym t e r]
  omega

theorem markChoice (ω a b t : V) :
    (w ω a + w ω b + w ω t = w ω t + w ω b + w ω a) ∧
    (w ω a + w ω b + w ω t = w ω a + w ω t + w ω b) := by omega

/-- Three successive segments can be divided at either of two opposite joins. -/
theorem cyclicRecut (a b d : V) (p q r : List V) :
    cost w a p b + cost w b (q ++ d :: r) a =
    cost w b q d + cost w d (r ++ a :: p) b := by
  rw [cutAt, cutAt]
  omega

theorem borrow (ω a b u v : V) :
    (w ω a + w ω b) + (w ω u + w ω v) =
    (w ω a + w ω v) + (w ω u + w ω b) := by omega

def Cut (s u v a b d f : ℤ) : Prop :=
  0 < u ∧ u < v ∧ s ≤ a ∧ a ≤ s + u ∧ s + u ≤ b ∧ b ≤ s + u + v ∧
  (a - s = d ∨ s + u - a = d) ∧ (b - (s + u) = f ∨ s + u + v - b = f)

/-- Coordinates of both marks in the common cyclic lift. Zero distance
means an endpoint. The two middle cases exchange a site with the donor. -/
theorem allFour {u v d : ℤ} (hd : 0 < d) (hu : d < u) (hv : u < v) :
    Cut 0 u v u (u+v) 0 0 ∧
    Cut 0 u v (u-d) (u+v) d 0 ∧
    Cut (-u) u v 0 (u-d) 0 (u-d) ∧
    Cut (u-d) u v u (u+v) d (u-d) := by
  unfold Cut
  omega

theorem longChoice {s u v : ℤ} (hu : 0 < u) (hv : u < v) :
    Cut s u v (s+u) (s+u+v) 0 0 ∧
    Cut (s+u) u v (s+u) (s+u+v) 0 u := by
  unfold Cut
  omega

theorem fixedPair {u v a : ℤ} (ha : 0 < a) (hb : a < u) (hv : u < v) :
    a ≠ u ∧ u-a ≠ u ∧ a ≠ v ∧ u-a ≠ v := by omega

theorem lowLink {m j i : ℤ} (hi : i = 2*j) :
    2*(2*j)+2 = 2*(i+1) ∧
    (4*m-1-4*(j-1)) + 2*(4*j) = (4*m-1) + 4*(j+1) ∧
    2*j + 2*(j+1) = 2*(i+1) ∧
    2*i + 2*(m-1) = 2*(m+2*j-1) ∧ 4*(m-1) = (4*m-1)-3 := by omega

theorem highLink {m j i e : ℤ} (hi : i = 2*j-(m+3-e)) :
    4*(j+e) + 2*(4*m-1-4*(j+e-1)) = 2*(4*m-1)-4*(j+e-2) ∧
    2*j-2*m+2*(j+e-2) = 2*(i+1) ∧
    2*i+2*m+6 = 2*(2*j+e) := by omega

theorem tripleOrder {j k : ℤ} (hj : 1 ≤ j) (hk : j < k) :
    let a := 2*j+1
    let b := 2*(j+k)+1
    let t := 4*k+1
    3 ≤ a ∧ 2*a+1 ≤ b ∧ b < t ∧ t = 2*b-2*a+1 ∧
    2*a ≠ 2*b ∧ 2*a ≠ 2*t-2*b := by
  dsimp
  omega

theorem oneVeto {x j i k : ℤ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hi' : i < k) (hj' : j < k)
    (h : x = i ∨ x = i+k) (g : x = j ∨ x = j+k) : i = j := by omega

theorem layerBounds {M k : ℕ} (h : 4 ≤ M)
    (a : M / 4 < k) (b : k ≤ M / 2) :
    M/4-1 < k-1 ∧ k-1 ≤ 2*(M/4) ∧ 2*(M/4) < 2*k-1 ∧
    2*k-1 < 2*k ∧ 2*k ≤ M := by omega

theorem layerWaste {M : ℕ} (h : 4 ≤ M) :
    let n := 3*(M/2-M/4)+(M/4-1)
    n ≤ M ∧ M ≤ n+2 := by
  dsimp
  omega

theorem rootBudget {m p b : ℕ} (hp : 3*p+2 ≤ m) (hb : b ≤ m-1) :
    ∃ x y : ℕ, x ≤ p ∧ y ≤ m-1-2*p ∧ b = 2*x+y := by
  by_cases h : b ≤ 2*p
  · exact ⟨b/2, b%2, by omega⟩
  · exact ⟨p, b-2*p, by omega⟩

/-- Separation constraint for a single active short arc. -/
def Fits (L u d w : ℤ) : Prop :=
  w = d ∨ w = u-d ∨ L-w = d ∨ L-w = u-d

/-- Directed exchanges use different marks at a common cycle. The incoming
one replaces u by u-d. The outgoing one replaces zero by 2u. -/
def gap (u d : ℤ) (incoming outgoing : Bool) : ℤ :=
  match incoming, outgoing with
  | true, true => u+d
  | true, false => u-d
  | _, _ => u

theorem forcedEdge {m u d : ℤ} (hm : 17 ≤ m) (hd : 0 < d)
    (hb : d ≤ 16) (hu : d < u) (hv : 2*u < 4*m-1) (a b : Bool)
    (h : Fits (4*m-1) u d (gap u d a b)) : a = true ∧ b = false := by
  cases a <;> cases b <;> simp only [gap, Fits] at h <;> first | exact ⟨rfl, rfl⟩ | omega

theorem adjacentBarrier {m u v d e : ℤ} (hm : 17 ≤ m) (a b c : Bool)
    (hd : 0 < d) (hb : d ≤ 16) (hu : d < u) (hs : 2*u < 4*m-1)
    (he : 0 < e) (hc : e ≤ 16) (hv : e < v) (ht : 2*v < 4*m-1)
    (h : Fits (4*m-1) u d (gap u d a b))
    (g : Fits (4*m-1) v e (gap v e b c)) : False := by
  have x := (forcedEdge hm hd hb hu hs a b h).2
  have y := (forcedEdge hm he hc hv ht b c g).1
  exact Bool.false_ne_true (x.symm.trans y)

end E743.ER22
