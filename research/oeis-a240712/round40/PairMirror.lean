import Threshold
import Collision
namespace A240712.Round40
open Round29 Round36 Round38 Round39

/-- One upper prime pair suffices for both ordered Goldbach partitions. -/
theorem pair_mirror {T z k x q d : Nat} (wheel : Wheel z T)
    (next : ∀ r, PrimeD r → z<r → k≤r)
    (tot : x+q+d=T) (upper : Lower PrimeD d q) (large : z<q)
    (lo : 2≤x) (small : x+d<k*k) (sep : x+d≤q) :
    Nearby PrimeD d T ∧ PairSum (Endpoint PrimeD d) T := by
  have low : Lower PrimeD d x :=
    ⟨mirror_prime wheel (by omega : x+(q+d)=T) upper.2 (by omega) lo (by omega) next,
     mirror_prime wheel (by omega : x+d+q=T) upper.1 large (by omega) small next⟩
  exact tot ▸ ⟨collision_nearby low upper (.inl sep),collision low upper⟩

private def mult : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*mult k

private theorem mult_pos (c : Nat) : 0 < mult c := by
  induction c with
  | zero => decide
  | succ c ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem divides_mult {d c : Nat} (hd : 0 < d) (hc : d ≤ c) : d ∣ mult c := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases e : d=c+1
    · subst d; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

/-- Keep the wheel and its omitted prime while clearing any prescribed window. -/
theorem wheel_gap {z S k : Nat} (hs : 2≤S) (hk : 0<k)
    (wheel : Wheel z S) (missing : ¬k∣S) (L K : Nat) :
    ∃ T, K<T ∧ Wheel z T ∧ ¬k∣T ∧ ∀ x≤L, ¬PrimeD (T-x) := by
  let m := mult (S+L+k)
  let B := (K+3*S+3*L+5)*m
  have big : K+3*S+3*L+5≤B := Nat.le_mul_of_pos_right _ (mult_pos _)
  have allDiv {d : Nat} (pos : 0<d) (le : d≤S+L+k) : d∣B :=
    Nat.dvd_mul_left_of_dvd (divides_mult pos le) _
  have sub : B-S+S=B := by omega
  refine ⟨B-S,by omega,?_,?_,?_⟩
  · intro r pr bound
    have rs := wheel r pr bound
    exact Nat.dvd_sub (Nat.dvd_trans rs (allDiv (by omega : 0<S) (by omega))) rs
  · intro dv
    have both : k∣(B-S)+S := by rw [sub]; exact allDiv hk (by omega)
    exact missing ((Nat.dvd_add_iff_right dv).mpr both)
  · intro x bound prime
    have dvd : S+x∣B-(S+x) := Nat.dvd_sub (allDiv (by omega) (by omega)) (Nat.dvd_refl _)
    exact prime.2 (S+x) (by omega) (by omega) ((show B-(S+x)=B-S-x by omega) ▸ dvd)

/-- On the residual set, the reflected upper window is free of usable prime pairs. -/
theorem residual_window {n z k x q d : Nat} (res : Round25.Residual PrimeD n)
    (gap : d=6 ∨ d=12) (wheel : Wheel z (2*n))
    (next : ∀ r, PrimeD r → z<r → k≤r)
    (tot : x+q+d=2*n) (large : z<q) (lo : 2≤x) (small : x+d<k*k)
    (sep : x+d≤q) : ¬Lower PrimeD d q := by
  intro upper
  have near := (pair_mirror wheel next tot upper large lo small sep).1
  have cover : Covered PrimeD d (2*n) := ⟨2*n,near,.inr (.inl rfl)⟩
  rcases gap with rfl|rfl
  · exact res.2.1 cover
  · exact res.2.2.1 cover

#print axioms residual_window
#print axioms pair_mirror
#print axioms wheel_gap
end A240712.Round40
