import Quad
namespace A000166.Quad

structure Stage where
  t : ℕ
  rules : List Filter

inductive Checked : ℕ → List Stage → Prop
  | nil {M} : Checked M []
  | cons {M t rs rest} : 0 < t → M * t ∣ 55440 → (∀ r ∈ rs, Sound (M * t) r) →
      Checked (M * t) rest → Checked M (⟨t,rs⟩ :: rest)

def line (a b c M x y : ℕ) : List Stage → Bool
  | [] => false
  | S :: rest =>
    (List.range S.t).all fun u => (List.range S.t).all fun v =>
      let z := x + M * u
      let w := y + M * v
      let N := M * S.t
      !(S.rules.all (fun r => r.test (a * z % N) (b * z % N) (c * z % N) w)) ||
        line a b c N z w rest

theorem line_sound {i j k l : ℕ} (hc : Candidate i j k l) (a b c x : ℕ)
    (hi : i % 55440 = a*x % 55440) (hj : j % 55440 = b*x % 55440)
    (hk : k % 55440 = c*x % 55440) {M : ℕ} {plan : List Stage}
    (cert : Checked M plan) (hm : 0 < M) :
    line a b c M (x % M) (l % M) plan ≠ true := by
  induction cert with
  | nil => simp [line]
  | @cons M t rs rest ht hd checks _ ih =>
    obtain ⟨u,hu,eu⟩ := coordinate_lift x M t hm ht
    obtain ⟨v,hv,ev⟩ := coordinate_lift l M t hm ht
    have proj (p d : ℕ) (e : p % 55440 = d*x % 55440) :
        d * (x % (M*t)) % (M*t) = p % (M*t) := by
      rw [Nat.mul_mod_mod, ← Nat.mod_mod_of_dvd (d*x) hd, ← e, Nat.mod_mod_of_dvd _ hd]
    intro closed
    rw [line] at closed
    have h := List.all_eq_true.mp (List.all_eq_true.mp closed u (List.mem_range.mpr hu))
      v (List.mem_range.mpr hv)
    simp only [eu,ev,proj _ _ hi,proj _ _ hj,proj _ _ hk] at h
    have pass : rs.all (fun r => r.test (i % (M*t)) (j % (M*t)) (k % (M*t)) (l % (M*t))) = true :=
      List.all_eq_true.mpr fun r hr => checks r hr i j k l hc
    simp only [pass,Bool.not_true,Bool.false_or] at h
    exact ih (Nat.mul_pos hm ht) h

end A000166.Quad
