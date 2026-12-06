import Std
namespace A240712.Round2750
/-- Bits encode the signs in lexicographic order, minus before plus. -/
def valid (r d n i p : Nat) : Bool := Id.run do
  let q := 2*n+315-p-d
  let step := fun (x g bit : Nat) => if i.testBit bit then x+g else x+420-g
  return [p,step p 6 3,p+d,step (p+d) 6 2,q,step q 12 1,q+d,step (q+d) 12 0].all (fun x => x%r != 0)
def mask (r d n : Nat) := (List.range 16).foldl (fun v i =>
  if (List.range r).any (valid r d n i) then v+2^i else v) 0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def pool5 : List Nat := [85, 170, 771, 2815, 3084, 4047, 12336, 14135, 21760, 21879, 29438, 32590, 43520, 44979, 49344, 52725, 60652, 61098, 62448, 63903, 65360, 65535]
theorem audit5 : (List.range 5).all (fun d => (List.range 5).all (fun n => (pool5).contains (mask 5 d n))) = true := by decide
def pool7 : List Nat := [30719, 32639, 48951, 54775, 60669, 61355, 64511, 65278, 65503, 65518, 65535]
theorem audit7 : (List.range 7).all (fun d => (List.range 7).all (fun n => (pool7).contains (mask 7 d n))) = true := by decide

theorem compatible : pool5.all (fun a => pool7.all (fun b => (a &&& b) != 0)) = true := by decide
theorem three : (List.range 3).all (fun d => (List.range 3).all (fun n =>
  mask 3 d n == (if d=0 ∨ n=0 then 65535 else 0))) = true := by decide

theorem bounds {t u v w : Nat} (tu : t≤u) (tv : t≤v) (union : u+v≤w+t) :
    u+v-w ≤ t ∧ t≤min u v := by omega

theorem slack {t u v : Nat} (h : t≤u) (j : t≤v) :
    min u v-t = min (u-t) (v-t) := by omega

theorem three_forced {p q d n : Nat} (e : p+q+d=2*n)
    (h1 : p%3≠0) (h2 : (p+d)%3≠0) (h3 : q%3≠0) (h4 : (q+d)%3≠0) :
    d%3=0 ∨ n%3=0 := by
  rw [Nat.add_mod] at h2 h4
  have E := congrArg (fun x : Nat => x%3) e
  change (p+q+d)%3=(2*n)%3 at E
  rw [Nat.add_mod, Nat.add_mod p q, Nat.mul_mod] at E
  have cases3 (x : Nat) : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases cases3 p with p0|p0|p0 <;> rcases cases3 q with q0|q0|q0 <;>
    rcases cases3 d with d0|d0|d0 <;> rcases cases3 n with n0|n0|n0 <;>
    simp_all

private theorem subsize (xs ys : List Nat) (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have nx := List.nodup_cons.mp nd
    have m := sub x (by simp)
    have rest := ih (ys.erase x) nx.2 (by
      intro z hz
      exact (List.mem_erase_of_ne (show z≠x from fun e => nx.1 (e ▸ hz))).mpr
        (sub z (List.mem_cons_of_mem _ hz)))
    have len := List.length_erase_of_mem m
    have pos := List.length_pos_of_mem m
    simp only [List.length_cons]; omega

theorem large_modulus (r : Nat) (bad : List Nat) (hr : 8<r) (size : bad.length≤8) :
    ∃ x<r, x∉bad := by
  apply Classical.byContradiction
  intro no
  have le := subsize (List.range r) bad List.nodup_range (by
    intro x hx
    exact Classical.byContradiction (fun h => no ⟨x,List.mem_range.mp hx,h⟩))
  simp at le;omega

theorem phase_iff (d n : Nat) :
    (mask 3 (d%3) (n%3) &&& mask 5 (d%5) (n%5) &&& mask 7 (d%7) (n%7)) ≠ 0 ↔
      d%3=0 ∨ n%3=0 := by
  have get {r x t : Nat} (F : Nat → Nat → Bool)
      (h : (List.range r).all (fun i => (List.range r).all (F i))=true)
      (hx : x<r) (ht : t<r) : F x t=true :=
    List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_range.mpr hx)) t (List.mem_range.mpr ht)
  have M := get (x:=d%3) (t:=n%3) _ three (by omega) (by omega)
  have A := get (x:=d%5) (t:=n%5) _ audit5 (by omega) (by omega)
  have B := get (x:=d%7) (t:=n%7) _ audit7 (by omega) (by omega)
  simp only [beq_iff_eq] at M
  have H : mask 5 (d%5) (n%5) ∈ pool5 := by simpa using A
  have J : mask 7 (d%7) (n%7) ∈ pool7 := by simpa using B
  have c := List.all_eq_true.mp (List.all_eq_true.mp compatible _ H) _ J
  have trunc : ∀ x∈pool5, (65535 &&& x)=x := by decide
  by_cases h : d%3=0 ∨ n%3=0
  · simp_all [trunc _ H]
  · simp_all
#print axioms phase_iff
#print axioms audit5
#print axioms audit7
#print axioms compatible
#print axioms three
#print axioms bounds
#print axioms slack
#print axioms three_forced
#print axioms large_modulus
end A240712.Round2750
