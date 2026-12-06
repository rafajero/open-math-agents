import Lean
namespace A240712.Round27

/-- Equal factor labels at two increasing anchors force product spacing.
A and B are the two (possibly shifted) natural target totals. -/
theorem crt_spacing {x y A B r s : Nat} (lt : x<y) (boundA : y≤A) (boundB : y≤B)
    (cop : Nat.gcd r s=1) (rx : r∣A-x) (ry : r∣A-y) (sx : s∣B-x) (sy : s∣B-y) :
    r*s ≤ y-x := by
  have rdiv : r∣y-x := (show (A-x)-(A-y)=y-x by omega) ▸ Nat.dvd_sub rx ry
  have sdiv : s∣y-x := (show (B-x)-(B-y)=y-x by omega) ▸ Nat.dvd_sub sx sy
  have eq := Nat.gcd_mul_lcm r s
  rw [cop,Nat.one_mul] at eq
  exact Nat.le_of_dvd (by omega) (eq ▸ Nat.lcm_dvd rdiv sdiv)

-- A failed anchor supplies a left and a right factor label. For the chosen cut,
-- it uses a source edge, a sink edge, or a crossing edge.
def leftCharge (u : Nat → Bool) (k : Nat × Nat) := !(u k.1)
def rightCharge (v : Nat → Bool) (k : Nat × Nat) := v k.2
def crossCharge (u v : Nat → Bool) (k : Nat × Nat) := u k.1 && !(v k.2)

theorem cut_charge (rows : List (Nat × Nat)) (u v : Nat → Bool) :
    rows.length ≤ (rows.filter (leftCharge u)).length +
      (rows.filter (rightCharge v)).length + (rows.filter (crossCharge u v)).length := by
  induction rows with
  | nil => simp
  | cons k ks ih =>
    cases a : u k.1 <;> cases b : v k.2 <;>
      simp [leftCharge,rightCharge,crossCharge,a,b] at ih ⊢ <;> omega

theorem cut_surplus (allCount clean : Nat) (lost : List (Nat × Nat)) (u v : Nat → Bool)
    (inventory : allCount=clean+lost.length) {l r cells}
    (hl : (lost.filter (leftCharge u)).length ≤ l)
    (hr : (lost.filter (rightCharge v)).length ≤ r)
    (hc : (lost.filter (crossCharge u v)).length ≤ cells)
    (positive : l+r+cells < allCount) : 0<clean := by
  have h := cut_charge lost u v
  omega

#print axioms crt_spacing
#print axioms cut_charge
#print axioms cut_surplus
end A240712.Round27
