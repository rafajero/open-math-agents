import Residual
namespace A240712.Round26
set_option maxHeartbeats 0
set_option maxRecDepth 50000

-- Coordinates relative to q-12; use q>29 for the arithmetic application.
def offset : Fin 4 → Nat := fun i => #[0,6,18,24][i.val]!

private theorem differences : ∀ i j : Fin 4, i<j →
    offset i < offset j ∧ (offset j-offset i=6 ∨ offset j-offset i=12 ∨
      offset j-offset i=18 ∨ offset j-offset i=24) := by decide

private theorem excludes (r : Nat) (hr : 3<r) (hcop : Nat.gcd r 6=1) :
    ¬r∣6 ∧ ¬r∣12 ∧ ¬r∣18 ∧ ¬r∣24 := by
  by_cases small : r<25
  · have tab : ∀ i : Fin 25, 3<i.val → Nat.gcd i.val 6=1 →
        ¬i.val∣6 ∧ ¬i.val∣12 ∧ ¬i.val∣18 ∧ ¬i.val∣24 := by decide
    exact tab ⟨r,small⟩ hr hcop
  · exact ⟨fun h => by have := Nat.le_of_dvd (by decide) h; omega,
           fun h => by have := Nat.le_of_dvd (by decide) h; omega,
           fun h => by have := Nat.le_of_dvd (by decide) h; omega,
           fun h => by have := Nat.le_of_dvd (by decide) h; omega⟩

theorem one_slot (b r : Nat) (hr : 3<r) (hcop : Nat.gcd r 6=1) {i j : Fin 4}
    (hij : i<j) (hi : r∣b+offset i) (hj : r∣b+offset j) : False := by
  obtain ⟨hlt,hd⟩ := differences i j hij
  have sub := Nat.dvd_sub hj hi
  have eq : b+offset j-(b+offset i)=offset j-offset i := by omega
  rw [eq] at sub
  obtain ⟨h₁,h₂,h₃,h₄⟩ := excludes r hr hcop
  rcases hd with h|h|h|h <;> rw [h] at sub <;> contradiction

theorem three_slots {P : Nat → Prop} (b r s : Nat)
    (hr : 3<r) (hs : 3<s) (cr : Nat.gcd r 6=1) (cs : Nat.gcd s 6=1)
    (i j k : Fin 4) (ij : i<j) (jk : j<k)
    (block : ∀ t, t=i ∨ t=j ∨ t=k → ¬P (b+offset t) →
      r∣b+offset t ∨ s∣b+offset t) :
    P (b+offset i) ∨ P (b+offset j) ∨ P (b+offset k) := by
  apply Classical.byContradiction
  intro no
  have hi := block i (.inl rfl) (fun h => no (.inl h))
  have hj := block j (.inr (.inl rfl)) (fun h => no (.inr (.inl h)))
  have hk := block k (.inr (.inr rfl)) (fun h => no (.inr (.inr h)))
  have ik : i<k := by omega
  rcases hi with a|a <;> rcases hj with c|c <;> rcases hk with e|e <;>
    first | exact one_slot b r hr cr ij a c | exact one_slot b s hs cs ij a c |
            exact one_slot b r hr cr ik a e | exact one_slot b s hs cs ik a e |
            exact one_slot b r hr cr jk c e | exact one_slot b s hs cs jk c e

-- Specified by trial divisors including the square-root endpoint.
def TrialPrime (v : Nat) := 2≤v ∧ ∀ d, 2≤d → d*d≤v → ¬d∣v

theorem under_841 (v : Nat) (lo : 2≤v) (hi : v<841)
    (rough : ∀ d, 2≤d → d≤17 → ¬d∣v)
    (bad : ¬TrialPrime v) : 19∣v ∨ 23∣v := by
  apply Classical.byContradiction
  intro h
  apply bad
  refine ⟨lo,fun d lower sq divides => ?_⟩
  have small : d<29 := by
    by_cases hd : 29≤d
    · have u := Nat.mul_le_mul hd hd; omega
    · omega
  have tab : ∀ i : Fin 29, 2≤i.val → i.val=19 ∨ i.val=23 ∨
      ∃ j : Fin 18, 2≤j.val ∧ j.val∣i.val := by decide
  rcases tab ⟨d,small⟩ lower with a|a|⟨j,hj,dj⟩
  · exact h (.inl (a ▸ divides))
  · exact h (.inr (a ▸ divides))
  · exact rough j.val hj (by omega) (Nat.dvd_trans dj divides)

theorem bounded_cover {p q n : Nat} (hp : Endpoint TrialPrime 6 p)
    (hq : TrialPrime q) (lo : 29<q) (hi : q+12<841) (total : p+q=2*n)
    (i j k : Fin 4) (ij : i<j) (jk : j<k)
    (rough : ∀ t, t=i ∨ t=j ∨ t=k → ∀ d, 2≤d → d≤17 → ¬d∣q-12+offset t) :
    PairSum (fun x => Endpoint TrialPrime 6 x ∨ Endpoint TrialPrime 12 x) (2*n) := by
  have vals : ∀ t : Fin 4, offset t=0 ∨ offset t=6 ∨ offset t=18 ∨ offset t=24 := by decide
  have block (t : Fin 4) (ht : t=i ∨ t=j ∨ t=k) := under_841 (q-12+offset t)
    (by omega) (by rcases vals t with h|h|h|h <;> omega) (rough t ht)
  have win := three_slots (P:=TrialPrime) (q-12) 19 23 (by decide) (by decide)
    (by decide) (by decide) i j k ij jk block
  have qual (t : Fin 4) (h : TrialPrime (q-12+offset t)) :
      Endpoint TrialPrime 6 q ∨ Endpoint TrialPrime 12 q := by
    rcases vals t with e|e|e|e <;> rw [e] at h
    · exact Or.inr ⟨hq,Or.inr (by simpa using h)⟩
    · exact Or.inl ⟨hq,Or.inr (by exact (show q-12+6=q-6 by omega) ▸ h)⟩
    · exact Or.inl ⟨hq,Or.inl (by exact (show q-12+18=q+6 by omega) ▸ h)⟩
    · exact Or.inr ⟨hq,Or.inl (by exact (show q-12+24=q+12 by omega) ▸ h)⟩
  exact ⟨p,q,Or.inl hp,win.elim (qual i) (fun h => h.elim (qual j) (qual k)),total⟩

def trial28 (v : Nat) : Bool :=
  decide (2≤v) && (List.range 27).all (fun j => v % (j+2) != 0 || v == j+2)

def roughCount (q : Nat) := ((List.finRange 4).filter
    (fun t => Nat.gcd (q-12+offset t) 510510 == 1)).length

theorem unique_431 : ∀ q : Fin 829, 29<q.val → trial28 q → 3≤roughCount q →
    trial28 (q-6)=false → trial28 (q+6)=false → q.val=431 := by decide +kernel

#print axioms bounded_cover
#print axioms unique_431
#print axioms one_slot
#print axioms three_slots
#print axioms under_841
end A240712.Round26
