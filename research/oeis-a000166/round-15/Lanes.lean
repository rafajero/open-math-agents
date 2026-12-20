import Reach
namespace A000166.Quad.R15
open R13 R14

/-- Little-endian rows. Only forward containment will be needed. -/
def rows (w : ℕ) (f : Point4 → ℕ) : List Point4 → ℕ
  | [] => 0
  | x :: xs => f x ||| (rows w f xs <<< w)

theorem row_bit (w : ℕ) (ps : List Point4) (x : Point4) (hx : x ∈ ps) (j : ℕ) :
    ∃ k : ℕ, ∀ f : Point4 → ℕ, (f x).testBit j = true →
      (rows w f ps).testBit k = true := by
  induction ps with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · refine ⟨j, fun f h => ?_⟩
      simp only [rows,Nat.testBit_or,h,Bool.true_or]
    obtain ⟨k,hk⟩ := ih ht
    refine ⟨w+k, fun f h => ?_⟩
    rw [rows,Nat.testBit_or,Bool.or_eq_true]
    right
    simp [Nat.testBit_shiftLeft,hk f h]

def planeRows (M t : ℕ) (ps : List Point4) (r : Entry) :=
  rows (t^4) (fun x => child M t x.1 x.2.1 x.2.2.1 x.2.2.2 r) ps

def batch (M t : ℕ) (ps : List Point4) : List Entry → ℕ → ℕ
  | [], v => v
  | r :: rs, v => if v = 0 then 0 else batch M t ps rs (v &&& planeRows M t ps r)

theorem batchZero (M t : ℕ) (ps : List Point4) (rs : List Entry)
    (h : batch M t ps rs (rows (t^4) (fun _ => 2^(t^4)-1) ps) = 0)
    (a b c d : ℕ) (hm : (a,b,c,d) ∈ ps) :
    mask M t a b c d rs (2^(t^4)-1) = 0 := by
  by_contra hn
  obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero hn
  obtain ⟨k,hk⟩ := row_bit (t^4) ps _ hm j
  have go (es : List Entry) (v u : ℕ)
      (hz : batch M t ps es u = 0)
      (hu : v.testBit j = true → u.testBit k = true)
      (hv : (mask M t a b c d es v).testBit j = true) : False := by
    induction es generalizing v u with
    | nil => simp only [batch] at hz; simpa [hz] using hu hv
    | cons r tail ih =>
      have nz : v ≠ 0 := by intro e; simp [mask,e] at hv
      rw [mask,if_neg nz] at hv
      have z : batch M t ps tail (u &&& planeRows M t ps r) = 0 := by
        by_cases e : u = 0
        · simp only [e,Nat.zero_and]; cases tail <;> simp [batch]
        · rwa [batch,if_neg e] at hz
      refine ih _ _ z ?_ hv
      rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true]
      rintro ⟨hl,hr⟩
      exact ⟨hu hl,hk (fun x => child M t x.1 x.2.1 x.2.2.1 x.2.2.2 r) hr⟩
  exact go rs _ _ h (hk (fun _ => 2^(t^4)-1)) hj

def testRows (M t : ℕ) (ps : List Point4) (rs : List Entry) :=
  batch M t ps rs (rows (t^4) (fun _ => 2^(t^4)-1) ps) == 0

theorem testRows_sound (M t : ℕ) (ps : List Point4) (rs : List Entry)
    (h : testRows M t ps rs = true) (a b c d : ℕ) (hm : (a,b,c,d) ∈ ps) :
    mask M t a b c d rs (2^(t^4)-1) = 0 :=
  batchZero M t ps rs (beq_iff_eq.mp h) a b c d hm

def checkBatch (ps : List Point4) : Bool := testRows 7560 11 ps pre11

theorem batchEmpty (ps : List Point4) (h : checkBatch ps = true)
    (a b c d : ℕ) (hm : (a,b,c,d) ∈ ps) : empty11 a b c d := by
  have z := testRows_sound 7560 11 ps pre11 h a b c d hm
  rw [show (11:ℕ)^4 = 14641 by decide] at z
  exact z

end A000166.Quad.R15
