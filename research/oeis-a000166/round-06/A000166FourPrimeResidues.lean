import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Eval

/-!
# A000166: the four surviving exponent classes at period 166320

The independent four-dimensional sieve leaves these four classes at its
penultimate level. This standalone file rules all four out directly, using
three primes. The signed recurrence is checked in blocks of at most 24
steps. Each numeric checkpoint is certified against its predecessor.
-/

namespace A000166.FourPrimeResidues

private theorem recurrence_mod (q j : ℕ) :
    (numDerangements (j + 1) : ZMod q) =
      ((j : ZMod q) + 1) * (numDerangements j : ZMod q) - (-1 : ZMod q) ^ j := by
  have h := congrArg (fun z : ℤ => (z : ZMod q)) (numDerangements_succ j)
  push_cast at h
  exact h

/-- Um deslocamento múltiplo de q altera o resíduo apenas pelo sinal. -/
private theorem transfer (q d : ℕ) (hq : q ∣ d) (s : ℕ) :
    (numDerangements (d + s) : ZMod q) =
      (-1 : ZMod q) ^ d * (numDerangements s : ZMod q) := by
  have hd : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).2 hq
  induction s with
  | zero =>
    simp only [Nat.add_zero, numDerangements_zero, Nat.cast_one, mul_one]
    cases d with
    | zero => simp
    | succ j =>
      rw [recurrence_mod q j, pow_succ]
      rw [Nat.cast_succ] at hd
      rw [hd]
      ring
  | succ s ih =>
    rw [← Nat.add_assoc, recurrence_mod q (d + s), recurrence_mod q s, ih]
    rw [Nat.cast_add, hd, zero_add, pow_add]
    ring

private def signedValue (q n : ℕ) : ZMod q := (-1) ^ n * (numDerangements n : ZMod q)

private theorem signed_succ (q n : ℕ) :
    signedValue q (n + 1) = 1 - ((n : ZMod q) + 1) * signedValue q n := by
  rw [signedValue, recurrence_mod, pow_succ, signedValue]
  rcases neg_one_pow_eq_or (ZMod q) n with h | h <;> rw [h] <;> ring

private theorem signed_period (q n : ℕ) : signedValue q n = signedValue q (n % q) := by
  let d := q * (n / q)
  let r := n % q
  have hn : d + r = n := Nat.div_add_mod n q
  calc
    signedValue q n = signedValue q (d + r) := congrArg _ hn.symm
    _ = signedValue q r := by
      simp only [signedValue, pow_add, transfer q d (dvd_mul_right _ _) r]
      rcases neg_one_pow_eq_or (ZMod q) d with h | h <;> rw [h] <;> ring

/-- Recorrência inteira modular de F(j) = (−1)^j D(j), que permite calcular
um resíduo sem construir fatoriais nem números de desarranjos grandes. -/
private def signedRem (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | j + 1 => (1 + q - ((j + 1) * signedRem q j) % q) % q

private theorem signedRem_correct (q j : ℕ) (hq : 0 < q) :
    (signedRem q j : ZMod q) = signedValue q j := by
  induction j with
  | zero => simp [signedRem, signedValue, ZMod.natCast_mod]
  | succ j ih =>
    have hlt := Nat.mod_lt ((j + 1) * signedRem q j) hq
    simp only [signedRem, ZMod.natCast_mod, Nat.cast_sub (by omega :
      ((j + 1) * signedRem q j) % q ≤ 1 + q), Nat.cast_add, Nat.cast_one,
      ZMod.natCast_self, add_zero, Nat.cast_mul, ih, signed_succ]


-- Compute intermediate values for 24-step blocks. The elaborator may generate
-- the list, but checkChain verifies every value in the kernel.
private def checkpoints (q : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | count+1, remaining, start, x =>
    let size := min 24 remaining
    let v := ((List.range size).foldl (fun y k => (1+q-((start+k+1)*y)%q)%q) x)
    (size, v) :: checkpoints q count (remaining-size) (start+size) v

private def advance (q start x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => (1+q-((start+k+1)*advance q start x k)%q)%q

private theorem advance_correct (q start steps : ℕ) :
    advance q start (signedRem q start) steps = signedRem q (start+steps) := by
  induction steps with
  | zero => rfl
  | succ k ih =>
    change (1 + q - ((start+k+1) * advance q start (signedRem q start) k) % q) % q = _
    rw [ih]
    rfl

private def checkChain (q target final : ℕ) :
    List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], start, x => (start == target) && (x == final)
  | (k,y)::rest, start, x =>
    (advance q start x k == y) && checkChain q target final rest (start+k) y

private theorem checkChain_correct (q target final : ℕ) (points : List (ℕ × ℕ))
    (start x : ℕ) (hx : x = signedRem q start)
    (checked : checkChain q target final points start x = true) :
    signedRem q target = final := by
  induction points generalizing start x with
  | nil =>
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at checked
    exact checked.1 ▸ (hx.symm.trans checked.2)
  | cons p rest ih =>
    obtain ⟨k,y⟩ := p
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at checked
    apply ih (start+k) y _ checked.2
    rw [← checked.1, hx, advance_correct]

private def index4 (i j k l : ℕ) := 3 * (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) + 1

private def phaseOK (q M i j k l r v : ℕ) : Bool :=
  decide (q.Prime ∧ q % 2 = 1 ∧ r < q ∧
    (25 : ZMod q)^M = 1 ∧ (49 : ZMod q)^M = 1 ∧
    (169 : ZMod q)^M = 1 ∧ (289 : ZMod q)^M = 1 ∧
    (3 : ZMod q) * (25^i * 49^j * 169^k * 289^l) + 1 = (r : ZMod q) ∧
    (v : ZMod q) ≠ 0 ∧ (v : ZMod q) ^ (q / 2) ≠ 1)

private theorem class_forbidden (q M ei ej ek el r v i j k l a : ℕ)
    (hv : signedRem q r = v) (test : phaseOK q M ei ej ek el r v = true)
    (hi : i % M = ei) (hj : j % M = ej) (hk : k % M = ek) (hl : l % M = el) :
    numDerangements (index4 i j k l) ≠ a ^ 2 := by
  simp only [phaseOK, decide_eq_true_eq] at test
  obtain ⟨prime, odd, bound, p5, p7, p13, p17, target, nonzero, nonresidue⟩ := test
  let : Fact q.Prime := ⟨prime⟩
  have eq : ((index4 i j k l : ℕ) : ZMod q) = (r : ZMod q) := by
    unfold index4
    push_cast
    rw [pow_eq_pow_mod i p5, pow_eq_pow_mod j p7, pow_eq_pow_mod k p13, pow_eq_pow_mod l p17,
      hi, hj, hk, hl]
    exact target
  have hr : index4 i j k l % q = r :=
    ((ZMod.natCast_eq_natCast_iff' _ _ _).mp eq).trans (Nat.mod_eq_of_lt bound)
  have he : Even (index4 i j k l) := by
    unfold index4
    exact (Odd.mul (by decide : Odd 3)
      ((((Odd.pow (by decide : Odd 25)).mul (Odd.pow (by decide : Odd 49))).mul
          (Odd.pow (by decide : Odd 169))).mul (Odd.pow (by decide : Odd 289)))).add_odd (by decide : Odd 1)
  intro hs
  have h : (a : ZMod q)^2 = (v : ZMod q) := by
    calc
      (a : ZMod q)^2 = signedValue q (index4 i j k l) := by
        simp only [signedValue, he.neg_one_pow, one_mul, hs, Nat.cast_pow]
      _ = signedValue q r := (signed_period q _).trans (congrArg _ hr)
      _ = (v : ZMod q) := hv ▸ (signedRem_correct q r prime.pos).symm
  have ha : (a : ZMod q) ≠ 0 := by
    intro zero
    exact nonzero (by simpa [zero] using h.symm)
  apply nonresidue
  rw [← h, ← pow_mul, show 2 * (q / 2) = q - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one ha

private theorem primeBelow (q bound : ℕ) (two : 2 ≤ q) (hs : q < bound * bound)
    (h : ∀ m : Fin bound, 2 ≤ m.val → ¬ m.val ∣ q) : q.Prime :=
  Nat.prime_def_le_sqrt.mpr ⟨two, fun m hm hM => h ⟨m, lt_of_le_of_lt hM (Nat.sqrt_lt.mpr hs)⟩ hm⟩

private def readBits : List (Bool × ℕ) → ℕ
  | [] => 0
  | (flag,_) :: rest => 2 * readBits rest + (if flag then 1 else 0)

private def resultOf : List (Bool × ℕ) → ℕ
  | [] => 1
  | (_,v) :: _ => v

private def goodBits (q b : ℕ) : List (Bool × ℕ) → Bool
  | [] => true
  | (flag,v) :: rest =>
    ((resultOf rest * resultOf rest * (if flag then b else 1)) % q == v) && goodBits q b rest

private theorem certifiedPower (q b : ℕ) (bits : List (Bool × ℕ)) (h : goodBits q b bits = true) :
    (b : ZMod q) ^ (readBits bits) = ((resultOf bits : ℕ) : ZMod q) := by
  induction bits with
  | nil => simp [readBits, resultOf]
  | cons hd rest ih =>
    obtain ⟨flag,v⟩ := hd
    simp only [goodBits, Bool.and_eq_true, beq_iff_eq] at h
    have step := congrArg (fun n : ℕ => (n : ZMod q)) h.1
    rw [ZMod.natCast_mod] at step
    cases flag <;> simp only [Bool.false_eq_true, if_false, ite_true, mul_one, Nat.cast_mul] at step ⊢
    · simpa only [readBits, Bool.false_eq_true, if_false, Nat.add_zero, Nat.mul_comm 2 _, pow_mul,
        ih h.2, pow_two, resultOf] using step
    · simpa only [readBits, ite_true, pow_succ, Nat.mul_comm 2 _, pow_mul, ih h.2, pow_two, pow_zero, one_mul,
        resultOf] using step

private theorem modPow0 : (25 : ZMod 66529) ^ 166320 = (1 : ZMod 66529) :=
  certifiedPower 66529 25 [(false,1), (false,1), (false,66528), (false,14520), (true,33088), (true,4764), (false,29827), (true,20735), (true,42131), (false,48460), (false,51744), (true,38557), (false,26514), (false,5257), (false,29928), (true,52391), (false,625), (true,25)] (by decide +kernel)

private theorem modPow1 : (49 : ZMod 66529) ^ 166320 = (1 : ZMod 66529) :=
  certifiedPower 66529 49 [(false,1), (false,1), (false,1), (false,1), (true,1), (true,9504), (false,36304), (true,27322), (true,35577), (false,43891), (false,38808), (true,37382), (false,11444), (false,42799), (false,34577), (true,59644), (false,2401), (true,49)] (by decide +kernel)

private theorem modPow2 : (169 : ZMod 66529) ^ 166320 = (1 : ZMod 66529) :=
  certifiedPower 66529 169 [(false,1), (false,66528), (false,14520), (false,33441), (true,17871), (true,53827), (false,34823), (true,51871), (true,47794), (false,52562), (false,42307), (true,26853), (false,33343), (false,18234), (false,16065), (true,25325), (false,28561), (true,169)] (by decide +kernel)

private theorem modPow3 : (289 : ZMod 66529) ^ 166320 = (1 : ZMod 66529) :=
  certifiedPower 66529 289 [(false,1), (false,1), (false,66528), (false,52009), (true,34678), (true,43395), (false,51132), (true,46729), (true,24467), (false,60171), (false,1588), (true,28870), (false,30854), (false,30600), (false,58035), (true,8942), (false,16992), (true,289)] (by decide +kernel)

private theorem modPow4 : (25 : ZMod 66529) ^ 116782 = (61851 : ZMod 66529) :=
  certifiedPower 66529 25 [(false,61851), (true,24007), (true,12100), (true,66507), (false,28941), (true,51455), (false,52919), (false,54459), (false,62966), (false,56122), (false,19899), (true,30691), (false,54911), (false,16062), (true,12107), (true,15625), (true,25)] (by decide +kernel)

private theorem modPow5 : (49 : ZMod 66529) ^ 64742 = (34287 : ZMod 66529) :=
  certifiedPower 66529 49 [(false,34287), (true,6634), (true,6475), (false,61996), (false,64252), (true,26592), (true,58720), (true,58078), (false,64564), (false,61332), (true,11800), (true,39635), (true,44646), (true,34836), (true,51120), (true,49)] (by decide +kernel)

private theorem modPow6 : (169 : ZMod 66529) ^ 138866 = (16143 : ZMod 66529) :=
  certifiedPower 66529 169 [(false,16143), (true,32660), (false,1028), (false,19557), (true,53488), (true,58622), (true,53465), (false,22357), (false,60668), (true,65759), (true,46914), (true,60358), (true,40219), (false,5444), (false,16963), (false,18652), (false,28561), (true,169)] (by decide +kernel)

private theorem modPow7 : (289 : ZMod 66529) ^ 144544 = (28812 : ZMod 66529) :=
  certifiedPower 66529 289 [(false,28812), (false,18851), (false,36108), (false,34871), (false,12537), (true,4694), (false,61994), (true,43984), (false,48204), (false,20721), (true,41941), (false,7354), (true,3783), (true,41705), (false,36639), (false,58733), (false,16992), (true,289)] (by decide +kernel)

private theorem modPow8 : (23850 : ZMod 66529) ^ 33264 = (66528 : ZMod 66529) :=
  certifiedPower 66529 23850 [(false,66528), (false,52009), (false,31851), (false,53626), (true,29553), (true,62546), (true,32863), (true,6130), (true,59897), (false,36108), (false,31658), (false,13896), (false,36386), (false,2913), (false,66079), (true,23850)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem phase0 : phaseOK 66529 166320 116782 64742 138866 144544 4741 23850 = true := by
  simp only [phaseOK, decide_eq_true_eq]
  refine ⟨primeBelow 66529 258 (by decide) (by decide) (by decide +kernel), by decide, by decide, modPow0, modPow1, modPow2, modPow3, ?_, by decide, ?_⟩
  · rw [modPow4, modPow5, modPow6, modPow7]
    decide
  · change (23850 : ZMod 66529) ^ 33264 ≠ 1
    rw [modPow8]
    decide

private theorem modPow9 : (25 : ZMod 55441) ^ 166320 = (1 : ZMod 55441) :=
  certifiedPower 55441 25 [(false,1), (false,1), (false,1), (false,55440), (true,41001), (true,30564), (false,42768), (true,5248), (true,28254), (false,43527), (false,52088), (true,54737), (false,42668), (false,5752), (false,54285), (true,8009), (false,625), (true,25)] (by decide +kernel)

private theorem modPow10 : (49 : ZMod 55441) ^ 166320 = (1 : ZMod 55441) :=
  certifiedPower 55441 49 [(false,1), (false,1), (false,1), (false,55440), (true,41001), (true,53512), (false,870), (true,1290), (true,48779), (false,35709), (false,17425), (true,21646), (false,16633), (false,2200), (false,50234), (true,3354), (false,2401), (true,49)] (by decide +kernel)

private theorem modPow11 : (169 : ZMod 55441) ^ 166320 = (1 : ZMod 55441) :=
  certifiedPower 55441 169 [(false,1), (false,1), (false,1), (false,55440), (true,41001), (true,52215), (false,33462), (true,51766), (true,12830), (false,7199), (false,33552), (true,25132), (false,55177), (false,44397), (false,38613), (true,10069), (false,28561), (true,169)] (by decide +kernel)

private theorem modPow12 : (289 : ZMod 55441) ^ 166320 = (1 : ZMod 55441) :=
  certifiedPower 55441 289 [(false,1), (false,1), (false,1), (false,1), (true,1), (true,42396), (false,38092), (true,31524), (true,33012), (false,30969), (false,51976), (true,41581), (false,21198), (false,6707), (false,45207), (true,24779), (false,28080), (true,289)] (by decide +kernel)

private theorem modPow13 : (25 : ZMod 55441) ^ 41892 = (50710 : ZMod 55441) :=
  certifiedPower 55441 25 [(false,50710), (false,13261), (true,3365), (false,862), (false,9819), (true,31822), (false,31565), (true,14628), (true,27057), (true,54737), (false,42668), (false,5752), (false,54285), (true,8009), (false,625), (true,25)] (by decide +kernel)

private theorem modPow14 : (49 : ZMod 55441) ^ 104173 = (3697 : ZMod 55441) :=
  certifiedPower 55441 49 [(true,3697), (false,22088), (true,49152), (true,30757), (false,29267), (true,52710), (true,30472), (true,53354), (false,41890), (true,15547), (true,52822), (false,46252), (true,5147), (false,27659), (false,53464), (true,6767), (true,49)] (by decide +kernel)

private theorem modPow15 : (169 : ZMod 55441) ^ 123335 = (43538 : ZMod 55441) :=
  certifiedPower 55441 169 [(true,43538), (true,19771), (true,13475), (false,33499), (false,29744), (false,32539), (true,16567), (true,34145), (true,51877), (false,53983), (false,6668), (false,32684), (false,10200), (true,42005), (true,8242), (true,3442), (true,169)] (by decide +kernel)

private theorem modPow16 : (289 : ZMod 55441) ^ 25565 = (36496 : ZMod 55441) :=
  certifiedPower 55441 289 [(true,36496), (false,25791), (true,12659), (true,36197), (true,383), (false,17277), (true,1703), (true,37224), (true,16236), (true,5948), (false,8182), (false,35424), (false,9242), (true,20734), (true,289)] (by decide +kernel)

private theorem modPow17 : (8286 : ZMod 55441) ^ 27720 = (55440 : ZMod 55441) :=
  certifiedPower 55441 8286 [(false,55440), (false,14440), (false,2677), (true,37529), (false,7903), (false,14851), (true,11256), (false,23097), (false,18943), (false,19464), (true,26296), (true,4723), (false,42780), (true,45685), (true,8286)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem phase1 : phaseOK 55441 166320 41892 104173 123335 25565 33943 8286 = true := by
  simp only [phaseOK, decide_eq_true_eq]
  refine ⟨primeBelow 55441 236 (by decide) (by decide) (by decide +kernel), by decide, by decide, modPow9, modPow10, modPow11, modPow12, ?_, by decide, ?_⟩
  · rw [modPow13, modPow14, modPow15, modPow16]
    decide
  · change (8286 : ZMod 55441) ^ 27720 ≠ 1
    rw [modPow17]
    decide

private theorem modPow18 : (25 : ZMod 66529) ^ 27893 = (13692 : ZMod 66529) :=
  certifiedPower 66529 25 [(true,13692), (false,62755), (true,42700), (false,27767), (true,50342), (true,11184), (true,38787), (true,34001), (false,28654), (false,15739), (true,44775), (true,59188), (false,45724), (true,15625), (true,25)] (by decide +kernel)

private theorem modPow19 : (49 : ZMod 66529) ^ 36182 = (7418 : ZMod 66529) :=
  certifiedPower 66529 49 [(false,7418), (true,41081), (true,37163), (false,61183), (true,47107), (false,42949), (true,6014), (false,61561), (true,27890), (false,48638), (true,24745), (true,16827), (false,43739), (false,43307), (false,2401), (true,49)] (by decide +kernel)

private theorem modPow20 : (169 : ZMod 66529) ^ 46519 = (17733 : ZMod 66529) :=
  certifiedPower 66529 169 [(true,17733), (true,62331), (true,31852), (false,55511), (true,65680), (true,40674), (false,46972), (true,13786), (true,33592), (false,51291), (true,25407), (false,58791), (true,53825), (true,25325), (false,28561), (true,169)] (by decide +kernel)

private theorem modPow21 : (289 : ZMod 66529) ^ 33358 = (41647 : ZMod 66529) :=
  certifiedPower 66529 289 [(false,41647), (true,4140), (true,3630), (true,24454), (false,993), (false,8504), (true,22616), (false,40522), (false,8734), (true,17604), (false,54433), (false,60688), (false,36639), (false,58733), (false,16992), (true,289)] (by decide +kernel)

private theorem modPow22 : (48445 : ZMod 66529) ^ 33264 = (66528 : ZMod 66529) :=
  certifiedPower 66529 48445 [(false,66528), (false,14520), (false,33088), (false,23820), (true,5037), (true,954), (true,36429), (true,48798), (true,38409), (false,17082), (false,15212), (false,13145), (false,56552), (false,4444), (false,41021), (true,48445)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem phase2 : phaseOK 66529 166320 27893 36182 46519 33358 37689 48445 = true := by
  simp only [phaseOK, decide_eq_true_eq]
  refine ⟨primeBelow 66529 258 (by decide) (by decide) (by decide +kernel), by decide, by decide, modPow0, modPow1, modPow2, modPow3, ?_, by decide, ?_⟩
  · rw [modPow18, modPow19, modPow20, modPow21]
    decide
  · change (48445 : ZMod 66529) ^ 33264 ≠ 1
    rw [modPow22]
    decide

private theorem modPow23 : (25 : ZMod 332641) ^ 166320 = (1 : ZMod 332641) :=
  certifiedPower 332641 25 [(false,1), (false,1), (false,332640), (false,198912), (true,221275), (true,265815), (false,64036), (true,36537), (true,78757), (false,279712), (false,52891), (true,23676), (false,175706), (false,310675), (false,60619), (true,119036), (false,625), (true,25)] (by decide +kernel)

private theorem modPow24 : (49 : ZMod 332641) ^ 166320 = (1 : ZMod 332641) :=
  certifiedPower 332641 49 [(false,1), (false,1), (false,332640), (false,133729), (true,139038), (true,314801), (false,157922), (true,207552), (true,284172), (false,64834), (false,78555), (true,127002), (false,284897), (false,130515), (false,312214), (true,63040), (false,2401), (true,49)] (by decide +kernel)

private theorem modPow25 : (169 : ZMod 332641) ^ 166320 = (1 : ZMod 332641) :=
  certifiedPower 332641 169 [(false,1), (false,1), (false,332640), (false,133729), (true,193603), (true,294072), (false,12425), (true,249663), (true,115146), (false,62010), (false,249193), (true,20381), (false,272829), (false,273946), (false,155422), (true,86373), (false,28561), (true,169)] (by decide +kernel)

private theorem modPow26 : (289 : ZMod 332641) ^ 166320 = (1 : ZMod 332641) :=
  certifiedPower 332641 289 [(false,1), (false,1), (false,332640), (false,133729), (true,193603), (true,205598), (false,148141), (true,33731), (true,47026), (false,74670), (false,48841), (true,332420), (false,312530), (false,112133), (false,212235), (true,167720), (false,83521), (true,289)] (by decide +kernel)

private theorem modPow27 : (25 : ZMod 332641) ^ 73704 = (244355 : ZMod 332641) :=
  certifiedPower 332641 25 [(false,244355), (false,165508), (false,286366), (true,275418), (false,282636), (true,39912), (true,83672), (true,326082), (true,11777), (true,224290), (true,173353), (true,54186), (true,281035), (false,141669), (false,57984), (false,625), (true,25)] (by decide +kernel)

private theorem modPow28 : (49 : ZMod 332641) ^ 129554 = (169701 : ZMod 332641) :=
  certifiedPower 332641 49 [(false,169701), (true,259107), (false,174302), (false,208272), (true,207826), (false,232696), (false,187877), (false,18416), (false,38917), (true,186592), (false,99976), (true,195980), (true,306098), (true,267872), (true,7385), (true,117649), (true,49)] (by decide +kernel)

private theorem modPow29 : (169 : ZMod 332641) ^ 48593 = (313284 : ZMod 332641) :=
  certifiedPower 332641 169 [(true,313284), (false,46155), (false,135222), (false,24601), (true,258657), (false,264833), (true,306998), (true,313533), (true,3890), (false,43908), (true,313158), (true,120163), (true,320320), (true,86373), (false,28561), (true,169)] (by decide +kernel)

private theorem modPow30 : (289 : ZMod 332641) ^ 145698 = (320216 : ZMod 332641) :=
  certifiedPower 332641 289 [(false,320216), (true,6157), (false,143960), (false,120070), (false,102349), (true,24715), (false,160217), (false,57280), (true,322321), (false,166507), (false,60318), (true,322549), (true,63210), (true,62240), (false,2663), (false,275671), (false,83521), (true,289)] (by decide +kernel)

private theorem modPow31 : (135699 : ZMod 332641) ^ 166320 = (332640 : ZMod 332641) :=
  certifiedPower 332641 135699 [(false,332640), (false,198912), (false,221275), (false,1489), (true,317701), (true,270442), (false,133897), (true,5392), (true,202312), (false,294996), (false,313776), (true,177640), (false,318318), (false,97585), (false,256015), (true,95938), (false,210764), (true,135699)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem phase3 : phaseOK 332641 166320 73704 129554 48593 145698 238636 135699 = true := by
  simp only [phaseOK, decide_eq_true_eq]
  refine ⟨primeBelow 332641 577 (by decide) (by decide) (by decide +kernel), by decide, by decide, modPow23, modPow24, modPow25, modPow26, ?_, by decide, ?_⟩
  · rw [modPow27, modPow28, modPow29, modPow30]
    decide
  · change (135699 : ZMod 332641) ^ 166320 ≠ 1
    rw [modPow31]
    decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v0part0 : signedRem 66529 1536 = 2442 :=
  checkChain_correct 66529 1536 2442
    (by exact eval% checkpoints 66529 64 1536 0 1) 0 1 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v0part1 : signedRem 66529 3072 = 20860 :=
  checkChain_correct 66529 3072 20860
    (by exact eval% checkpoints 66529 64 1536 1536 2442) 1536 2442 v0part0.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v0part2 : signedRem 66529 4608 = 37926 :=
  checkChain_correct 66529 4608 37926
    (by exact eval% checkpoints 66529 64 1536 3072 20860) 3072 20860 v0part1.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem value0 : signedRem 66529 4741 = 23850 :=
  checkChain_correct 66529 4741 23850
    (by exact eval% checkpoints 66529 6 133 4608 37926) 4608 37926 v0part2.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part0 : signedRem 55441 1536 = 35182 :=
  checkChain_correct 55441 1536 35182
    (by exact eval% checkpoints 55441 64 1536 0 1) 0 1 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part1 : signedRem 55441 3072 = 40982 :=
  checkChain_correct 55441 3072 40982
    (by exact eval% checkpoints 55441 64 1536 1536 35182) 1536 35182 v1part0.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part2 : signedRem 55441 4608 = 36753 :=
  checkChain_correct 55441 4608 36753
    (by exact eval% checkpoints 55441 64 1536 3072 40982) 3072 40982 v1part1.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part3 : signedRem 55441 6144 = 18016 :=
  checkChain_correct 55441 6144 18016
    (by exact eval% checkpoints 55441 64 1536 4608 36753) 4608 36753 v1part2.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part4 : signedRem 55441 7680 = 14341 :=
  checkChain_correct 55441 7680 14341
    (by exact eval% checkpoints 55441 64 1536 6144 18016) 6144 18016 v1part3.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part5 : signedRem 55441 9216 = 11900 :=
  checkChain_correct 55441 9216 11900
    (by exact eval% checkpoints 55441 64 1536 7680 14341) 7680 14341 v1part4.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part6 : signedRem 55441 10752 = 39563 :=
  checkChain_correct 55441 10752 39563
    (by exact eval% checkpoints 55441 64 1536 9216 11900) 9216 11900 v1part5.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part7 : signedRem 55441 12288 = 52744 :=
  checkChain_correct 55441 12288 52744
    (by exact eval% checkpoints 55441 64 1536 10752 39563) 10752 39563 v1part6.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part8 : signedRem 55441 13824 = 40903 :=
  checkChain_correct 55441 13824 40903
    (by exact eval% checkpoints 55441 64 1536 12288 52744) 12288 52744 v1part7.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part9 : signedRem 55441 15360 = 27000 :=
  checkChain_correct 55441 15360 27000
    (by exact eval% checkpoints 55441 64 1536 13824 40903) 13824 40903 v1part8.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part10 : signedRem 55441 16896 = 9746 :=
  checkChain_correct 55441 16896 9746
    (by exact eval% checkpoints 55441 64 1536 15360 27000) 15360 27000 v1part9.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part11 : signedRem 55441 18432 = 16871 :=
  checkChain_correct 55441 18432 16871
    (by exact eval% checkpoints 55441 64 1536 16896 9746) 16896 9746 v1part10.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part12 : signedRem 55441 19968 = 22124 :=
  checkChain_correct 55441 19968 22124
    (by exact eval% checkpoints 55441 64 1536 18432 16871) 18432 16871 v1part11.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part13 : signedRem 55441 21504 = 53864 :=
  checkChain_correct 55441 21504 53864
    (by exact eval% checkpoints 55441 64 1536 19968 22124) 19968 22124 v1part12.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part14 : signedRem 55441 23040 = 34507 :=
  checkChain_correct 55441 23040 34507
    (by exact eval% checkpoints 55441 64 1536 21504 53864) 21504 53864 v1part13.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part15 : signedRem 55441 24576 = 52340 :=
  checkChain_correct 55441 24576 52340
    (by exact eval% checkpoints 55441 64 1536 23040 34507) 23040 34507 v1part14.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part16 : signedRem 55441 26112 = 42523 :=
  checkChain_correct 55441 26112 42523
    (by exact eval% checkpoints 55441 64 1536 24576 52340) 24576 52340 v1part15.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part17 : signedRem 55441 27648 = 51265 :=
  checkChain_correct 55441 27648 51265
    (by exact eval% checkpoints 55441 64 1536 26112 42523) 26112 42523 v1part16.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part18 : signedRem 55441 29184 = 28166 :=
  checkChain_correct 55441 29184 28166
    (by exact eval% checkpoints 55441 64 1536 27648 51265) 27648 51265 v1part17.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part19 : signedRem 55441 30720 = 50196 :=
  checkChain_correct 55441 30720 50196
    (by exact eval% checkpoints 55441 64 1536 29184 28166) 29184 28166 v1part18.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part20 : signedRem 55441 32256 = 32754 :=
  checkChain_correct 55441 32256 32754
    (by exact eval% checkpoints 55441 64 1536 30720 50196) 30720 50196 v1part19.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v1part21 : signedRem 55441 33792 = 42309 :=
  checkChain_correct 55441 33792 42309
    (by exact eval% checkpoints 55441 64 1536 32256 32754) 32256 32754 v1part20.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem value1 : signedRem 55441 33943 = 8286 :=
  checkChain_correct 55441 33943 8286
    (by exact eval% checkpoints 55441 7 151 33792 42309) 33792 42309 v1part21.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part0 : signedRem 66529 1536 = 2442 :=
  checkChain_correct 66529 1536 2442
    (by exact eval% checkpoints 66529 64 1536 0 1) 0 1 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part1 : signedRem 66529 3072 = 20860 :=
  checkChain_correct 66529 3072 20860
    (by exact eval% checkpoints 66529 64 1536 1536 2442) 1536 2442 v2part0.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part2 : signedRem 66529 4608 = 37926 :=
  checkChain_correct 66529 4608 37926
    (by exact eval% checkpoints 66529 64 1536 3072 20860) 3072 20860 v2part1.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part3 : signedRem 66529 6144 = 10060 :=
  checkChain_correct 66529 6144 10060
    (by exact eval% checkpoints 66529 64 1536 4608 37926) 4608 37926 v2part2.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part4 : signedRem 66529 7680 = 65393 :=
  checkChain_correct 66529 7680 65393
    (by exact eval% checkpoints 66529 64 1536 6144 10060) 6144 10060 v2part3.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part5 : signedRem 66529 9216 = 15580 :=
  checkChain_correct 66529 9216 15580
    (by exact eval% checkpoints 66529 64 1536 7680 65393) 7680 65393 v2part4.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part6 : signedRem 66529 10752 = 3957 :=
  checkChain_correct 66529 10752 3957
    (by exact eval% checkpoints 66529 64 1536 9216 15580) 9216 15580 v2part5.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part7 : signedRem 66529 12288 = 15308 :=
  checkChain_correct 66529 12288 15308
    (by exact eval% checkpoints 66529 64 1536 10752 3957) 10752 3957 v2part6.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part8 : signedRem 66529 13824 = 30824 :=
  checkChain_correct 66529 13824 30824
    (by exact eval% checkpoints 66529 64 1536 12288 15308) 12288 15308 v2part7.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part9 : signedRem 66529 15360 = 47560 :=
  checkChain_correct 66529 15360 47560
    (by exact eval% checkpoints 66529 64 1536 13824 30824) 13824 30824 v2part8.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part10 : signedRem 66529 16896 = 58613 :=
  checkChain_correct 66529 16896 58613
    (by exact eval% checkpoints 66529 64 1536 15360 47560) 15360 47560 v2part9.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part11 : signedRem 66529 18432 = 20854 :=
  checkChain_correct 66529 18432 20854
    (by exact eval% checkpoints 66529 64 1536 16896 58613) 16896 58613 v2part10.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part12 : signedRem 66529 19968 = 7956 :=
  checkChain_correct 66529 19968 7956
    (by exact eval% checkpoints 66529 64 1536 18432 20854) 18432 20854 v2part11.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part13 : signedRem 66529 21504 = 21711 :=
  checkChain_correct 66529 21504 21711
    (by exact eval% checkpoints 66529 64 1536 19968 7956) 19968 7956 v2part12.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part14 : signedRem 66529 23040 = 59860 :=
  checkChain_correct 66529 23040 59860
    (by exact eval% checkpoints 66529 64 1536 21504 21711) 21504 21711 v2part13.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part15 : signedRem 66529 24576 = 22688 :=
  checkChain_correct 66529 24576 22688
    (by exact eval% checkpoints 66529 64 1536 23040 59860) 23040 59860 v2part14.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part16 : signedRem 66529 26112 = 18977 :=
  checkChain_correct 66529 26112 18977
    (by exact eval% checkpoints 66529 64 1536 24576 22688) 24576 22688 v2part15.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part17 : signedRem 66529 27648 = 46737 :=
  checkChain_correct 66529 27648 46737
    (by exact eval% checkpoints 66529 64 1536 26112 18977) 26112 18977 v2part16.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part18 : signedRem 66529 29184 = 62211 :=
  checkChain_correct 66529 29184 62211
    (by exact eval% checkpoints 66529 64 1536 27648 46737) 27648 46737 v2part17.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part19 : signedRem 66529 30720 = 47113 :=
  checkChain_correct 66529 30720 47113
    (by exact eval% checkpoints 66529 64 1536 29184 62211) 29184 62211 v2part18.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part20 : signedRem 66529 32256 = 34515 :=
  checkChain_correct 66529 32256 34515
    (by exact eval% checkpoints 66529 64 1536 30720 47113) 30720 47113 v2part19.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part21 : signedRem 66529 33792 = 65866 :=
  checkChain_correct 66529 33792 65866
    (by exact eval% checkpoints 66529 64 1536 32256 34515) 32256 34515 v2part20.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part22 : signedRem 66529 35328 = 5975 :=
  checkChain_correct 66529 35328 5975
    (by exact eval% checkpoints 66529 64 1536 33792 65866) 33792 65866 v2part21.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v2part23 : signedRem 66529 36864 = 51993 :=
  checkChain_correct 66529 36864 51993
    (by exact eval% checkpoints 66529 64 1536 35328 5975) 35328 5975 v2part22.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem value2 : signedRem 66529 37689 = 48445 :=
  checkChain_correct 66529 37689 48445
    (by exact eval% checkpoints 66529 35 825 36864 51993) 36864 51993 v2part23.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part0 : signedRem 332641 1536 = 274316 :=
  checkChain_correct 332641 1536 274316
    (by exact eval% checkpoints 332641 64 1536 0 1) 0 1 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part1 : signedRem 332641 3072 = 100502 :=
  checkChain_correct 332641 3072 100502
    (by exact eval% checkpoints 332641 64 1536 1536 274316) 1536 274316 v3part0.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part2 : signedRem 332641 4608 = 209248 :=
  checkChain_correct 332641 4608 209248
    (by exact eval% checkpoints 332641 64 1536 3072 100502) 3072 100502 v3part1.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part3 : signedRem 332641 6144 = 255899 :=
  checkChain_correct 332641 6144 255899
    (by exact eval% checkpoints 332641 64 1536 4608 209248) 4608 209248 v3part2.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part4 : signedRem 332641 7680 = 262295 :=
  checkChain_correct 332641 7680 262295
    (by exact eval% checkpoints 332641 64 1536 6144 255899) 6144 255899 v3part3.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part5 : signedRem 332641 9216 = 99568 :=
  checkChain_correct 332641 9216 99568
    (by exact eval% checkpoints 332641 64 1536 7680 262295) 7680 262295 v3part4.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part6 : signedRem 332641 10752 = 7152 :=
  checkChain_correct 332641 10752 7152
    (by exact eval% checkpoints 332641 64 1536 9216 99568) 9216 99568 v3part5.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part7 : signedRem 332641 12288 = 313595 :=
  checkChain_correct 332641 12288 313595
    (by exact eval% checkpoints 332641 64 1536 10752 7152) 10752 7152 v3part6.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part8 : signedRem 332641 13824 = 165800 :=
  checkChain_correct 332641 13824 165800
    (by exact eval% checkpoints 332641 64 1536 12288 313595) 12288 313595 v3part7.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part9 : signedRem 332641 15360 = 124942 :=
  checkChain_correct 332641 15360 124942
    (by exact eval% checkpoints 332641 64 1536 13824 165800) 13824 165800 v3part8.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part10 : signedRem 332641 16896 = 10989 :=
  checkChain_correct 332641 16896 10989
    (by exact eval% checkpoints 332641 64 1536 15360 124942) 15360 124942 v3part9.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part11 : signedRem 332641 18432 = 175505 :=
  checkChain_correct 332641 18432 175505
    (by exact eval% checkpoints 332641 64 1536 16896 10989) 16896 10989 v3part10.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part12 : signedRem 332641 19968 = 207956 :=
  checkChain_correct 332641 19968 207956
    (by exact eval% checkpoints 332641 64 1536 18432 175505) 18432 175505 v3part11.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part13 : signedRem 332641 21504 = 86311 :=
  checkChain_correct 332641 21504 86311
    (by exact eval% checkpoints 332641 64 1536 19968 207956) 19968 207956 v3part12.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part14 : signedRem 332641 23040 = 215472 :=
  checkChain_correct 332641 23040 215472
    (by exact eval% checkpoints 332641 64 1536 21504 86311) 21504 86311 v3part13.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part15 : signedRem 332641 24576 = 125078 :=
  checkChain_correct 332641 24576 125078
    (by exact eval% checkpoints 332641 64 1536 23040 215472) 23040 215472 v3part14.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part16 : signedRem 332641 26112 = 263268 :=
  checkChain_correct 332641 26112 263268
    (by exact eval% checkpoints 332641 64 1536 24576 125078) 24576 125078 v3part15.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part17 : signedRem 332641 27648 = 325291 :=
  checkChain_correct 332641 27648 325291
    (by exact eval% checkpoints 332641 64 1536 26112 263268) 26112 263268 v3part16.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part18 : signedRem 332641 29184 = 26587 :=
  checkChain_correct 332641 29184 26587
    (by exact eval% checkpoints 332641 64 1536 27648 325291) 27648 325291 v3part17.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part19 : signedRem 332641 30720 = 325372 :=
  checkChain_correct 332641 30720 325372
    (by exact eval% checkpoints 332641 64 1536 29184 26587) 29184 26587 v3part18.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part20 : signedRem 332641 32256 = 36948 :=
  checkChain_correct 332641 32256 36948
    (by exact eval% checkpoints 332641 64 1536 30720 325372) 30720 325372 v3part19.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part21 : signedRem 332641 33792 = 160544 :=
  checkChain_correct 332641 33792 160544
    (by exact eval% checkpoints 332641 64 1536 32256 36948) 32256 36948 v3part20.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part22 : signedRem 332641 35328 = 24540 :=
  checkChain_correct 332641 35328 24540
    (by exact eval% checkpoints 332641 64 1536 33792 160544) 33792 160544 v3part21.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part23 : signedRem 332641 36864 = 107068 :=
  checkChain_correct 332641 36864 107068
    (by exact eval% checkpoints 332641 64 1536 35328 24540) 35328 24540 v3part22.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part24 : signedRem 332641 38400 = 287849 :=
  checkChain_correct 332641 38400 287849
    (by exact eval% checkpoints 332641 64 1536 36864 107068) 36864 107068 v3part23.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part25 : signedRem 332641 39936 = 98882 :=
  checkChain_correct 332641 39936 98882
    (by exact eval% checkpoints 332641 64 1536 38400 287849) 38400 287849 v3part24.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part26 : signedRem 332641 41472 = 306690 :=
  checkChain_correct 332641 41472 306690
    (by exact eval% checkpoints 332641 64 1536 39936 98882) 39936 98882 v3part25.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part27 : signedRem 332641 43008 = 218711 :=
  checkChain_correct 332641 43008 218711
    (by exact eval% checkpoints 332641 64 1536 41472 306690) 41472 306690 v3part26.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part28 : signedRem 332641 44544 = 164800 :=
  checkChain_correct 332641 44544 164800
    (by exact eval% checkpoints 332641 64 1536 43008 218711) 43008 218711 v3part27.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part29 : signedRem 332641 46080 = 135931 :=
  checkChain_correct 332641 46080 135931
    (by exact eval% checkpoints 332641 64 1536 44544 164800) 44544 164800 v3part28.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part30 : signedRem 332641 47616 = 225887 :=
  checkChain_correct 332641 47616 225887
    (by exact eval% checkpoints 332641 64 1536 46080 135931) 46080 135931 v3part29.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part31 : signedRem 332641 49152 = 35432 :=
  checkChain_correct 332641 49152 35432
    (by exact eval% checkpoints 332641 64 1536 47616 225887) 47616 225887 v3part30.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part32 : signedRem 332641 50688 = 39918 :=
  checkChain_correct 332641 50688 39918
    (by exact eval% checkpoints 332641 64 1536 49152 35432) 49152 35432 v3part31.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part33 : signedRem 332641 52224 = 320405 :=
  checkChain_correct 332641 52224 320405
    (by exact eval% checkpoints 332641 64 1536 50688 39918) 50688 39918 v3part32.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part34 : signedRem 332641 53760 = 29459 :=
  checkChain_correct 332641 53760 29459
    (by exact eval% checkpoints 332641 64 1536 52224 320405) 52224 320405 v3part33.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part35 : signedRem 332641 55296 = 318499 :=
  checkChain_correct 332641 55296 318499
    (by exact eval% checkpoints 332641 64 1536 53760 29459) 53760 29459 v3part34.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part36 : signedRem 332641 56832 = 290540 :=
  checkChain_correct 332641 56832 290540
    (by exact eval% checkpoints 332641 64 1536 55296 318499) 55296 318499 v3part35.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part37 : signedRem 332641 58368 = 234213 :=
  checkChain_correct 332641 58368 234213
    (by exact eval% checkpoints 332641 64 1536 56832 290540) 56832 290540 v3part36.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part38 : signedRem 332641 59904 = 19080 :=
  checkChain_correct 332641 59904 19080
    (by exact eval% checkpoints 332641 64 1536 58368 234213) 58368 234213 v3part37.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part39 : signedRem 332641 61440 = 303975 :=
  checkChain_correct 332641 61440 303975
    (by exact eval% checkpoints 332641 64 1536 59904 19080) 59904 19080 v3part38.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part40 : signedRem 332641 62976 = 261248 :=
  checkChain_correct 332641 62976 261248
    (by exact eval% checkpoints 332641 64 1536 61440 303975) 61440 303975 v3part39.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part41 : signedRem 332641 64512 = 217028 :=
  checkChain_correct 332641 64512 217028
    (by exact eval% checkpoints 332641 64 1536 62976 261248) 62976 261248 v3part40.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part42 : signedRem 332641 66048 = 132959 :=
  checkChain_correct 332641 66048 132959
    (by exact eval% checkpoints 332641 64 1536 64512 217028) 64512 217028 v3part41.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part43 : signedRem 332641 67584 = 70124 :=
  checkChain_correct 332641 67584 70124
    (by exact eval% checkpoints 332641 64 1536 66048 132959) 66048 132959 v3part42.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part44 : signedRem 332641 69120 = 154376 :=
  checkChain_correct 332641 69120 154376
    (by exact eval% checkpoints 332641 64 1536 67584 70124) 67584 70124 v3part43.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part45 : signedRem 332641 70656 = 234801 :=
  checkChain_correct 332641 70656 234801
    (by exact eval% checkpoints 332641 64 1536 69120 154376) 69120 154376 v3part44.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part46 : signedRem 332641 72192 = 99846 :=
  checkChain_correct 332641 72192 99846
    (by exact eval% checkpoints 332641 64 1536 70656 234801) 70656 234801 v3part45.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part47 : signedRem 332641 73728 = 15969 :=
  checkChain_correct 332641 73728 15969
    (by exact eval% checkpoints 332641 64 1536 72192 99846) 72192 99846 v3part46.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part48 : signedRem 332641 75264 = 18500 :=
  checkChain_correct 332641 75264 18500
    (by exact eval% checkpoints 332641 64 1536 73728 15969) 73728 15969 v3part47.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part49 : signedRem 332641 76800 = 220428 :=
  checkChain_correct 332641 76800 220428
    (by exact eval% checkpoints 332641 64 1536 75264 18500) 75264 18500 v3part48.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part50 : signedRem 332641 78336 = 213840 :=
  checkChain_correct 332641 78336 213840
    (by exact eval% checkpoints 332641 64 1536 76800 220428) 76800 220428 v3part49.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part51 : signedRem 332641 79872 = 9695 :=
  checkChain_correct 332641 79872 9695
    (by exact eval% checkpoints 332641 64 1536 78336 213840) 78336 213840 v3part50.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part52 : signedRem 332641 81408 = 222235 :=
  checkChain_correct 332641 81408 222235
    (by exact eval% checkpoints 332641 64 1536 79872 9695) 79872 9695 v3part51.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part53 : signedRem 332641 82944 = 230043 :=
  checkChain_correct 332641 82944 230043
    (by exact eval% checkpoints 332641 64 1536 81408 222235) 81408 222235 v3part52.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part54 : signedRem 332641 84480 = 54871 :=
  checkChain_correct 332641 84480 54871
    (by exact eval% checkpoints 332641 64 1536 82944 230043) 82944 230043 v3part53.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part55 : signedRem 332641 86016 = 169779 :=
  checkChain_correct 332641 86016 169779
    (by exact eval% checkpoints 332641 64 1536 84480 54871) 84480 54871 v3part54.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part56 : signedRem 332641 87552 = 249236 :=
  checkChain_correct 332641 87552 249236
    (by exact eval% checkpoints 332641 64 1536 86016 169779) 86016 169779 v3part55.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part57 : signedRem 332641 89088 = 119079 :=
  checkChain_correct 332641 89088 119079
    (by exact eval% checkpoints 332641 64 1536 87552 249236) 87552 249236 v3part56.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part58 : signedRem 332641 90624 = 192694 :=
  checkChain_correct 332641 90624 192694
    (by exact eval% checkpoints 332641 64 1536 89088 119079) 89088 119079 v3part57.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part59 : signedRem 332641 92160 = 192318 :=
  checkChain_correct 332641 92160 192318
    (by exact eval% checkpoints 332641 64 1536 90624 192694) 90624 192694 v3part58.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part60 : signedRem 332641 93696 = 41863 :=
  checkChain_correct 332641 93696 41863
    (by exact eval% checkpoints 332641 64 1536 92160 192318) 92160 192318 v3part59.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part61 : signedRem 332641 95232 = 63707 :=
  checkChain_correct 332641 95232 63707
    (by exact eval% checkpoints 332641 64 1536 93696 41863) 93696 41863 v3part60.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part62 : signedRem 332641 96768 = 316024 :=
  checkChain_correct 332641 96768 316024
    (by exact eval% checkpoints 332641 64 1536 95232 63707) 95232 63707 v3part61.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part63 : signedRem 332641 98304 = 80196 :=
  checkChain_correct 332641 98304 80196
    (by exact eval% checkpoints 332641 64 1536 96768 316024) 96768 316024 v3part62.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part64 : signedRem 332641 99840 = 298702 :=
  checkChain_correct 332641 99840 298702
    (by exact eval% checkpoints 332641 64 1536 98304 80196) 98304 80196 v3part63.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part65 : signedRem 332641 101376 = 269286 :=
  checkChain_correct 332641 101376 269286
    (by exact eval% checkpoints 332641 64 1536 99840 298702) 99840 298702 v3part64.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part66 : signedRem 332641 102912 = 11419 :=
  checkChain_correct 332641 102912 11419
    (by exact eval% checkpoints 332641 64 1536 101376 269286) 101376 269286 v3part65.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part67 : signedRem 332641 104448 = 189906 :=
  checkChain_correct 332641 104448 189906
    (by exact eval% checkpoints 332641 64 1536 102912 11419) 102912 11419 v3part66.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part68 : signedRem 332641 105984 = 320297 :=
  checkChain_correct 332641 105984 320297
    (by exact eval% checkpoints 332641 64 1536 104448 189906) 104448 189906 v3part67.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part69 : signedRem 332641 107520 = 137629 :=
  checkChain_correct 332641 107520 137629
    (by exact eval% checkpoints 332641 64 1536 105984 320297) 105984 320297 v3part68.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part70 : signedRem 332641 109056 = 211932 :=
  checkChain_correct 332641 109056 211932
    (by exact eval% checkpoints 332641 64 1536 107520 137629) 107520 137629 v3part69.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part71 : signedRem 332641 110592 = 202444 :=
  checkChain_correct 332641 110592 202444
    (by exact eval% checkpoints 332641 64 1536 109056 211932) 109056 211932 v3part70.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part72 : signedRem 332641 112128 = 276533 :=
  checkChain_correct 332641 112128 276533
    (by exact eval% checkpoints 332641 64 1536 110592 202444) 110592 202444 v3part71.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part73 : signedRem 332641 113664 = 261378 :=
  checkChain_correct 332641 113664 261378
    (by exact eval% checkpoints 332641 64 1536 112128 276533) 112128 276533 v3part72.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part74 : signedRem 332641 115200 = 101071 :=
  checkChain_correct 332641 115200 101071
    (by exact eval% checkpoints 332641 64 1536 113664 261378) 113664 261378 v3part73.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part75 : signedRem 332641 116736 = 182673 :=
  checkChain_correct 332641 116736 182673
    (by exact eval% checkpoints 332641 64 1536 115200 101071) 115200 101071 v3part74.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part76 : signedRem 332641 118272 = 42279 :=
  checkChain_correct 332641 118272 42279
    (by exact eval% checkpoints 332641 64 1536 116736 182673) 116736 182673 v3part75.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part77 : signedRem 332641 119808 = 106850 :=
  checkChain_correct 332641 119808 106850
    (by exact eval% checkpoints 332641 64 1536 118272 42279) 118272 42279 v3part76.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part78 : signedRem 332641 121344 = 211396 :=
  checkChain_correct 332641 121344 211396
    (by exact eval% checkpoints 332641 64 1536 119808 106850) 119808 106850 v3part77.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part79 : signedRem 332641 122880 = 263835 :=
  checkChain_correct 332641 122880 263835
    (by exact eval% checkpoints 332641 64 1536 121344 211396) 121344 211396 v3part78.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part80 : signedRem 332641 124416 = 246661 :=
  checkChain_correct 332641 124416 246661
    (by exact eval% checkpoints 332641 64 1536 122880 263835) 122880 263835 v3part79.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part81 : signedRem 332641 125952 = 269280 :=
  checkChain_correct 332641 125952 269280
    (by exact eval% checkpoints 332641 64 1536 124416 246661) 124416 246661 v3part80.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part82 : signedRem 332641 127488 = 266412 :=
  checkChain_correct 332641 127488 266412
    (by exact eval% checkpoints 332641 64 1536 125952 269280) 125952 269280 v3part81.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part83 : signedRem 332641 129024 = 114037 :=
  checkChain_correct 332641 129024 114037
    (by exact eval% checkpoints 332641 64 1536 127488 266412) 127488 266412 v3part82.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part84 : signedRem 332641 130560 = 324880 :=
  checkChain_correct 332641 130560 324880
    (by exact eval% checkpoints 332641 64 1536 129024 114037) 129024 114037 v3part83.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part85 : signedRem 332641 132096 = 314355 :=
  checkChain_correct 332641 132096 314355
    (by exact eval% checkpoints 332641 64 1536 130560 324880) 130560 324880 v3part84.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part86 : signedRem 332641 133632 = 248916 :=
  checkChain_correct 332641 133632 248916
    (by exact eval% checkpoints 332641 64 1536 132096 314355) 132096 314355 v3part85.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part87 : signedRem 332641 135168 = 235550 :=
  checkChain_correct 332641 135168 235550
    (by exact eval% checkpoints 332641 64 1536 133632 248916) 133632 248916 v3part86.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part88 : signedRem 332641 136704 = 8425 :=
  checkChain_correct 332641 136704 8425
    (by exact eval% checkpoints 332641 64 1536 135168 235550) 135168 235550 v3part87.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part89 : signedRem 332641 138240 = 92131 :=
  checkChain_correct 332641 138240 92131
    (by exact eval% checkpoints 332641 64 1536 136704 8425) 136704 8425 v3part88.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part90 : signedRem 332641 139776 = 278338 :=
  checkChain_correct 332641 139776 278338
    (by exact eval% checkpoints 332641 64 1536 138240 92131) 138240 92131 v3part89.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part91 : signedRem 332641 141312 = 158208 :=
  checkChain_correct 332641 141312 158208
    (by exact eval% checkpoints 332641 64 1536 139776 278338) 139776 278338 v3part90.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part92 : signedRem 332641 142848 = 280706 :=
  checkChain_correct 332641 142848 280706
    (by exact eval% checkpoints 332641 64 1536 141312 158208) 141312 158208 v3part91.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part93 : signedRem 332641 144384 = 130199 :=
  checkChain_correct 332641 144384 130199
    (by exact eval% checkpoints 332641 64 1536 142848 280706) 142848 280706 v3part92.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part94 : signedRem 332641 145920 = 191142 :=
  checkChain_correct 332641 145920 191142
    (by exact eval% checkpoints 332641 64 1536 144384 130199) 144384 130199 v3part93.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part95 : signedRem 332641 147456 = 181243 :=
  checkChain_correct 332641 147456 181243
    (by exact eval% checkpoints 332641 64 1536 145920 191142) 145920 191142 v3part94.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part96 : signedRem 332641 148992 = 127560 :=
  checkChain_correct 332641 148992 127560
    (by exact eval% checkpoints 332641 64 1536 147456 181243) 147456 181243 v3part95.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part97 : signedRem 332641 150528 = 133786 :=
  checkChain_correct 332641 150528 133786
    (by exact eval% checkpoints 332641 64 1536 148992 127560) 148992 127560 v3part96.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part98 : signedRem 332641 152064 = 168631 :=
  checkChain_correct 332641 152064 168631
    (by exact eval% checkpoints 332641 64 1536 150528 133786) 150528 133786 v3part97.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part99 : signedRem 332641 153600 = 58344 :=
  checkChain_correct 332641 153600 58344
    (by exact eval% checkpoints 332641 64 1536 152064 168631) 152064 168631 v3part98.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part100 : signedRem 332641 155136 = 210028 :=
  checkChain_correct 332641 155136 210028
    (by exact eval% checkpoints 332641 64 1536 153600 58344) 153600 58344 v3part99.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part101 : signedRem 332641 156672 = 117860 :=
  checkChain_correct 332641 156672 117860
    (by exact eval% checkpoints 332641 64 1536 155136 210028) 155136 210028 v3part100.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part102 : signedRem 332641 158208 = 18928 :=
  checkChain_correct 332641 158208 18928
    (by exact eval% checkpoints 332641 64 1536 156672 117860) 156672 117860 v3part101.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part103 : signedRem 332641 159744 = 112130 :=
  checkChain_correct 332641 159744 112130
    (by exact eval% checkpoints 332641 64 1536 158208 18928) 158208 18928 v3part102.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part104 : signedRem 332641 161280 = 82172 :=
  checkChain_correct 332641 161280 82172
    (by exact eval% checkpoints 332641 64 1536 159744 112130) 159744 112130 v3part103.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part105 : signedRem 332641 162816 = 21239 :=
  checkChain_correct 332641 162816 21239
    (by exact eval% checkpoints 332641 64 1536 161280 82172) 161280 82172 v3part104.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part106 : signedRem 332641 164352 = 9991 :=
  checkChain_correct 332641 164352 9991
    (by exact eval% checkpoints 332641 64 1536 162816 21239) 162816 21239 v3part105.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part107 : signedRem 332641 165888 = 160031 :=
  checkChain_correct 332641 165888 160031
    (by exact eval% checkpoints 332641 64 1536 164352 9991) 164352 9991 v3part106.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part108 : signedRem 332641 167424 = 101400 :=
  checkChain_correct 332641 167424 101400
    (by exact eval% checkpoints 332641 64 1536 165888 160031) 165888 160031 v3part107.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part109 : signedRem 332641 168960 = 73851 :=
  checkChain_correct 332641 168960 73851
    (by exact eval% checkpoints 332641 64 1536 167424 101400) 167424 101400 v3part108.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part110 : signedRem 332641 170496 = 31489 :=
  checkChain_correct 332641 170496 31489
    (by exact eval% checkpoints 332641 64 1536 168960 73851) 168960 73851 v3part109.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part111 : signedRem 332641 172032 = 89588 :=
  checkChain_correct 332641 172032 89588
    (by exact eval% checkpoints 332641 64 1536 170496 31489) 170496 31489 v3part110.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part112 : signedRem 332641 173568 = 141744 :=
  checkChain_correct 332641 173568 141744
    (by exact eval% checkpoints 332641 64 1536 172032 89588) 172032 89588 v3part111.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part113 : signedRem 332641 175104 = 215362 :=
  checkChain_correct 332641 175104 215362
    (by exact eval% checkpoints 332641 64 1536 173568 141744) 173568 141744 v3part112.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part114 : signedRem 332641 176640 = 276576 :=
  checkChain_correct 332641 176640 276576
    (by exact eval% checkpoints 332641 64 1536 175104 215362) 175104 215362 v3part113.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part115 : signedRem 332641 178176 = 32028 :=
  checkChain_correct 332641 178176 32028
    (by exact eval% checkpoints 332641 64 1536 176640 276576) 176640 276576 v3part114.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part116 : signedRem 332641 179712 = 328253 :=
  checkChain_correct 332641 179712 328253
    (by exact eval% checkpoints 332641 64 1536 178176 32028) 178176 32028 v3part115.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part117 : signedRem 332641 181248 = 328723 :=
  checkChain_correct 332641 181248 328723
    (by exact eval% checkpoints 332641 64 1536 179712 328253) 179712 328253 v3part116.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part118 : signedRem 332641 182784 = 267690 :=
  checkChain_correct 332641 182784 267690
    (by exact eval% checkpoints 332641 64 1536 181248 328723) 181248 328723 v3part117.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part119 : signedRem 332641 184320 = 300404 :=
  checkChain_correct 332641 184320 300404
    (by exact eval% checkpoints 332641 64 1536 182784 267690) 182784 267690 v3part118.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part120 : signedRem 332641 185856 = 54466 :=
  checkChain_correct 332641 185856 54466
    (by exact eval% checkpoints 332641 64 1536 184320 300404) 184320 300404 v3part119.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part121 : signedRem 332641 187392 = 304067 :=
  checkChain_correct 332641 187392 304067
    (by exact eval% checkpoints 332641 64 1536 185856 54466) 185856 54466 v3part120.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part122 : signedRem 332641 188928 = 318521 :=
  checkChain_correct 332641 188928 318521
    (by exact eval% checkpoints 332641 64 1536 187392 304067) 187392 304067 v3part121.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part123 : signedRem 332641 190464 = 6218 :=
  checkChain_correct 332641 190464 6218
    (by exact eval% checkpoints 332641 64 1536 188928 318521) 188928 318521 v3part122.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part124 : signedRem 332641 192000 = 227759 :=
  checkChain_correct 332641 192000 227759
    (by exact eval% checkpoints 332641 64 1536 190464 6218) 190464 6218 v3part123.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part125 : signedRem 332641 193536 = 65510 :=
  checkChain_correct 332641 193536 65510
    (by exact eval% checkpoints 332641 64 1536 192000 227759) 192000 227759 v3part124.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part126 : signedRem 332641 195072 = 249830 :=
  checkChain_correct 332641 195072 249830
    (by exact eval% checkpoints 332641 64 1536 193536 65510) 193536 65510 v3part125.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part127 : signedRem 332641 196608 = 125738 :=
  checkChain_correct 332641 196608 125738
    (by exact eval% checkpoints 332641 64 1536 195072 249830) 195072 249830 v3part126.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part128 : signedRem 332641 198144 = 178881 :=
  checkChain_correct 332641 198144 178881
    (by exact eval% checkpoints 332641 64 1536 196608 125738) 196608 125738 v3part127.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part129 : signedRem 332641 199680 = 131484 :=
  checkChain_correct 332641 199680 131484
    (by exact eval% checkpoints 332641 64 1536 198144 178881) 198144 178881 v3part128.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part130 : signedRem 332641 201216 = 143397 :=
  checkChain_correct 332641 201216 143397
    (by exact eval% checkpoints 332641 64 1536 199680 131484) 199680 131484 v3part129.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part131 : signedRem 332641 202752 = 46698 :=
  checkChain_correct 332641 202752 46698
    (by exact eval% checkpoints 332641 64 1536 201216 143397) 201216 143397 v3part130.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part132 : signedRem 332641 204288 = 283063 :=
  checkChain_correct 332641 204288 283063
    (by exact eval% checkpoints 332641 64 1536 202752 46698) 202752 46698 v3part131.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part133 : signedRem 332641 205824 = 276401 :=
  checkChain_correct 332641 205824 276401
    (by exact eval% checkpoints 332641 64 1536 204288 283063) 204288 283063 v3part132.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part134 : signedRem 332641 207360 = 120183 :=
  checkChain_correct 332641 207360 120183
    (by exact eval% checkpoints 332641 64 1536 205824 276401) 205824 276401 v3part133.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part135 : signedRem 332641 208896 = 263120 :=
  checkChain_correct 332641 208896 263120
    (by exact eval% checkpoints 332641 64 1536 207360 120183) 207360 120183 v3part134.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part136 : signedRem 332641 210432 = 275215 :=
  checkChain_correct 332641 210432 275215
    (by exact eval% checkpoints 332641 64 1536 208896 263120) 208896 263120 v3part135.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part137 : signedRem 332641 211968 = 277449 :=
  checkChain_correct 332641 211968 277449
    (by exact eval% checkpoints 332641 64 1536 210432 275215) 210432 275215 v3part136.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part138 : signedRem 332641 213504 = 313174 :=
  checkChain_correct 332641 213504 313174
    (by exact eval% checkpoints 332641 64 1536 211968 277449) 211968 277449 v3part137.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part139 : signedRem 332641 215040 = 50861 :=
  checkChain_correct 332641 215040 50861
    (by exact eval% checkpoints 332641 64 1536 213504 313174) 213504 313174 v3part138.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part140 : signedRem 332641 216576 = 71698 :=
  checkChain_correct 332641 216576 71698
    (by exact eval% checkpoints 332641 64 1536 215040 50861) 215040 50861 v3part139.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part141 : signedRem 332641 218112 = 311964 :=
  checkChain_correct 332641 218112 311964
    (by exact eval% checkpoints 332641 64 1536 216576 71698) 216576 71698 v3part140.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part142 : signedRem 332641 219648 = 152750 :=
  checkChain_correct 332641 219648 152750
    (by exact eval% checkpoints 332641 64 1536 218112 311964) 218112 311964 v3part141.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part143 : signedRem 332641 221184 = 277828 :=
  checkChain_correct 332641 221184 277828
    (by exact eval% checkpoints 332641 64 1536 219648 152750) 219648 152750 v3part142.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part144 : signedRem 332641 222720 = 92127 :=
  checkChain_correct 332641 222720 92127
    (by exact eval% checkpoints 332641 64 1536 221184 277828) 221184 277828 v3part143.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part145 : signedRem 332641 224256 = 325257 :=
  checkChain_correct 332641 224256 325257
    (by exact eval% checkpoints 332641 64 1536 222720 92127) 222720 92127 v3part144.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part146 : signedRem 332641 225792 = 278217 :=
  checkChain_correct 332641 225792 278217
    (by exact eval% checkpoints 332641 64 1536 224256 325257) 224256 325257 v3part145.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part147 : signedRem 332641 227328 = 314269 :=
  checkChain_correct 332641 227328 314269
    (by exact eval% checkpoints 332641 64 1536 225792 278217) 225792 278217 v3part146.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part148 : signedRem 332641 228864 = 92694 :=
  checkChain_correct 332641 228864 92694
    (by exact eval% checkpoints 332641 64 1536 227328 314269) 227328 314269 v3part147.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part149 : signedRem 332641 230400 = 168477 :=
  checkChain_correct 332641 230400 168477
    (by exact eval% checkpoints 332641 64 1536 228864 92694) 228864 92694 v3part148.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part150 : signedRem 332641 231936 = 322976 :=
  checkChain_correct 332641 231936 322976
    (by exact eval% checkpoints 332641 64 1536 230400 168477) 230400 168477 v3part149.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part151 : signedRem 332641 233472 = 39067 :=
  checkChain_correct 332641 233472 39067
    (by exact eval% checkpoints 332641 64 1536 231936 322976) 231936 322976 v3part150.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part152 : signedRem 332641 235008 = 220622 :=
  checkChain_correct 332641 235008 220622
    (by exact eval% checkpoints 332641 64 1536 233472 39067) 233472 39067 v3part151.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part153 : signedRem 332641 236544 = 238860 :=
  checkChain_correct 332641 236544 238860
    (by exact eval% checkpoints 332641 64 1536 235008 220622) 235008 220622 v3part152.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem v3part154 : signedRem 332641 238080 = 165394 :=
  checkChain_correct 332641 238080 165394
    (by exact eval% checkpoints 332641 64 1536 236544 238860) 236544 238860 v3part153.symm (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem value3 : signedRem 332641 238636 = 135699 :=
  checkChain_correct 332641 238636 135699
    (by exact eval% checkpoints 332641 24 556 238080 165394) 238080 165394 v3part154.symm (by decide +kernel)

/-- Membership in one of the four classes preceding the final sieve level. -/
def terminalClasses (i j k l : ℕ) : Prop :=
  (i % 166320 = 116782 ∧ j % 166320 = 64742 ∧ k % 166320 = 138866 ∧ l % 166320 = 144544) ∨
  (i % 166320 = 41892 ∧ j % 166320 = 104173 ∧ k % 166320 = 123335 ∧ l % 166320 = 25565) ∨
  (i % 166320 = 27893 ∧ j % 166320 = 36182 ∧ k % 166320 = 46519 ∧ l % 166320 = 33358) ∨
  (i % 166320 = 73704 ∧ j % 166320 = 129554 ∧ k % 166320 = 48593 ∧ l % 166320 = 145698)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem no_square_in_terminal_classes (i j k l a : ℕ) (h : terminalClasses i j k l) :
    numDerangements (3 * (5 ^ i * 7 ^ j * 13 ^ k * 17 ^ l) ^ 2 + 1) ≠ a ^ 2 := by
  have square_power (b e : ℕ) : (b ^ e) ^ 2 = (b ^ 2) ^ e := by
    rw [← pow_mul, Nat.mul_comm e 2, pow_mul]
  have eq : 3 * (5 ^ i * 7 ^ j * 13 ^ k * 17 ^ l) ^ 2 + 1 = index4 i j k l := by
    simp only [index4, mul_pow, square_power]
    rfl
  rw [eq]
  rcases h with h | h | h | h
  · obtain ⟨hi, hj, hk, hl⟩ := h
    exact class_forbidden 66529 166320 116782 64742 138866 144544 4741 _ i j k l a
      value0 phase0 hi hj hk hl
  · obtain ⟨hi, hj, hk, hl⟩ := h
    exact class_forbidden 55441 166320 41892 104173 123335 25565 33943 _ i j k l a
      value1 phase1 hi hj hk hl
  · obtain ⟨hi, hj, hk, hl⟩ := h
    exact class_forbidden 66529 166320 27893 36182 46519 33358 37689 _ i j k l a
      value2 phase2 hi hj hk hl
  · obtain ⟨hi, hj, hk, hl⟩ := h
    exact class_forbidden 332641 166320 73704 129554 48593 145698 238636 _ i j k l a
      value3 phase3 hi hj hk hl

end A000166.FourPrimeResidues
