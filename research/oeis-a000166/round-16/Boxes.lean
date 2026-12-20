import Local
namespace A000166.Quad.R16
open QuadLift R13 R14 R15

/-- CRT coordinate constant on a residue class modulo 36. -/
def tag (r : Filter) (i j k l : ℕ) := (145 * dot r i j k l) % r.d

theorem tag36 (r : Filter) (hr : r.d ∣ 180) (i j k l : ℕ) :
    tag r (i%36) (j%36) (k%36) (l%36) = tag r i j k l := by
  have he : dot r (i%36) (j%36) (k%36) (l%36) ≡ dot r i j k l [MOD 36] := by
    unfold Nat.ModEq dot
    simp only [← Nat.add_assoc]
    exact reduceDot 36 36 _ _ _ _ _ _ _ _ (dvd_refl _)
  have h := he.mul_left' 145
  exact h.of_dvd (dvd_trans hr (by decide))

def slab (r : Filter) (z : ℕ) (s : Bool) :=
  select 5 (tab r 5) (fun h => r.keep.testBit ((z+36*h)%r.d) == s)

def pos5 (i j k l : ℕ) := code 5 (i%5) (j%5) (k%5) (l%5)

theorem slab_hit (r : Filter) (hr : r.d ∣ 180) (i j k l : ℕ) :
    (slab r (tag r i j k l) (r.test i j k l)).testBit (pos5 i j k l) = true := by
  let x := dot r (i%5) (j%5) (k%5) (l%5)
  let y := dot r i j k l
  have e : x%5 = y%5 := by
    unfold x y dot
    simp only [← Nat.add_assoc]
    exact reduceDot 5 5 _ _ _ _ _ _ _ _ (dvd_refl _)
  have ht : 36 * (x%5) ≡ 36*y [MOD r.d] := by
    rw [e]
    exact ((Nat.mod_modEq y 5).mul_left' 36).of_dvd hr
  have eq : (tag r i j k l+36*(x%5))%r.d = y%r.d := by
    unfold tag
    rw [Nat.mod_add_mod,show dot r i j k l = y by rfl,← Nat.ModEq]
    apply (ht.add_left (145*y)).trans
    rw [show 145*y+36*y = y+180*y by omega]
    unfold Nat.ModEq
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hr y),Nat.add_zero,Nat.mod_mod]
  unfold slab select
  apply union_hit _ _ (x%5) _ (Nat.mod_lt _ (by decide))
  have h : r.keep.testBit (y%r.d) = r.test i j k l := by
    simp only [y,dot,Filter.test,Nat.add_assoc]
  simp only [eq,h,beq_self_eq_true,if_true]
  exact tab_hit r 5 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

abbrev Key := Fin 12 × ℕ
def rule (u : Fin 12) := rules180[u.val]'(by exact u.isLt)
def fits (i j k l : ℕ) (u : Key) := tag (rule u.1) i j k l = u.2

def reduce5 : List Key → ℕ → ℕ
  | [], m => m
  | u::us, m => reduce5 us (m &&& slab (rule u.1) u.2 true)

theorem reduce5_hit (i j k l : ℕ) (hc : Candidate i j k l) (ks : List Key)
    (h : ∀ u ∈ ks, fits i j k l u) (m : ℕ) (hm : m.testBit (pos5 i j k l) = true) :
    (reduce5 ks m).testBit (pos5 i j k l) = true := by
  induction ks generalizing m with
  | nil => exact hm
  | cons u us ih =>
    have hr : rule u.1 ∈ rules180 := List.getElem_mem _
    obtain ⟨hd,hs⟩ := ok180 _ hr
    have es := hs i j k l hc
    unfold Filter.test at es
    rw [reduceDot 180 _ _ _ _ _ _ _ _ _ hd] at es
    have e := slab_hit (rule u.1) hd i j k l
    rw [show (rule u.1).test i j k l = true from es,
      show tag (rule u.1) i j k l = u.2 from h u (by simp)] at e
    rw [reduce5]
    apply ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [Nat.testBit_and,hm,e]; rfl

abbrev Box := List Key × Option (ℕ × ℕ)
def inside (i j k l : ℕ) (b : Box) : Prop :=
  (∀ u ∈ b.1, fits i j k l u) ∧
  ∀ z, b.2 = some z → tag s37 i j k l = z.1 ∧ tag s41 i j k l = z.2

def start5 : Option (ℕ × ℕ) → ℕ
  | none => 2^625-1
  | some (u,v) =>
    let t := fun x y z => slab s11 0 x &&& slab s37 u y &&& slab s41 v z
    t false false false ||| t false true true ||| t true false true ||| t true true false

def impossible (b : Box) := reduce5 b.1 (start5 b.2) == 0

theorem outside (i j k l : ℕ) (hc : Candidate i j k l) (b : Box)
    (hb : impossible b = true) : ¬ inside i j k l b := by
  rintro ⟨hk,hs⟩
  have h : (start5 b.2).testBit (pos5 i j k l) = true := by
    cases ht : b.2 with
    | none =>
      rw [start5,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (code_correct (Nat.mod_lt i (by decide : 0 < 5))
        (Nat.mod_lt j (by decide)) (Nat.mod_lt k (by decide)) (Nat.mod_lt l (by decide))).1
    | some z =>
      rcases z with ⟨u,v⟩
      obtain ⟨hu,hv⟩ := hs _ ht
      have hi := slab_hit s11 (by decide) i j k l
      have hj := slab_hit s37 (by decide) i j k l
      have hh := slab_hit s41 (by decide) i j k l
      have hz : tag s11 i j k l = 0 := Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_left (by decide : s11.d ∣ 145) _)
      rw [hz] at hi
      rw [hu] at hj
      rw [hv] at hh
      have h9 := nineValid _ _ _ _ hc
      change (!((s11.test i j k l ^^ s37.test i j k l) ^^ s41.test i j k l)) = true at h9
      simp only [start5,Nat.testBit_or,Nat.testBit_and]
      cases e : s11.test i j k l <;> cases f : s37.test i j k l <;> cases g : s41.test i j k l <;>
        simp only [e,f,g] at hi hj hh h9 <;> simp [hi,hj,hh] at h9 ⊢
  have e := reduce5_hit i j k l hc b.1 hk _ h
  rw [show reduce5 b.1 (start5 b.2) = 0 from beq_iff_eq.mp hb] at e
  simp at e

end A000166.Quad.R16
