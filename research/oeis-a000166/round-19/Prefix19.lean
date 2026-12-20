import Plane18
import Batch18

namespace A000166.Quad.R19
open QuadLift R13 R14 R15 R16 R17 R18

def full := 2^14641-1
def target (wide : Bool) (u : Item) :=
  if wide then select 11 (tab (rf u.1) 11) u.2.testBit else ref4 u

def tags (p : Point4) (r : Filter) := tag11 r p.1 p.2.1 p.2.2.1 p.2.2.2
def actual (p : Point4) (u : Item) := flat (rf u.1) (tags p (rf u.1))

def edge (wide : Bool) (s : ℕ) (u : Item) (p : Point4) :=
  let r := rf u.1
  if wide then
    active (fun h => r.keep.testBit ((tags p r + 30240*h)%r.d)) &&&
      forbidden s (target true u) (tab r 11) == 0
  else tags p r == u.2

theorem edge_ok (w : Bool) (s : ℕ) (u : Item) (p : Point4)
    (h : edge w s u p = true) : within s (actual p u) (target w u) := by
  cases w
  · simp only [edge,Bool.false_eq_true,if_false,beq_iff_eq] at h
    unfold actual
    rw [h]
    exact within_of_sub (Nat.and_self _)
  · exact selector_sound _ _ _ _ (by simpa only [edge,if_true,beq_iff_eq] using h)

def run (w : Bool) : List Item → ℕ → ℕ
  | [], s => s
  | u::us,s => run w us (s &&& target w u)
def fits (w : Bool) (p : Point4) : List Item → ℕ → Bool
  | [], _ => true
  | u::us,s => edge w s u p && fits w p us (s &&& target w u)

theorem run_hit (w : Bool) (p : Point4) (us : List Item) (s j : ℕ)
    (ha : ∀ u, (actual p u).testBit j = true)
    (hs : s.testBit j = true) (h : fits w p us s = true) :
    (run w us s).testBit j = true := by
  induction us generalizing s with
  | nil => exact hs
  | cons u us ih =>
    rw [fits,Bool.and_eq_true] at h
    have ht := within_bit (edge_ok _ _ _ _ h.1) hs (ha u)
    exact ih _ (by rw [Nat.testBit_and,hs,ht];rfl) h.2

abbrev Row := Point4 × List (Fin 56)
abbrev Group := List Item × List Row
def tailMask (p : Point4) : List (Fin 56) → ℕ → ℕ
  | [],s => s
  | r::rs,s => tailMask p rs (s &&& actual p (r,0))

theorem tail_hit (p : Point4) (rs : List (Fin 56)) (s j : ℕ)
    (ha : ∀ u, (actual p u).testBit j = true) (hs : s.testBit j = true) :
    (tailMask p rs s).testBit j = true := by
  induction rs generalizing s with
  | nil => exact hs
  | cons r rs ih => exact ih _ (by rw [Nat.testBit_and,hs,ha];rfl)

def good (w : Bool) (g : Group) :=
  let m := run w g.1 full
  g.2.all (fun x => fits w x.1 g.1 full && tailMask x.1 x.2 m == 0)

def parents (gs : List Group) := gs.flatMap (fun g => g.2.map Prod.fst)

theorem noParent (w : Bool) (gs : List Group) (h : gs.all (good w) = true)
    (i j k l : ℕ) (hc : Candidate i j k l) :
    (i%7560,j%7560,k%7560,l%7560) ∉ parents gs := by
  intro hh
  obtain ⟨g,hg,hx⟩ := List.mem_flatMap.mp hh
  obtain ⟨⟨p,rs⟩,hx,hp⟩ := List.mem_map.mp hx
  change p = _ at hp
  subst p
  have b := List.all_eq_true.mp (List.all_eq_true.mp h g hg) _ hx
  rw [Bool.and_eq_true,beq_iff_eq] at b
  have ha : ∀ u, (actual (i%7560,j%7560,k%7560,l%7560) u).testBit (pos4 i j k l) = true := by
    intro u
    have hr : rf u.1 ∈ data83160.map RuleData.out := List.getElem_mem _
    have hv := verified 83160 _ valid83160 _ hr
    change (flat (rf u.1) (tag11 _ (i%7560) (j%7560) (k%7560) (l%7560))).testBit _ = true
    rw [tag11_mod _ hv.1]
    exact flat_hit _ hv _ _ _ _ hc
  have hs : full.testBit (pos4 i j k l) = true := by
    rw [full,Nat.testBit_two_pow_sub_one]
    apply decide_eq_true
    unfold pos4 code
    omega
  have hz := tail_hit _ rs _ _ ha (run_hit _ _ _ _ _ ha hs b.1)
  dsimp only at b
  rw [b.2] at hz
  simp at hz
end A000166.Quad.R19
