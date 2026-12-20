import Bundle17
namespace A000166.Quad.R17
open QuadLift R13 R14 R15 R16

def paths (bs : List Bundle) := bs.flatMap (fun b => b.2.map (fun t => b.1 ++ t))
theorem noPath (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l)
    (t : List Item) (ht : t ∈ paths bBundle17)
    (h : ∀ u ∈ t, matches11 (i%7560) (j%7560) (k%7560) (l%7560) u) : False := by
  obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact skipB i j k l hc hp b (List.all_eq_true.mp goodBundle17 b hb)
    ⟨fun u hu => h u (List.mem_append_left _ hu),s,hs,fun u hu => h u (List.mem_append_right _ hu)⟩

def encodeP (a b c d : ℕ) := ((a*7560+b)*7560+c)*7560+d
def tap (n : ℕ) (u : Item) :=
  tag11 (rf u.1) (n/7560/7560/7560) (n/7560/7560%7560) (n/7560%7560) (n%7560) == u.2

def stamp (ts : List (List Item)) (x : ℕ) :=
  match ts[x%320]? with
  | none => false
  | some t => t.all (tap (x/320))

theorem skipStamp (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l)
    (x : ℕ) (hs : stamp (paths bBundle17) x = true)
    (he : x/320 = encodeP (i%7560) (j%7560) (k%7560) (l%7560)) : False := by
  unfold stamp at hs
  split at hs
  · contradiction
  next t ht =>
    apply noPath i j k l hc hp t (List.mem_of_getElem? ht)
    intro u hu
    have e := beq_iff_eq.mp (List.all_eq_true.mp hs u hu)
    unfold matches11
    rw [he] at e
    unfold encodeP at e
    have ed (a b : ℕ) : (a*7560 + b%7560)/7560 = a := by omega
    simp only [ed,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod] at e
    exact e
end A000166.Quad.R17
