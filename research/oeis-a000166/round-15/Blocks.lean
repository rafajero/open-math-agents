import Reach

namespace A000166.Quad.R15
open R13 R14

def tail15 : List Step := (7,rules1260) :: path14
theorem good15 : Good 180 tail15 83160 :=
  Good.step (by decide) (by decide) ok1260 good14

def gated (q : Check4) : Check4 := fun i j k l =>
  if pass9 i j k l then q i j k l else true

def block (a b c d : ℕ) : Bool :=
  checkChildren 36 5 a b c d (pack 5 rules180) (gated (run dest 180 tail15))

def raw (a b c d : ℕ) : Bool :=
  checkChildren 36 5 a b c d (pack 5 rules180) (run dest 180 tail15)

def atPoint (q : Check4) (p : Point4) := q p.1 p.2.1 p.2.2.1 p.2.2.2

theorem close36 (h : covers 36 (fun a b c d => block a b c d = true)) : FrontCover := by
  have aux : covers 180 (fun i j k l => gated (run dest 180 tail15) i j k l = true) :=
    advance_sparse (M := 36) (t := 5) _ (by decide) (by decide) ok180 h
      (fun _ _ _ _ hv => hv)
  have start : covers 180 (fun i j k l => run dest 180 tail15 i j k l = true) := by
    intro i j k l hc
    have h9 := (reach180Nine i j k l hc).2
    simpa only [gated,h9,if_true] using aux i j k l hc
  intro i j k l hc
  simpa only [dest,List.contains_eq_mem,decide_eq_true_eq] using
    propagate dest good15 start i j k l hc

def head15 := [(12,rules12),(3,rules36)]
theorem goodHead : Good 1 head15 36 :=
  Good.step (by decide) (by decide) ok12
    (Good.step (by decide) (by decide) ok36 (Good.done _))

theorem byRoot (h : run block 1 head15 0 0 0 0 = true) : FrontCover := by
  apply close36
  apply propagate block goodHead
  intro i j k l _
  simpa only [Nat.mod_one] using h

def pending (done : List Point4) := ∀ a b c d : ℕ,
  a < 36 → b < 36 → c < 36 → d < 36 → at36 a b c d →
  (a,b,c,d) ∉ done → block a b c d = true

theorem point_get (q : Check4) (ps : List Point4) (h : ps.all (atPoint q) = true)
    (a b c d : ℕ) (hp : (a,b,c,d) ∈ ps) : q a b c d = true :=
  List.all_eq_true.mp h (a,b,c,d) hp

theorem byRegions (done : List Point4) (hd : done.all (atPoint block) = true)
    (hr : pending done) : FrontCover := by
  apply close36
  intro i j k l hc
  by_cases hx : (i%36,j%36,k%36,l%36) ∈ done
  · exact point_get block done hd (i%36) (j%36) (k%36) (l%36) hx
  · exact hr (i%36) (j%36) (k%36) (l%36) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (reach36 i j k l hc) hx

end A000166.Quad.R15
