import Std

namespace A240712.Round12

abbrev Edge := Nat × Nat
def Hit (q a b : Nat) (e : Edge) : Prop :=
  a = e.1 % q ∨ a = (e.1+6) % q ∨
  b = (e.1+6*e.2) % q ∨ b = (e.1+6*e.2+12) % q
instance (q a b e) : Decidable (Hit q a b e) := by unfold Hit; infer_instance

def Bad (E : Edge → Prop) (q s B : Nat) : Prop :=
  ∃ a b, ∀ e, E e → s ≤ e.1 → e.1 < s+B → Hit q a b e

/-- If a protected d-window starts in each G consecutive positions,
at most (G-1+d)-B consecutive B-window starts can be vulnerable (Nat subtraction). -/
theorem spacing {E q B d G : _} (hd : d ≤ B)
    (dense : ∀ s, ∃ x, s ≤ x ∧ x < s+G ∧ ¬ Bad E q x d) (s : Nat) :
    ∃ i ≤ (G-1+d)-B, ¬ Bad E q (s+i) B := by
  obtain ⟨x,lo,hi,h⟩ := dense s
  refine ⟨(x+d)-(s+B), by omega, ?_⟩
  rintro ⟨a,b,hc⟩
  apply h
  exact ⟨a,b,fun e he left right => hc e he (by omega) (by omega)⟩

theorem residual {E : Edge → Prop} (q r : Nat) :
    (∃ a b c d, ∀ e, E e → Hit q a b e ∨ Hit r c d e) ↔
    ∃ a b, ∃ c d, ∀ e, E e → ¬ Hit q a b e → Hit r c d e := by
  constructor
  · rintro ⟨a,b,c,d,h⟩
    exact ⟨a,b,c,d,fun e he hn => (h e he).resolve_left hn⟩
  · rintro ⟨a,b,c,d,h⟩
    refine ⟨a,b,c,d,fun e he => ?_⟩
    by_cases hq : Hit q a b e
    · exact Or.inl hq
    · exact Or.inr (h e he hq)

def blocked (q : Nat) (es : List Edge) : Bool :=
  (List.range q).all fun a => (List.range q).all fun b =>
    es.any fun e => decide (¬Hit q a b e)

-- x coordinates are relative to the position immediately preceding each void.
theorem six_ends :
    blocked 13 [(0,0),(30,0),(60,0)] &&
    blocked 13 [(30,0),(60,0),(234,1)] &&
    blocked 17 [(0,1),(54,3),(228,3)] &&
    blocked 17 [(168,1),(228,3),(498,1)] &&
    blocked 19 [(0,0),(246,3),(402,0)] &&
    blocked 19 [(246,3),(402,0),(780,2)] = true := by decide

def sampleEdges : List Edge := [(133027,0),(133027,1),(133033,0),(133261,1),
  (133261,2),(133411,2),(133417,1),(133417,3),(133423,0),(133423,2),(133657,1),(133657,3)]
theorem joint_example : blocked 19 sampleEdges && blocked 23 sampleEdges &&
    sampleEdges.all (fun e => decide (Hit 19 1 10 e ∨ Hit 23 1 0 e)) = true := by decide

def oldPass (x j : Nat) : Bool :=
  let v := (2*4447 + 510510 - x - 6*j)
  [x,x+6,v,v+12].all fun z => z.gcd 510510 == 1
set_option maxRecDepth 12000
set_option maxHeartbeats 0 in
theorem example_complete : ∀ i : Fin 631, ∀ j : Fin 4,
    oldPass (133027+i.val) j.val = sampleEdges.contains (133027+i.val,j.val) := by decide

#print axioms example_complete
#print axioms joint_example
#print axioms spacing
#print axioms residual
#print axioms six_ends
end A240712.Round12
