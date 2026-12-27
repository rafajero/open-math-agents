/- Rafael Jerônimo de Lima e Silva and Codex, Burr REC13.
   Acyclic conflicts with alternating labels at every fork. -/
namespace BurrREC13
variable {V : Type}
def Big (A : V → V → Prop) (x : V) := ∃ y z, A x y ∧ A x z ∧ y ≠ z

open Classical in
noncomputable def side (A : V → V → Prop) (c : V → Nat) (x : V) :=
  if ∃ y, A x y ∧ c x < c y then 0 else 1

theorem three (A : V → V → Prop) (c d : V → Nat)
    (down : ∀ x y, A x y → d y < d x)
    (proper : ∀ x y, A x y → c x ≠ c y)
    (same : ∀ x y z, A x y → A x z → c y = c z)
    (back : ∀ x y z, Big A x → A x y → A y z → c z = c x)
    (k : Nat) (bound : ∀ x, d x < k) :
    ∃ f : V → Nat, (∀ x, f x ≤ 2) ∧ (∀ x y, A x y → f x ≠ f y) ∧
      ∀ x, (∀ y, ¬ A x y) → f x = 2 := by
  classical
  let s := side A c
  have sb (x : V) : s x ≤ 1 := by unfold s side; split <;> omega
  have can (x y : V) (e : A x y) : s x = if c x < c y then 0 else 1 := by
    have h : (∃ z, A x z ∧ c x < c z) ↔ c x < c y := by
      constructor
      · rintro ⟨z,g,l⟩
        rwa [same x y z e g]
      · exact fun l => ⟨y,e,l⟩
    simp [s,side,h]
  have opp (x y z : V) (b : Big A x) (e : A x y) (g : A y z) : s x ≠ s y := by
    have p := proper x y e
    rw [can x y e, can y z g, back x y z b e g]
    split <;> split <;> omega
  have stage (n : Nat) : ∃ f : V → Nat, ∀ x, d x < n →
      (f x = s x ∨ f x = 2) ∧ (Big A x → f x = s x) ∧
      ((∀ y, ¬ A x y) → f x = 2) ∧ (∀ y, A x y → f x ≠ f y) := by
    induction n with
    | zero => exact ⟨fun _ => 2,fun _ h => by omega⟩
    | succ n ih =>
      obtain ⟨f,h⟩ := ih
      let g := fun x => if d x < n then f x else
        if Big A x ∨ (∃ y, A x y ∧ f y ≠ s x) then s x else 2
      have old (x : V) (a : d x < n) : g x = f x := if_pos a
      refine ⟨g, ?_⟩
      intro x l
      have keep (y : V) (e : A x y) : d y < n := by have := down x y e; omega
      by_cases a : d x < n
      · rw [old x a]
        obtain ⟨u,v,w,b⟩ := h x a
        exact ⟨u,v,w,fun y e => by rw [old y (keep y e)]; exact b y e⟩
      by_cases b : Big A x
      · have gx : g x = s x := by simp [g,a,b]
        refine ⟨.inl gx,fun _ => gx,?_,?_⟩
        · intro empty
          obtain ⟨y,_,e,_⟩ := b
          exact (empty y e).elim
        · intro y e
          rw [gx, old y (keep y e)]
          obtain ⟨u,_,w,_⟩ := h y (keep y e)
          have m := sb x
          by_cases live : ∃ z, A y z
          · obtain ⟨z,r⟩ := live
            have := opp x y z b e r
            omega
          · have := w (fun z r => live ⟨z,r⟩)
            omega
      by_cases live : ∃ y, A x y ∧ f y ≠ s x
      · obtain ⟨y,e,t⟩ := live
        have gx : g x = s x := by
          have aux : ∃ z, A x z ∧ f z ≠ s x := ⟨y,e,t⟩
          simp [g,a,aux]
        refine ⟨.inl gx,fun _ => gx,fun u => (u y e).elim,?_⟩
        intro z p
        have eq : y = z := by
          apply Classical.byContradiction; intro ne
          exact b ⟨y,z,e,p,ne⟩
        rw [gx, ← eq, old y (keep y e)]
        exact Ne.symm t
      · have gx : g x = 2 := by simp [g,a,b,live]
        refine ⟨.inr gx,fun u => (b u).elim,fun _ => gx,?_⟩
        intro y e
        have fy : f y = s x := by
          apply Classical.byContradiction; intro ne
          exact live ⟨y,e,ne⟩
        rw [gx, old y (keep y e), fy]
        have := sb x
        omega
  obtain ⟨f,h⟩ := stage k
  refine ⟨f, ?_, fun x => (h x (bound x)).2.2.2, fun x => (h x (bound x)).2.2.1⟩
  intro x
  have a := (h x (bound x)).1
  have := sb x
  omega
end BurrREC13
