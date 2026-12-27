/- Rafael Jerônimo de Lima e Silva and Codex. Burr REC13.
   A Boolean fixed point with an order on the dependencies.
   The definitions do not assume the existence of a tree embedding. -/
namespace BurrREC13
variable {X : Type}

theorem fixed (F : (X → Prop) → X → Prop)
    (m : ∀ p q : X → Prop, (∀ x, p x → q x) → ∀ x, F p x → F q x) :
    ∃ p : X → Prop, ∀ x, p x ↔ F p x := by
  let p := fun x => ∀ q : X → Prop, (∀ z, F q z → q z) → q x
  have h : ∀ x, F p x → p x := by
    intro x a q b
    exact b x (m p q (fun z r => r q b) x a)
  exact ⟨p, fun x => ⟨fun a => a (F p) (m (F p) p h), h x⟩⟩

def Stratified (f : X → Nat) (F : (X → Prop) → X → Prop) :=
  ∀ (p q : X → Prop) (x : X),
    (∀ z, f z < f x → (p z ↔ q z)) →
    (∀ z, f z = f x → p z → q z) → F p x → F q x

theorem solve (f : X → Nat) (F : (X → Prop) → X → Prop)
    (h : Stratified f F) (k : Nat) :
    ∃ p : X → Prop, ∀ x, f x < k → (p x ↔ F p x) := by
  induction k with
  | zero => exact ⟨fun _ => False, fun _ e => by omega⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih
    let G := fun (q : X → Prop) (x : X) =>
      if f x = k then F (fun z => if f z = k then q z else p z) x else p x
    have mono : ∀ q r : X → Prop, (∀ x, q x → r x) → ∀ x, G q x → G r x := by
      intro q r d x
      unfold G
      by_cases e : f x = k
      · rw [if_pos e, if_pos e]
        apply h
        · intro z l
          have ne : f z ≠ k := by omega
          simp [ne]
        · intro z eq
          simpa [eq,e] using d z
      · simp [e]
    obtain ⟨q,hq⟩ := fixed G mono
    have same : ∀ x, f x ≠ k → (q x ↔ p x) := by
      intro x ne
      simpa [G, ne] using hq x
    refine ⟨q, ?_⟩
    intro x lt
    by_cases e : f x = k
    · have eq : (fun z => if f z = k then q z else p z) = q := by
        funext z
        split
        · rfl
        · exact propext (same z ‹_›).symm
      have a := hq x
      unfold G at a
      rw [if_pos e, eq] at a
      exact a
    · rw [same x e, hp x (by omega)]
      exact ⟨h p q x (fun z l => (same z (by omega)).symm)
          (fun z l => (same z (by omega)).mpr),
        h q p x (fun z l => same z (by omega)) (fun z l => (same z (by omega)).mp)⟩

open Classical in
noncomputable def tintFinal (n i : Nat) (a : Option (Option X)) (f : X → Nat) (p : X → Prop) :=
  match a with
  | none => i+1
  | some none => i
  | some (some z) => if i < (if p z then n else f z) then i else i+1

theorem forcedEquilibrium {Y : Type} (n : Nat) (f : X → Nat) (i : Y → Nat)
    (L : X → Y → Prop) (a : Y → Option (Option X)) (B : X → Prop)
    (bf : ∀ x, f x < n) (bi : ∀ y, i y < n) :
    ∃ p : X → Prop, ∀ x,
      p x ↔ B x ∨ ∃ y, L x y ∧ f x = tintFinal n (i y) (a y) f p := by
  classical
  let F := fun p x => B x ∨ ∃ y, L x y ∧ f x = tintFinal n (i y) (a y) f p
  have h : Stratified f F := by
    rintro p q x low mid (b|⟨y,l,e⟩)
    · exact .inl b
    right
    refine ⟨y,l,?_⟩
    have b := bi y
    cases w : a y with
    | none => rw [w] at e; exact e
    | some z =>
      cases z with
      | none => rw [w] at e; exact e
      | some z =>
        rw [w] at e
        simp only [tintFinal] at e ⊢
        by_cases lt : f z < f x
        · rw [← low z lt]
          exact e
        · have m : f z = f x → p z → q z := mid z
          by_cases u : p z <;> by_cases v : q z <;>
            simp only [u,v, if_true, if_false] at e ⊢ <;>
            split at e <;> split <;> first | omega | exact (v (m (by omega) u)).elim
  obtain ⟨p,hp⟩ := solve f F h n
  exact ⟨p, fun x => hp x (bf x)⟩

open Classical in
theorem shared {Y : Type} (n : Nat) (f : X → Nat) (i : Y → Nat)
    (L : X → Y → Prop) (a : Y → Option (Option X)) (B : X → Prop)
    (A : X → X → Prop) (D : Y → Y → Prop)
    (bf : ∀ x, f x < n) (bi : ∀ y, i y < n)
    (pf : ∀ x z, A x z → f x ≠ f z)
    (dec : ∀ y w, D y w → i w < i y)
    (rl : ∀ x z y w, A x z → L x y → L z w → y = w)
    (unique : ∀ x y w, L x y → L x w → y = w)
    (forced : ∀ x, B x → f x+1 = n)
    (alone : ∀ x y, B x → ¬ L x y)
    (sep : ∀ x z y, B x → A x z ∨ A z x → ¬ L z y)
    (persist : ∀ y w x, D y w → a y = some x → a w = some x) :
    ∃ p : X → Nat, ∃ q : Y → Nat,
      (∀ x, p x ≤ n) ∧ (∀ y, q y ≤ n) ∧
      (∀ x z, A x z → p x ≠ p z) ∧ (∀ y w, D y w → q y ≠ q w) ∧
      (∀ x y, L x y ∨ a y = some (some x) → p x ≠ q y) ∧
      (∀ x, B x → p x = n) ∧ (∀ x, p x = n → B x ∨ ∃ y, L x y) ∧
      (∀ y, i y ≤ q y ∧ q y ≤ i y + 1) ∧ (∀ y, a y = some none → q y = i y) := by
  obtain ⟨p,h⟩ := forcedEquilibrium n f i L a B bf bi
  let q := fun y => tintFinal n (i y) (a y) f p
  have bounds (y : Y) : i y ≤ q y ∧ q y ≤ i y + 1 := by
    unfold q tintFinal
    cases a y with
    | none => simp
    | some v => cases v <;> simp only <;> (repeat' split) <;> omega
  refine ⟨fun x => if p x then n else f x, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, bounds, ?_⟩
  · intro x
    have := bf x
    dsimp only
    split <;> omega
  · intro y
    have := bounds y
    have := bi y
    omega
  · intro x z e
    have b := bf x
    have c := bf z
    have d := pf x z e
    dsimp only
    split <;> split
    · rcases (h x).mp ‹_› with u|⟨y,l,s⟩
      · rcases (h z).mp ‹_› with v|⟨w,m,_⟩
        · have := forced x u
          have := forced z v
          omega
        · exact (sep x z w u (.inl e) m).elim
      rcases (h z).mp ‹_› with v|⟨w,m,t⟩
      · exact (sep z x y v (.inr e) l).elim
      have eq := rl x z y w e l m
      subst w
      exact (d (s.trans t.symm)).elim
    all_goals omega
  · intro y w e
    have d := dec y w e
    have hw := bounds w
    cases a1 : a y with
    | none =>
      have eq : q y = i y + 1 := by simp [q,tintFinal,a1]
      omega
    | some x =>
      have a2 := persist y w x e a1
      cases x <;> simp only [q,tintFinal,a1,a2] <;> (repeat' split) <;> omega
  · rintro x y (l|l)
    · dsimp only
      split
      · rcases (h x).mp ‹_› with v|⟨w,m,t⟩
        · exact (alone x y v l).elim
        have eq := unique x y w l m
        subst w
        have b := bf x
        change n ≠ tintFinal n (i y) (a y) f p
        omega
      · rename_i u
        exact fun eq => u ((h x).mpr (.inr ⟨y,l,eq⟩))
    · simp only [q,tintFinal,l]
      (repeat' split) <;> omega
  · intro x u
    have k := (h x).mpr (.inl u)
    simp [k]
  · intro x
    have b := bf x
    dsimp only
    split
    · rcases (h x).mp ‹_› with v|⟨y,l,_⟩
      · exact fun _ => .inl v
      · exact fun _ => .inr ⟨y,l⟩
    · omega
  · intro y a1
    simp [q,tintFinal,a1]

theorem finalCost (t : Nat) :
    2*max 3 t+(3+t)+t+(max 3 t+1)+(max 3 t+1) =
    2*(1+3+t+2*max 3 t)-3 := by omega
end BurrREC13
