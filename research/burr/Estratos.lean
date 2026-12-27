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
noncomputable def paint (n i : Nat) (a : Option X) (f : X → Nat) (p : X → Prop) :=
  match a with
  | none => i+1
  | some z => if i < (if p z then n else f z) then i else i+1

theorem equilibrium {Y : Type} (n : Nat) (f : X → Nat) (i : Y → Nat)
    (L : X → Y → Prop) (a : Y → Option X)
    (bf : ∀ x, f x < n) (bi : ∀ y, i y < n) :
    ∃ p : X → Prop, ∀ x,
      p x ↔ ∃ y, L x y ∧ f x = paint n (i y) (a y) f p := by
  classical
  let F := fun p x => ∃ y, L x y ∧ f x = paint n (i y) (a y) f p
  have h : Stratified f F := by
    rintro p q x low mid ⟨y,l,e⟩
    refine ⟨y,l,?_⟩
    have b := bi y
    cases w : a y with
    | none => rw [w] at e; exact e
    | some z =>
      rw [w] at e
      simp only [paint] at e ⊢
      by_cases lt : f z < f x
      · rw [← low z lt]
        exact e
      · have m : f z = f x → p z → q z := mid z
        by_cases u : p z <;> by_cases v : q z <;>
          simp only [u,v, if_true, if_false] at e ⊢ <;>
          split at e <;> split <;> first | omega | exact (v (m (by omega) u)).elim
  obtain ⟨p,hp⟩ := solve f F h n
  exact ⟨p, fun x => hp x (bf x)⟩

theorem price (r t a b : Nat) (ht : t ≤ b) :
    a+b+(r+t)+t+(t+1)+(a+2)+1 =
    2*(1+r+t+a+b)-2+4+t-r-b := by
  omega

theorem remaining (r t a b : Nat) (h : 1 ≤ r) (lr : r ≤ t)
    (lt : t ≤ a) (la : a ≤ b) (size : 8 < 1+r+t+a+b)
    (old : b + min t (a-1) < 1+r+t)
    (new : 3 ≤ r → r+b < 4+t) :
    (r=2 ∧ t=2 ∧ a=2 ∧ b=2) ∨
    (r=2 ∧ t=2 ∧ a=2 ∧ b=3) ∨
    (r=2 ∧ t=3 ∧ a=3 ∧ b=3) ∨
    (r=3 ∧ t=3 ∧ a=3 ∧ b=3) ∨
    (r=3 ∧ t=4 ∧ a=4 ∧ b=4) := by
  have e : r = 2 ∨ r = 3 := by omega
  rcases e with rfl|rfl
  · have u : t = 2 ∨ t = 3 := by omega
    rcases u with rfl|rfl
    · by_cases b2 : b = 2
      · left; omega
      · right; left; omega
    · right; right; left; omega
  · right; right; right
    by_cases t3 : t = 3
    · left; omega
    · right; omega

open Classical in
theorem joint {Y : Type} (n : Nat) (f : X → Nat) (i : Y → Nat)
    (L : X → Y → Prop) (a : Y → Option X)
    (A : X → X → Prop) (D : Y → Y → Prop)
    (bf : ∀ x, f x < n) (bi : ∀ y, i y < n)
    (pf : ∀ x z, A x z → f x ≠ f z)
    (dec : ∀ y w, D y w → i w < i y)
    (rl : ∀ x z y w, A x z → L x y → L z w → y = w)
    (unique : ∀ x y w, L x y → L x w → y = w)
    (persist : ∀ y w x, D y w → a y = some x → a w = some x) :
    ∃ p : X → Nat, ∃ q : Y → Nat,
      (∀ x, p x ≤ n) ∧ (∀ y, q y ≤ n) ∧
      (∀ x z, A x z → p x ≠ p z) ∧ (∀ y w, D y w → q y ≠ q w) ∧
      (∀ x y, L x y ∨ a y = some x → p x ≠ q y) ∧
      (∀ x, p x = n → ∃ y, L x y) ∧ (∀ y, q y = n → i y + 1 = n) := by
  obtain ⟨p,h⟩ := equilibrium n f i L a bf bi
  let q := fun y => paint n (i y) (a y) f p
  have bounds (y : Y) : i y ≤ q y ∧ q y ≤ i y + 1 := by
    unfold q paint
    cases a y <;> simp only <;> (repeat' split) <;> omega
  refine ⟨fun x => if p x then n else f x, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · obtain ⟨y,l,s⟩ := (h x).mp ‹_›
      obtain ⟨w,m,t⟩ := (h z).mp ‹_›
      have eq := rl x z y w e l m
      subst w
      exact (d (s.trans t.symm)).elim
    all_goals omega
  · intro y w e
    have d := dec y w e
    have hw := bounds w
    cases a1 : a y with
    | none =>
      have eq : q y = i y + 1 := by simp [q,paint,a1]
      omega
    | some x =>
      have a2 := persist y w x e a1
      simp only [q,paint,a1,a2]
      (repeat' split) <;> omega
  · rintro x y (l|l)
    · dsimp only
      split
      · obtain ⟨w,m,t⟩ := (h x).mp ‹_›
        have eq := unique x y w l m
        subst w
        have b := bf x
        change n ≠ paint n (i y) (a y) f p
        omega
      · rename_i u
        exact fun eq => u ((h x).mpr ⟨y,l,eq⟩)
    · simp only [q,paint,l]
      (repeat' split) <;> omega
  · intro x
    have b := bf x
    dsimp only
    split
    · obtain ⟨y,l,_⟩ := (h x).mp ‹_›
      exact fun _ => ⟨y,l⟩
    · omega
  · intro y
    have := bounds y
    have := bi y
    omega
end BurrREC13
