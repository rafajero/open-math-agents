/- Rafael Jerônimo de Lima e Silva (@rafajero) and Codex.
   Initial placements in Erdős 743 R2.H1 (@minimumnz after @davmy).
   An existing injection into directed tickets is required. A second
   injection can pay ordinary tickets or use credits indexed by class.
   Rechoose the first injection to realize all ordinary payments.
   No hypothesis on the size or number of the classes. -/
namespace Reassign743
def Inj {A C : Type} (f : A → C) := ∀ ⦃i j⦄, f i = f j → i = j

variable {I T R : Type}

structure Input (I T R : Type) where
  allow : I → T → Prop
  fits : T → R → Prop
  reg : I → Prop
  base : I → T
  old : I → T
  credit : I → R
  baseGood : ∀ i, allow i (base i)
  baseInj : Inj base
  good : ∀ i, reg i → allow i (old i) ∧ fits (old i) (credit i)
  unique : ∀ i j, reg i → reg j → old i = old j → i = j
  cash : ∀ i, ¬ reg i → ∀ t, allow i t → fits t (credit i)
  transfer : ∀ i j, reg j → base i = old j → ∀ r, (∃ s, ¬ reg s ∧ credit s = r) →
    (∀ t, allow i t → fits t r) → ∀ t, allow j t → fits t r
  creditInj : Inj credit

variable (A : Input I T R)
inductive Path : I → I → Prop
  | nil (i : I) : Path i i
  | cons {i j k : I} (hj : A.reg j) (e : A.base i = A.old j)
      (p : Path j k) : Path i k

def Stop (i : I) := ∀ j, A.reg j → A.base i ≠ A.old j
def Live (i : I) := ∃ r, ¬ A.reg r ∧ Path A r i

theorem extend {i j k} (p : Path A i j) (hk : A.reg k)
    (e : A.base j = A.old k) : Path A i k := by
  induction p with
  | nil => exact .cons hk e (.nil _)
  | cons g w _ ih => exact .cons g w (ih e)

theorem carry {r i} (h : Path A r i) {c : R} (hc : ∃ s, ¬ A.reg s ∧ A.credit s = c) (cash : ∀ t, A.allow r t → A.fits t c) :
    ∀ t, A.allow i t → A.fits t c := by
  induction h with
  | nil => exact cash
  | cons g w _ ih => exact ih (A.transfer _ _ g w _ hc cash)

theorem lastUnique {r i j} (p : Path A r i) (q : Path A r j)
    (a : Stop A i) (b : Stop A j) : i = j := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons g e _ => exact (a _ g e).elim
  | cons g e _ ih =>
    cases q with
    | nil => exact (b _ g e).elim
    | cons h f q =>
      have u := A.unique _ _ g h (e.symm.trans f)
      cases u
      exact ih q a

def Pay (i : I) (t : T) (j : I) : Prop :=
  (¬ Live A i ∧ A.reg i ∧ t = A.old i ∧ j = i) ∨
  (Live A i ∧ t = A.base i ∧
    ((A.reg j ∧ t = A.old j) ∨ (¬ A.reg j ∧ Path A j i ∧ Stop A i)))

theorem payable (i : I) : ∃ z : T × I, Pay A i z.1 z.2 := by
  by_cases h : Live A i
  · by_cases s : ∃ j, A.reg j ∧ A.base i = A.old j
    · obtain ⟨j,g,e⟩ := s
      exact ⟨(A.base i,j),.inr ⟨h,rfl,.inl ⟨g,e⟩⟩⟩
    obtain ⟨r,n,p⟩ := h
    exact ⟨(A.base i,r),.inr ⟨⟨r,n,p⟩,rfl,.inr
      ⟨n,p,fun j g e => s ⟨j,g,e⟩⟩⟩⟩
  have g : A.reg i := Classical.byContradiction (fun n => h ⟨i,n,.nil _⟩)
  exact ⟨(A.old i,i),.inl ⟨h,g,rfl,rfl⟩⟩

theorem valid {i t j} (h : Pay A i t j) : A.allow i t ∧ A.fits t (A.credit j) := by
  rcases h with ⟨_,g,rfl,rfl⟩ | ⟨_,rfl,h⟩
  · exact A.good _ g
  refine ⟨A.baseGood _,?_⟩
  rcases h with ⟨g,e⟩ | ⟨n,p,_⟩
  · rw [e]
    exact (A.good _ g).2
  exact carry A p ⟨_,n,rfl⟩ (A.cash _ n) _ (A.baseGood _)

theorem cross {i j} (a : Live A i) (b : ¬ Live A j) (g : A.reg j) :
    A.base i ≠ A.old j := by
  obtain ⟨r,n,p⟩ := a
  exact fun e => b ⟨r,n,extend A p g e⟩

theorem tokenInj {i j t k l} (a : Pay A i t k) (b : Pay A j t l) : i = j := by
  rcases a with ⟨x,g,e,_⟩ | ⟨x,e,_⟩ <;> rcases b with ⟨y,h,f,_⟩ | ⟨y,f,_⟩
  · exact A.unique _ _ g h (e.symm.trans f)
  · exact (cross A y x g (f.symm.trans e)).elim
  · exact (cross A x y h (e.symm.trans f)).elim
  exact A.baseInj (e.symm.trans f)

theorem describe {i t k} (a : Pay A i t k) :
    (A.reg k ∧ t = A.old k) ∨ (¬ A.reg k ∧ Path A k i ∧ Stop A i) := by
  rcases a with ⟨_,g,e,rfl⟩ | ⟨_,_,d⟩
  · exact .inl ⟨g,e⟩
  exact d

theorem slotInj {i j t u k} (a : Pay A i t k) (b : Pay A j u k) : i = j := by
  rcases describe A a with ⟨g,e⟩ | ⟨n,p,s⟩ <;>
    rcases describe A b with ⟨h,f⟩ | ⟨m,q,d⟩
  · rw [e] at a
    rw [f] at b
    exact tokenInj A a b
  · exact (m g).elim
  · exact (n h).elim
  exact lastUnique A p q s d

theorem realize :
    ∃ (x : I → T) (z : I → R), Inj x ∧ Inj z ∧
      ∀ i, A.allow i (x i) ∧ A.fits (x i) (z i) := by
  let f i := Classical.choose (payable A i)
  have h i : Pay A i (f i).1 (f i).2 := Classical.choose_spec (payable A i)
  refine ⟨fun i => (f i).1,fun i => A.credit (f i).2,?_,?_,fun i => valid A (h i)⟩
  · intro i j e
    exact tokenInj A (show Pay A i (f j).1 (f i).2 from
      (congrArg (fun v => Pay A i v (f i).2) e).mp (h i)) (h j)
  · intro i j e
    have w : (f i).2 = (f j).2 := A.creditInj e
    exact slotInj A (show Pay A i (f i).1 (f j).2 from
      (congrArg (fun v => Pay A i (f i).1 v) w).mp (h i)) (h j)

variable {Q E K : Type}

def Covers (edge : T → E) (site : T → Q) (cap : K → Q → Prop) (t : T) :
    E ⊕ K → Prop
  | .inl e => edge t = e
  | .inr c => cap c (site t)

/-- Realize physical edges and site credits together with distinct directed tickets. -/
theorem joint (allow : I → T → Prop) (edge : T → E) (site : T → Q)
    (q : I → Q) (cap : K → Q → Prop)
    (bySite : ∀ i t, allow i t → site t = q i) :
    (∃ (x : I → T) (z : I → E ⊕ K), Inj x ∧ Inj z ∧
      ∀ i, allow i (x i) ∧ Covers edge site cap (x i) (z i)) ↔
    (∃ b : I → T, Inj b ∧ ∀ i, allow i (b i)) ∧
    (∃ z : I → E ⊕ K, Inj z ∧ ∀ i, ∃ t, allow i t ∧ Covers edge site cap t (z i)) := by
  constructor
  · rintro ⟨x,z,ix,iz,h⟩
    exact ⟨⟨x,ix,fun i => (h i).1⟩,⟨z,iz,fun i => ⟨x i,h i⟩⟩⟩
  rintro ⟨⟨b,ib,hb⟩,⟨z,iz,hz⟩⟩
  let w i := Classical.choose (hz i)
  have hw i : allow i (w i) ∧ Covers edge site cap (w i) (z i) :=
    Classical.choose_spec (hz i)
  let regular i := z i = Sum.inl (edge (w i))
  have flexible (i) (n : ¬ regular i) : ∃ k, z i = Sum.inr k := by
    have d := (hw i).2
    cases e : z i with
    | inl a =>
      rw [e] at d
      exact (n (e.trans (congrArg Sum.inl (show edge (w i) = a from d).symm))).elim
    | inr k => exact ⟨k,rfl⟩
  let A : Input I T (E ⊕ K) := {
    allow := allow, fits := Covers edge site cap, reg := regular, base := b, old := w
    credit := z, baseGood := hb, baseInj := ib
    good := fun i _ => hw i
    unique := fun i j a d e => iz (a.trans ((congrArg (fun v => Sum.inl (edge v)) e).trans d.symm))
    cash := by
      intro i n t h
      obtain ⟨k,e⟩ := flexible i n
      have d := (hw i).2
      rw [e] at d ⊢
      change cap k (site t)
      rw [bySite i t h, ← bySite i (w i) (hw i).1]
      exact d
    transfer := by
      intro i j _ eq r hr h t ht
      obtain ⟨l,n,rfl⟩ := hr
      obtain ⟨k,e⟩ := flexible l n
      have d := h (b i) (hb i)
      rw [e,eq] at d
      rw [e]
      change cap k (site t)
      rw [bySite j t ht, ← bySite j (w j) (hw j).1]
      exact d
    creditInj := iz }
  exact realize A

end Reassign743
