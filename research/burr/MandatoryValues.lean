/-
Mandatory values under intersection of row sets
Rafael Jerônimo de Lima e Silva with OpenAI Codex, 2026.

For any fixed lists admitting a common injection, the mandatory values
of the intersection of a nonempty family of sets of rows are exactly
the values mandatory on every member. No finiteness assumptions.
The proof uses alternating reachability and pasting injections.
Motivated by list assignments in the oriented tree problem of Burr.
This independent matching lemma does not settle the conjecture.
-/
namespace Owner69
variable {I V : Type}

/-- Mandatory values propagate to every option of a row carrying one.
    Neither the family nor its lists need be finite. -/
theorem ownerClosed (L : I → V → Prop) (r : I) (f : I → V)
    (fi : ∀ i j, f i = f j → i = j) (fl : ∀ i, L i (f i))
    (forced : ∀ h : I → V, (∀ i j, h i = h j → i = j) →
      (∀ i, L i (h i)) → ∃ i, h i = f r)
    (y : V) (hy : L r y) (g : I → V)
    (gi : ∀ i j, g i = g j → i = j) (gl : ∀ i, L i (g i)) :
    ∃ i, g i = y := by
  classical
  apply Classical.byContradiction
  intro miss
  let A := fun i : I => ∀ P : I → Prop, P r →
    (∀ j k, P j → g j = f k → P k) → P i
  have root : A r := fun _ hr _ => hr
  have step : ∀ i j, A i → g i = f j → A j := by
    intro i j ai e P pr ps
    exact ps i j (ai P pr ps) e
  let b := fun i => if A i then g i else f i
  have bg : ∀ i, A i → b i = g i := fun _ t => if_pos t
  have bf : ∀ i, ¬ A i → b i = f i := fun _ t => if_neg t
  have bi : ∀ i j, b i = b j → i = j := by
    intro i j e
    by_cases a : A i
    · rw [bg i a] at e
      by_cases c : A j
      · rw [bg j c] at e
        exact gi i j e
      · rw [bf j c] at e
        exact (c (step i j a e)).elim
    · rw [bf i a] at e
      by_cases c : A j
      · rw [bg j c] at e
        exact (a (step j i c e.symm)).elim
      · rw [bf j c] at e
        exact fi i j e
  have bl : ∀ i, L i (b i) := by
    intro i
    by_cases a : A i
    · rw [bg i a]
      exact gl i
    · rw [bf i a]
      exact fl i
  obtain ⟨k,ek⟩ := forced b bi bl
  have back : ∃ i, A i ∧ g i = f r := by
    by_cases a : A k
    · rw [bg k a] at ek
      exact ⟨k,a,ek⟩
    · rw [bf k a] at ek
      exact (a ((fi k r ek).symm ▸ root)).elim
  have predA : ∀ i, A i → ∃ j, A j ∧ g j = f i := by
    intro i ai
    apply ai (fun u => ∃ j, A j ∧ g j = f u) back
    rintro j u ⟨v,av,ev⟩ e
    exact ⟨j,step v j av ev,e⟩
  let p := fun i => if i = r then y else f i
  have pr : p r = y := if_pos rfl
  have po : ∀ i, i ≠ r → p i = f i := fun _ t => if_neg t
  have py : ∀ i, A i → p i = y → i = r := by
    intro i ai e
    by_cases a : i = r
    · exact a
    · rw [po i a] at e
      obtain ⟨j,_,ej⟩ := predA i ai
      exact (miss ⟨j,ej.trans e⟩).elim
  have sep : ∀ i j, A i → A j → p i = p j → i = j := by
    intro i j ai aj e
    by_cases a : i = r
    · rw [a,pr] at e
      exact a.trans (py j aj e.symm).symm
    · by_cases c : j = r
      · rw [c,pr] at e
        exact (py i ai e).trans c.symm
      · rw [po i a,po j c] at e
        exact fi i j e
  have cross : ∀ i j, A i → p i = g j → A j := by
    intro i j ai e
    by_cases a : i = r
    · rw [a,pr] at e
      exact (miss ⟨j,e.symm⟩).elim
    · rw [po i a] at e
      obtain ⟨v,av,ev⟩ := predA i ai
      exact gi v j (ev.trans e) ▸ av
  let c := fun i => if A i then p i else g i
  have cp : ∀ i, A i → c i = p i := fun _ t => if_pos t
  have cg : ∀ i, ¬ A i → c i = g i := fun _ t => if_neg t
  have ci : ∀ i j, c i = c j → i = j := by
    intro i j e
    by_cases a : A i
    · rw [cp i a] at e
      by_cases t : A j
      · rw [cp j t] at e
        exact sep i j a t e
      · rw [cg j t] at e
        exact (t (cross i j a e)).elim
    · rw [cg i a] at e
      by_cases t : A j
      · rw [cp j t] at e
        exact (a (cross j i t e.symm)).elim
      · rw [cg j t] at e
        exact gi i j e
  have cl : ∀ i, L i (c i) := by
    intro i
    by_cases a : A i
    · rw [cp i a]
      by_cases t : i = r
      · rw [t,pr]
        exact hy
      · rw [po i t]
        exact fl i
    · rw [cg i a]
      exact gl i
  obtain ⟨i,ei⟩ := forced c ci cl
  by_cases a : A i
  · rw [cp i a] at ei
    by_cases t : i = r
    · rw [t,pr] at ei
      obtain ⟨j,_,ej⟩ := back
      exact miss ⟨j,ej.trans ei.symm⟩
    · rw [po i t] at ei
      exact t (fi i r ei)
  · rw [cg i a] at ei
    obtain ⟨j,aj,ej⟩ := back
    exact a (gi j i (ej.trans ei.symm) ▸ aj)
end Owner69
namespace Joint71
variable {I V K : Type}

def Fits (L : I → V → Prop) (P : I → Prop) (f : I → V) : Prop :=
  (∀ i, P i → L i (f i)) ∧ (∀ i j, P i → P j → f i = f j → i = j)

def Must (L : I → V → Prop) (P : I → Prop) (x : V) : Prop :=
  ∀ g, Fits L P g → ∃ i, P i ∧ g i = x

theorem close (L : I → V → Prop) (P : I → Prop) (f : I → V)
    (fit : ∀ i, L i (f i)) (inj : ∀ i j, f i = f j → i = j)
    (i : I) (m : Must L P (f i)) :
    P i ∧ ∀ y, L i y → Must L P y := by
  classical
  obtain ⟨j,pj,e⟩ := m f ⟨fun k _ => fit k,fun k l _ _ => inj k l⟩
  have pi : P i := inj j i e ▸ pj
  refine ⟨pi,?_⟩
  intro y hy g hg
  let R := fun k : Subtype P => L k.val
  let F := fun k : Subtype P => f k.val
  have req : ∀ h : Subtype P → V,
      (∀ a b, h a = h b → a = b) → (∀ a, R a (h a)) → ∃ a, h a = f i := by
    intro h hi hl
    let ext := fun a => if ha : P a then h ⟨a,ha⟩ else f a
    have ex : ∀ a (ha : P a), ext a = h ⟨a,ha⟩ := fun a ha => dif_pos ha
    have ok : Fits L P ext := by
      constructor
      · intro a ha
        rw [ex a ha]
        exact hl ⟨a,ha⟩
      · intro a b ha hb he
        rw [ex a ha,ex b hb] at he
        exact congrArg Subtype.val (hi _ _ he)
    obtain ⟨a,ha,he⟩ := m ext ok
    exact ⟨⟨a,ha⟩,(ex a ha).symm.trans he⟩
  obtain ⟨a,ea⟩ := Owner69.ownerClosed R ⟨i,pi⟩ F
    (fun k l h => Subtype.ext (inj _ _ h)) (fun k => fit k.val)
    req y hy (fun k => g k.val)
    (fun k l h => Subtype.ext (hg.2 _ _ k.property l.property h))
    (fun k => hg.1 _ k.property)
  exact ⟨a.val,a.property,ea⟩

/-- Arbitrary nonempty intersections of row systems, with a common
    feasible injection. The value set and row set need not be finite. -/
theorem intersection (L : I → V → Prop) (P : K → I → Prop)
    (f : I → V) (fit : ∀ i, L i (f i)) (inj : ∀ i j, f i = f j → i = j)
    (k0 : K) (x : V) :
    Must L (fun i => ∀ k, P k i) x ↔ ∀ k, Must L (P k) x := by
  classical
  constructor
  · intro h k g hg
    obtain ⟨i,p,e⟩ := h g ⟨fun i pi => hg.1 i (pi k),
      fun i j pi pj => hg.2 i j (pi k) (pj k)⟩
    exact ⟨i,p k,e⟩
  intro all g hg
  let Z := fun y => ∀ k, Must L (P k) y
  have inside : ∀ i, Z (f i) → ∀ k, P k i :=
    fun i h k => (close L (P k) f fit inj i (h k)).1
  have nextZ : ∀ i, Z (f i) → Z (g i) := by
    intro i h k
    exact (close L (P k) f fit inj i (h k)).2 (g i) (hg.1 i (inside i h))
  let b := fun i => if Z (f i) then g i else f i
  have yes : ∀ i, Z (f i) → b i = g i := fun _ h => if_pos h
  have no : ∀ i, ¬ Z (f i) → b i = f i := fun _ h => if_neg h
  have ok : Fits L (P k0) b := by
    constructor
    · intro i _
      by_cases a : Z (f i)
      · rw [yes i a]
        exact hg.1 i (inside i a)
      · rw [no i a]
        exact fit i
    · intro i j _ _ e
      by_cases a : Z (f i)
      · rw [yes i a] at e
        by_cases d : Z (f j)
        · rw [yes j d] at e
          exact hg.2 i j (inside i a) (inside j d) e
        · rw [no j d] at e
          exact (d (e ▸ nextZ i a)).elim
      · rw [no i a] at e
        by_cases d : Z (f j)
        · rw [yes j d] at e
          exact (a (e.symm ▸ nextZ j d)).elim
        · rw [no j d] at e
          exact inj i j e
  obtain ⟨i,_,e⟩ := all k0 b ok
  by_cases a : Z (f i)
  · exact ⟨i,inside i a,(yes i a).symm.trans e⟩
  · rw [no i a] at e
    exact (a (e.symm ▸ all)).elim
end Joint71

