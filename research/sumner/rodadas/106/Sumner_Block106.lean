import Sumner_Count106
import Sumner_Palette106
namespace SumnerLocal.Round106
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
def Painted (r : V → Finset V) (S : Finset V) (f : V → Fin 7) :=
  (∀ x ∈ S, ∀ y ∈ S, f x = f y → x=y) ∧
  (∀ x ∈ S, ∀ y ∈ r x, y ∈ S ∧ pal (f x) (f y))
def Block (r : V → Finset V) := ∃ S : Finset V, S.card=7 ∧ ∃ f, Painted r S f

private theorem add_painted {r : V → Finset V} {S : Finset V} {f : V → Fin 7}
    (old : Painted r S f) (v : V) (c : Fin 7) (off : v ∉ S)
    (free : ∀ x ∈ S, f x ≠ c) (arcs : ∀ y ∈ r v, y ∈ S ∧ pal c (f y)) :
    Painted r (insert v S) (fun x => if x=v then c else f x) := by
  have ne : ∀ x ∈ S, x ≠ v := fun _ hx e => off (e ▸ hx)
  constructor
  · intro x hx y hy eq
    rcases mem_insert.mp hx with ex | ox <;> rcases mem_insert.mp hy with ey | oy
    · exact ex.trans ey.symm
    · subst x
      simp [ne y oy] at eq
      exact (free y oy eq.symm).elim
    · subst y
      simp [ne x ox] at eq
      exact (free x ox eq).elim
    · exact old.1 x ox y oy (by simpa [ne x ox,ne y oy] using eq)
  · intro x hx y hy
    rcases mem_insert.mp hx with ex | ox
    · subst x
      obtain ⟨oy,edge⟩ := arcs y hy
      exact ⟨mem_insert_of_mem oy,by simpa [ne y oy] using edge⟩
    · obtain ⟨oy,edge⟩ := old.2 x ox y hy
      exact ⟨mem_insert_of_mem oy,by simpa [ne x ox,ne y oy] using edge⟩

private def indices {K : Finset V} {n : Nat} (e : K ≃ Fin n) (T : Finset V) :=
  univ.filter fun i => (e.symm i).val ∈ T
private theorem indexBound {K : Finset V} {n : Nat} (e : K ≃ Fin n) (T : Finset V) :
    (indices e T).card ≤ T.card :=
  card_le_card_of_inj_on (fun i => (e.symm i).val)
    (fun _ hi => (mem_filter.mp hi).2)
    (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
private def onSinks {r : V → Finset V} {n : Nat} (e : sinks r ≃ Fin n) (f : Fin n → Fin 7)
    (x : V) : Fin 7 := if hx : x ∈ sinks r then f (e ⟨x,hx⟩) else 0

private theorem paintedSinks (r : V → Finset V) {n : Nat} (e : sinks r ≃ Fin n)
    (f : Fin n → Fin 7) (inj : Function.Injective f) : Painted r (sinks r) (onSinks e f) := by
  constructor
  · intro x hx y hy eq
    simp only [onSinks,dif_pos hx,dif_pos hy] at eq
    exact congrArg Subtype.val (e.injective (inj eq))
  · intro x hx y hy
    have emp := (mem_filter.mp hx).2
    simp [emp] at hy

private theorem details {r : V → Finset V} {x : V} (h : x ∈ small r (sinks r)) :
    x ∉ sinks r ∧ r x ⊆ sinks r ∧ (r x).card ≤ 2 := by
  obtain ⟨_,hp,sub,cap⟩ := mem_filter.mp h
  exact ⟨fun hx => hp.ne_empty (mem_filter.mp hx).2,sub,cap⟩

private theorem colorArc {r : V → Finset V} {n : Nat} (e : sinks r ≃ Fin n)
    (f : Fin n → Fin 7) (x : V) (c : Fin 7) (sub : r x ⊆ sinks r)
    (cov : ∀ i ∈ indices e (r x), pal c (f i)) :
    ∀ y ∈ r x, y ∈ sinks r ∧ pal c (onSinks e f y) := by
  intro y hy
  have h := sub hy
  let z : sinks r := ⟨y,h⟩
  have iz : e z ∈ indices e (r x) := mem_filter.mpr ⟨mem_univ _,by simpa [z] using hy⟩
  exact ⟨h,by simpa [onSinks,h,z] using cov _ iz⟩

/-- A five-sink block using only the numerical tree edge budget, the leaf
profile and the no-four-cycle consequence of being an underlying forest. -/
theorem five_block (r : V → Finset V)
    (budget : (∑ x, (r x).card) + 1 = Fintype.card V)
    (pos : ∀ x ∈ sinks r, 0 < incoming r x)
    (leaves : ((sinks r).filter fun x => incoming r x = 1).card = 2)
    (size : (sinks r).card = 5)
    (square : ∀ x y, x ≠ y → ((r x) ∩ (r y)).card ≤ 1) : Block r := by
  classical
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp ((choose_small r budget pos leaves).1 size.symm)
  obtain ⟨ox,sx,cx⟩ := details hx
  obtain ⟨oy,sy,cy⟩ := details hy
  let e := Fintype.equivFinOfCardEq (α:= ↥(sinks r)) (by simpa using size)
  let A := indices e (r x)
  let B := indices e (r y)
  have ab : A ∩ B = indices e ((r x) ∩ (r y)) := by ext i; simp [A,B,indices]
  obtain ⟨f,hf,hcov⟩ := List.any_eq_true.mp (lookup5 A B ((indexBound e _).trans cx)
    ((indexBound e _).trans cy) (ab ▸ (indexBound e _).trans (square x y xy)))
  have safeF := List.all_eq_true.mp safe5 _ hf
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at safeF
  simp only [cover5,Bool.and_eq_true,decide_eq_true_eq] at hcov
  let g := onSinks e f
  have floorG (t : V) (ht : t ∈ sinks r) : 2 ≤ (g t).val := by
    simpa [g,onSinks,ht] using safeF.1 (e ⟨t,ht⟩)
  have arcsX := colorArc e f x 0 sx hcov.1
  have arcsY := colorArc e f y 1 sy hcov.2
  have first := add_painted (paintedSinks r e f safeF.2) x 0 ox
    (fun t ht eq => by have h := floorG t ht; change g t = 0 at eq; rw [eq] at h; contradiction) arcsX
  have outside : y ∉ insert x (sinks r) := fun h => (mem_insert.mp h).elim (Ne.symm xy) oy
  refine ⟨insert y (insert x (sinks r)),by rw [card_insert_of_not_mem outside,card_insert_of_not_mem ox,size],(fun t => if t=y then 1 else if t=x then 0 else g t),?_⟩
  apply add_painted first y 1 outside
  · intro t ht
    rcases mem_insert.mp ht with eq | old
    · simp [eq]
    · have ne : t ≠ x := fun eq => ox (eq ▸ old)
      simp only [if_neg ne]
      intro eq
      have h := floorG t old
      change g t = 1 at eq
      rw [eq] at h
      contradiction
  · intro t ht
    obtain ⟨old,arc⟩ := arcsY t ht
    have ne : t ≠ x := fun eq => ox (eq ▸ old)
    exact ⟨mem_insert_of_mem old,by simpa [ne] using arc⟩

theorem six_block (r : V → Finset V)
    (budget : (∑ x, (r x).card) + 1 = Fintype.card V)
    (pos : ∀ x ∈ sinks r, 0 < incoming r x)
    (leaves : ((sinks r).filter fun x => incoming r x = 1).card = 2)
    (size : (sinks r).card = 6) : Block r := by
  classical
  have num := (choose_small r budget pos leaves).2 size.symm
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (small r (sinks r)).card by omega)
  obtain ⟨ox,sx,cx⟩ := details hx
  let e := Fintype.equivFinOfCardEq (α:= ↥(sinks r)) (by simpa using size)
  obtain ⟨f,hf,hcov⟩ := List.any_eq_true.mp (lookup6 (indices e (r x)) ((indexBound e _).trans cx))
  have safeF := List.all_eq_true.mp safe6 _ hf
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at safeF
  simp only [cover6,decide_eq_true_eq] at hcov
  refine ⟨insert x (sinks r),by rw [card_insert_of_not_mem ox,size],(fun t => if t=x then 0 else onSinks e f t),?_⟩
  apply add_painted (paintedSinks r e f safeF.2) x 0 ox _ (colorArc e f x 0 sx hcov)
  intro t ht eq
  simp only [onSinks,dif_pos ht] at eq
  have h := safeF.1 (e ⟨t,ht⟩)
  rw [eq] at h
  contradiction

set_option linter.hashCommand false
#print axioms five_block
#print axioms six_block
end SumnerLocal.Round106
