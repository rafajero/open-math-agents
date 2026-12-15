import BOJoin
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c n b d : ℕ}
set_option maxHeartbeats 2000000

omit [Fintype V] in
theorem regSequence (U : Finset V) (ne : U.Nonempty)
    (deg : ∀ x ∈ U, n≤(inc A U x).card) :
    ∃ p : Fin n → V, Function.Injective p ∧ (∀ i, p i ∈ U) ∧
      ∀ i j, i.val+1=j.val → A (p i) (p j) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p,pi,ps,path⟩ := ih (fun x hx => (Nat.le_succ _).trans (deg x hx))
    have lift : ∃ v ∈ U, v ∉ univ.image p ∧ ∀ j : Fin n, j.val=0 → A v (p j) := by
      by_cases h : n=0
      · subst n
        obtain ⟨x,hx⟩ := ne
        exact ⟨x,hx,by simp,fun j => Fin.elim0 j⟩
      let i : Fin n := ⟨0,by omega⟩
      have sz : (univ.image p).card ≤ n := card_image_le.trans (by simp)
      obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card (sz.trans_lt (deg _ (ps i)))
      obtain ⟨mem,e⟩ := mem_filter.mp hv
      exact ⟨v,mem,off,fun j hj => (show j=i from Fin.ext hj).symm ▸ e⟩
    obtain ⟨v,hv,off,link⟩ := lift
    let q : Fin (n+1) → V := Fin.cons v p
    have sep (j) : v ≠ p j := fun e => off (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
    refine ⟨q,?_,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [q]
      · exact fun h => (sep _ h).elim
      · exact (sep _).symm
      exact fun h => pi h
    · intro i
      cases i using Fin.cases with
      | zero => simpa [q] using hv
      | succ i => simpa [q] using ps i
    intro i j eq
    cases j using Fin.cases with
    | zero => simp at eq
    | succ j =>
      cases i using Fin.cases with
      | zero => simpa [q] using link j (by simp at eq;omega)
      | succ i => simpa [q] using path i j (by simp at eq;omega)
#print axioms regSequence

include ori in
omit [Fintype V] in
theorem regSpare (S : Finset V) (p : Fin c → V)
    (pi : Function.Injective p)
    (path : ∀ i j, i.val+1=j.val → A (p i) (p j))
    (deg : ∀ i, b+c ≤ (inc A S (p i)).card)
    (i : Fin c) (live : i.val+1<c) :
    b+2 ≤ (inc A S (p i) \ univ.image p).card := by
  let q := p ∘ Fin.rev
  have rev (j k : Fin c) (e : j.val+1=k.val) : A (q k) (q j) := by
    exact path k.rev j.rev (by simp only [Fin.val_rev];omega)
  have price := missTwo A ori q (pi.comp Fin.rev_injective) rev S i.rev
    (by simp only [Fin.val_rev];omega)
  have e : univ.image q = univ.image p := by
    ext v
    constructor
    · intro hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem p (mem_univ j.rev)
    intro hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨j.rev,mem_univ _,by simp [q]⟩
  rw [e,show q i.rev=p i by simp [q]] at price
  have := deg i
  omega
#print axioms regSpare

include ori in
omit [Fintype V] in
theorem regPath (S : Finset V) (ne : S.Nonempty)
    (deg : ∀ x ∈ S, b+c ≤ (inc A S x).card ∧ b+c ≤ (out A S x).card)
    (a : Fin 2 → Fin c) (ai : Function.Injective a) (hb : 2 ≤ b) :
    ∃ (p : Fin c → V) (j : Fin 2), Function.Injective p ∧ (∀ i, p i ∈ S) ∧
      (∀ i l, i.val+1=l.val → A (p i) (p l)) ∧
      b+2 ≤ (inc A S (p ⟨0,by have := (a 0).isLt;omega⟩) \ univ.image p).card ∧
      b+2 ≤ (inc A S (p (a j)) \ univ.image p).card ∧
      ∀ y ∈ inc A S (p (a j)) \ univ.image p, ∃ g : Fin 2 → V,
        Function.Injective g ∧ g j=y ∧ ∀ z, g z ∈ inc A S (p (a z)) \ univ.image p := by
  have diff : a 0 ≠ a 1 := ai.ne (by decide)
  have hc : 2≤c := by omega
  have live : ∃ j, (a j).val+1<c := by
    by_cases first : (a 0).val+1<c
    · exact ⟨0,first⟩
    exact ⟨1,by omega⟩
  obtain ⟨j,jl⟩ := live
  obtain ⟨p,pi,ps,path⟩ := regSequence A (n:=c) S ne
    (fun x hx => (Nat.le_add_left _ _).trans (deg x hx).1)
  have lower (i) : b+c ≤ (inc A S (p i)).card := (deg _ (ps i)).1
  have sp := regSpare A ori S p pi path lower
  refine ⟨p,j,pi,ps,path,sp _ (by simp;omega),sp _ jl,?_⟩
  intro y hy
  let L (z : Fin 2) := inc A S (p (a z)) \ univ.image p
  have alt (z : Fin 2) : ∃ w ∈ L z, w ≠ y := by
    have all := outside A ori S p (a z)
    have := lower (a z)
    have sz : ({y} : Finset V).card < (L z).card := by
      rw [card_singleton];unfold L;omega
    obtain ⟨w,m,n⟩ := exists_mem_notMem_of_card_lt_card sz
    exact ⟨w,m,by simpa using n⟩
  choose h mem sep using alt
  let g (z : Fin 2) := if z=j then y else h z
  refine ⟨g,?_,if_pos rfl,?_⟩
  · intro u v e
    unfold g at e
    split_ifs at e <;> first | omega | exact (sep _ e).elim | exact (sep _ e.symm).elim
  intro z
  by_cases eq : z=j
  · subst z;simpa [g] using hy
  simpa [g,eq,L] using mem z
#print axioms regPath
end BurrP1.Twin.Spine.Multi
