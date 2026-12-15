import BOFund
/- BO. A terminal universal vertex converts the even case into the odd
   case of the charged path estimate. -/
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c m n : ℕ}
set_option maxHeartbeats 2500000

def terminal : Option V → Option V → Prop
  | none, _ => False
  | some _, none => True
  | some x, some y => A x y

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem terminalChi (chi : ((n+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ((n+2 : ℕ) : ℕ∞) ≤ (fromRel (terminal A)).chromaticNumber := by
  by_contra! low
  rw [show n+2=n+1+1 by omega,ENat.natCast_add, Nat.cast_one,
    ENat.lt_add_one_iff (by simp)] at low
  obtain ⟨g⟩ := chromaticNumber_le_iff_colorable.mp low
  let e := Equiv.swap (g none) (Fin.last n)
  have last : e (g none)=Fin.last n := Equiv.swap_apply_left _ _
  have good (x : V) : (e (g (some x))).val < n := by
    have h : g (some x) ≠ g none := g.valid
      ((fromRel_adj _ _ _).mpr ⟨Option.some_ne_none _,.inl trivial⟩)
    have l : e (g (some x)) ≠ Fin.last n := by rw [← last];exact e.injective.ne h
    have : (e (g (some x))).val ≠ n := fun eq => l (Fin.ext eq)
    omega
  let p (x : V) : Fin n := ⟨(e (g (some x))).val,good x⟩
  have pc : (fromRel A).Colorable n := by
    refine ⟨Coloring.mk p ?_⟩
    intro x y h eq
    obtain ⟨ne,a⟩ := (fromRel_adj _ _ _).mp h
    have ge : g (some x) ≠ g (some y) :=
      g.valid ((fromRel_adj _ _ _).mpr ⟨fun f => ne (Option.some.inj f),a⟩)
    exact ge (e.injective (Fin.ext (congrArg (fun i : Fin n => i.val) eq)))
  have : n+1 ≤ n := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr pc)
  omega
#print axioms terminalChi

include ori in
theorem anyPath (hc : 0<c) (room : c ≤ n+1)
    (chi : ((n+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ p : Fin c → V, Function.Injective p ∧
      (∀ i j, i.val+1=j.val → A (p i) (p j)) ∧
      ∀ i, n+1 ≤ 2*(inc A univ (p i) \ univ.image p).card+c+i.val := by
  by_cases even : n+1=2*(n/2)+2
  · rw [even] at chi ⊢
    exact chargedPath A ori hc (by omega) chi
  have ch := terminalChi A chi
  rw [show n+2=2*(n/2)+2 by omega] at ch
  have asym : ∀ x y,terminal A x y → ¬ terminal A y x := by
    rintro (_|x) (_|y) <;> simp only [terminal] <;> tauto
  obtain ⟨q,qi,edge,slots⟩ := chargedPath (terminal A) asym (c:=c+1) (by omega) (by omega) ch
  have someAt (i : Fin c) : ∃ x, q i.castSucc=some x := by
    have step := edge i.castSucc i.succ rfl
    cases e : q i.castSucc with
    | some v => exact ⟨v,rfl⟩
    | none =>
      rw [e] at step
      exact False.elim step
  choose p eq using someAt
  have pi : Function.Injective p := by
    intro i j e
    have z := qi (show q i.castSucc=q j.castSucc by rw [eq,eq,e])
    exact Fin.ext (congrArg (fun a : Fin (c+1) => a.val) z)
  refine ⟨p,pi,?_,?_⟩
  · intro i j ij
    have z := edge i.castSucc j.castSucc ij
    rw [eq,eq] at z
    exact z
  intro i
  let L := inc (terminal A) univ (q i.castSucc) \ univ.image q
  let R := inc A univ (p i) \ univ.image p
  have sub : L ⊆ R.image some := by
    intro v h
    obtain ⟨mem,off⟩ := mem_sdiff.mp h
    have e := (mem_filter.mp mem).2
    rw [eq] at e
    cases v with
    | none => exact False.elim e
    | some v =>
      refine mem_image_of_mem some (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,?_⟩)
      rintro z
      obtain ⟨j,_,rfl⟩ := mem_image.mp z
      exact off (mem_image.mpr ⟨j.castSucc,mem_univ _,eq j⟩)
  have sz : L.card ≤ R.card := (card_le_card sub).trans card_image_le
  have price : 2*(n/2)+2 ≤ 2*L.card+(c+1)+i.val := slots i.castSucc
  change n+1 ≤ 2*R.card+c+i.val
  omega
#print axioms anyPath
end BurrP1.Twin.Spine.Multi
