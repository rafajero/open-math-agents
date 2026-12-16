import CDBundle
/- Burr • P02.1.4 L13.5 • CE • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- CEBase
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [DecidableEq V]

/-- Extended colour index. The original f retains its path meaning. -/
def paintRank (f : V → ℕ) (P6 P7 P8 : Finset V) (s : ℕ) (x : V) :=
  if x∈P6 then s+6 else if x∈P7 then s+7 else if x∈P8 then s+8 else f x

variable [Fintype V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x)
set_option maxHeartbeats 2200000

def Can6 (Z F H : Finset V) (f : V → ℕ) (D s : ℕ) (x : V) :=
  x∈Z \ (F ∪ H) ∧ f x=0 ∧ 1≤credit A F H x ∧
  (∃ y, A y x ∧ f y=s+5) ∧ (out A univ x).card=D ∧
  ∀ y∈Rich A Z F H ∪ H, ¬ A x y

def Can7 (Z F H : Finset V) (f : V → ℕ) (P6 : Finset V) (s i : ℕ) (x : V) :=
  x∈Z \ (F ∪ H) ∧ f x=0 ∧ x∉P6 ∧ (i=s+6 → 1≤credit A F H x) ∧
  ∃ y, A y x ∧ (y∈P6 ∨ f y=s+6)

/-- The eighth class also receives the extended sixth class. This
certifies only s+7 path vertices when the predecessor is in P6. -/
def Can8 (Z F H : Finset V) (f : V → ℕ) (P6 P7 : Finset V) (s i : ℕ) (x : V) :=
  x∈Z \ (F ∪ H) ∧ f x=0 ∧ x∉P6 ∧ x∉P7 ∧ (i=s+6 → 1≤credit A F H x) ∧
  ∃ y, A y x ∧ (y∈P6 ∨ f y=s+6)

structure Layers (Z F H : Finset V) (f : V → ℕ) (P6 P7 P8 : Finset V) (D s i : ℕ) : Prop where
  mem6 : ∀ x∈P6, Can6 A Z F H f D s x
  mem7 : ∀ x∈P7, Can7 A Z F H f P6 s i x
  mem8 : ∀ x∈P8, Can8 A Z F H f P6 P7 s i x
  sep6 : ∀ x∈P6, ∀ y, y∈P6 ∨ f y=s+6 → ¬ A x y ∧ ¬ A y x
  sep7 : ∀ x∈P7, ∀ y, y∈P7 ∨ f y=s+7 → ¬ A x y ∧ ¬ A y x
  sep8 : ∀ x∈P8, ∀ y, y∈P8 ∨ f y=s+8 → ¬ A x y ∧ ¬ A y x
  max6 : ∀ x, Can6 A Z F H f D s x → x∉P6 →
    ∃ y, (y∈P6 ∨ f y=s+6) ∧ (A x y ∨ A y x)
  max7 : ∀ x, Can7 A Z F H f P6 s i x → x∉P7 →
    ∃ y, (y∈P7 ∨ f y=s+7) ∧ (A x y ∨ A y x)
  max8 : ∀ x, Can8 A Z F H f P6 P7 s i x → x∉P8 →
    ∃ y, (y∈P8 ∨ f y=s+8) ∧ (A x y ∨ A y x)

/- A predicate may depend on all the previous choices. It does not
depend on the set being chosen in the current step. -/
include ori in
omit [DecidableRel A] in
theorem extendLayer (want original : V → Prop) :
    ∃ P : Finset V, (∀ x∈P, want x) ∧
      (∀ x∈P, ∀ y, y∈P ∨ original y → ¬ A x y ∧ ¬ A y x) ∧
      ∀ x, want x → x∉P → ∃ y, (y∈P ∨ original y) ∧ (A x y ∨ A y x) := by
  let ok (P : Finset V) := (∀ x∈P, want x) ∧
    ∀ x∈P, ∀ y, y∈P ∨ original y → ¬ A x y ∧ ¬ A y x
  let C := univ.filter ok
  obtain ⟨P,hp,top⟩ := C.exists_max_image Finset.card ⟨∅,by simp [C,ok]⟩
  obtain ⟨mem,sep⟩ := (mem_filter.mp hp).2
  refine ⟨P,mem,sep,?_⟩
  intro x hx off
  by_contra! none
  have bigger : insert x P ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · exact hx
      exact mem y h
    intro y hy z hz
    by_cases e : y=x
    · subst y
      by_cases h : z=x
      · subst z;exact ⟨fun p => ori _ _ p p,fun p => ori _ _ p p⟩
      exact none z (hz.imp_left fun m => (mem_insert.mp m).resolve_left h)
    have yp := (mem_insert.mp hy).resolve_left e
    by_cases h : z=x
    · subst z;exact (none y (.inl yp)).symm
    exact sep y yp z (hz.imp_left fun m => (mem_insert.mp m).resolve_left h)
  exact (card_lt_card (ssubset_insert off)).not_ge (top _ bigger)
#print axioms extendLayer

include ori in
theorem layersExist (Z F H : Finset V) (f : V → ℕ) (D s i : ℕ) :
    ∃ P6 P7 P8, Layers A Z F H f P6 P7 P8 D s i := by
  obtain ⟨P6,h6,a6,m6⟩ :=
    extendLayer A ori (Can6 A Z F H f D s) (fun y => f y=s+6)
  obtain ⟨P7,h7,a7,m7⟩ :=
    extendLayer A ori (Can7 A Z F H f P6 s i) (fun y => f y=s+7)
  obtain ⟨P8,h8,a8,m8⟩ :=
    extendLayer A ori (Can8 A Z F H f P6 P7 s i) (fun y => f y=s+8)
  exact ⟨P6,P7,P8,h6,h7,h8,a6,a7,a8,m6,m7,m8⟩
#print axioms layersExist
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CEPaint
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
theorem paletteJoin (Z F H : Finset V) (h : Collective A Z F H m s j)
    (hn : 0<n) (pal : Density.colours A F n) (room : c-1+n≤r)
    (d : V → ℕ) (bound : ∀ x,d x<c)
    (blank : ∀ x∈F∪H,d x=0)
    (diff : ∀ x y,0<d x → 0<d y → (fromRel A).Adj x y → d x≠d y) :
    ∃ p : V → Fin r, Proper A (Mark d ∪ (F ∪ H)) p ∧
      (∀ x ∈ Mark d, (p x).val+1=d x) ∧ ∀ x∈H,∀ y∈H,p x=p y := by
  obtain ⟨g,good,flat⟩ := collectivePaint A Z F H h hn pal
  let p (x : V) : Fin (r) :=
    ⟨if 0 < d x then d x-1 else c-1+(g x).val,by
       have := bound x;have := (g x).isLt;split <;> omega⟩
  have ini (x) (a : x ∈ Mark d ∪ (F ∪ H)) (zero : ¬0<d x) : x ∈ F ∪ H :=
    (mem_union.mp a).resolve_left (fun u => zero (mem_filter.mp u).2)
  refine ⟨p,?_,?_,?_⟩
  · intro x hx y hy e eq
    have z := congrArg Fin.val eq
    have := bound x;have := bound y
    dsimp only [p] at z
    split_ifs at z with xp yp yp
    · exact diff x y xp yp e (by omega)
    · omega
    · omega
    have xf := ini _ hx xp
    have yf := ini _ hy yp
    rcases ((fromRel_adj _ _ _).mp e).2 with a|a
    · exact good x xf y yf a (Fin.ext (by omega))
    exact good y yf x xf a (Fin.ext (by omega))
  · intro x u
    have v := (mem_filter.mp u).2
    change (p x).val+1=d x; change 0<d x at v;dsimp only [p];rw [if_pos v];omega
  intro x hx y hy
  apply Fin.ext
  have ex := blank x (mem_union_right _ hx)
  have ey := blank y (mem_union_right _ hy)
  simp [p,ex,ey,flat x hx,flat y hy]
#print axioms paletteJoin

theorem richMarked (Z F H : Finset V) (h : Collective A Z F H m s j)
    (f : V → ℕ) (opt : Maximal A (Z \ (F ∪ H)) (coins A F H s) (s+9) f)
    (x : V) (hx : x∈Rich A Z F H) : 0<f x := by
  by_contra! low
  have q := start A _ _ _ opt (richPoint A Z F H h x hx).1 (by omega)
  simp [coins,(mem_filter.mp hx).2] at q
#print axioms richMarked
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CEDiff
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
theorem layered (Z F H : Finset V) (h : Collective A Z F H m s j)
    (hc : s+9≤c) (hn : 0<n) (pal : Density.colours A F n) (room : c-1+n≤r)
    (f : V → ℕ) (P6 P7 P8 : Finset V)
    (opt : Maximal A (Z \ (F ∪ H)) (coins A F H s) (s+9) f)
    (bd : ∀ x,f x<c) (lay : Layers A Z F H f P6 P7 P8 m s j) :
    let d := paintRank f P6 P7 P8 s
    ∃ p : V → Fin r, Proper A (Mark d ∪ (F ∪ H)) p ∧
      (∀ x ∈ Mark d, (p x).val+1=d x) ∧ ∀ x∈H,∀ y∈H,p x=p y := by
  let d := paintRank f P6 P7 P8 s
  apply paletteJoin A Z F H h hn pal room d
  · intro x
    have := bd x
    unfold d paintRank;split_ifs <;> omega
  · intro x hx
    have notin (e : x∈Z \ (F ∪ H)) : False := (mem_sdiff.mp e).2 hx
    have no6 : x∉P6 := fun k => notin (lay.mem6 x k).1
    have no7 : x∉P7 := fun k => notin (lay.mem7 x k).1
    have no8 : x∉P8 := fun k => notin (lay.mem8 x k).1
    simp only [d,paintRank,if_neg no6,if_neg no7,if_neg no8]
    by_contra! bad;exact notin (opt.1 x (by omega)).1
  intro x y xp yp adj eq
  have check (a z : V) (e : (fromRel A).Adj a z) (tie : d a=d z) : d a=f a := by
    unfold d paintRank at tie ⊢
    have no (u : ¬A a z ∧ ¬A z a) : False :=
      ((fromRel_adj _ _ _).mp e).2.elim u.1 u.2
    by_cases m6 : a∈P6
    · exfalso
      apply no (lay.sep6 a m6 z ?_)
      rw [if_pos m6] at tie
      split_ifs at tie <;> first | exact .inl (by assumption) | exact .inr (by omega)
    rw [if_neg m6] at tie ⊢
    by_cases m7 : a∈P7
    · exfalso
      apply no (lay.sep7 a m7 z ?_)
      rw [if_pos m7] at tie
      split_ifs at tie <;> first | exact .inl (by assumption) | exact .inr (by omega)
    rw [if_neg m7] at tie ⊢
    by_cases m8 : a∈P8
    · exfalso
      apply no (lay.sep8 a m8 z ?_)
      rw [if_pos m8] at tie
      split_ifs at tie <;> first | exact .inl (by assumption) | exact .inr (by omega)
    rw [if_neg m8] at tie ⊢
  have xq := check _ _ adj eq
  have yq := check _ _ adj.symm eq.symm
  rw [xq] at xp eq
  rw [yq] at yp eq
  exact apart A opt xp yp adj eq
#print axioms layered
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CEPack
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
structure Painted (Z F H : Finset V) (f : V → ℕ) (P6 P7 P8 : Finset V)
    (b c s i : ℕ) (p : V → Fin (2*(b+c-1)+5+s)) : Prop where
  group : Collective A Z F H (b+c-1) s i
  opt : Maximal A (Z \ (F ∪ H)) (coins A F H s) (s+9) f
  lay : Layers A Z F H f P6 P7 P8 (b+c-1) s i
  proper : Proper A (Mark (paintRank f P6 P7 P8 s) ∪ (F ∪ H)) p
  eq : ∀ x∈Mark (paintRank f P6 P7 P8 s), (p x).val+1=paintRank f P6 P7 P8 s x
  flat : ∀ x∈H,∀ y∈H,p x=p y

include ori in
theorem prepareNine (Z F H : Finset V) (h : Collective A Z F H (b+c-1) s j)
    (hc : s+9≤c) (pal : Density.colours A F (c+2*(2+b)+s))
    (no : ¬ SpinePath A (Z \ (F ∪ H)) (coins A F H s) (s+9) c) :
    ∃ f P6 P7 P8 p, Painted A Z F H f P6 P7 P8 b c s j p := by
  obtain ⟨f,opt⟩ := best A _ _ _ (by omega) no
  obtain ⟨P6,P7,P8,lay⟩ := layersExist A ori Z F H f (b+c-1) s j
  obtain ⟨p,proper,eq,flat⟩ := layered A Z F H h hc (by omega) pal
    (by omega : c-1+(c+2*(2+b)+s) ≤ 2*(b+c-1)+5+s) f P6 P7 P8 opt
    (bounded A _ _ _ (by omega) no opt.1) lay
  exact ⟨f,P6,P7,P8,p,h,opt,lay,proper,eq,flat⟩
#print axioms prepareNine
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
