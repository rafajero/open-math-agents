import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# Degree thresholds with a bounded sum of excess outdegrees

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
An auxiliary result from work on the oriented tree conjecture of Burr.
The two bounds from iterating an antitone map restrict the exact threshold
problem to the undecided vertices. If a set P meets all their odd directed
closed walks, Bounds.force permits keeping P when its total excess is at
most m. This retains the external degree lower bound and a colouring
bound, without claiming an exact fixed point. The proof uses the finite
fixed point argument of Knaster and Tarski and Richardson's parity method.
Preliminary colouring tools follow our DoubleStarSaving, including
adaptations of work by Falcury and @zxcipo753 (open-math-agents #304984).
The exact threshold argument is from our DegreeThreshold. See also
Aracena on Boolean networks and Van Gelder on alternating fixed points.
No novelty claim is made for the underlying fixed point results.
-/
namespace ThresholdColouring
open Finset

open scoped Classical
variable {V : Type} {A E : V → V → Prop}
 {S H W U X Y R D L Z K B P Q N : Finset V} {x y : V} {m n a b t : ℕ}

section Colours
variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
def Paint (A : V → V → Prop) (B : Finset V) (p : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ B, f x < p) ∧ ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y

theorem splitColors {a b : ℕ} (h : Paint A C a) (j : Paint A (S \ C) b) :
    Paint A S (a+b) := by
  obtain ⟨f,u,p⟩ := h
  obtain ⟨g,v,q⟩ := j
  refine ⟨fun x => if x ∈ C then f x else a+g x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    next h => exact (u x h).trans_le (Nat.le_add_right _ _)
    next h => exact Nat.add_lt_add_left (v x (mem_sdiff.mpr ⟨hx,h⟩)) _
  intro x hx y hy e
  dsimp only
  split_ifs with i l l
  · exact p _ i _ l e
  · have := u _ i
    omega
  · have := u _ l
    omega
  · exact fun z => q _ (mem_sdiff.mpr ⟨hx,i⟩) _ (mem_sdiff.mpr ⟨hy,l⟩) e
      (Nat.add_left_cancel z)

theorem addColor {v : V} {f : V → ℕ} {a t : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x)
    (small : ∀ x ∈ C, f x < t)
    (good : ∀ x ∈ C, ∀ y ∈ C, A x y → f x ≠ f y)
    (ha : a < t)
    (miss : ∀ y ∈ C, A v y ∨ A y v → f y ≠ a) :
    Paint A (insert v C) t := by
  refine ⟨fun x => if x = v then a else f x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    · exact ha
    next ne => exact small _ ((mem_insert.mp hx).resolve_left ne)
  intro x hx y hy e
  dsimp only
  split_ifs with i j j
  · subst x y
    exact (ori _ _ e e).elim
  · subst x
    exact (miss _ ((mem_insert.mp hy).resolve_left j) (.inl e)).symm
  · subst y
    exact miss _ ((mem_insert.mp hx).resolve_left i) (.inr e)
  exact good _ ((mem_insert.mp hx).resolve_left i) _ ((mem_insert.mp hy).resolve_left j) e

theorem palette {v : V} {P : V → Prop} [DecidablePred P] {n : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (col : Paint A C n)
    (blocked : ¬ Paint A (insert v C) n)
    (cover : ∀ y ∈ C, A v y ∨ A y v → P y) :
    n ≤ (C.filter P).card := by
  obtain ⟨f,b,d⟩ := col
  have h : range n ⊆ (C.filter P).image f := by
    intro a ha
    by_contra h
    exact blocked (addColor ori b d (mem_range.mp ha) fun y hy e eq =>
      h (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,cover y hy e⟩,eq⟩))
  simpa only [card_range] using (card_le_card h).trans card_image_le

def Asym (A : V → V → Prop) := ∀ x y, A x y → ¬ A y x

theorem Asym.ne (o : Asym A) {x y : V} (e : A x y) : x ≠ y := by
  rintro rfl
  exact o _ _ e e

theorem Paint.mono {a b : ℕ} (h : Paint A S a) (sub : C ⊆ S) (le : a ≤ b) :
    Paint A C b := by
  obtain ⟨f,d,c⟩ := h
  exact ⟨f,fun x hx => (d x (sub hx)).trans_le le,fun x hx y hy => c x (sub hx) y (sub hy)⟩

theorem Paint.rev {a : ℕ} (h : Paint A S a) : Paint (flip A) S a := by
  obtain ⟨f,d,c⟩ := h
  exact ⟨f,d,fun x hx y hy e => (c y hy x hx e).symm⟩

theorem clear {n : ℕ} : Paint A ∅ n := by
  exact ⟨fun _ => 0, by simp, by simp⟩

end Colours

noncomputable def deg (A : V → V → Prop) (W : Finset V) (x : V) :=
  (W.filter (A x)).card

def Close (A : V → V → Prop) (W : Finset V) (n : ℕ) :=
  ¬ Paint A W n ∧ ∀ x ∈ W, n ≤ deg A W x + deg (flip A) W x

theorem kernelAt (o : Asym A) (big : ¬ Paint A S n) :
    ∃ W ⊆ S, Close A W n := by
  obtain ⟨U,hu,mini⟩ := exists_min_image (S.powerset.filter fun Z => ¬Paint A Z (n))
    Finset.card ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,big⟩⟩
  obtain ⟨s,hard⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp s
  let out := fun x => (U.filter (A x)).card
  let inn := fun x => (U.filter (flip A x)).card
  have deg (x) (hx : x ∈ U) : n ≤ out x + inn x := by
    have p : Paint A (U.erase x) (n) := by
      by_contra bad
      have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩)
      exact (not_lt.mpr this) (card_lt_card (erase_ssubset hx))
    have t : ¬Paint A (insert x (U.erase x)) (n) := by rwa [insert_erase hx]
    have q := palette (P := fun y => A x y ∨ A y x) o p t (fun _ _ => id)
    apply q.trans
    apply le_trans _ (card_union_le (U.filter (A x)) (U.filter (flip A x)))
    apply card_le_card
    intro y hy
    obtain ⟨m,a|a⟩ := mem_filter.mp hy
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_erase.mp m).2,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_erase.mp m).2,a⟩)
  exact ⟨U,sub,hard,deg⟩

theorem balance (A : V → V → Prop) (W : Finset V) :
    ∑ x ∈ W, deg (flip A) W x = ∑ x ∈ W, deg A W x := by
  simp only [deg,flip,card_filter]
  exact sum_comm

theorem finiteFixed (P : Finset V) (f : Finset V → Finset V)
    (mono : ∀ B D, B ⊆ D → f B ⊆ f D) (bound : ∀ B, f B ⊆ P) :
    ∃ B, B = f B := by
  obtain ⟨B,hb,hi⟩ := exists_max_image (P.powerset.filter fun S => S ⊆ f S)
    Finset.card ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_subset _⟩⟩
  have incl := (mem_filter.mp hb).2
  exact ⟨B,eq_of_subset_of_card_le incl
    (hi (f B) (mem_filter.mpr ⟨mem_powerset.mpr (bound B),mono _ _ incl⟩))⟩

theorem degreeCut (col : Paint E R 2) (U : Finset V) (m : ℕ) :
    ∃ K ⊆ R, ∀ x ∈ R, x ∈ K ↔ deg E (U ∪ K) x ≤ m := by
  obtain ⟨c,lt,p⟩ := col
  let P := R.filter fun x => c x = 0
  let Q := R.filter fun x => c x ≠ 0
  let F := fun (L B : Finset V) => L.filter fun x => deg E (U ∪ B) x ≤ m
  have anti (L B D : Finset V) (sub : B ⊆ D) : F L D ⊆ F L B := by
    intro x hx
    obtain ⟨xl,t⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xl,(card_le_card (filter_subset_filter _
      (union_subset_union Subset.rfl sub))).trans t⟩
  obtain ⟨B,same⟩ := finiteFixed P (fun S => F P (F Q S))
    (fun _ _ e => anti _ _ _ (anti _ _ _ e)) (fun _ => filter_subset _ _)
  let D := F Q B
  have bp : B ⊆ P := by rw [same]; exact filter_subset _ _
  have dq : D ⊆ Q := filter_subset _ _
  have br : B ⊆ R := bp.trans (filter_subset _ _)
  have dr : D ⊆ R := dq.trans (filter_subset _ _)
  refine ⟨B ∪ D,union_subset br dr,?_⟩
  intro x xr
  by_cases cx : c x = 0
  · have ns : x ∉ D := fun t => (mem_filter.mp (dq t)).2 cx
    have eq : deg E (U ∪ (B ∪ D)) x = deg E (U ∪ D) x := by
      unfold deg
      congr 1
      ext y
      have n (yb : y ∈ B) (xy : E x y) : False :=
        p x xr y (br yb) xy (cx.trans (mem_filter.mp (bp yb)).2.symm)
      simp only [mem_filter,mem_union]
      tauto
    have val : x ∈ B ↔ x ∈ F P D := Iff.of_eq (congrArg (fun S : Finset V => x ∈ S) same)
    rw [mem_union,or_iff_left ns,eq,val]
    simp only [F,P,mem_filter,xr,cx,true_and]
  have ns : x ∉ B := fun t => cx (mem_filter.mp (bp t)).2
  have eq : deg E (U ∪ (B ∪ D)) x = deg E (U ∪ B) x := by
    unfold deg
    congr 1
    ext y
    have n (yd : y ∈ D) (xy : E x y) : False := by
      have := (mem_filter.mp (dq yd)).2
      have := lt x xr
      have := lt y (dr yd)
      exact p x xr y (dr yd) xy (by omega)
    simp only [mem_filter,mem_union]
    tauto
  rw [mem_union,or_iff_right ns,eq]
  simp only [D,F,Q,mem_filter,xr,cx,ne_eq,not_false_eq_true,true_and]


-- A directed walk. Repeated vertices are permitted.
inductive Steps (A : V → V → Prop) (U : Finset V) : V → V → ℕ → Prop
| stop {a : V} : a ∈ U → Steps A U a a 0
| more {a b c : V} {n : ℕ} : a ∈ U → A a b → Steps A U b c n → Steps A U a c (n+1)

theorem joinSteps {a b c : V} {n m : ℕ} (h : Steps A U a b n) (q : Steps A U b c m) :
    Steps A U a c (m+n) := by
  induction h with
  | stop => exact q
  | more hx e _ ih => exact .more hx e (ih q)

theorem liftSteps {a b : V} {n : ℕ} (h : Steps A U a b n) (inc : U ⊆ S) :
    Steps A S a b n := by
  induction h with
  | stop h => exact .stop (inc h)
  | more hx e _ ih => exact .more (inc hx) e ih

-- Adapt the minimal reachable set in the proof of Richardson's theorem
-- (BurrPool.absorb). All its vertices can return to the same start.
theorem evenSink (ne : R.Nonempty)
    (even : ∀ x ∈ R, ∀ n, Steps E R x x n → n%2 = 0) :
    ∃ D ⊆ R, D.Nonempty ∧ Paint E D 2 ∧ ∀ x ∈ D, ∀ y ∈ R, E x y → y ∈ D := by
  let D := fun x => R.filter (fun y => ∃ n, Steps E R x y n)
  obtain ⟨v,vm,least⟩ := exists_min_image R (fun x => (D x).card) ne
  have stay (x) (hx : x ∈ D v) (y) (hy : y ∈ R) (e : E x y) : y ∈ D v := by
    obtain ⟨xm,n,w⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,_,joinSteps w (.more xm e (.stop hy))⟩
  have start : v ∈ D v := mem_filter.mpr ⟨vm,0,.stop vm⟩
  have back (x) (hx : x ∈ D v) : ∃ n, Steps E R x v n := by
    obtain ⟨xm,n,w⟩ := mem_filter.mp hx
    have sub : D x ⊆ D v := by
      intro y hy
      obtain ⟨ym,k,q⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨ym,_,joinSteps w q⟩
    have eq := eq_of_subset_of_card_le sub (least x xm)
    exact (mem_filter.mp (show v ∈ D x from eq.symm ▸ start)).2
  let d (x) := if m : x ∈ D v then (back x m).choose else 0
  have path (x) (hx : x ∈ D v) : Steps E R x v (d x) := by
    rw [show d x = (back x hx).choose from dif_pos hx]
    exact (back x hx).choose_spec
  refine ⟨D v,filter_subset _ _,⟨v,start⟩,⟨fun x => d x % 2,
    fun _ _ => Nat.mod_lt _ (by decide),?_⟩,stay⟩
  intro x hx y hy e
  obtain ⟨xm,n,w⟩ := mem_filter.mp hx
  have := even v vm _ (joinSteps w (path x hx))
  have := even v vm _ (joinSteps w (.more xm e (path y hy)))
  dsimp only
  omega

-- The fixed stock U is arbitrary. Solving a terminal component first
-- leaves its decisions invariant as the remaining vertices are added.
theorem evenDegreeCut (even : ∀ x ∈ R, ∀ n, Steps E R x x n → n%2 = 0)
    (U : Finset V) (m : ℕ) :
    ∃ K ⊆ R, ∀ x ∈ R, x ∈ K ↔ deg E (U ∪ K) x ≤ m := by
  induction R using Finset.strongInductionOn generalizing U with
  | _ R ih =>
    by_cases ne : R.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅,Subset.rfl,by simp⟩
    obtain ⟨D,dr,⟨v,vd⟩,col,closed⟩ := evenSink ne even
    obtain ⟨B,bd,fix⟩ := degreeCut col U m
    have sub : R \ D ⊂ R := ⟨sdiff_subset,fun z => (mem_sdiff.mp (z (dr vd))).2 vd⟩
    obtain ⟨L,ls,rest⟩ := ih _ sub
      (fun x xm n w => even x (sub.1 xm) n (liftSteps w sub.1)) (U ∪ B)
    refine ⟨B ∪ L,union_subset (bd.trans dr) (ls.trans sub.1),?_⟩
    intro x xr
    by_cases xd : x ∈ D
    · have xl : x ∉ L := fun t => (mem_sdiff.mp (ls t)).2 xd
      have eq : deg E (U ∪ (B ∪ L)) x = deg E (U ∪ B) x := by
        unfold deg
        congr 1
        ext y
        have no (yl : y ∈ L) (e : E x y) : False :=
          (mem_sdiff.mp (ls yl)).2 (closed x xd y (sub.1 (ls yl)) e)
        simp only [mem_filter,mem_union]
        tauto
      rw [mem_union,or_iff_left xl,eq]
      exact fix x xd
    have xb : x ∉ B := fun t => xd (bd t)
    rw [mem_union,or_iff_right xb,← union_assoc]
    exact rest x (mem_sdiff.mpr ⟨xr,xd⟩)

theorem paintSize (o : Asym A) (K : Finset V) : Paint A K K.card := by
  let c := fun v => if h : v ∈ K then (Fintype.equivFin ↥K ⟨v,h⟩).val else 0
  refine ⟨c,fun v m => ?_,fun v h w l e eq => ?_⟩
  · simp only [c,dif_pos m]
    simpa using (Fintype.equivFin ↥K ⟨v,m⟩).isLt
  simp only [c,dif_pos h,dif_pos l] at eq
  exact o.ne e (congrArg Subtype.val ((Fintype.equivFin ↥K).injective (Fin.ext eq)))

def OddClosed (A : V → V → Prop) (R : Finset V) :=
  ∃ x ∈ R, ∃ n, Steps A R x x n ∧ n%2 = 1

theorem allEven (no : ¬OddClosed A R) :
    ∀ x ∈ R, ∀ n, Steps A R x x n → n%2 = 0 := by
  intro x xr n w
  by_contra bad
  exact no ⟨x,xr,n,w,by omega⟩

def QuotaCut (E : V → V → Prop) (R U : Finset V) (a : ℕ) (K : Finset V) :=
  K ⊆ R ∧ ∀ x ∈ R, x ∈ K ↔ deg E (U ∪ K) x < a

theorem quotaExists (no : ¬OddClosed E R) (U : Finset V) (a : ℕ) :
    ∃ K, QuotaCut E R U a K := by
  cases a with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ n =>
    obtain ⟨K,ks,e⟩ := evenDegreeCut (allEven no) U n
    exact ⟨K,ks,fun x xr => (e x xr).trans Nat.lt_succ_iff.symm⟩

theorem greatestFinite (Z : Finset V) (f : Finset V → Finset V)
    (mono : ∀ B D, B ⊆ D → f B ⊆ f D) (bound : ∀ B, f B ⊆ Z) :
    ∃ H, H = f H ∧ ∀ K, K ⊆ f K → K ⊆ H := by
  obtain ⟨H,hb,hi⟩ := exists_max_image (Z.powerset.filter fun S => S ⊆ f S)
    Finset.card ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_subset _⟩⟩
  have incl := (mem_filter.mp hb).2
  have greatest (K) (h : K ⊆ f K) : K ⊆ H := by
    have j : H ∪ K ⊆ f (H ∪ K) := union_subset
      (incl.trans (mono _ _ subset_union_left)) (h.trans (mono _ _ subset_union_right))
    have eq : H = H ∪ K := eq_of_subset_of_card_le subset_union_left
      (hi _ (mem_filter.mpr ⟨mem_powerset.mpr (j.trans (bound _)),j⟩))
    exact subset_union_right.trans eq.symm.subset
  exact ⟨H,Subset.antisymm incl (greatest _ (mono _ _ incl)),greatest⟩

noncomputable def selectLow (E : V → V → Prop) (Z U : Finset V) (t : ℕ) (K : Finset V) :=
  Z.filter fun x => deg E (U ∪ K) x < t

theorem selectAnti (E : V → V → Prop) (Z U : Finset V) (t : ℕ) (s : K ⊆ B) :
    selectLow E Z U t B ⊆ selectLow E Z U t K := by
  intro x m
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,lt_of_le_of_lt (card_le_card
    (filter_subset_filter _ (union_subset_union Subset.rfl s))) (mem_filter.mp m).2⟩

theorem cutEq : QuotaCut E Z U t K ↔ K = selectLow E Z U t K := by
  constructor
  · rintro ⟨s,e⟩
    exact Subset.antisymm (fun x m => mem_filter.mpr ⟨s m,(e x (s m)).mp m⟩)
      (fun x m => (e x (mem_filter.mp m).1).mpr (mem_filter.mp m).2)
  intro e
  refine ⟨e.subset.trans (filter_subset _ _),?_⟩
  intro x m
  exact ⟨fun p => (mem_filter.mp (e.subset p)).2,fun p => e.symm.subset (mem_filter.mpr ⟨m,p⟩)⟩

def Bounds (E : V → V → Prop) (Z U : Finset V) (t : ℕ) (H L : Finset V) :=
  H = selectLow E Z U t L ∧ L = selectLow E Z U t H ∧
    ∀ K, K ⊆ selectLow E Z U t (selectLow E Z U t K) → K ⊆ H

theorem boundsExist (E : V → V → Prop) (Z U : Finset V) (t : ℕ) :
    ∃ H L, Bounds E Z U t H L := by
  let f := selectLow E Z U t
  obtain ⟨H,e,g⟩ := greatestFinite Z (fun K => f (f K))
    (fun _ _ s => selectAnti _ _ _ _ (selectAnti _ _ _ _ s)) (fun _ => filter_subset _ _)
  exact ⟨H,f H,e,rfl,g⟩

theorem Bounds.nested (c : Bounds E Z U t H L) : L ⊆ H ∧ H ⊆ Z := by
  refine ⟨c.2.2 L ?_,c.1.subset.trans (filter_subset _ _)⟩
  rw [← c.1,← c.2.1]

theorem Bounds.marginal (c : Bounds E Z U t H L) (p : x ∈ H \ L) :
    deg E (U ∪ L) x < t ∧ t ≤ deg E (U ∪ H) x := by
  obtain ⟨xh,xl⟩ := mem_sdiff.mp p
  obtain ⟨xz,lo⟩ := mem_filter.mp (c.1.subset xh)
  exact ⟨lo,le_of_not_gt (fun h => xl (c.2.1.symm.subset (mem_filter.mpr ⟨xz,h⟩)))⟩

theorem Bounds.zero (c : Bounds E Z U 0 H L) : H = ∅ ∧ L = ∅ := by
  exact ⟨c.1.trans (by simp [selectLow]),c.2.1.trans (by simp [selectLow])⟩

theorem Bounds.interval (c : Bounds E Z U t H L) (k : QuotaCut E Z U t K) :
    L ⊆ K ∧ K ⊆ H := by
  have e := cutEq.mp k
  have kh : K ⊆ H := c.2.2 K (by rw [← e,← e])
  exact ⟨c.2.1.subset.trans ((selectAnti _ _ _ _ kh).trans e.symm.subset),kh⟩

theorem Bounds.restrict (c : Bounds E Z U t H L) (k : QuotaCut E Z U t K) :
    QuotaCut E (H \ L) (U ∪ L) t (K \ L) ∧ K = L ∪ (K \ L) := by
  obtain ⟨lk,kh⟩ := c.interval k
  have e : L ∪ (K \ L) = K := union_sdiff_of_subset lk
  refine ⟨⟨sdiff_subset_sdiff kh Subset.rfl,?_⟩,e.symm⟩
  intro x m
  obtain ⟨xh,xl⟩ := mem_sdiff.mp m
  rw [union_assoc,e,mem_sdiff,and_iff_left xl]
  exact k.2 x (c.nested.2 xh)

theorem Bounds.extend (c : Bounds E Z U t H L) (k : QuotaCut E (H \ L) (U ∪ L) t K) :
    QuotaCut E Z U t (L ∪ K) := by
  have sub := union_subset c.nested.1 (k.1.trans sdiff_subset)
  have lower : L ⊆ selectLow E Z U t (L ∪ K) :=
    c.2.1.subset.trans (selectAnti _ _ _ _ sub)
  have upper : selectLow E Z U t (L ∪ K) ⊆ H :=
    (selectAnti _ _ _ _ subset_union_left).trans c.1.symm.subset
  refine ⟨sub.trans c.nested.2,?_⟩
  intro x m
  by_cases xl : x ∈ L
  · exact iff_of_true (mem_union_left _ xl) (mem_filter.mp (lower xl)).2
  by_cases xh : x ∈ H
  · rw [mem_union,or_iff_right xl,← union_assoc]
    exact k.2 x (mem_sdiff.mpr ⟨xh,xl⟩)
  exact iff_of_false (fun p => xh (sub p)) (fun p => xh (upper (mem_filter.mpr ⟨m,p⟩)))

def MarginalFailure (E : V → V → Prop) (Z U : Finset V) (t : ℕ) :=
  ¬(∃ K, QuotaCut E Z U t K) ∧
    ∃ H L, Bounds E Z U t H L ∧ OddClosed E (H \ L)

theorem localize (fail : ¬∃ K, QuotaCut E Z U t K) : MarginalFailure E Z U t := by
  obtain ⟨H,L,c⟩ := boundsExist E Z U t
  refine ⟨fail,H,L,c,?_⟩
  by_contra no
  obtain ⟨K,k⟩ := quotaExists no (U ∪ L) t
  exact fail ⟨_,c.extend k⟩

theorem degIncl (E : V → V → Prop) (x : V) (s : W ⊆ X) :
    deg E W x ≤ deg E X x := card_le_card (filter_subset_filter _ s)

theorem excessColor (o : Asym E)
    (cap : ∑ x ∈ W, (deg E W x - m) ≤ m) : Paint E W (2*m+1) := by
  by_contra no
  obtain ⟨N,s,cl⟩ := kernelAt o no
  have big : 2*m+1 < N.card := lt_of_not_ge fun h =>
    cl.1 ((paintSize o N).mono Subset.rfl h)
  have low := sum_le_sum (s:=N) (fun x p => cl.2 x p)
  rw [sum_const,smul_eq_mul,sum_add_distrib,balance,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm] at low
  have high : (∑ x ∈ N, deg E N x) ≤ ∑ x ∈ N, (m + (deg E W x - m)) := by
    apply sum_le_sum
    intro x _
    have := degIncl E x s
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul] at high
  have small : ∑ x ∈ N, (deg E W x - m) ≤ m :=
    (sum_le_sum_of_subset s).trans cap
  omega

-- A relaxed cut remembers the two facts actually needed for gluing.
def Paid (E : V → V → Prop) (Z U : Finset V) (t : ℕ) (K : Finset V) :=
  K ⊆ Z ∧ (∀ x ∈ Z, x ∉ K → t ≤ deg E (U ∪ K) x) ∧
  ∀ X, U ⊆ X → K ⊆ X → Paint E ((U.filter fun x => deg E X x < t) ∪ K) (2*t-1)

theorem Bounds.force (o : Asym E) (c : Bounds E Z U (m+1) H L)
    (sub : P ⊆ H \ L) (even : ¬ OddClosed E ((H \ L) \ P))
    (cap : ∑ x ∈ P, (deg E (U ∪ H) x - m) ≤ m) :
    ∃ K, L ∪ P ⊆ K ∧ K ⊆ H ∧ Paid E Z U (m+1) K := by
  obtain ⟨B,b⟩ := quotaExists even ((U ∪ L) ∪ P) (m+1)
  let K := (L ∪ P) ∪ B
  have kh : K ⊆ H := union_subset (union_subset c.nested.1 (sub.trans sdiff_subset))
    (b.1.trans (sdiff_subset.trans sdiff_subset))
  have eq : U ∪ K = ((U ∪ L) ∪ P) ∪ B := by simp only [K,union_assoc]
  refine ⟨K,subset_union_left,kh,kh.trans c.nested.2,?_,?_⟩
  · intro x m n
    simp only [K,mem_union,not_or] at n
    by_cases xh : x ∈ H
    · rw [eq]
      exact le_of_not_gt (fun p => n.2 ((b.2 x
        (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xh,n.1.1⟩,n.1.2⟩)).mpr p))
    exact le_of_not_gt fun p => xh (c.1.symm.subset
      (mem_filter.mpr ⟨m,lt_of_le_of_lt (degIncl E x
        (union_subset_union Subset.rfl (subset_union_left.trans subset_union_left))) p⟩))
  intro X ux kx
  let W := (U.filter fun x => deg E X x < m+1) ∪ K
  have wk : W ⊆ U ∪ K := union_subset_union (filter_subset _ _) Subset.rfl
  have wh := wk.trans (union_subset_union Subset.rfl kh)
  have pw : P ⊆ W := subset_union_right.trans (subset_union_left.trans subset_union_right)
  have good (x) (p : x ∈ W) (np : x ∉ P) : deg E W x ≤ m := by
    rcases mem_union.mp p with l|r
    · exact (degIncl E x (wk.trans (union_subset ux kx))).trans
        (Nat.le_of_lt_succ (mem_filter.mp l).2)
    rcases mem_union.mp r with l|r
    · exact (degIncl E x wh).trans (Nat.le_of_lt_succ
        (mem_filter.mp (c.2.1.subset ((mem_union.mp l).resolve_right np))).2)
    rw [eq] at wk
    exact (degIncl E x wk).trans (Nat.le_of_lt_succ ((b.2 x (b.1 r)).mp r))
  rw [show 2*(m+1)-1 = 2*m+1 by omega]
  apply excessColor o (W:=W)
  rw [← sum_subset pw (fun x p np => Nat.sub_eq_zero_of_le (good x p np))]
  exact le_trans (sum_le_sum (fun x _ => Nat.sub_le_sub_right (degIncl E x wh) m)) cap

theorem degreeUnion (E : V → V → Prop) (U D : Finset V) (x : V) :
    deg E (U ∪ D) x ≤ deg E U x + deg E D x := by
  simp only [deg,filter_union]
  exact card_union_le _ _

theorem Bounds.one (o : Asym E) (c : Bounds E Z U (m+1) H L)
    (p : x ∈ H \ L) (even : ¬OddClosed E ((H \ L) \ {x}))
    (fee : deg E (H \ L) x ≤ m) :
    ∃ K, x ∈ K ∧ Paid E Z U (m+1) K := by
  have price : ∑ y ∈ ({x} : Finset V), (deg E (U ∪ H) y - m) ≤ m := by
    rw [sum_singleton]
    have l := (c.marginal p).1
    have h := degreeUnion E (U ∪ L) (H \ L) x
    rw [union_assoc,union_sdiff_of_subset c.nested.1] at h
    omega
  obtain ⟨K,sub,_,k⟩ := c.force o (singleton_subset_iff.mpr p) even price
  exact ⟨K,sub (mem_union_right _ (mem_singleton_self _)),k⟩

end ThresholdColouring
