import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Oriented trees with three internal vertices: directed spines and fork families

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Partial result for Burr's oriented-tree problem.
The proof uses a two-layer coloring argument, list extension on a square,
and direct selection of the leaf sets. The image sets specify the entire
embedding. No criticality or tournament assumption is made in the final theorem.
-/
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A R : V → V → Prop} {S U C W B H : Finset V}
 {x y z w : V} {n b d r : ℕ}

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

def Far (A : V → V → Prop) (x z : V) := z ≠ x ∧ ¬A x z ∧ ¬A z x

noncomputable def arcs (A : V → V → Prop) (H Y : Finset V) :=
  ∑ a ∈ H, (Y.filter (A a)).card

theorem reverseCount (A : V → V → Prop) (H Y : Finset V) : arcs A H Y = arcs (flip A) Y H := by
  simp only [arcs,card_filter,flip]
  exact sum_comm

structure LeafCore (R : V → V → Prop) (S U : Finset V) (n b : ℕ) : Prop where
  sub : U ⊆ S
  high : ¬Paint R U (2*n)
  low : ∀ x ∈ U, (S.filter (R x)).card ≤ b
  deg : ∀ x ∈ U, 2*n ≤ (U.filter (R x)).card + (U.filter (flip R x)).card

theorem LeafCore.regular (c : LeafCore R S U n n) (m : x ∈ U) :
    (U.filter (R x)).card = n ∧ (U.filter (flip R x)).card = n ∧
    S.filter (R x) = U.filter (R x) := by
  have r (y) (h : y ∈ U) : (U.filter (R y)).card ≤ n :=
    (card_le_card (filter_subset_filter _ c.sub)).trans (c.low _ h)
  have l (y) (h : y ∈ U) : n ≤ (U.filter (flip R y)).card := by
    have := c.deg _ h
    have := r _ h
    omega
  have eq : (∑ x ∈ U, (U.filter (flip R x)).card) = ∑ x ∈ U, (U.filter (R x)).card :=
    (reverseCount R U U).symm
  have hl := sum_le_sum l
  have hr := sum_le_sum r
  have v := (sum_eq_sum_iff_of_le r).mp (le_antisymm hr (hl.trans eq.le)) x m
  exact ⟨v,((sum_eq_sum_iff_of_le l).mp (le_antisymm hl (eq.le.trans hr)) x m).symm,
    (eq_of_subset_of_card_le (filter_subset_filter _ c.sub) ((c.low x m).trans v.symm.le)).symm⟩

theorem LeafCore.live (c : LeafCore A S U n d) : U.Nonempty := by
  by_contra h
  exact c.high (by rw [not_nonempty_iff_eq_empty.mp h]; exact clear)

theorem squareLists {L M N P : Finset ℕ}
    (l : 2 ≤ L.card) (m : 2 ≤ M.card) (n : 2 ≤ N.card) (p : 2 ≤ P.card) :
    ∃ a ∈ L, ∃ b ∈ M, ∃ c ∈ N, ∃ d ∈ P, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have pick (B : Finset ℕ) (h : 2 ≤ B.card) (x : ℕ) : ∃ y ∈ B, x ≠ y := by
    obtain ⟨y,u,t⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset ℕ).card < B.card by rw [card_singleton]; omega)
    exact ⟨y,u,fun e => t (mem_singleton.mpr e.symm)⟩
  by_cases both : (N ∩ P).Nonempty
  · obtain ⟨c,u⟩ := both
    obtain ⟨a,f,r⟩ := pick _ l c
    obtain ⟨b,g,s⟩ := pick _ m c
    exact ⟨a,f,b,g,c,(mem_inter.mp u).1,c,(mem_inter.mp u).2,r.symm,r.symm,s.symm,s.symm⟩
  obtain ⟨a,f⟩ := card_pos.mp (show 0 < L.card by omega)
  by_cases u : a ∈ N
  · obtain ⟨c,h,r⟩ := pick _ n a
    obtain ⟨b,g,s⟩ := pick _ m c
    obtain ⟨d,i,t⟩ := pick _ p b
    exact ⟨a,f,b,g,c,h,d,i,r,fun e => both ⟨a,mem_inter.mpr ⟨u,e.symm ▸ i⟩⟩,s.symm,t⟩
  obtain ⟨d,i,r⟩ := pick _ p a
  obtain ⟨b,g,s⟩ := pick _ m d
  obtain ⟨c,h,t⟩ := pick _ n b
  exact ⟨a,f,b,g,c,h,d,i,fun e => u (e.symm ▸ h),r,t,s.symm⟩

theorem colorPatch {p : V → ℕ} (old : ∀ a ∈ U \ B, p a < n)
    (good : ∀ a ∈ U \ B, ∀ b ∈ U \ B, A a b → p a ≠ p b)
    (new : V → ℕ)
    (safe : ∀ a ∈ B, new a ∈ range n \
      ((U \ B).filter (fun y => A a y ∨ A y a)).image p)
    (sep : ∀ a ∈ B, ∀ b ∈ B, A a b → new a ≠ new b) : Paint A U n := by
  have avoid (a) (m : a ∈ B) (b) (t : b ∈ U \ B) (e : A a b ∨ A b a) : new a ≠ p b :=
    fun eq => (mem_sdiff.mp (safe a m)).2 (mem_image.mpr ⟨_,mem_filter.mpr ⟨t,e⟩,eq.symm⟩)
  refine ⟨fun a => if a ∈ B then new a else p a,?_,?_⟩
  · intro a m
    dsimp
    by_cases h : a ∈ B
    · rw [if_pos h]; exact mem_range.mp (mem_sdiff.mp (safe _ h)).1
    rw [if_neg h]; exact old _ (mem_sdiff.mpr ⟨m,h⟩)
  intro a m b t e
  dsimp
  split_ifs with x y y
  · exact sep a x b y e
  · exact avoid a x b (mem_sdiff.mpr ⟨t,y⟩) (.inl e)
  · exact (avoid b y a (mem_sdiff.mpr ⟨m,x⟩) (.inr e)).symm
  exact good _ (mem_sdiff.mpr ⟨m,x⟩) _ (mem_sdiff.mpr ⟨t,y⟩) e

theorem sparePair {p : V → ℕ} (c : LeafCore A S U n n) (a : x ∈ U)
    (v : z ∈ B) (t : w ∈ B) (l : z ∈ U) (q : w ∈ U) (ne : z ≠ w)
    (e : A x z ∨ A z x) (d : A x w ∨ A w x) :
    2 ≤ (range (2*n) \ ((U \ B).filter (fun y => A x y ∨ A y x)).image p).card := by
  let G := (U \ B).filter (fun y => A x y ∨ A y x)
  let D := U.filter (A x) ∪ U.filter (flip A x)
  have add (j) (m : j ∈ U) (b : A x j ∨ A j x) : j ∈ D :=
    b.elim (fun u => mem_union_left _ (mem_filter.mpr ⟨m,u⟩))
      (fun u => mem_union_right _ (mem_filter.mpr ⟨m,u⟩))
  have sub : G ⊆ D := fun i u =>
    add _ (mem_sdiff.mp (mem_filter.mp u).1).1 (mem_filter.mp u).2
  have h := (card_le_card (insert_subset (add _ l e) (insert_subset (add _ q d) sub))).trans
    (card_union_le _ _)
  have nz : z ∉ G := fun m => (mem_sdiff.mp (mem_filter.mp m).1).2 v
  have nw : w ∉ G := fun m => (mem_sdiff.mp (mem_filter.mp m).1).2 t
  rw [card_insert_of_notMem (show z ∉ insert w G by simp [ne,nz]),card_insert_of_notMem nw,
    (c.regular a).1,(c.regular a).2.1] at h
  have := card_image_le (s := G) (f := p)
  have := card_sdiff_add_card_inter (range (2*n)) (G.image p)
  have : (range (2*n) ∩ G.image p).card ≤ (G.image p).card := card_le_card inter_subset_right
  rw [card_range] at *
  change 2 ≤ (range (2*n) \ G.image p).card
  omega

theorem squarePatch (o : Asym A) (c : LeafCore A S U n n)
    (u : x ∈ U) (v : y ∈ U) (l : z ∈ U) (q : w ∈ U)
    (xy : Far A x y) (zw : Far A z w)
    (xz : A x z) (xw : A x w) (yz : A y z) (yw : A y w)
    (col : Paint A (U \ {x,y,z,w}) (2*n)) : False := by
  obtain ⟨p,low,good⟩ := col
  let B : Finset V := {x,y,z,w}
  have bx : x ∈ B := by simp [B]
  have by' : y ∈ B := by simp [B]
  have bz : z ∈ B := by simp [B]
  have bw : w ∈ B := by simp [B]
  obtain ⟨a,s,b,t,d,g,e,h,ad,ae,bd,be⟩ := squareLists
    (sparePair (p := p) c u bz bw l q zw.1.symm (.inl xz) (.inl xw))
    (sparePair (p := p) c v bz bw l q zw.1.symm (.inl yz) (.inl yw))
    (sparePair (p := p) c l bx by' u v xy.1.symm (.inr xz) (.inr yz))
    (sparePair (p := p) c q bx by' u v xy.1.symm (.inr xw) (.inr yw))
  let f := fun i => if i = x then a else if i = y then b else if i = z then d else e
  have fx : f x = a := by simp [f]
  have fy : f y = b := by simp [f,xy.1]
  have fz : f z = d := by simp [f,(o.ne xz).symm,(o.ne yz).symm]
  have fw : f w = e := by simp [f,(o.ne xw).symm,(o.ne yw).symm,zw.1]
  apply c.high
  refine colorPatch low good f ?_ ?_
  · intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · rwa [fx]
    · rwa [fy]
    · rwa [fz]
    rwa [fw]
  intro i m j k r
  simp only [mem_insert,mem_singleton] at m k
  rcases m with rfl|rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl|rfl <;>
    simp only [fx,fy,fz,fw] <;>
    first | assumption | exact ad.symm | exact ae.symm | exact bd.symm | exact be.symm |
      exact (o.ne r rfl).elim | exact (xy.2.1 r).elim | exact (xy.2.2 r).elim |
      exact (zw.2.1 r).elim | exact (zw.2.2 r).elim

theorem LeafCore.reduce (o : Asym A) (c : LeafCore A S W n b) :
    ∃ U, LeafCore A S U n b ∧ ∀ x ∈ U, Paint A (U.erase x) (2*n) := by
  obtain ⟨U,u,mini⟩ := exists_min_image (W.powerset.filter fun Z => ¬Paint A Z (2*n))
    Finset.card ⟨W,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,c.high⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  have small (x) (m : x ∈ U) : Paint A (U.erase x) (2*n) := by
    by_contra bad
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  refine ⟨U,⟨sub.trans c.sub,q,fun _ m => c.low _ (sub m),?_⟩,small⟩
  intro x m
  have t : ¬Paint A (insert x (U.erase x)) (2*n) := by rwa [insert_erase m]
  have v := palette (P := fun y => A x y ∨ A y x) o (small x m) t (fun _ _ => id)
  apply v.trans
  apply le_trans _ (card_union_le (U.filter (A x)) (U.filter (flip A x)))
  apply card_le_card
  intro y hy
  obtain ⟨a,e|e⟩ := mem_filter.mp hy
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_erase.mp a).2,e⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_erase.mp a).2,e⟩)

theorem LeafCore.inputs (c : LeafCore A S U n b) (l : b < 2*n) (u : x ∈ U) :
    ∃ y ∈ U, A y x := by
  have low := (card_le_card (filter_subset_filter (A x) c.sub)).trans (c.low _ u)
  have d : 2*n ≤ (U.filter (A x)).card+(U.filter (flip A x)).card := c.deg _ u
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < (U.filter (flip A x)).card by omega)
  exact ⟨y,mem_filter.mp m⟩

theorem doublePick {B : Finset V} (m : 2 ≤ B.card) :
    ∃ x ∈ B, ∃ y ∈ B, y ≠ x := by
  obtain ⟨x,l⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨y,t⟩ := card_pos.mp (show 0 < (B.erase x).card by rw [card_erase_of_mem l]; omega)
  exact ⟨x,l,y,(mem_erase.mp t).2,(mem_erase.mp t).1⟩

theorem noTriangleClosure (o : Asym A) (c : LeafCore A S U n n) (sz : 2 ≤ n)
    (small : ∀ x ∈ U, Paint A (U.erase x) (2*n))
    (all : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A x y → A y z → A z x) : False := by
  obtain ⟨a,m⟩ := c.live
  obtain ⟨x,u,y,v,xy⟩ := doublePick (sz.trans (c.regular m).1.ge)
  obtain ⟨z,l,w,t,zw⟩ := doublePick (sz.trans (c.regular m).2.1.ge)
  obtain ⟨mx,ax⟩ := mem_filter.mp u
  obtain ⟨my,ay⟩ := mem_filter.mp v
  obtain ⟨mz,za⟩ := mem_filter.mp l
  obtain ⟨mw,wa⟩ := mem_filter.mp t
  have f : Far A x y := ⟨xy,fun h => o _ _ ay (all a m x mx y my ax h),
    fun h => o _ _ ax (all a m y my x mx ay h)⟩
  have g : Far A z w := ⟨zw,fun h => o _ _ za (all z mz w mw a m h wa),
    fun h => o _ _ wa (all w mw z mz a m h za)⟩
  apply squarePatch o c mx my mz mw f g
    (all z mz a m x mx za ax) (all w mw a m x mx wa ax)
    (all z mz a m y my za ay) (all w mw a m y my wa ay)
  refine (small x mx).mono ?_ le_rfl
  intro i h
  obtain ⟨b,k⟩ := mem_sdiff.mp h
  exact mem_erase.mpr ⟨fun e => k (mem_insert.mpr (.inl e)),b⟩

theorem LeafCore.backward (o : Asym A) (c : LeafCore A S U n b)
    (sz : 2 ≤ n) (l : b < 2*n) :
    ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, A y x ∧ A z y ∧
      (n < (S.filter (A x)).card ∨ n ≤ (S.filter (A x)).card ∧ ¬A x z) := by
  by_contra! bad
  have small (x) (u : x ∈ U) : (S.filter (A x)).card ≤ n := by
    obtain ⟨y,v,e⟩ := c.inputs l u
    obtain ⟨z,w,f⟩ := c.inputs l v
    exact (bad x u y v z w e f).1
  have regular : LeafCore A U U n n :=
    ⟨Subset.rfl,c.high,fun x m => (card_le_card (filter_subset_filter _ c.sub)).trans (small x m),c.deg⟩
  obtain ⟨W,c',del⟩ := regular.reduce o
  have sub := c'.sub
  refine noTriangleClosure o c' sz del ?_
  intro z w y v x u g f
  exact (bad x (sub u) y (sub v) z (sub w) f g).2 (by
    exact (c'.regular u).1.ge.trans (card_le_card (filter_subset_filter _ (sub.trans c.sub))))

noncomputable def bothDeg (A : V → V → Prop) (U : Finset V) (x : V) :=
  (U.filter (A x)).card + (U.filter (flip A x)).card

theorem bothMass (A : V → V → Prop) (U : Finset V) :
    (∑ x ∈ U, bothDeg A U x) = 2 * arcs A U U := by
  unfold bothDeg
  rw [sum_add_distrib,two_mul]
  exact congrArg (_ + ·) (reverseCount A U U).symm

theorem colorCore (o : Asym A) (no : ¬Paint A W n) :
    ∃ U ⊆ W, ¬Paint A U n ∧ ∀ x ∈ U, n ≤ bothDeg A U x := by
  obtain ⟨U,u,mini⟩ := exists_min_image (W.powerset.filter fun Z => ¬Paint A Z n)
    Finset.card ⟨W,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,no⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  have small (x) (m : x ∈ U) : Paint A (U.erase x) n := by
    by_contra bad
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  refine ⟨U,sub,q,?_⟩
  intro x m
  have t : ¬Paint A (insert x (U.erase x)) n := by rwa [insert_erase m]
  have v := palette (P := fun y => A x y ∨ A y x) o (small x m) t (fun _ _ => id)
  apply v.trans
  apply le_trans _ (card_union_le (U.filter (A x)) (U.filter (flip A x)))
  apply card_le_card
  intro y hy
  obtain ⟨a,e|e⟩ := mem_filter.mp hy
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_erase.mp a).2,e⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_erase.mp a).2,e⟩)

def RestrictedColor (A : V → V → Prop) (C : Finset V) (L : V → ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ C, f x < L x) ∧ ∀ x ∈ C, ∀ y ∈ C, A x y → f x ≠ f y

theorem restrictedCore (o : Asym A) {R : V → ℕ} (no : ¬RestrictedColor A W R) :
    ∃ C ⊆ W, ¬RestrictedColor A C R ∧ ∀ x ∈ C, R x ≤ bothDeg A C x := by
  obtain ⟨C,u,mini⟩ := exists_min_image (W.powerset.filter fun Z => ¬RestrictedColor A Z R)
    Finset.card ⟨W,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,no⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  refine ⟨C,sub,q,?_⟩
  intro x m
  have small : RestrictedColor A (C.erase x) R := by
    by_contra bad
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  obtain ⟨f,b,g⟩ := small
  let D := C.filter (A x) ∪ C.filter (flip A x)
  by_contra! h
  have lim : (D.image f).card < (range (R x)).card := by
    rw [card_range]
    exact lt_of_le_of_lt (card_image_le.trans (card_union_le _ _)) h
  obtain ⟨i,t,ok⟩ := exists_mem_notMem_of_card_lt_card lim
  apply q
  refine ⟨Function.update f x i,?_,?_⟩
  · intro y u
    by_cases d : y = x
    · subst y; rw [Function.update_self]; exact mem_range.mp t
    rw [Function.update_of_ne d]
    exact b _ (mem_erase.mpr ⟨d,u⟩)
  intro a ma z mz e
  by_cases d : a = x
  · subst a
    rw [Function.update_self,Function.update_of_ne (o.ne e).symm]
    exact fun eq => ok (mem_image.mpr ⟨z,mem_union_left _ (mem_filter.mpr ⟨mz,e⟩),eq.symm⟩)
  rw [Function.update_of_ne d]
  by_cases n : z = x
  · subst z
    rw [Function.update_self]
    exact fun eq => ok (mem_image.mpr ⟨a,mem_union_right _ (mem_filter.mpr ⟨ma,e⟩),eq⟩)
  rw [Function.update_of_ne n]
  exact g _ (mem_erase.mpr ⟨d,ma⟩) _ (mem_erase.mpr ⟨n,mz⟩) e

theorem threeRoom (o : Asym A) (yx : A y x) (cap : n ≤ (S.filter (A x)).card)
    (eq : (S.filter (A x)).card = n → ¬A x z) :
    n ≤ (S.filter (A x) \ {z,x,y}).card := by
  let C := S.filter (A x)
  have no : C ∩ {z,x,y} ⊆ ({z} : Finset V) := by
    intro a m
    obtain ⟨q,b⟩ := mem_inter.mp m
    obtain ⟨_,e⟩ := mem_filter.mp q
    simp only [mem_insert,mem_singleton] at b ⊢
    rcases b with r|rfl|rfl
    · exact r
    · exact (o.ne e rfl).elim
    exact (o _ _ yx e).elim
  have r := card_le_card no
  rw [card_singleton] at r
  have u := card_sdiff_add_card_inter C {z,x,y}
  change n ≤ C.card at cap
  change n ≤ (C \ {z,x,y}).card
  by_contra! h
  obtain ⟨w,m⟩ := card_pos.mp (show 0 < (C ∩ {z,x,y}).card by omega)
  have := mem_singleton.mp (no m)
  subst w
  exact eq (show C.card = n by omega) (mem_filter.mp (mem_inter.mp m).1).2

theorem layerPalette (o : Asym A) (pos : 0 < n) (budget : 2*n ≤ r)
    (ind : ∀ x ∈ H, ∀ y ∈ H, ¬A x y)
    (cap : ∀ x ∈ U \ H, ((U \ H).filter (A x)).card ≤ n)
    (loss : ∀ x ∈ U \ H, ∀ y ∈ H, A x y ∨ A y x →
      ((U \ H).filter (A x)).card < n)
    (bad : ¬Paint A U r) :
    r = 2*n ∧ ∃ C ⊆ U \ H, LeafCore A C C n n := by
  let L (x : V) := if ∃ y ∈ H, A x y ∨ A y x then r-1 else r
  have no : ¬RestrictedColor A (U \ H) L := by
    rintro ⟨f,b,g⟩
    apply bad
    refine ⟨fun x => if x ∈ H then r-1 else f x,?_,?_⟩
    · intro x u
      dsimp
      split
      · omega
      next hx =>
        have := b _ (mem_sdiff.mpr ⟨u,hx⟩)
        unfold L at this
        split at this <;> omega
    intro x m y u e
    dsimp
    split_ifs with a b' b'
    · exact (ind _ a _ b' e).elim
    · have h := b _ (mem_sdiff.mpr ⟨u,b'⟩)
      rw [show L y = r-1 from if_pos ⟨x,a,.inr e⟩] at h
      omega
    · have h := b _ (mem_sdiff.mpr ⟨m,a⟩)
      rw [show L x = r-1 from if_pos ⟨y,b',.inl e⟩] at h
      omega
    exact g _ (mem_sdiff.mpr ⟨m,a⟩) _ (mem_sdiff.mpr ⟨u,b'⟩) e
  obtain ⟨C,s,hard,deg⟩ := restrictedCore o no
  have aux (x) (m : x ∈ C) :
      2*(C.filter (A x)).card ≤ bothDeg A C x ∧
      (2*(C.filter (A x)).card = bothDeg A C x →
        L x = r ∧ r = 2*n ∧ (C.filter (A x)).card = n) := by
    have a := card_le_card (filter_subset_filter (A x) s)
    have b := cap x (s m)
    have h := deg x m
    unfold L at *
    split at h
    next u =>
      obtain ⟨y,v,e⟩ := u
      have := loss x (s m) y v e
      constructor
      · omega
      intro eq
      omega
    next u =>
      rw [if_neg u]
      omega
  have eq (x) (m : x ∈ C) : 2*(C.filter (A x)).card = bothDeg A C x := by
    apply (sum_eq_sum_iff_of_le (fun y v => (aux y v).1)).mp _ x m
    rw [← mul_sum,bothMass]
    rfl
  have allx (x) (m : x ∈ C) := (aux x m).2 (eq x m)
  have ne : C.Nonempty := by
    by_contra! empty
    subst C
    exact hard ⟨fun _ => 0,by simp,by simp⟩
  obtain ⟨x,m⟩ := ne
  have rr := (allx x m).2.1
  refine ⟨rr,C,s,Subset.rfl,?_,fun y v => (allx y v).2.2.le,?_⟩
  · rintro ⟨f,b,g⟩
    exact hard ⟨f,fun y v => by rw [(allx y v).1,rr]; exact b y v,g⟩
  intro y v
  have h := deg y v
  rw [(allx y v).1,rr] at h
  exact h

theorem chainPaint (o : Asym A) (sz : 2 ≤ n)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      (U.filter (A x)).card ≤ n ∧ (n ≤ (U.filter (A x)).card → A x z)) :
    Paint A U (2*n+1) := by
  let F := U.filter (fun x => ∀ y ∈ U, ¬A y x)
  let H := (U \ F).filter (fun x => n < (U.filter (A x)).card)
  have first : Paint A F 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro _ u _ v e
    exact ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim
  have pre (x) (m : x ∈ H) : ∃ y ∈ F, A y x := by
    obtain ⟨s,h⟩ := mem_filter.mp m
    obtain ⟨u,b⟩ := mem_sdiff.mp s
    obtain ⟨y,v,e⟩ : ∃ y ∈ U, A y x := by
      by_contra! z
      exact b (mem_filter.mpr ⟨u,z⟩)
    exact ⟨y,mem_filter.mpr ⟨v,fun z w f => h.not_ge (miss x u y v z w e f).1⟩,e⟩
  have sub : H ⊆ U := (filter_subset _ _).trans sdiff_subset
  have ind (x) (m : x ∈ H) (y) (v : y ∈ H) (e : A x y) : False := by
    obtain ⟨z,w,g⟩ := pre x m
    exact (mem_filter.mp v).2.not_ge (miss y (sub v) x (sub m) z (mem_filter.mp w).1 e g).1
  rw [Nat.add_comm]
  apply splitColors first
  by_contra bad
  have small : (U \ F) \ H ⊆ U := sdiff_subset.trans sdiff_subset
  have cap (x) (m : x ∈ (U \ F) \ H) : (U.filter (A x)).card ≤ n :=
    le_of_not_gt fun h => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩)
  have loss (x) (m : x ∈ (U \ F) \ H) (y) (v : y ∈ H) (e : A x y ∨ A y x) :
      (((U \ F) \ H).filter (A x)).card < n := by
    have lo := card_le_card (filter_subset_filter (A x) small)
    rcases e with e|e
    · have f : x ∈ F := mem_filter.mpr ⟨small m,fun z w g =>
        (mem_filter.mp v).2.not_ge (miss y (sub v) x (small m) z w e g).1⟩
      exact ((mem_sdiff.mp (mem_sdiff.mp m).1).2 f).elim
    obtain ⟨z,w,g⟩ := pre y v
    exact lt_of_not_ge fun h => (mem_filter.mp w).2 _ (small m)
      ((miss x (small m) y (sub v) z (mem_filter.mp w).1 e g).2 (h.trans lo))
  obtain ⟨_,C,s,c⟩ := layerPalette o (by omega : 0 < n) le_rfl ind
    (fun x m => (card_le_card (filter_subset_filter _ small)).trans (cap x m)) loss bad
  have cu := s.trans small
  obtain ⟨x,u,y,v,z,w,e,f,h⟩ := c.backward o sz (by omega)
  have l := (c.regular u).1
  exact h.elim (by omega) (fun q => q.2 ((miss x (cu u) y (cu v) z (cu w) e f).2
    (q.1.trans (card_le_card (filter_subset_filter _ cu)))))

theorem sparseChainPaint (o : Asym A) (sz : 0 < n)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      n < (U.filter (A y)).card → n < (U.filter (A z)).card →
      (U.filter (A x)).card ≤ n ∧ (n ≤ (U.filter (A x)).card → A x z)) :
    Paint A U (2*n+2) := by
  let B := U.filter (fun x => n < (U.filter (A x)).card)
  let F := B.filter (fun x => ∀ y ∈ B, ¬A y x)
  let H := B \ F
  have first : Paint A F 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro _ u _ v e
    exact ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim
  have pre (x) (m : x ∈ H) : ∃ y ∈ B, A y x := by
    obtain ⟨u,b⟩ := mem_sdiff.mp m
    by_contra! z
    exact b (mem_filter.mpr ⟨u,z⟩)
  have hb : H ⊆ B := sdiff_subset
  have sub : B ⊆ U := filter_subset _ _
  have ind (x) (m : x ∈ H) (y) (v : y ∈ H) (e : A x y) : False := by
    obtain ⟨z,w,g⟩ := pre x m
    exact (mem_filter.mp (hb v)).2.not_ge (miss y (sub (hb v)) x (sub (hb m)) z (sub w) e g
      (mem_filter.mp (hb m)).2 (mem_filter.mp w).2).1
  rw [show 2*n+2 = 1+(2*n+1) by omega]
  apply splitColors first
  by_contra bad
  let C := (U \ F) \ H
  have small : C ⊆ U := sdiff_subset.trans sdiff_subset
  have away (x) (m : x ∈ C) (v : x ∈ B) : False :=
    (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨v,(mem_sdiff.mp (mem_sdiff.mp m).1).2⟩)
  have cap (x) (m : x ∈ C) : (U.filter (A x)).card ≤ n :=
    le_of_not_gt fun h => away x m (mem_filter.mpr ⟨small m,h⟩)
  have loss (x) (m : x ∈ C) (y) (v : y ∈ H) (e : A x y ∨ A y x) :
      (C.filter (A x)).card < n := by
    by_contra! h
    have eq := eq_of_subset_of_card_le (filter_subset_filter (A x) small) ((cap x m).trans h)
    have no (z) (w : z ∈ B) (g : A x z) : False := by
      have t : z ∈ U.filter (A x) := mem_filter.mpr ⟨sub w,g⟩
      rw [← eq] at t
      exact away z (mem_filter.mp t).1 w
    rcases e with e|e
    · exact no y (hb v) e
    obtain ⟨z,w,g⟩ := pre y v
    apply no z w
    apply (miss x (small m) y (sub (hb v)) z (sub w) e g (mem_filter.mp (hb v)).2
      (mem_filter.mp w).2).2
    rwa [← eq]
  have := (layerPalette o sz (by omega : 2*n ≤ 2*n+1) ind
    (fun x m => (card_le_card (filter_subset_filter _ small)).trans (cap x m)) loss bad).1
  omega


/-- The length-three case of the path coloring principle (Gallai–Roy).
A directed triangle with an outside neighbor already gives a path. -/
theorem unitChainPaint (o : Asym A)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      (U.filter (A x)).card ≤ 1 ∧ (1 ≤ (U.filter (A x)).card → A x z)) :
    Paint A U 3 := by
  by_contra b
  obtain ⟨C,s,q,h⟩ := colorCore o b
  have terminal (x) (u : x ∈ C) (y) (v : y ∈ C) (z) (w : z ∈ C)
      (e : A y x) (g : A z y) (t) (m : t ∈ C) (a : A x t) : False := by
    have row := miss x (s u) y (s v) z (s w) e g
    have r := card_pos.mpr (show (U.filter (A x)).Nonempty from
      ⟨t,mem_filter.mpr ⟨s m,a⟩⟩)
    have d := row.2 r
    have lim : (C.filter (flip A z)).card ≤ 1 := by
      have one (i) (p : i ∈ C.filter (flip A z)) : i = x := by
        obtain ⟨i',j⟩ := mem_filter.mp p
        have u' := (miss y (s v) z (s w) i (s i') g j).2
          (card_pos.mpr ⟨x,mem_filter.mpr ⟨s u,e⟩⟩)
        exact card_le_one.mp (miss y (s v) z (s w) x (s u) g d).1
          i (mem_filter.mpr ⟨s i',u'⟩) x (mem_filter.mpr ⟨s u,e⟩)
      exact card_le_one.mpr fun _ a _ b => (one _ a).trans (one _ b).symm
    have l := (card_le_card (filter_subset_filter (A z) s)).trans
      (miss z (s w) x (s u) y (s v) d e).1
    have hd := h z w
    unfold bothDeg at hd
    omega
  let first (x : V) := ∃ y ∈ C, A y x
  let second (x : V) := ∃ y ∈ C, A y x ∧ first y
  apply q
  refine ⟨fun x => if second x then 2 else if first x then 1 else 0,?_,?_⟩
  · intro x _
    dsimp
    split_ifs <;> decide
  intro x u y v e
  have a : ¬second x := by
    rintro ⟨i,m,g,j,t,f⟩
    exact terminal _ u _ m _ t g f y v e
  have l : first y := ⟨x,u,e⟩
  have d : first x → second y := fun p => ⟨x,u,e,p⟩
  dsimp only
  split_ifs <;> first | decide | (exfalso; solve_by_elim)

theorem chainPaintPositive (o : Asym A) (sz : 1 ≤ n)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      (U.filter (A x)).card ≤ n ∧ (n ≤ (U.filter (A x)).card → A x z)) :
    Paint A U (2*n+1) := by
  by_cases a : n = 1
  · subst n
    exact unitChainPaint o miss
  exact chainPaint o (by omega) miss


/-- A chain z → y → x, with p outgoing leaves at x, and a,b,c incoming
leaves respectively at x,y,z. Equality for the union enforces disjointness. -/
def Realized (A : V → V → Prop) (S : Finset V) (p a b c : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, A z y ∧ A y x ∧
    ∃ P I J K : Finset V,
      P ⊆ S.filter (A x) \ {z,x,y} ∧ I ⊆ S.filter (flip A x) \ {z,x,y} ∧
      J ⊆ S.filter (flip A y) \ {z,x,y} ∧ K ⊆ S.filter (flip A z) \ {z,x,y} ∧
      P.card = p ∧ I.card = a ∧ J.card = b ∧ K.card = c ∧
      (P ∪ I ∪ J ∪ K).card = p+a+b+c

theorem selectBlock (U B : Finset V) (n : ℕ) (h : n+B.card ≤ U.card) :
    ∃ D ⊆ U, D.card = n ∧ (B ∪ D).card = B.card+n := by
  have l := card_sdiff_add_card_inter U B
  have t := card_le_card (show U ∩ B ⊆ B from inter_subset_right)
  obtain ⟨D,s,g⟩ := exists_subset_card_eq (s := U \ B) (n := n) (by omega)
  have d : Disjoint B D := disjoint_left.mpr (fun _ m u => (mem_sdiff.mp (s u)).2 m)
  exact ⟨D,s.trans sdiff_subset,g,by rw [card_union_of_disjoint d,g]⟩

theorem roomTwo (o : Asym A) (n : ℕ) (d : n+2 ≤ (S.filter (A x)).card) :
    n ≤ (S.filter (A x) \ {z,x,y}).card := by
  let D := S.filter (A x)
  have h : D ∩ {z,x,y} ⊆ ({z,y} : Finset V) := by
    intro a m
    obtain ⟨u,v⟩ := mem_inter.mp m
    simp only [mem_insert,mem_singleton] at v ⊢
    rcases v with h|rfl|h
    · exact .inl h
    · exact (o.ne (mem_filter.mp u).2 rfl).elim
    exact .inr h
  have h₂ := (card_le_card h).trans (card_insert_le z {y})
  rw [card_singleton] at h₂
  have := card_sdiff_add_card_inter D {z,x,y}
  change n+2 ≤ D.card at d
  change n ≤ (D \ {z,x,y}).card
  omega

/-- The two coloring bounds give a direct embedding. The threshold is
2k-2 for k = p+a+b+c+3. No assumption on the degrees of the host. -/
theorem directedSpine (o : Asym A) (p a b c : ℕ) (hp : 1 ≤ p) (hc : 1 ≤ c)
    (high : ¬Paint A S (2*(p+a+b+c)+3)) : Realized A S p a b c := by
  obtain ⟨D,s,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+a+b+c+1)
  have us : U ⊆ S := (filter_subset _ _).trans s
  have rev : Asym (flip A) := fun i j => o j i
  by_contra no
  have first : Paint A U (2*p+1) := by
    apply chainPaintPositive o hp
    intro x u y v z w e g
    have low (t) (m : t ∈ U) : p+a+b+c+2 ≤ (S.filter (flip A t)).card := by
      obtain ⟨r,d⟩ := mem_filter.mp m
      have l := deg t r
      unfold bothDeg at l
      have := card_le_card (filter_subset_filter (flip A t) s)
      omega
    have fail (d : p ≤ (U.filter (A x)).card)
        (spare : (U.filter (A x)).card = p → ¬A x z) : False := by
      have t := card_le_card (filter_subset_filter (A x) us)
      obtain ⟨P,r,i⟩ := exists_subset_card_eq
        (threeRoom o e (d.trans t) (fun m => spare (by omega)))
      obtain ⟨I,t,j,k⟩ := selectBlock (S.filter (flip A x) \ {z,x,y}) P a (roomTwo (z := z) (y := y) rev _ (by
        have := low x u; omega))
      have mid : p+a+b+c ≤ (S.filter (flip A y) \ {z,x,y}).card := by
        rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
        exact roomTwo rev _ (low y v)
      have last : p+a+b+c ≤ (S.filter (flip A z) \ {z,x,y}).card := by
        rw [insert_comm z x]
        exact roomTwo rev _ (low z w)
      obtain ⟨J,l,f,m⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) (P ∪ I) b (by omega)
      obtain ⟨K,d',n,q⟩ := selectBlock (S.filter (flip A z) \ {z,x,y}) (P ∪ I ∪ J) c (by omega)
      exact no ⟨x,us u,y,us v,z,us w,g,e,P,I,J,K,r,t,l,d',i,j,f,n,by omega⟩
    exact ⟨le_of_not_gt fun l => fail l.le (fun r => (l.ne r.symm).elim),
      fun r => Classical.byContradiction fun b => fail r (fun _ => b)⟩
  let W := D \ U
  have ws : W ⊆ S := sdiff_subset.trans s
  let n := a+b+c
  have second : Paint (flip A) W (2*n+2) := by
    apply sparseChainPaint rev (by unfold n; omega)
    intro z w y v x u g e hy hx
    have hi : p+n+2 ≤ (S.filter (A x)).card := by
      have l : ¬(D.filter (A x)).card ≤ p+a+b+c+1 :=
        fun t => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,t⟩)
      have := card_le_card (filter_subset_filter (A x) s)
      unfold n
      omega
    have fail (d : n ≤ (W.filter (flip A z)).card)
        (spare : (W.filter (flip A z)).card = n → ¬A x z) : False := by
      have xx := hx.trans_le (card_le_card (filter_subset_filter _ ws))
      have yy := hy.trans_le (card_le_card (filter_subset_filter _ ws))
      have zz := card_le_card (filter_subset_filter (flip A z) ws)
      have last : n ≤ (S.filter (flip A z) \ {z,x,y}).card := by
        rw [insert_comm z x]
        exact threeRoom rev g (d.trans zz) (fun m => spare (by omega))
      have mid : n ≤ (S.filter (flip A y) \ {z,x,y}).card := by
        rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
        exact threeRoom rev e yy.le (fun eq => (yy.ne eq.symm).elim)
      have cn : n = a+b+c := rfl
      obtain ⟨I,t,j⟩ := exists_subset_card_eq
        (roomTwo (z := z) (y := y) rev a (show a+2 ≤ (S.filter (flip A x)).card by omega))
      obtain ⟨J,l,f,m⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) I b (by omega)
      obtain ⟨K,d',r,q⟩ := selectBlock (S.filter (flip A z) \ {z,x,y}) (I ∪ J) c (by omega)
      have bnd := roomTwo (z := z) (y := y) o (p+n) hi
      obtain ⟨P,hp',i,sz⟩ := selectBlock (S.filter (A x) \ {z,x,y}) (I ∪ J ∪ K) p (by omega)
      apply no
      refine ⟨x,ws u,y,ws v,z,ws w,g,e,P,I,J,K,hp',t,l,d',i,j,f,r,?_⟩
      rw [show P ∪ I ∪ J ∪ K = (I ∪ J ∪ K) ∪ P by ac_rfl]
      omega
    exact ⟨le_of_not_gt fun l => fail l.le (fun r => (l.ne r.symm).elim),
      fun r => Classical.byContradiction fun b => fail r (fun _ => b)⟩
  exact h ((splitColors first second.rev).mono Subset.rfl (by unfold n; omega))


end ChainStar

/-!
# Directed spines of order three with arbitrary signed leaf counts

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
A partial result for Burr's oriented-tree problem. We choose a spine with
all leaves of one sign in a single color class of the degree partition,
then use the full support for the other sign.
-/
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U W C B H X Y Z : Finset V}
 {x y z w : V} {p q r a b c m n : ℕ}

/-- Arbitrary outward and inward profiles, in the order x,y,z for z → y → x.
All six sets are disjoint, by their sizes and the size of their union. -/
def AllRealized (A : V → V → Prop) (S : Finset V) (p q r a b c : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, A z y ∧ A y x ∧
    ∃ P Q R I J K : Finset V,
      P ⊆ S.filter (A x) \ {z,x,y} ∧ Q ⊆ S.filter (A y) \ {z,x,y} ∧
      R ⊆ S.filter (A z) \ {z,x,y} ∧ I ⊆ S.filter (flip A x) \ {z,x,y} ∧
      J ⊆ S.filter (flip A y) \ {z,x,y} ∧ K ⊆ S.filter (flip A z) \ {z,x,y} ∧
      P.card = p ∧ Q.card = q ∧ R.card = r ∧ I.card = a ∧ J.card = b ∧ K.card = c ∧
      (P ∪ Q ∪ R ∪ I ∪ J ∪ K).card = p+q+r+(a+b+c)

def Blocks (X Y Z : Finset V) (p q r : ℕ) : Prop :=
  ∃ P Q R : Finset V, P ⊆ X ∧ Q ⊆ Y ∧ R ⊆ Z ∧
    P.card = p ∧ Q.card = q ∧ R.card = r ∧ (P ∪ Q ∪ R).card = p+q+r

def OutChain (A : V → V → Prop) (U : Finset V) (p q r : ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, A z y ∧ A y x ∧
    Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A y) \ {z,x,y})
      (U.filter (A z) \ {z,x,y}) p q r

theorem Blocks.greedy (hx : p+q+r ≤ X.card) (hy : q+r ≤ Y.card) (hz : r ≤ Z.card) :
    Blocks X Y Z p q r := by
  obtain ⟨R,s,l⟩ := exists_subset_card_eq hz
  obtain ⟨Q,t,i,j⟩ := selectBlock Y R q (by omega)
  obtain ⟨P,u,g,h⟩ := selectBlock X (R ∪ Q) p (by omega)
  refine ⟨P,Q,R,u,t,s,g,i,l,?_⟩
  rw [show P ∪ Q ∪ R = R ∪ Q ∪ P by ac_rfl]
  omega

/-- The last list Y may be short by one if a first request in Z can use
a point missing from Y. -/
theorem Blocks.reserve (hx : p+r ≤ X.card) (hy : p+q+r ≤ Y.card+1)
    (hz : r ≤ Z.card) (hr : 0 < r) (u : w ∈ Z) (v : w ∉ Y) :
    Blocks X Y Z p q r := by
  obtain ⟨R,s,l⟩ := exists_subset_card_eq (s := Z.erase w) (n := r-1)
    (by rw [card_erase_of_mem u]; omega)
  have nv : w ∉ R := fun d => (mem_erase.mp (s d)).1 rfl
  have e : (insert w R).card = r := by rw [card_insert_of_notMem nv]; omega
  obtain ⟨P,t,i,j⟩ := selectBlock X (insert w R) p (by omega)
  have f : w ∉ P := by
    intro g
    have d := card_union_le R P
    rw [insert_union,insert_eq_of_mem (mem_union_right R g)] at j
    omega
  obtain ⟨Q,a',b',c'⟩ := selectBlock Y (R ∪ P) q (by
    have := card_union_le R P
    omega)
  have fw : w ∉ R ∪ P ∪ Q := by simp [nv,f,show w ∉ Q from fun g => v (a' g)]
  refine ⟨P,Q,insert w R,t,a',insert_subset u (s.trans (erase_subset _ _)),i,b',e,?_⟩
  rw [show P ∪ Q ∪ insert w R = insert w (R ∪ P ∪ Q) by
    ext; simp only [mem_union,mem_insert]; tauto,card_insert_of_notMem fw]
  rw [insert_union,card_insert_of_notMem (show w ∉ R ∪ P by simp [nv,f])] at j
  omega

theorem Blocks.rotate (h : Blocks X Y Z p q r) : Blocks Y Z X q r p := by
  obtain ⟨P,Q,R,s,t,u,i,j,k,l⟩ := h
  refine ⟨Q,R,P,t,u,s,j,k,i,?_⟩
  rw [show Q ∪ R ∪ P = P ∪ Q ∪ R by ac_rfl,l]
  omega

theorem roomStart (o : Asym A) (miss : ¬A z x) (d : m+1 ≤ (S.filter (A z)).card) :
    m ≤ (S.filter (A z) \ {z,x,y}).card := by
  let D := S.filter (A z)
  have s : D ∩ {z,x,y} ⊆ ({y} : Finset V) := by
    intro t h
    have e := (mem_filter.mp (mem_inter.mp h).1).2
    have u := (mem_inter.mp h).2
    simp only [mem_insert,mem_singleton] at u ⊢
    rcases u with rfl|rfl|g
    · exact (o.ne e rfl).elim
    · exact (miss e).elim
    exact g
  have := card_sdiff_add_card_inter D {z,x,y}
  have k := card_le_card s
  rw [card_singleton] at k
  change m+1 ≤ D.card at d
  change m ≤ (D \ {z,x,y}).card
  omega

/-- Only regularity of the outgoing lists is needed. For a cyclic triangle
we may rotate its three roles before assigning the leaves. -/
theorem regularOutChain (o : Asym A) (live : U.Nonempty)
    (deg : ∀ x ∈ U, (U.filter (A x)).card = m)
    (sum : p+q+r = m) (hp : p < m) (hq : q < m) (hr : r < m) :
    OutChain A U p q r := by
  obtain ⟨z,mz⟩ := live
  have pair : ∃ y ∈ U.filter (A z), ∃ w ∈ U.filter (A z), w ≠ y ∧ ¬A y w := by
    obtain ⟨v,i,w,j,d⟩ := doublePick (B := U.filter (A z)) (by rw [deg _ mz]; omega)
    by_cases e : A v w
    · exact ⟨w,j,v,i,d.symm,o _ _ e⟩
    exact ⟨v,i,w,j,d,e⟩
  obtain ⟨y,u,w,v,wy,yw⟩ := pair
  obtain ⟨my,zy⟩ := mem_filter.mp u
  have diff : ¬ U.filter (A y) ⊆ U.filter (A z) := by
    intro s
    have eq := eq_of_subset_of_card_le s (by rw [deg _ mz,deg _ my])
    rw [← eq] at u
    exact o.ne (mem_filter.mp u).2 rfl
  obtain ⟨x,mx',h⟩ := not_subset.mp diff
  obtain ⟨mx,yx⟩ := mem_filter.mp mx'
  have zx : ¬A z x := fun e => h (mem_filter.mpr ⟨mx,e⟩)
  let X := U.filter (A x) \ {z,x,y}
  let Y := U.filter (A y) \ {z,x,y}
  let Z := U.filter (A z) \ {z,x,y}
  have cx : m-1 ≤ X.card :=
    threeRoom o yx (by rw [deg _ mx]; omega) (by rw [deg _ mx]; omega)
  have cy : m-1 ≤ Y.card := by
    unfold Y
    rw [show ({z,x,y} : Finset V) = {x,y,z} by ext; simp; tauto]
    exact threeRoom o zy (by rw [deg _ my]; omega) (by rw [deg _ my]; omega)
  have cz : m-1 ≤ Z.card := roomStart o zx (by rw [deg _ mz]; omega)
  have wz : w ∈ Z := by
    have wx : w ≠ x := fun d => yw (d.symm ▸ yx)
    exact mem_sdiff.mpr ⟨v,by simp [wy,wx,(o.ne (mem_filter.mp v).2).symm]⟩
  have wny : w ∉ Y := fun t => yw (mem_filter.mp (mem_sdiff.mp t).1).2
  have reserve (i j k : ℕ) (e : i+j+k = m) (j' : 0 < j) (k' : 0 < k) :
      Blocks X Y Z i j k :=
    Blocks.reserve (by omega) (by omega) (by omega) k' wz wny
  by_cases both : 0 < q ∧ 0 < r
  · exact ⟨x,mx,y,my,z,mz,zy,yx,reserve p q r sum both.1 both.2⟩
  by_cases xz : A x z
  · by_cases q' : 0 < q
    · refine ⟨y,my,z,mz,x,mx,xz,zy,?_⟩
      rw [show ({x,y,z} : Finset V) = {z,x,y} by ext; simp; tauto]
      exact (reserve r p q (by omega) (by omega) q').rotate
    refine ⟨z,mz,x,mx,y,my,yx,xz,?_⟩
    rw [show ({y,z,x} : Finset V) = {z,x,y} by ext; simp; tauto]
    exact (reserve q r p (by omega) (by omega) (by omega)).rotate.rotate
  have full : m ≤ X.card := threeRoom o yx (deg _ mx).ge (fun _ => xz)
  exact ⟨x,mx,y,my,z,mz,zy,yx,show Blocks X Y Z p q r from
    Blocks.greedy (by omega) (by omega) (by omega)⟩

/-- Equality case of sparseChainPaint, retaining the regular core. -/
theorem sparseChainCore (o : Asym A) (sz : 0 < n)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      n < (U.filter (A y)).card → n < (U.filter (A z)).card →
      (U.filter (A x)).card ≤ n ∧ (n ≤ (U.filter (A x)).card → A x z)) :
    (¬Paint A U (2*n+1)) → ∃ K ⊆ U, LeafCore A K K n n := by
  intro bad
  let B := U.filter (fun x => n < (U.filter (A x)).card)
  let F := B.filter (fun x => ∀ y ∈ B, ¬A y x)
  let H := B \ F
  have first : Paint A F 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro _ u _ v e
    exact ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim
  have pre (x) (m : x ∈ H) : ∃ y ∈ B, A y x := by
    obtain ⟨u,b⟩ := mem_sdiff.mp m
    by_contra! z
    exact b (mem_filter.mpr ⟨u,z⟩)
  have hb : H ⊆ B := sdiff_subset
  have sub : B ⊆ U := filter_subset _ _
  have ind (x) (m : x ∈ H) (y) (v : y ∈ H) (e : A x y) : False := by
    obtain ⟨z,w,g⟩ := pre x m
    exact (mem_filter.mp (hb v)).2.not_ge (miss y (sub (hb v)) x (sub (hb m)) z (sub w) e g
      (mem_filter.mp (hb m)).2 (mem_filter.mp w).2).1
  have failed : ¬Paint A (U \ F) (2*n) := fun t =>
    bad ((splitColors first t).mono Subset.rfl (by omega))
  let C := (U \ F) \ H
  have small : C ⊆ U := sdiff_subset.trans sdiff_subset
  have away (x) (m : x ∈ C) (v : x ∈ B) : False :=
    (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨v,(mem_sdiff.mp (mem_sdiff.mp m).1).2⟩)
  have cap (x) (m : x ∈ C) : (U.filter (A x)).card ≤ n :=
    le_of_not_gt fun h => away x m (mem_filter.mpr ⟨small m,h⟩)
  have loss (x) (m : x ∈ C) (y) (v : y ∈ H) (e : A x y ∨ A y x) :
      (C.filter (A x)).card < n := by
    by_contra! h
    have eq := eq_of_subset_of_card_le (filter_subset_filter (A x) small) ((cap x m).trans h)
    have no (z) (w : z ∈ B) (g : A x z) : False := by
      have t : z ∈ U.filter (A x) := mem_filter.mpr ⟨sub w,g⟩
      rw [← eq] at t
      exact away z (mem_filter.mp t).1 w
    rcases e with e|e
    · exact no y (hb v) e
    obtain ⟨z,w,g⟩ := pre y v
    apply no z w
    apply (miss x (small m) y (sub (hb v)) z (sub w) e g (mem_filter.mp (hb v)).2
      (mem_filter.mp w).2).2
    rwa [← eq]
  obtain ⟨_,K,hK,core⟩ := layerPalette o sz le_rfl ind
    (fun x m => (card_le_card (filter_subset_filter _ small)).trans (cap x m)) loss failed
  exact ⟨K,hK.trans small,core⟩

theorem OutChain.mono (h : OutChain A U p q r) (s : U ⊆ S) :
    OutChain A S p q r := by
  obtain ⟨x,u,y,v,z,w,e,g,P,Q,R,i,j,k,f,l,t,b⟩ := h
  have inc (a) : U.filter (A a) \ {z,x,y} ⊆ S.filter (A a) \ {z,x,y} := by
    intro b m
    obtain ⟨m',o⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨filter_subset_filter _ s m',o⟩
  exact ⟨x,s u,y,s v,z,s w,e,g,P,Q,R,i.trans (inc x),j.trans (inc y),
    k.trans (inc z),f,l,t,b⟩

theorem sparseOutRule (o : Asym A) (sum : p+q+r = m) (hr : r < m)
    (miss : ¬OutChain A U p q r) (x) (u : x ∈ U) (y) (v : y ∈ U) (z) (w : z ∈ U)
    (e : A y x) (g : A z y) (hy : m < (U.filter (A y)).card)
    (hz : m < (U.filter (A z)).card) :
    (U.filter (A x)).card ≤ m ∧ (m ≤ (U.filter (A x)).card → A x z) := by
  have yc : q+r ≤ (U.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {x,y,z} by ext; simp; tauto]
    exact threeRoom o g (by omega) (by omega)
  have zc : r ≤ (U.filter (A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    exact roomTwo o r (by omega)
  have fail (d : m ≤ (U.filter (A x)).card)
      (spare : (U.filter (A x)).card = m → ¬A x z) : False := by
    have xc : m ≤ (U.filter (A x) \ {z,x,y}).card := threeRoom o e d spare
    rw [← sum] at xc
    exact miss ⟨x,u,y,v,z,w,g,e,Blocks.greedy xc yc zc⟩
  exact ⟨le_of_not_gt fun l => fail l.le (by omega),
    fun d => Classical.byContradiction fun b => fail d (fun _ => b)⟩

theorem mixedOutPaint (o : Asym A) (sum : p+q+r = m)
    (hp : p < m) (hq : q < m) (hr : r < m) (miss : ¬OutChain A U p q r) :
    Paint A U (2*m+1) := by
  by_contra bad
  obtain ⟨K,s,k⟩ := sparseChainCore o (by omega : 0 < m) (sparseOutRule o sum hr miss) bad
  exact miss ((regularOutChain o k.live (fun _ i => (k.regular i).1) sum hp hq hr).mono s)

theorem endOutPaint (o : Asym A) (pos : 0 < p) (miss : ¬OutChain A U p 0 0) :
    Paint A U (2*p+1) := by
  apply chainPaintPositive o pos
  intro x u y v z w e g
  have fail (d : p ≤ (U.filter (A x)).card)
      (spare : (U.filter (A x)).card = p → ¬A x z) : False :=
    miss ⟨x,u,y,v,z,w,g,e,Blocks.greedy (threeRoom o e d spare) (by omega) (by omega)⟩
  exact ⟨le_of_not_gt fun l => fail l.le (by omega),
    fun d => Classical.byContradiction fun b => fail d (fun _ => b)⟩

/-- An initial vertex with more than m successors must dominate every
two-step successor, and along such a walk its outdegree is exactly m+1. -/
theorem startRule (o : Asym A) (miss : ¬OutChain A U 0 0 m)
    (u : x ∈ U) (v : y ∈ U) (w : z ∈ U) (yx : A y x) (zy : A z y)
    (d : m < (U.filter (A z)).card) :
    A z x ∧ (U.filter (A z)).card = m+1 := by
  have small : ¬m ≤ (U.filter (A z) \ {z,x,y}).card := by
    intro h
    obtain ⟨R,s,l⟩ := exists_subset_card_eq h
    exact miss ⟨x,u,y,v,z,w,zy,yx,∅,∅,R,empty_subset _,empty_subset _,s,rfl,rfl,l,by simp [l]⟩
  constructor
  · by_contra t
    exact small (roomStart o t d)
  by_contra b
  apply small
  rw [insert_comm z x]
  exact roomTwo o m (by omega)

/-- A list obstruction after reserving a color for an independent set
forces a nonempty closed set of vertices of full outdegree, each adjacent
to that independent set. -/
theorem contactCore (o : Asym A) (bu : B ⊆ U) (ind : ∀ x ∈ B, ∀ y ∈ B, ¬A x y)
    (low : ∀ x ∈ U \ B, (U.filter (A x)).card ≤ m)
    (bad : ¬Paint A U (2*m+1)) :
    ∃ K ⊆ U \ B, K.Nonempty ∧ ∀ x ∈ K,
      (K.filter (A x)).card = m ∧ ∃ z ∈ B, A z x := by
  let L (x : V) := if ∃ y ∈ B, A x y ∨ A y x then 2*m else 2*m+1
  have no : ¬RestrictedColor A (U \ B) L := by
    rintro ⟨f,b,g⟩
    apply bad
    refine ⟨fun x => if x ∈ B then 2*m else f x,?_,?_⟩
    · intro x u
      dsimp
      split
      · omega
      next hx =>
        have := b _ (mem_sdiff.mpr ⟨u,hx⟩)
        unfold L at this
        split at this <;> omega
    intro x u y v e
    dsimp
    split_ifs with a b' b'
    · exact (ind _ a _ b' e).elim
    · have h := b _ (mem_sdiff.mpr ⟨v,b'⟩)
      rw [show L y = 2*m from if_pos ⟨x,a,.inr e⟩] at h
      omega
    · have h := b _ (mem_sdiff.mpr ⟨u,a⟩)
      rw [show L x = 2*m from if_pos ⟨y,b',.inl e⟩] at h
      omega
    exact g _ (mem_sdiff.mpr ⟨u,a⟩) _ (mem_sdiff.mpr ⟨v,b'⟩) e
  obtain ⟨K,s,hard,deg⟩ := restrictedCore o no
  have ku : K ⊆ U := s.trans sdiff_subset
  have cap (x) (u : x ∈ K) : (K.filter (A x)).card ≤ m :=
    (card_le_card (filter_subset_filter _ ku)).trans (low x (s u))
  have le (x) (u : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x := by
    apply le_trans _ (deg x u)
    have := cap x u
    unfold L
    split <;> omega
  refine ⟨K,s,?_,?_⟩
  · by_contra! empty
    subst K
    exact hard ⟨fun _ => 0,by simp,by simp⟩
  intro x u
  have eq : 2*(K.filter (A x)).card = bothDeg A K x := by
    apply (sum_eq_sum_iff_of_le le).mp _ x u
    rw [← mul_sum,bothMass]
    rfl
  have h := deg x u
  have l := cap x u
  unfold L at h
  split at h
  next e =>
    have full : (K.filter (A x)).card = m := by omega
    obtain ⟨z,w,g|g⟩ := e
    · have same := eq_of_subset_of_card_le (filter_subset_filter (A x) ku)
        ((low _ (s u)).trans full.ge)
      have t : z ∈ U.filter (A x) := mem_filter.mpr ⟨bu w,g⟩
      rw [← same] at t
      exact ((mem_sdiff.mp (s (mem_filter.mp t).1)).2 w).elim
    exact ⟨full,z,w,g⟩
  omega

theorem startOutPaint (o : Asym A) (pos : 0 < m) (miss : ¬OutChain A U 0 0 m) :
    Paint A U (2*m+1) := by
  let B := U.filter (fun z => m < (U.filter (A z)).card)
  have bu : B ⊆ U := filter_subset _ _
  have incl (z) (w : z ∈ B) (y) (v : y ∈ U) (g : A z y) :
      insert y (U.filter (A y)) ⊆ U.filter (A z) := by
    apply insert_subset (mem_filter.mpr ⟨v,g⟩)
    intro x h
    obtain ⟨u,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨u,(startRule o miss u v (bu w) e g (mem_filter.mp w).2).1⟩
  have ir (y) (K : Finset V) : y ∉ K.filter (A y) := fun t => o.ne (mem_filter.mp t).2 rfl
  have ind (z) (w : z ∈ B) (y) (v : y ∈ B) (g : A z y) : False := by
    have d := (mem_filter.mp v).2
    obtain ⟨x,h⟩ := card_pos.mp (show 0 < (U.filter (A y)).card by omega)
    obtain ⟨u,e⟩ := mem_filter.mp h
    have sz := (startRule o miss u (bu v) (bu w) e g (mem_filter.mp w).2).2
    have l := card_le_card (incl z w y (bu v) g)
    rw [card_insert_of_notMem (ir _ _)] at l
    omega
  by_contra bad
  have low (x) (u : x ∈ U \ B) : (U.filter (A x)).card ≤ m :=
    le_of_not_gt fun d => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,d⟩)
  obtain ⟨K,s,⟨y,v⟩,reg⟩ := contactCore o bu ind low bad
  have ku : K ⊆ U := s.trans sdiff_subset
  obtain ⟨d,z,w,g⟩ := reg _ v
  obtain ⟨x,h⟩ := card_pos.mp (pos.trans_eq d.symm)
  obtain ⟨u,e⟩ := mem_filter.mp h
  obtain ⟨a',sz⟩ := startRule o miss (ku u) (ku v) (bu w) e g (mem_filter.mp w).2
  have eq := eq_of_subset_of_card_le (incl z w x (ku u) a') (by
    rw [sz,card_insert_of_notMem (ir _ _)]
    have := (reg _ u).1
    have := card_le_card (filter_subset_filter (A x) ku)
    omega)
  have t : y ∈ U.filter (A z) := mem_filter.mpr ⟨ku v,g⟩
  rw [← eq] at t
  exact o _ _ e (mem_filter.mp ((mem_insert.mp t).resolve_left (o.ne e))).2

/-- Bounded outdegree gives a uniform color bound, including m = 0. -/
theorem boundedOutPaint (o : Asym A) (cap : ∀ x ∈ U, (U.filter (A x)).card ≤ m) :
    Paint A U (2*m+1) := by
  by_contra bad
  obtain ⟨K,s,no,h⟩ := colorCore o bad
  have live : K.Nonempty := by
    by_contra! empty
    subst K
    exact no clear
  have lt (x) (u : x ∈ K) : 2*(K.filter (A x)).card < bothDeg A K x := by
    have := (card_le_card (filter_subset_filter (A x) s)).trans (cap _ (s u))
    have := h _ u
    omega
  have l := sum_lt_sum_of_nonempty live lt
  rw [← mul_sum,bothMass] at l
  exact (lt_irrefl _ l)

/-- A chain with demands at its middle only. A second extra color is
needed for this one-sided statement, even for the empty profile. -/
theorem midOutPaint (o : Asym A) (miss : ¬OutChain A U 0 q 0) :
    Paint A U (2*q+2) := by
  let B := U.filter (fun y => q < (U.filter (A y)).card)
  have ind : Paint A B 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro z w y v g
    obtain ⟨my,d⟩ := mem_filter.mp v
    obtain ⟨x,mx⟩ := card_pos.mp (show 0 < (U.filter (A y)).card by omega)
    obtain ⟨u,e⟩ := mem_filter.mp mx
    have h : q ≤ (U.filter (A y) \ {z,x,y}).card := by
      rw [show ({z,x,y} : Finset V) = {x,y,z} by ext; simp; tauto]
      exact threeRoom o g d.le (by omega)
    obtain ⟨Q,s,l⟩ := exists_subset_card_eq h
    exact (miss ⟨x,u,y,my,z,(mem_filter.mp w).1,g,e,∅,Q,∅,empty_subset _,s,empty_subset _,
      rfl,l,rfl,by simp [l]⟩).elim
  have cap (x) (u : x ∈ U \ B) : ((U \ B).filter (A x)).card ≤ q := by
    apply le_trans (card_le_card (filter_subset_filter (A x) (show U \ B ⊆ U from sdiff_subset)))
    exact le_of_not_gt fun d => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,d⟩)
  exact (splitColors ind (boundedOutPaint o cap)).mono Subset.rfl (by omega)

/-- All one-sided profiles with an occupied endpoint save one color. -/
theorem outPaint (o : Asym A) (endpt : 0 < p+r) (miss : ¬OutChain A U p q r) :
    Paint A U (2*(p+q+r)+1) := by
  by_cases i : q+r = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp i
    exact endOutPaint o (by omega) miss
  by_cases j : p+q = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp j
    simpa only [Nat.zero_add] using startOutPaint o (by omega) miss
  exact mixedOutPaint o rfl (by omega) (by omega) (by omega) miss

theorem anyOutPaint (o : Asym A) (miss : ¬OutChain A U p q r) :
    Paint A U (2*(p+q+r)+2) := by
  by_cases i : p+r = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp i
    simpa only [Nat.zero_add,Nat.add_zero] using midOutPaint o miss
  exact (outPaint o (by omega) miss).mono Subset.rfl (by omega)

/-- Whenever every possible parent has enough incoming neighbors in
the larger support, we may place the outward leaves first. -/
theorem OutChain.complete (o : Asym A) (sub : U ⊆ S) (h : OutChain A U p q r)
    (deg : ∀ t ∈ U, p+q+r+(a+b+c)+2 ≤ (S.filter (flip A t)).card) :
    AllRealized A S p q r a b c := by
  obtain ⟨x,u,y,v,z,w,g,e,P,Q,R,i,j,k,l,f,t,d⟩ := h
  have rev : Asym (flip A) := fun i j => o j i
  have inc (a) : U.filter (A a) \ {z,x,y} ⊆ S.filter (A a) \ {z,x,y} := by
    intro b m
    obtain ⟨m',o⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨filter_subset_filter _ sub m',o⟩
  have hx : p+q+r+(a+b+c) ≤ (S.filter (flip A x) \ {z,x,y}).card := roomTwo rev _ (deg x u)
  have hy : p+q+r+(a+b+c) ≤ (S.filter (flip A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo rev _ (deg y v)
  have hz : p+q+r+(a+b+c) ≤ (S.filter (flip A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    exact roomTwo rev _ (deg z w)
  obtain ⟨I,hI,sI,dI⟩ := selectBlock (S.filter (flip A x) \ {z,x,y}) (P ∪ Q ∪ R) a (by omega)
  obtain ⟨J,hJ,sJ,dJ⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) (P ∪ Q ∪ R ∪ I) b (by omega)
  obtain ⟨K,hK,sK,dK⟩ := selectBlock (S.filter (flip A z) \ {z,x,y}) (P ∪ Q ∪ R ∪ I ∪ J) c (by omega)
  exact ⟨x,sub u,y,sub v,z,sub w,g,e,P,Q,R,I,J,K,i.trans (inc x),j.trans (inc y),
    k.trans (inc z),hI,hJ,hK,l,f,t,sI,sJ,sK,by omega⟩

theorem AllRealized.rev (h : AllRealized A S p q r a b c) :
    AllRealized (flip A) S c b a r q p := by
  obtain ⟨x,u,y,v,z,w,g,e,P,Q,R,I,J,K,i,j,k,o,t,s,l,f,d,hI,hJ,hK,size⟩ := h
  refine ⟨z,w,y,v,x,u,e,g,K,J,I,R,Q,P,?_⟩
  rw [insert_comm x z]
  refine ⟨s,t,o,k,j,i,hK,hJ,hI,d,f,l,?_⟩
  rw [show K ∪ J ∪ I ∪ R ∪ Q ∪ P = P ∪ Q ∪ R ∪ I ∪ J ∪ K by ac_rfl,size]
  omega

/-- If no endpoint carries leaves, the entire configuration is a star.
The stronger bound here follows from splitting by the degrees at its center. -/
theorem middleSpine (o : Asym A) (q b : ℕ) (high : ¬Paint A S (2*(q+b)+2)) :
    AllRealized A S 0 q 0 0 b 0 := by
  have rev : Asym (flip A) := fun i j => o j i
  have center : ∃ y ∈ S, q < (S.filter (A y)).card ∧ b < (S.filter (flip A y)).card := by
    by_contra! bad
    let U := S.filter (fun y => (S.filter (A y)).card ≤ q)
    have us : U ⊆ S := filter_subset _ _
    have first : Paint A U (2*q+1) := boundedOutPaint o fun x u =>
      (card_le_card (filter_subset_filter (A x) us)).trans (mem_filter.mp u).2
    have second : Paint (flip A) (S \ U) (2*b+1) := by
      apply boundedOutPaint rev
      intro x m
      obtain ⟨u,t⟩ := mem_sdiff.mp m
      exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans
        (bad x u (lt_of_not_ge fun h => t (mem_filter.mpr ⟨u,h⟩)))
    exact high ((splitColors first second.rev).mono Subset.rfl (by omega))
  obtain ⟨y,v,d,g⟩ := center
  obtain ⟨x,u⟩ := card_pos.mp (show 0 < (S.filter (A y)).card by omega)
  obtain ⟨z,w⟩ := card_pos.mp (show 0 < (S.filter (flip A y)).card by omega)
  obtain ⟨mx,yx⟩ := mem_filter.mp u
  obtain ⟨mz,zy⟩ := mem_filter.mp w
  have out : q ≤ (S.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {x,y,z} by ext; simp; tauto]
    exact threeRoom o zy d.le (by omega)
  have inc : b ≤ (S.filter (flip A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact threeRoom rev yx g.le (by omega)
  obtain ⟨Q,i,j⟩ := exists_subset_card_eq out
  obtain ⟨J,k,l⟩ := exists_subset_card_eq inc
  have dis : Disjoint Q J := disjoint_left.mpr fun _ u v =>
    o _ _ (mem_filter.mp (mem_sdiff.mp (i u)).1).2 (mem_filter.mp (mem_sdiff.mp (k v)).1).2
  exact ⟨x,mx,y,v,z,mz,zy,yx,∅,Q,∅,∅,J,∅,empty_subset _,i,empty_subset _,empty_subset _,
    k,empty_subset _,rfl,j,rfl,rfl,l,rfl,by simp [card_union_of_disjoint dis,j,l]⟩

theorem endpointSpine (o : Asym A) (endpt : 0 < p+r)
    (high : ¬Paint A S (2*(p+q+r+(a+b+c))+3)) :
    AllRealized A S p q r a b c := by
  obtain ⟨D,s,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+q+r+(a+b+c)+1)
  have rev : Asym (flip A) := fun i j => o j i
  by_contra no
  have first : Paint A U (2*(p+q+r)+1) := by
    apply outPaint o endpt
    intro copied
    apply no
    apply OutChain.complete o ((filter_subset _ _).trans s) copied
    intro x m
    obtain ⟨u,t⟩ := mem_filter.mp m
    have l := deg x u
    unfold bothDeg at l
    have := card_le_card (filter_subset_filter (flip A x) s)
    omega
  have second : Paint (flip A) (D \ U) (2*(c+b+a)+2) := by
    apply anyOutPaint rev
    intro copied
    apply no
    apply AllRealized.rev (A := flip A)
    apply OutChain.complete rev (sdiff_subset.trans s) copied
    intro x m
    obtain ⟨u,t⟩ := mem_sdiff.mp m
    have l : ¬(D.filter (A x)).card ≤ p+q+r+(a+b+c)+1 := fun d => t (mem_filter.mpr ⟨u,d⟩)
    have := card_le_card (filter_subset_filter (A x) s)
    change c+b+a+(r+q+p)+2 ≤ (S.filter (A x)).card
    omega
  exact h ((splitColors first second.rev).mono Subset.rfl (by omega))

/-- Burr's bound for all directed three-vertex spines. The order is
k = p+q+r+(a+b+c)+3. The host may have nonedges and the copy need not
be induced. All multiplicities, including zero, are allowed. -/
theorem uniformSpine (o : Asym A) (p q r a b c : ℕ)
    (high : ¬Paint A S (2*(p+q+r+(a+b+c))+3)) : AllRealized A S p q r a b c := by
  by_cases first : 0 < p+r
  · exact endpointSpine o first high
  by_cases second : 0 < c+a
  · apply AllRealized.rev (A := flip A)
    apply endpointSpine (fun i j => o j i) second
    exact fun h => high (h.rev.mono Subset.rfl (by omega))
  have hp : p = 0 := by omega
  have hr : r = 0 := by omega
  have ha : a = 0 := by omega
  have hc : c = 0 := by omega
  subst p r a c
  exact middleSpine o q b fun h => high (h.mono Subset.rfl (by omega))

end ChainStar
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S X Y Z : Finset V}
    {x y z : V} {p q r m : ℕ}

def InFork (A : V → V → Prop) (U : Finset V) (p q r : ℕ) :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ z ∧ A x y ∧ A z y ∧
    Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A y) \ {z,x,y})
      (U.filter (A z) \ {z,x,y}) p q r

theorem Blocks.swapXZ (h : Blocks X Y Z p q r) : Blocks Z Y X r q p := by
  obtain ⟨P,Q,R,s,t,u,i,j,k,l⟩ := h
  refine ⟨R,Q,P,u,t,s,k,j,i,?_⟩
  rw [show R ∪ Q ∪ P = P ∪ Q ∪ R by ac_rfl,l]
  omega

theorem sinkSelect (o : Asym A) (hq : 0 < q)
    (xy : A x y) (zy : A z y) (nx : ¬A x z) (hp : 0 < p ∨ r = 0)
    (dx : p+q+r ≤ (U.filter (A x)).card)
    (dy : p+q+r ≤ (U.filter (A y)).card)
    (dz : p+q+r ≤ (U.filter (A z)).card) :
    Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A y) \ {z,x,y})
      (U.filter (A z) \ {z,x,y}) p q r := by
  have cy : p+q+r ≤ (U.filter (A y) \ {z,x,y}).card := by
    rw [sdiff_eq_self_of_disjoint (disjoint_left.mpr (by
      intro t u v
      have h := (mem_filter.mp u).2
      simp only [mem_insert,mem_singleton] at v
      rcases v with rfl|rfl|rfl
      · exact o _ _ zy h
      · exact o _ _ xy h
      exact o.ne h rfl))]
    exact dy
  have cx : p+r ≤ (U.filter (A x) \ {z,x,y}).card := by
    have h : U.filter (A x) ∩ {z,x,y} ⊆ ({y} : Finset V) := by
      intro t u
      obtain ⟨b,c⟩ := mem_inter.mp u
      have g := (mem_filter.mp b).2
      simp only [mem_insert,mem_singleton] at c ⊢
      rcases c with rfl|rfl|e
      · exact (nx g).elim
      · exact (o.ne g rfl).elim
      exact e
    have l := card_le_card h
    rw [card_singleton] at l
    have := card_sdiff_add_card_inter (U.filter (A x)) ({z,x,y} : Finset V)
    omega
  have cz : r ≤ (U.filter (A z) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {x,z,y} by ext; simp; tauto]
    by_cases rr : r = 0
    · omega
    apply roomTwo o
    omega
  apply Blocks.rotate
  apply Blocks.swapXZ
  exact Blocks.greedy (by omega) cx cz

theorem sinkMiddle (o : Asym A) (hq : 0 < q)
    (no : ¬InFork A U p q r) : Paint A U (2*(p+q+r)+2) := by
  let B := U.filter fun t => p+q+r ≤ (U.filter (A t)).card
  have bu : B ⊆ U := filter_subset _ _
  have top {t} (v : t ∈ B) : p+q+r ≤ (U.filter (A t)).card := (mem_filter.mp v).2
  have lo : Paint A (U \ B) (2*(p+q+r-1)+1) := by
    apply boundedOutPaint o
    intro t v
    have h := mem_sdiff.mp v
    have d : ¬ p+q+r ≤ (U.filter (A t)).card := fun b => h.2 (mem_filter.mpr ⟨h.1,b⟩)
    exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (by omega)
  have hi : Paint (flip A) B (2*1+1) := by
    apply boundedOutPaint (fun v w => o w v)
    intro y v
    by_contra! f
    obtain ⟨x,h,z,j,d⟩ := doublePick (show 2 ≤ (B.filter (flip A y)).card from f)
    obtain ⟨u,xy⟩ := mem_filter.mp h
    obtain ⟨w,zy⟩ := mem_filter.mp j
    have step {x z} (u : x ∈ B) (w : z ∈ B) (xy : A x y) (zy : A z y)
        (d : z ≠ x) (nx : ¬ A x z) : False := by
      apply no
      by_cases h : 0 < p
      · exact ⟨x,bu u,y,bu v,z,bu w,d.symm,xy,zy,sinkSelect o hq xy zy nx (.inl h) (top u) (top v) (top w)⟩
      have t := sinkSelect (p := r) (q := q) (r := p) (U := U) o hq xy zy nx (.inr (by omega))
        (by have := top u; omega) (by have := top v; omega) (by have := top w; omega)
      rw [show ({z,x,y} : Finset V) = {x,z,y} by ext; simp; tauto] at t
      exact ⟨z,bu w,y,bu v,x,bu u,d,zy,xy,t.swapXZ⟩
    by_cases h : A x z
    · exact step w u zy xy d.symm (o _ _ h)
    exact step u w xy zy d h
  exact (splitColors (S := U) hi.rev lo).mono Subset.rfl (by omega)

theorem sinkPair (o : Asym A) (pos : 0 < p+r)
    (xy : A x y) (zy : A z y) (nx : ¬A x z)
    (dx : p+r+1 ≤ (U.filter (A x)).card)
    (dz : p+r+1 ≤ (U.filter (A z)).card)
    (u : x ∈ U) (v : y ∈ U) (w : z ∈ U) (d : z ≠ x) : InFork A U p 0 r := by
  have cx : p+r ≤ (U.filter (A x) \ {z,x,y}).card := by
    have h : U.filter (A x) ∩ {z,x,y} ⊆ ({y} : Finset V) := by
      intro t b
      obtain ⟨b,c⟩ := mem_inter.mp b
      have g := (mem_filter.mp b).2
      simp only [mem_insert,mem_singleton] at c ⊢
      rcases c with rfl|rfl|e
      · exact (nx g).elim
      · exact (o.ne g rfl).elim
      exact e
    have l := card_le_card h
    rw [card_singleton] at l
    have := card_sdiff_add_card_inter (U.filter (A x)) ({z,x,y} : Finset V)
    omega
  by_cases h : p = 0
  · subst p
    refine ⟨z,w,y,v,x,u,d,zy,xy,?_⟩
    rw [show ({x,z,y} : Finset V) = {z,x,y} by ext; simp; tauto]
    apply Blocks.swapXZ
    apply Blocks.greedy <;> omega
  have cz : r ≤ (U.filter (A z) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {x,z,y} by ext; simp; tauto]
    apply roomTwo o
    omega
  refine ⟨x,u,y,v,z,w,d.symm,xy,zy,?_⟩
  apply Blocks.swapXZ
  apply Blocks.rotate
  exact Blocks.greedy (by omega) (by omega) (by omega)

theorem sinkAll (o : Asym A) (pos : 0 < p+q+r) (no : ¬InFork A U p q r) :
    Paint A U (2*(p+q+r)+2) := by
  by_cases h : 0 < q
  · exact sinkMiddle o h no
  have q0 : q = 0 := by omega
  subst q
  simp only [Nat.add_zero] at pos ⊢
  by_contra bad
  obtain ⟨K,s,fail,deg⟩ := colorCore o bad
  let B := K.filter fun t => p+r < (K.filter (A t)).card
  have bk : B ⊆ K := filter_subset _ _
  have small (y) (v : y ∈ K) : (B.filter (flip A y)).card ≤ 1 := by
    by_contra! f
    obtain ⟨x,h,z,j,d⟩ := doublePick (show 2 ≤ (B.filter (flip A y)).card from f)
    obtain ⟨u,xy⟩ := mem_filter.mp h
    obtain ⟨w,zy⟩ := mem_filter.mp j
    have top {t} (m : t ∈ B) : p+r+1 ≤ (U.filter (A t)).card :=
      le_trans (mem_filter.mp m).2 (card_le_card (filter_subset_filter _ s))
    by_cases a : A x z
    · exact no (sinkPair o pos zy xy (o _ _ a) (top w) (top u) (s (bk w)) (s v) (s (bk u)) d.symm)
    exact no (sinkPair o pos xy zy a (top u) (top w) (s (bk u)) (s v) (s (bk w)) d)
  have up : arcs A B K ≤ K.card := by
    rw [reverseCount]
    simpa [arcs] using sum_le_sum small
  have low (t) (m : t ∈ K \ B) : (K.filter (A t)).card ≤ p+r :=
    le_of_not_gt fun a => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,a⟩)
  have l : arcs A (K \ B) K ≤ (K \ B).card * (p+r) := by simpa [arcs] using sum_le_sum low
  have b : B.Nonempty := by
    by_contra! e
    apply fail
    apply Paint.mono (a := 2*(p+r)+1) (C := K) (S := K) _ Subset.rfl (by omega)
    apply boundedOutPaint o
    simpa [e] using low
  have t := sum_le_sum deg
  rw [bothMass,sum_const,smul_eq_mul] at t
  have total : arcs A (K \ B) K + arcs A B K = arcs A K K := sum_sdiff bk
  have lt := Nat.mul_lt_mul_of_pos_right (show (K \ B).card < K.card by
    rw [card_sdiff_of_subset bk]
    have := card_pos.mpr b
    have := card_le_card bk
    omega) pos
  rw [Nat.mul_add K.card, Nat.mul_left_comm K.card, Nat.mul_comm K.card 2] at t
  omega
end ChainStar

/-!
# Oriented trees with three-vertex spines and a source in the middle

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Partial result for Burr's oriented-tree problem. The proof uses the
earlier selection and coloring lemmas for directed spines.
-/
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U W C B H X Y Z : Finset V}
 {x y z w : V} {p q r a b c m n : ℕ}

/-- Arbitrary outward and inward profiles, in the order x,y,z for y → x and y → z.
All six sets are disjoint, by their sizes and the size of their union. -/
def SourceRealized (A : V → V → Prop) (S : Finset V) (p q r a b c : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ z ∧ A y x ∧ A y z ∧
    ∃ P Q R I J K : Finset V,
      P ⊆ S.filter (A x) \ {z,x,y} ∧ Q ⊆ S.filter (A y) \ {z,x,y} ∧
      R ⊆ S.filter (A z) \ {z,x,y} ∧ I ⊆ S.filter (flip A x) \ {z,x,y} ∧
      J ⊆ S.filter (flip A y) \ {z,x,y} ∧ K ⊆ S.filter (flip A z) \ {z,x,y} ∧
      P.card = p ∧ Q.card = q ∧ R.card = r ∧ I.card = a ∧ J.card = b ∧ K.card = c ∧
      (P ∪ Q ∪ R ∪ I ∪ J ∪ K).card = p+q+r+(a+b+c)

def OutFork (A : V → V → Prop) (U : Finset V) (p q r : ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ z ∧ A y x ∧ A y z ∧
    Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A y) \ {z,x,y})
      (U.filter (A z) \ {z,x,y}) p q r

theorem OutFork.swap (h : OutFork A U p q r) : OutFork A U r q p := by
  obtain ⟨x,u,y,v,z,w,d,e,g,k⟩ := h
  refine ⟨z,w,y,v,x,u,d.symm,g,e,?_⟩
  rw [insert_comm x z]
  exact k.swapXZ

/-- In a graph of outdegree at most one, one color can be restricted to
vertices which start a directed walk of two steps. -/
theorem specialColor (o : Asym A) (small : ∀ y ∈ B, (B.filter (A y)).card ≤ 1) :
    ∃ H ⊆ B, Paint A (B \ H) 2 ∧ (∀ x ∈ H, ∀ y ∈ H, ¬A x y) ∧
      ∀ y ∈ H, ∃ x ∈ B, ∃ w ∈ B, A y x ∧ A x w := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases src : ∃ t ∈ B, ∀ x ∈ B, ¬ A x t
    · obtain ⟨t,u,empty⟩ := src
      have sub : B.erase t ⊆ B := erase_subset _ _
      obtain ⟨H,s,h,ind,walk⟩ := ih _ (erase_ssubset u) fun y v =>
        (card_le_card (filter_subset_filter _ sub)).trans (small y (sub v))
      refine ⟨H,s.trans sub,?_,ind,?_⟩
      · have e : B \ H = insert t (B.erase t \ H) := by
          have f : t ∉ H := fun d => (mem_erase.mp (s d)).1 rfl
          ext i
          by_cases j : i = t
          · subst i; simp [u,f]
          simp [j]
        rw [e]
        by_contra no
        have l := palette (P := A t) o h no fun y v g =>
          g.resolve_right (empty y (sub (mem_sdiff.mp v).1))
        have d := l.trans ((card_le_card
          (filter_subset_filter (A t) (sdiff_subset.trans sub))).trans (small t u))
        omega
      intro y v
      obtain ⟨x,i,w,j,e,g⟩ := walk y v
      exact ⟨x,sub i,w,sub j,e,g⟩
    push Not at src
    have high (x) (u : x ∈ B) : 1 ≤ (B.filter (flip A x)).card := by
      obtain ⟨y,v,e⟩ := src x u
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨v,e⟩⟩
    have step (x) (u : x ∈ B) : ∃ y ∈ B, A x y := by
      have eq := (sum_eq_sum_iff_of_le small).mp (le_antisymm (sum_le_sum small)
        ((sum_le_sum high).trans (reverseCount A B B).ge)) x u
      obtain ⟨y,t⟩ := card_pos.mp (show 0 < (B.filter (A x)).card by omega)
      exact ⟨y,mem_filter.mp t⟩
    obtain ⟨f,d,g⟩ := boundedOutPaint o small
    let H := B.filter (fun x => f x = 2)
    have sub : H ⊆ B := filter_subset _ _
    refine ⟨H,sub,⟨f,?_,?_⟩,?_,?_⟩
    · intro x u
      obtain ⟨v,t⟩ := mem_sdiff.mp u
      have := d x v
      have : f x ≠ 2 := fun e => t (mem_filter.mpr ⟨v,e⟩)
      omega
    · exact fun _ v _ u => g _ (mem_sdiff.mp v).1 _ (mem_sdiff.mp u).1
    · exact fun _ v _ u e => g _ (sub v) _ (sub u) e
        ((mem_filter.mp v).2.trans (mem_filter.mp u).2.symm)
    intro y v
    obtain ⟨x,u,e⟩ := step y (sub v)
    obtain ⟨w,i,h⟩ := step x u
    exact ⟨x,u,w,i,e,h⟩

theorem Blocks.extra (hx : p+q ≤ X.card) (hy : q ≤ Y.card) (hz : p+q+r ≤ Z.card+1)
    (hp : 0 < p) (i : w ∈ X) (j : w ∉ Y) (k : w ∉ Z) :
    Blocks X Y Z p q r := by
  have u : Blocks Z (X.erase w) Y r (p-1) q := Blocks.greedy (by omega)
    (by rw [card_erase_of_mem i]; omega) hy
  obtain ⟨P,Q,R,l,t,s,d,f,g,e⟩ := u.rotate
  have miss : w ∉ P ∪ Q ∪ R := by
    have a : w ∉ P := fun v => (mem_erase.mp (l v)).1 rfl
    have b : w ∉ Q := fun v => j (t v)
    have c : w ∉ R := fun v => k (s v)
    simp [a,b,c]
  have a : w ∉ P := fun v => (mem_erase.mp (l v)).1 rfl
  refine ⟨insert w P,Q,R,insert_subset i (l.trans (erase_subset _ _)),t,s,?_,f,g,?_⟩
  · rw [card_insert_of_notMem a]; omega
  rw [insert_union,insert_union,card_insert_of_notMem miss]
  omega

theorem forkStrong (o : Asym A) (sum : p+q+r = m) (hp : 0 < p) (hr : 0 < r)
    (u : x ∈ U) (v : y ∈ U) (t : z ∈ U) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : m ≤ (U.filter (A x)).card) (dy : m ≤ (U.filter (A y)).card)
    (dz : m-1 ≤ (U.filter (A z)).card)
    (free : ¬A x z) (back : (U.filter (A z)).card = m-1 → ¬A z x) :
    OutFork A U p q r := by
  have i : m ≤ (U.filter (A x) \ {z,x,y}).card := threeRoom o e dx (fun _ => free)
  have j : q ≤ (U.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo o q (by omega)
  have k : m-1 ≤ (U.filter (A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    exact threeRoom o g dz back
  refine ⟨x,u,y,v,z,t,d,e,g,?_⟩
  have h : Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A z) \ {z,x,y})
      (U.filter (A y) \ {z,x,y}) p r q := Blocks.greedy (by omega) (by omega) j
  exact h.swapXZ.rotate.rotate

theorem forkTwoPaint (o : Asym A) (sum : p+q+r = m) (hp : 0 < p) (hr : 0 < r)
    (no : ¬OutFork A U p q r) : Paint A U (2*m+1) := by
  let B := U.filter (fun t => m ≤ (U.filter (A t)).card)
  have bu : B ⊆ U := filter_subset _ _
  have large (x) (i : x ∈ B) : m ≤ (U.filter (A x)).card := (mem_filter.mp i).2
  have small (y) (j : y ∈ B) : (B.filter (A y)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x l z t
    obtain ⟨i,e⟩ := mem_filter.mp l
    obtain ⟨k,g⟩ := mem_filter.mp t
    by_contra d
    have xx := large x i
    have yy := large y j
    have zz := large z k
    by_cases a : A x z
    · exact no (forkStrong o sum hp hr (bu k) (bu j) (bu i) (Ne.symm d) g e zz yy
        (by omega) (o _ _ a) (by omega))
    exact no (forkStrong o sum hp hr (bu i) (bu j) (bu k) d e g xx yy
      (by omega) a (by omega))
  obtain ⟨H,hb,two,ind,walk⟩ := specialColor o small
  let L := U \ (B \ H)
  have hl : H ⊆ L := fun _ i =>
    mem_sdiff.mpr ⟨bu (hb i),fun e => (mem_sdiff.mp e).2 i⟩
  have away (z) (t : z ∈ L \ H) : z ∉ B :=
    fun i => (mem_sdiff.mp (mem_sdiff.mp t).1).2 (mem_sdiff.mpr ⟨i,(mem_sdiff.mp t).2⟩)
  have low (z) (t : z ∈ L \ H) : (U.filter (A z)).card ≤ m-1 := by
    have : ¬m ≤ (U.filter (A z)).card :=
      fun h => away z t (mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp t).1).1,h⟩)
    omega
  by_contra fail
  have bad : ¬Paint A L (2*(m-1)+1) :=
    fun t => fail ((splitColors two t).mono Subset.rfl (by omega))
  obtain ⟨K,s,⟨z,t⟩,reg⟩ := contactCore o hl ind (fun i l =>
    (card_le_card (filter_subset_filter (A i) sdiff_subset)).trans (low i l)) bad
  obtain ⟨dz,y,v,g⟩ := reg z t
  have ku : K ⊆ U := s.trans (sdiff_subset.trans sdiff_subset)
  have close := eq_of_subset_of_card_le (filter_subset_filter (A z) ku)
    ((low z (s t)).trans dz.ge)
  have never (a) (j : a ∈ B) (e : A z a) : False := by
    have i : a ∈ U.filter (A z) := mem_filter.mpr ⟨bu j,e⟩
    rw [← close] at i
    exact away a (s (mem_filter.mp i).1) j
  obtain ⟨x,u,w,i,e,f⟩ := walk y v
  have d : x ≠ z := fun h => away z (s t) (h ▸ u)
  have dx := large x u
  have dy := large y (hb v)
  have cz : m-1 ≤ (U.filter (A z)).card := by rw [← close,dz]
  by_cases a : A x z
  · have xi : m-1 ≤ (U.filter (A x) \ {z,x,y}).card :=
      threeRoom o e (by omega) (by omega)
    have yi : q ≤ (U.filter (A y) \ {z,x,y}).card := by
      rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
      exact roomTwo o q (by omega)
    have zi : m-1 ≤ (U.filter (A z) \ {z,x,y}).card := by
      rw [insert_comm z x]
      exact threeRoom o g cz (fun _ => never x u)
    have wx : w ∈ U.filter (A x) \ {z,x,y} := by
      have wz : w ≠ z := fun h => away z (s t) (h ▸ i)
      have wy : w ≠ y := by rintro rfl; exact o _ _ e f
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨bu i,f⟩,by simp [wz,wy,(o.ne f).symm]⟩
    have wy : ¬A y w := fun h => o.ne f (card_le_one.mp (small y (hb v))
      _ (mem_filter.mpr ⟨u,e⟩) _ (mem_filter.mpr ⟨i,h⟩))
    exact no ⟨x,bu u,y,bu (hb v),z,ku t,d,e,g,Blocks.extra (by omega) yi (by omega)
      hp wx (fun j => wy (mem_filter.mp (mem_sdiff.mp j).1).2)
      (fun j => never w i (mem_filter.mp (mem_sdiff.mp j).1).2)⟩
  exact no (forkStrong o sum hp hr (bu u) (bu (hb v)) (ku t) d e g dx dy cz a
    (fun _ => never x u))

/-- When only x has a nonzero endpoint demand, the other endpoint z is
an additional leaf at y. Tightness forces the arc x → z. -/
theorem oneForkRule (o : Asym A) (sum : p+q = m) (hp : 0 < p)
    (no : ¬OutFork A U p q 0)
    (u : x ∈ U) (v : y ∈ U) (t : z ∈ U) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : m ≤ (U.filter (A x)).card) (dy : m < (U.filter (A y)).card) :
    (U.filter (A x)).card = m ∧ A x z := by
  have h : q ≤ (U.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo o q (by omega)
  have fail (f : (U.filter (A x)).card = m → ¬A x z) : False := by
    apply no
    refine ⟨x,u,y,v,z,t,d,e,g,?_⟩
    have l : m ≤ (U.filter (A x) \ {z,x,y}).card := threeRoom o e dx f
    apply Blocks.greedy <;> omega
  have a : (U.filter (A x)).card = m := by
    by_contra b
    exact fail (fun t => (b t).elim)
  exact ⟨a,Classical.byContradiction fun b => fail (fun _ => b)⟩

theorem forkOnePaint (o : Asym A) (sum : p+q = m) (hp : 0 < p)
    (no : ¬OutFork A U p q 0) : Paint A U (2*m+1) := by
  let B := U.filter (fun y => m < (U.filter (A y)).card)
  have bu : B ⊆ U := filter_subset _ _
  have large (y) (i : y ∈ B) : m < (U.filter (A y)).card := (mem_filter.mp i).2
  have extra (y) (v : y ∈ B) (x : V) : ∃ z ∈ U, x ≠ z ∧ A y z := by
    have d := large y v
    obtain ⟨z,t,h⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset V).card < (U.filter (A y)).card by rw [card_singleton]; omega)
    exact ⟨z,(mem_filter.mp t).1,fun e => h (mem_singleton.mpr e.symm),(mem_filter.mp t).2⟩
  have ind (y) (v : y ∈ B) (x) (u : x ∈ B) (e : A y x) : False := by
    obtain ⟨z,t,d,g⟩ := extra y v x
    exact (large x u).ne (oneForkRule o sum hp no (bu u) (bu v) t d e g
      (large x u).le (large y v)).1.symm
  have low (x) (u : x ∈ U \ B) : (U.filter (A x)).card ≤ m :=
    le_of_not_gt fun h => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,h⟩)
  by_contra bad
  obtain ⟨K,s,⟨x,i⟩,reg⟩ := contactCore o bu ind low bad
  have ku : K ⊆ U := s.trans sdiff_subset
  obtain ⟨dx,y,v,e⟩ := reg x i
  have close := eq_of_subset_of_card_le (filter_subset_filter (A x) ku)
    ((low x (s i)).trans dx.ge)
  obtain ⟨z,t,d,g⟩ := extra y v x
  have h := (oneForkRule o sum hp no (ku i) (bu v) t d e g (by rw [← close,dx]) (large y v)).2
  have u : z ∈ U.filter (A x) := mem_filter.mpr ⟨t,h⟩
  rw [← close] at u
  have dz := (reg _ (mem_filter.mp u).1).1.ge.trans
    (card_le_card (filter_subset_filter (A z) ku))
  exact o _ _ h (oneForkRule o sum hp no t (bu v) (ku i) d.symm g e dz (large y v)).2

theorem sourcePaint (o : Asym A) (active : 0 < p+r) (no : ¬OutFork A U p q r) :
    Paint A U (2*(p+q+r)+1) := by
  by_cases pj : p = 0
  · subst p
    have g := forkOnePaint o rfl (by omega : 0 < r)
      (show ¬OutFork A U r q 0 from fun h => no h.swap)
    exact g.mono Subset.rfl (by omega)
  by_cases rj : r = 0
  · subst r
    exact forkOnePaint (p := p) (q := q) o rfl (by omega) no
  exact forkTwoPaint o rfl (by omega) (by omega) no

/-- The extension by the second sign does not use the directions of the
two spine arcs. -/
theorem Blocks.finish (o : Asym A) (sub : U ⊆ S)
    (u : x ∈ U) (v : y ∈ U) (w : z ∈ U)
    (h : Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A y) \ {z,x,y})
      (U.filter (A z) \ {z,x,y}) p q r)
    (deg : ∀ t ∈ U, p+q+r+(a+b+c)+2 ≤ (S.filter (flip A t)).card) :
    ∃ P Q R I J K : Finset V,
      P ⊆ S.filter (A x) \ {z,x,y} ∧ Q ⊆ S.filter (A y) \ {z,x,y} ∧
      R ⊆ S.filter (A z) \ {z,x,y} ∧ I ⊆ S.filter (flip A x) \ {z,x,y} ∧
      J ⊆ S.filter (flip A y) \ {z,x,y} ∧ K ⊆ S.filter (flip A z) \ {z,x,y} ∧
      P.card = p ∧ Q.card = q ∧ R.card = r ∧ I.card = a ∧ J.card = b ∧ K.card = c ∧
      (P ∪ Q ∪ R ∪ I ∪ J ∪ K).card = p+q+r+(a+b+c) := by
  obtain ⟨P,Q,R,i,j,k,l,f,t,d⟩ := h
  have rev : Asym (flip A) := fun i j => o j i
  have inc (a) : U.filter (A a) \ {z,x,y} ⊆ S.filter (A a) \ {z,x,y} := by
    intro b m
    obtain ⟨m',o⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨filter_subset_filter _ sub m',o⟩
  have hx : p+q+r+(a+b+c) ≤ (S.filter (flip A x) \ {z,x,y}).card := roomTwo rev _ (deg x u)
  have hy : p+q+r+(a+b+c) ≤ (S.filter (flip A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo rev _ (deg y v)
  have hz : p+q+r+(a+b+c) ≤ (S.filter (flip A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    exact roomTwo rev _ (deg z w)
  obtain ⟨I,hI,sI,dI⟩ := selectBlock (S.filter (flip A x) \ {z,x,y}) (P ∪ Q ∪ R) a (by omega)
  obtain ⟨J,hJ,sJ,dJ⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) (P ∪ Q ∪ R ∪ I) b (by omega)
  obtain ⟨K,hK,sK,dK⟩ := selectBlock (S.filter (flip A z) \ {z,x,y}) (P ∪ Q ∪ R ∪ I ∪ J) c (by omega)
  exact ⟨P,Q,R,I,J,K,i.trans (inc x),j.trans (inc y),
    k.trans (inc z),hI,hJ,hK,l,f,t,sI,sJ,sK,by omega⟩


theorem OutFork.complete (o : Asym A) (sub : U ⊆ S) (h : OutFork A U p q r)
    (deg : ∀ t ∈ U, p+q+r+(a+b+c)+2 ≤ (S.filter (flip A t)).card) :
    SourceRealized A S p q r a b c := by
  obtain ⟨x,u,y,v,z,w,d,e,g,t⟩ := h
  exact ⟨x,sub u,y,sub v,z,sub w,d,e,g,Blocks.finish o sub u v w t deg⟩

theorem InFork.complete (o : Asym A) (sub : U ⊆ S) (h : InFork (flip A) U a b c)
    (deg : ∀ t ∈ U, a+b+c+(p+q+r)+2 ≤ (S.filter (A t)).card) :
    SourceRealized A S p q r a b c := by
  obtain ⟨x,u,y,v,z,w,d,e,g,t⟩ := h
  have rev : Asym (flip A) := fun i j => o j i
  obtain ⟨I,J,K,P,Q,R,i,j,k,l,f,h1,i1,j1,k1,l1,f1,h2,h3⟩ := Blocks.finish rev sub u v w t deg
  refine ⟨x,sub u,y,sub v,z,sub w,d,e,g,P,Q,R,I,J,K,l,f,h1,i,j,k,l1,f1,h2,i1,j1,k1,?_⟩
  rw [show P ∪ Q ∪ R ∪ I ∪ J ∪ K = I ∪ J ∪ K ∪ P ∪ Q ∪ R by ac_rfl,h3]
  omega

theorem OutFork.alone (h : OutFork A S p q r) :
    SourceRealized A S p q r 0 0 0 := by
  obtain ⟨x,u,y,v,z,w,d,e,g,P,Q,R,i,j,k,l,f,h1,h2⟩ := h
  exact ⟨x,u,y,v,z,w,d,e,g,P,Q,R,∅,∅,∅,i,j,k,empty_subset _,empty_subset _,empty_subset _,
    l,f,h1,rfl,rfl,rfl,by simpa using h2⟩

theorem sourceEmpty (o : Asym A) (a b c : ℕ)
    (high : ¬Paint A S (2*(0+0+0+(a+b+c))+3)) :
    SourceRealized A S 0 0 0 a b c := by
  have rev : Asym (flip A) := fun i j => o j i
  have h : InFork (flip A) S a b c := by
    by_contra no
    by_cases pos : 0 < a+b+c
    · exact high ((sinkAll rev pos no).rev.mono Subset.rfl (by omega))
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst a b c
    apply high
    apply boundedOutPaint (m := 1) o
    intro y v
    by_contra! h
    obtain ⟨x,u,z,w,d⟩ := doublePick (show 2 ≤ (S.filter (A y)).card from h)
    obtain ⟨mx,e⟩ := mem_filter.mp u
    obtain ⟨mz,g⟩ := mem_filter.mp w
    exact no ⟨x,mx,y,v,z,mz,d.symm,e,g,Blocks.greedy (by omega) (by omega) (by omega)⟩
  obtain ⟨x,u,y,v,z,w,d,e,g,I,J,K,i,j,k,l,f,h1,h2⟩ := h
  exact ⟨x,u,y,v,z,w,d,e,g,∅,∅,∅,I,J,K,empty_subset _,empty_subset _,empty_subset _,i,j,k,
    rfl,rfl,rfl,l,f,h1,by simpa using h2⟩

/-- A source in the middle and at least one outward request at an endpoint.
The incoming demands a,b,c are unrestricted. -/
theorem sourceSpine (o : Asym A) (p q r a b c : ℕ) (active : 0 < p+r)
    (high : ¬Paint A S (2*(p+q+r+(a+b+c))+3)) : SourceRealized A S p q r a b c := by
  by_cases pos : 0 < a+b+c
  case neg =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst a b c
    apply OutFork.alone
    by_contra no
    exact high ((sourcePaint o active no).mono Subset.rfl (by omega))
  obtain ⟨D,s,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+q+r+(a+b+c)+1)
  have rev : Asym (flip A) := fun i j => o j i
  by_contra no
  have first : Paint A U (2*(p+q+r)+1) := by
    apply sourcePaint o active
    intro copied
    apply no
    apply OutFork.complete o ((filter_subset _ _).trans s) copied
    intro x m
    obtain ⟨u,t⟩ := mem_filter.mp m
    have l := deg x u
    unfold bothDeg at l
    have := card_le_card (filter_subset_filter (flip A x) s)
    omega
  have second : Paint (flip A) (D \ U) (2*(a+b+c)+2) := by
    apply sinkAll rev pos
    intro copied
    apply no
    apply InFork.complete o (sdiff_subset.trans s) copied
    intro x m
    obtain ⟨u,t⟩ := mem_sdiff.mp m
    have l : ¬(D.filter (A x)).card ≤ p+q+r+(a+b+c)+1 := fun d => t (mem_filter.mpr ⟨u,d⟩)
    have := card_le_card (filter_subset_filter (A x) s)
    change a+b+c+(p+q+r)+2 ≤ (S.filter (A x)).card
    omega
  exact h ((splitColors first second.rev).mono Subset.rfl (by omega))

end ChainStar
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S X Y Z : Finset V}
    {x y z : V} {a b c q : ℕ}

theorem centerLists (o : Asym A) (hq : q < b) (ac : 0 < a) (d : x ≠ z)
    (xy : A y x) (zy : A y z) (nx : ¬A z x)
    (dx : a+b+c ≤ (S.filter (flip A x)).card)
    (dy : a+b+c ≤ (S.filter (flip A y)).card)
    (dz : a+b+c ≤ (S.filter (flip A z)).card)
    (big : a+b+c+q+2 ≤ (S.filter (A y)).card ∨ a+b+c+q+2 ≤ (S.filter (flip A y)).card)
    (deg : q+2 ≤ (S.filter (A y)).card)
    (u : x ∈ S) (v : y ∈ S) (w : z ∈ S) :
    SourceRealized A S 0 q 0 a b c := by
  have rev : Asym (flip A) := fun i j => o j i
  have ox (m) (t : m+2 ≤ (S.filter (A y)).card) :
      m ≤ (S.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo o _ t
  rcases big with big|big
  · obtain ⟨I,J,K,si,sj,sk,ai,bj,ck,tot⟩ := sinkSelect (A := flip A) (p := a)
      (q := b) (r := c) (x := x) (y := y) (z := z) rev (by omega) xy zy nx
      (.inl ac) dx dy dz
    obtain ⟨Q,sq,eq,sz⟩ := selectBlock (S.filter (A y) \ {z,x,y}) (I ∪ J ∪ K) q
      (by have := ox (a+b+c+q) big; omega)
    refine ⟨x,u,y,v,z,w,d,xy,zy,∅,Q,∅,I,J,K,empty_subset _,sq,empty_subset _,si,sj,sk,
      rfl,eq,rfl,ai,bj,ck,?_⟩
    simp only [empty_union,union_empty]
    rw [show Q ∪ I ∪ J ∪ K = I ∪ J ∪ K ∪ Q by ac_rfl]
    omega
  obtain ⟨Q,sq,eq⟩ := exists_subset_card_eq (ox q deg)
  have cx : q+c+a ≤ (S.filter (flip A x) \ {z,x,y}).card := by
    have h : S.filter (flip A x) ∩ {z,x,y} ⊆ ({y} : Finset V) := by
      intro t m
      obtain ⟨b1,c1⟩ := mem_inter.mp m
      have g := (mem_filter.mp b1).2
      simp only [mem_insert,mem_singleton] at c1 ⊢
      rcases c1 with rfl|rfl|e
      · exact (nx g).elim
      · exact (o.ne g rfl).elim
      exact e
    have l := card_le_card h
    rw [card_singleton] at l
    have := card_sdiff_add_card_inter (S.filter (flip A x)) ({z,x,y} : Finset V)
    omega
  have cz : q+c ≤ (S.filter (flip A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    apply roomTwo rev
    omega
  have cy : q+c+a+b ≤ (S.filter (flip A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    apply roomTwo rev
    omega
  obtain ⟨K,sk,ck,t⟩ := selectBlock (S.filter (flip A z) \ {z,x,y}) Q c (by omega)
  obtain ⟨I,si,ai,j⟩ := selectBlock (S.filter (flip A x) \ {z,x,y}) (Q ∪ K) a (by omega)
  obtain ⟨J,sj,bj,l⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) (Q ∪ K ∪ I) b (by omega)
  refine ⟨x,u,y,v,z,w,d,xy,zy,∅,Q,∅,I,J,K,empty_subset _,sq,empty_subset _,si,sj,sk,
    rfl,eq,rfl,ai,bj,ck,?_⟩
  simp only [empty_union,union_empty]
  rw [show Q ∪ I ∪ J ∪ K = Q ∪ K ∪ I ∪ J by ac_rfl]
  omega

theorem SourceRealized.exchange (h : SourceRealized A S 0 q 0 c b a) :
    SourceRealized A S 0 q 0 a b c := by
  obtain ⟨x,u,y,v,z,w,d,xy,zy,P,Q,R,I,J,K,i,j,k,l,m,n,r,s,t,e,f,g,h⟩ := h
  refine ⟨z,w,y,v,x,u,d.symm,zy,xy,P,Q,R,K,J,I,?_⟩
  rw [show ({x,z,y} : Finset V) = {z,x,y} by ext; simp; tauto]
  rw [card_eq_zero.mp r] at i ⊢
  rw [card_eq_zero.mp t] at k ⊢
  refine ⟨empty_subset _,j,empty_subset _,n,m,l,rfl,s,rfl,g,f,e,?_⟩
  rw [card_eq_zero.mp r,card_eq_zero.mp t] at h
  rw [show (∅ : Finset V) ∪ Q ∪ ∅ ∪ K ∪ J ∪ I = ∅ ∪ Q ∪ ∅ ∪ I ∪ J ∪ K by ac_rfl]
  omega

theorem centerDominant (o : Asym A) (ha : 0 < a) (hc : 0 < c) (hb : q < b)
    (high : ¬Paint A S (2*(0+q+0+(a+b+c))+3)) : SourceRealized A S 0 q 0 a b c := by
  obtain ⟨D,s,h,deg⟩ := colorCore o high
  let U := D.filter fun x => a+b+c ≤ (S.filter (flip A x)).card
  have us : U ⊆ S := (filter_subset _ _).trans s
  have good {t} (e : t ∈ U) : a+b+c ≤ (S.filter (flip A t)).card := (mem_filter.mp e).2
  by_contra no
  have lo : Paint (flip A) (D \ U) (2*(a+b+c-1)+1) := by
    apply boundedOutPaint (fun i j => o j i)
    intro t v
    have m := mem_sdiff.mp v
    have e : ¬a+b+c ≤ (S.filter (flip A t)).card :=
      fun l => m.2 (mem_filter.mpr ⟨m.1,l⟩)
    exact (card_le_card (filter_subset_filter (flip A t) (sdiff_subset.trans s))).trans (by omega)
  have top : Paint A U (2*(q+1)+1) := by
    apply boundedOutPaint o
    intro y v
    by_contra! g
    obtain ⟨x,m,z,n,d⟩ := doublePick (show 2 ≤ (U.filter (A y)).card by omega)
    obtain ⟨u,xy⟩ := mem_filter.mp m
    obtain ⟨w,zy⟩ := mem_filter.mp n
    have l := deg y (mem_filter.mp v).1
    unfold bothDeg at l
    have := card_le_card (filter_subset_filter (A y) s)
    have := card_le_card (filter_subset_filter (flip A y) s)
    have t : q+2 ≤ (S.filter (A y)).card :=
      le_trans g (card_le_card (filter_subset_filter _ us))
    by_cases nx : A z x
    · apply no
      apply SourceRealized.exchange
      have t1 := good u
      have t2 := good v
      have t3 := good w
      exact centerLists o hb hc d zy xy (o _ _ nx) (by omega) (by omega) (by omega)
        (by omega) t (us w) (us v) (us u)
    exact no (centerLists o hb ha d.symm xy zy nx (good u) (good v) (good w)
      (by omega) t (us u) (us v) (us w))
  exact h ((splitColors top lo.rev).mono Subset.rfl (by omega))
end ChainStar

/-!
# Overlapping palettes for the remaining source profile of Burr's H2

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
A source at the center with outgoing leaves only there and incoming
demands at all three positions. This is a partial result for Burr.
-/
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B K R : Finset V}
  {x y z w : V} {a b c q n r : ℕ}

/-- Extend r colors on B to n colors on a disjoint set U with contacts
only from U into B. Charge at most r colors for the contacts of a vertex. -/
theorem shareColors (o : Asym A) (col : Paint A B r) (budget : r ≤ n)
    (dis : Disjoint U B) (away : ∀ t ∈ B, ∀ i ∈ U, ¬A t i)
    (cost : ∀ i ∈ U, 2*(U.filter (A i)).card + min r (B.filter (A i)).card < n) :
    Paint A (U ∪ B) n := by
  have extend (K : Finset V) (s : K ⊆ U) :
      ∃ f : V → ℕ, (∀ i ∈ B, f i < r) ∧ (∀ i ∈ K ∪ B, f i < n) ∧
      ∀ i ∈ K ∪ B, ∀ j ∈ K ∪ B, A i j → f i ≠ f j := by
    induction K using Finset.strongInductionOn with
    | _ K ih =>
      by_cases h : K.Nonempty
      case neg =>
        rw [not_nonempty_iff_eq_empty.mp h,empty_union]
        obtain ⟨f,l,g⟩ := col
        exact ⟨f,l,fun i u => (l i u).trans_le budget,g⟩
      have point : ∃ i ∈ K, bothDeg A K i ≤ 2*(K.filter (A i)).card := by
        by_contra! bad
        have d := sum_lt_sum_of_nonempty h bad
        rw [← mul_sum,bothMass] at d
        exact lt_irrefl _ d
      obtain ⟨i,u,d⟩ := point
      obtain ⟨f,l,t,g⟩ := ih _ (erase_ssubset u) ((erase_subset _ _).trans s)
      let X := (K.filter (A i) ∪ K.filter (flip A i)).image f
      let Y := (B.filter (A i)).image f
      have dx : X.card ≤ bothDeg A K i := card_image_le.trans (card_union_le _ _)
      have dy : Y.card ≤ min r (B.filter (A i)).card := by
        refine le_min ?_ card_image_le
        have sy : Y ⊆ range r := by
          intro j m
          obtain ⟨a,v,rfl⟩ := mem_image.mp m
          exact mem_range.mpr (l a (mem_filter.mp v).1)
        simpa only [card_range] using card_le_card sy
      have bd := card_le_card (filter_subset_filter (A i) s)
      have lim : (X ∪ Y).card < (range n).card := by
        rw [card_range]
        have := cost i (s u)
        have := card_union_le X Y
        omega
      obtain ⟨k,p,bad⟩ := exists_mem_notMem_of_card_lt_card lim
      have safe (j) (v : j ∈ K ∪ B) (e : A i j ∨ A j i) : f j ≠ k := by
        intro eq
        apply bad
        rcases mem_union.mp v with w|w
        · apply mem_union_left
          exact mem_image.mpr ⟨j,e.elim (fun a => mem_union_left _ (mem_filter.mpr ⟨w,a⟩))
            (fun a => mem_union_right _ (mem_filter.mpr ⟨w,a⟩)),eq⟩
        exact mem_union_right _ (mem_image.mpr
          ⟨j,mem_filter.mpr ⟨w,e.resolve_right (away j w i (s u))⟩,eq⟩)
      have old {j} (v : j ∈ K ∪ B) (hj : j ≠ i) : j ∈ K.erase i ∪ B :=
        (mem_union.mp v).elim (fun w => mem_union_left _ (mem_erase.mpr ⟨hj,w⟩))
          (mem_union_right _)
      refine ⟨Function.update f i k,?_,?_,?_⟩
      · intro j v
        have hj : j ≠ i := by rintro rfl; exact disjoint_left.mp dis (s u) v
        rw [Function.update_of_ne hj]
        exact l j v
      · intro j v
        by_cases e : j = i
        · subst j; rw [Function.update_self]; exact mem_range.mp p
        rw [Function.update_of_ne e]
        exact t _ (old v e)
      intro j v a w e
      by_cases ji : j = i
      · subst j
        rw [Function.update_self,Function.update_of_ne (o.ne e).symm]
        exact (safe a w (.inl e)).symm
      rw [Function.update_of_ne ji]
      by_cases ai : a = i
      · subst a
        rw [Function.update_self]
        exact safe j v (.inr e)
      rw [Function.update_of_ne ai]
      exact g j (old v ji) a (old w ai) e
  obtain ⟨f,_,l,g⟩ := extend U Subset.rfl
  exact ⟨f,l,g⟩

theorem highCenterOut (o : Asym A) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u : x ∈ S) (v : y ∈ S) (t : z ∈ S) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : a+b+c ≤ (S.filter (flip A x)).card)
    (dy : a+b+c ≤ (S.filter (flip A y)).card)
    (dz : a+b+c ≤ (S.filter (flip A z)).card)
    (big : q+(a+b+c)+2 ≤ (S.filter (A y)).card) :
    SourceRealized A S 0 q 0 a b c := by
  have rev : Asym (flip A) := fun i j => o j i
  have lists : Blocks (S.filter (flip A x) \ {z,x,y}) (S.filter (flip A y) \ {z,x,y})
      (S.filter (flip A z) \ {z,x,y}) a b c := by
    by_cases h : A z x
    · have l := sinkSelect (U := S) (A := flip A) (x := z) (y := y) (z := x)
        (p := c) (q := b) (r := a) rev hb g e (o _ _ h) (.inl hc)
        (by omega) (by omega) (by omega)
      rw [insert_comm x z] at l
      exact l.swapXZ
    exact sinkSelect (A := flip A) rev hb e g h (.inl ha) dx dy dz
  obtain ⟨I,J,K,si,sj,sk,ai,bj,ck,tot⟩ := lists
  have cap : q+(a+b+c) ≤ (S.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo o _ big
  obtain ⟨Q,sq,eq,sz⟩ := selectBlock (S.filter (A y) \ {z,x,y}) (I ∪ J ∪ K) q (by omega)
  refine ⟨x,u,y,v,z,t,d,e,g,∅,Q,∅,I,J,K,empty_subset _,sq,empty_subset _,si,sj,sk,
    rfl,eq,rfl,ai,bj,ck,?_⟩
  simp only [empty_union,union_empty]
  rw [show Q ∪ I ∪ J ∪ K = I ∪ J ∪ K ∪ Q by ac_rfl]
  omega

/-- If only two high-indegree positions are known, an incoming block
at the third position disjoint from the chosen outward leaves suffices. -/
theorem highCenterIn (o : Asym A)
    (u : x ∈ S) (v : y ∈ S) (t : z ∈ S) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : q+(a+b+c)+2 ≤ (S.filter (flip A x)).card)
    (dy : q+(a+b+c)+2 ≤ (S.filter (flip A y)).card)
    {Q : Finset V} (sq : Q ⊆ S.filter (A y) \ {z,x,y}) (eq : Q.card = q)
    (space : c ≤ ((S.filter (flip A z) \ {z,x,y}) \ Q).card) :
    SourceRealized A S 0 q 0 a b c := by
  have rev : Asym (flip A) := fun i j => o j i
  have cx : q+(a+b+c) ≤ (S.filter (flip A x) \ {z,x,y}).card := roomTwo rev _ dx
  have cy : q+(a+b+c) ≤ (S.filter (flip A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo rev _ dy
  obtain ⟨K,h,ck⟩ := exists_subset_card_eq space
  have dis : Disjoint Q K := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (h j)).2 i
  have cl := card_union_of_disjoint dis
  obtain ⟨I,si,ai,j⟩ := selectBlock (S.filter (flip A x) \ {z,x,y}) (Q ∪ K) a (by omega)
  obtain ⟨J,sj,bj,l⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) (Q ∪ K ∪ I) b (by omega)
  refine ⟨x,u,y,v,z,t,d,e,g,∅,Q,∅,I,J,K,empty_subset _,sq,empty_subset _,si,sj,
    h.trans sdiff_subset,rfl,eq,rfl,ai,bj,ck,?_⟩
  simp only [empty_union,union_empty]
  rw [show Q ∪ I ∪ J ∪ K = Q ∪ K ∪ I ∪ J by ac_rfl]
  omega

theorem fullTriple (o : Asym A)
    (u : x ∈ S) (v : y ∈ S) (t : z ∈ S) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : q+(a+b+c)+2 ≤ (S.filter (flip A x)).card)
    (dy : q+(a+b+c)+2 ≤ (S.filter (flip A y)).card)
    (dz : q+(a+b+c)+2 ≤ (S.filter (flip A z)).card)
    (hi : q+2 ≤ (S.filter (A y)).card) :
    SourceRealized A S 0 q 0 a b c := by
  have cap : q ≤ (S.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo o _ hi
  obtain ⟨Q,sq,eq⟩ := exists_subset_card_eq cap
  apply highCenterIn o u v t d e g dx dy sq eq
  have h : q+(a+b+c) ≤ (S.filter (flip A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    exact roomTwo (A := flip A) (fun i j => o j i) _ dz
  have := card_sdiff_add_card_inter (S.filter (flip A z) \ {z,x,y}) Q
  have := card_le_card (show (S.filter (flip A z) \ {z,x,y}) ∩ Q ⊆ Q from inter_subset_right)
  omega

theorem unitContact (o : Asym A) (ha : 0 < a) (hb : 0 < b)
    (u : x ∈ S) (v : y ∈ S) (t : z ∈ S) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : 1+(a+b+c)+2 ≤ (S.filter (flip A x)).card)
    (dy : 1+(a+b+c)+2 ≤ (S.filter (flip A y)).card)
    (dz : a+b+c ≤ (S.filter (flip A z)).card)
    (l : w ∈ S) (f : A y w) (wx : w ≠ x) (wz : w ≠ z) (nz : ¬A w z) :
    SourceRealized A S 0 1 0 a b c := by
  have sq : ({w} : Finset V) ⊆ S.filter (A y) \ {z,x,y} :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨l,f⟩,
      by simp [wx,wz,(o.ne f).symm]⟩)
  apply highCenterIn o u v t d e g dx dy sq (card_singleton _)
  have dis : Disjoint (S.filter (flip A z) \ {z,x,y}) ({w} : Finset V) := by
    apply disjoint_left.mpr
    intro j i k
    obtain rfl := mem_singleton.mp k
    exact nz (mem_filter.mp (mem_sdiff.mp i).1).2
  rw [sdiff_eq_self_of_disjoint dis,insert_comm z x]
  exact roomTwo (A := flip A) (fun i j => o j i) c (by omega)

/-- With no copy, three common colors suffice for R. A vertex of U with
two successors in U has low global outdegree. The one-leaf tie is broken
by choosing the two contacts in the order allowed by asymmetry. -/
theorem sharedSource (o : Asym A) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (us : U ⊆ S) (rs : R ⊆ S) (dis : Disjoint U R)
    (hi : ∀ i ∈ U, q+(a+b+c)+2 ≤ (S.filter (flip A i)).card)
    (lo : ∀ i ∈ R, a+b+c ≤ (S.filter (flip A i)).card)
    (col : Paint A R 3) (away : ∀ i ∈ R, ∀ j ∈ U, ¬A i j)
    (no : ¬SourceRealized A S 0 q 0 a b c) :
    Paint A (U ∪ R) (2*q+3) := by
  apply shareColors o col (by omega) dis away
  intro y v
  by_cases many : 2 ≤ (U.filter (A y)).card
  · obtain ⟨x,m,z,j,d⟩ := doublePick many
    obtain ⟨u,e⟩ := mem_filter.mp m
    obtain ⟨t,g⟩ := mem_filter.mp j
    have bd : ¬q+2 ≤ (S.filter (A y)).card := fun h =>
      no (fullTriple o (us u) (us v) (us t) d.symm e g (hi _ u) (hi _ v) (hi _ t) h)
    have dj : Disjoint (U.filter (A y)) (R.filter (A y)) :=
      dis.mono (filter_subset _ _) (filter_subset _ _)
    have sub := union_subset (filter_subset_filter (A y) us) (filter_subset_filter (A y) rs)
    have sum := card_le_card sub
    rw [card_union_of_disjoint dj] at sum
    omega
  by_cases extra : q = 1
  case neg => omega
  subst q
  by_cases empty : (U.filter (A y)).card = 0
  · omega
  obtain ⟨x,m⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
  obtain ⟨u,e⟩ := mem_filter.mp m
  by_contra! bad
  obtain ⟨z,j,w,l,d⟩ := doublePick (show 2 ≤ (R.filter (A y)).card by omega)
  obtain ⟨t,g⟩ := mem_filter.mp j
  obtain ⟨i,f⟩ := mem_filter.mp l
  have xz : x ≠ z := by rintro rfl; exact disjoint_left.mp dis u t
  have xw : x ≠ w := by rintro rfl; exact disjoint_left.mp dis u i
  by_cases z1 : A w z
  · exact no (unitContact o ha hb (us u) (us v) (rs i) xw e f (hi _ u) (hi _ v)
      (lo _ i) (rs t) g xz.symm d.symm (o _ _ z1))
  exact no (unitContact o ha hb (us u) (us v) (rs t) xz e g (hi _ u) (hi _ v)
    (lo _ t) (rs i) f xw.symm d z1)

/-- Separate the vertices of low indegree. Among the remaining vertices
whose outdegree is large, only those pointing to U need an exclusive color. -/
theorem extraSpine (o : Asym A) (q a b c : ℕ)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (high : ¬Paint A S (2*(0+q+0+(a+b+c))+3)) :
    SourceRealized A S 0 q 0 a b c := by
  obtain ⟨D,s,h,deg⟩ := colorCore o high
  let K := D.filter fun i => a+b+c ≤ (S.filter (flip A i)).card
  let U := K.filter fun i => q+(a+b+c)+2 ≤ (S.filter (flip A i)).card
  let W := K \ U
  have kd : K ⊆ D := filter_subset _ _
  have uk : U ⊆ K := filter_subset _ _
  have wk : W ⊆ K := sdiff_subset
  have ks : K ⊆ S := kd.trans s
  have lo (i) (v : i ∈ K) : a+b+c ≤ (S.filter (flip A i)).card := (mem_filter.mp v).2
  have hi (i) (v : i ∈ U) : q+(a+b+c)+2 ≤ (S.filter (flip A i)).card := (mem_filter.mp v).2
  have rev : Asym (flip A) := fun i j => o j i
  have low : Paint (flip A) (D \ K) (2*(a+b+c-1)+1) := by
    apply boundedOutPaint rev
    intro i v
    obtain ⟨j,t⟩ := mem_sdiff.mp v
    have l : ¬a+b+c ≤ (S.filter (flip A i)).card := fun e => t (mem_filter.mpr ⟨j,e⟩)
    exact (card_le_card (filter_subset_filter (flip A i) (sdiff_subset.trans s))).trans
      (by omega)
  by_contra no
  have scarce (y) (v : y ∈ W) : (K.filter (A y)).card ≤ 1 := by
    by_contra! many
    obtain ⟨x,l,z,j,d⟩ := doublePick (show 2 ≤ (K.filter (A y)).card from many)
    obtain ⟨u,e⟩ := mem_filter.mp l
    obtain ⟨t,g⟩ := mem_filter.mp j
    have highOut : q+(a+b+c)+2 ≤ (S.filter (A y)).card := by
      have m := deg _ (kd (wk v))
      have l := card_le_card (filter_subset_filter (flip A y) s)
      have r := card_le_card (filter_subset_filter (A y) s)
      have fail : ¬q+(a+b+c)+2 ≤ (S.filter (flip A y)).card :=
        fun d => (mem_sdiff.mp v).2 (mem_filter.mpr ⟨wk v,d⟩)
      unfold bothDeg at m
      omega
    exact no (highCenterOut o ha hb hc (ks u) (ks (wk v)) (ks t) d.symm e g
      (lo _ u) (lo _ (wk v)) (lo _ t) highOut)
  let B := W.filter fun i => ∃ j ∈ U, A i j
  let R := W \ B
  have bw : B ⊆ W := filter_subset _ _
  have rw' : R ⊆ W := sdiff_subset
  have single : Paint A B 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro i v j t e
    obtain ⟨x,u,g⟩ := (mem_filter.mp v).2
    have eq := card_le_one.mp (scarce i (bw v)) j (mem_filter.mpr ⟨wk (bw t),e⟩)
      x (mem_filter.mpr ⟨uk u,g⟩)
    exact ((mem_sdiff.mp (bw t)).2 (eq.symm ▸ u)).elim
  have col : Paint A R 3 := boundedOutPaint (m := 1) o fun i v =>
    (card_le_card (filter_subset_filter (A i) (rw'.trans wk))).trans (scarce i (rw' v))
  have dis : Disjoint U R :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp (rw' j)).2 i
  have away (i) (v : i ∈ R) (j) (t : j ∈ U) (e : A i j) : False :=
    (mem_sdiff.mp v).2 (mem_filter.mpr ⟨rw' v,j,t,e⟩)
  have common := sharedSource o hq ha hb (uk.trans ks) (rw'.trans (wk.trans ks))
    dis hi (fun i m => lo i (wk (rw' m))) col away no
  have sub : K \ B ⊆ U ∪ R := by
    intro i v
    by_cases t : i ∈ U
    · exact mem_union_left _ t
    obtain ⟨m,w⟩ := mem_sdiff.mp v
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,t⟩,w⟩)
  have top := splitColors single (common.mono sub le_rfl)
  exact h ((splitColors top low.rev).mono Subset.rfl (by omega))

end ChainStar
