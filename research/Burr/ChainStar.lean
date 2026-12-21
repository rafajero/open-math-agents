import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# A directed three-vertex spine with arbitrarily many incoming leaves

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
