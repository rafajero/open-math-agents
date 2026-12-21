import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Directed spines with up to four internal vertices and fork families

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Includes ChainStar.directedFour for arbitrary leaf multiplicities. Partial result for Burr's oriented-tree problem.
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
Includes ChainStar.directedFour for arbitrary leaf multiplicities. Partial result for Burr's oriented-tree problem. The proof uses the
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

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B C F G H X Y Z W : Finset V}
 {x y z w : V} {p q r s a b c d m n : ℕ}

/-- The four vertices are in path order. The first four requests are
outgoing and the remaining four incoming. -/
def QuadRealized (A : V → V → Prop) (S : Finset V) (p q r s a b c d : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S, A x y ∧ A y z ∧ A z w ∧ x ≠ w ∧
    ∃ P Q R T I J K L : Finset V,
      P ⊆ S.filter (A x) \ {x,y,z,w} ∧ Q ⊆ S.filter (A y) \ {x,y,z,w} ∧
      R ⊆ S.filter (A z) \ {x,y,z,w} ∧ T ⊆ S.filter (A w) \ {x,y,z,w} ∧
      I ⊆ S.filter (flip A x) \ {x,y,z,w} ∧ J ⊆ S.filter (flip A y) \ {x,y,z,w} ∧
      K ⊆ S.filter (flip A z) \ {x,y,z,w} ∧ L ⊆ S.filter (flip A w) \ {x,y,z,w} ∧
      P.card = p ∧ Q.card = q ∧ R.card = r ∧ T.card = s ∧
      I.card = a ∧ J.card = b ∧ K.card = c ∧ L.card = d ∧
      (P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K ∪ L).card = p+q+r+s+(a+b+c+d)

def QuadBlocks (X Y Z W : Finset V) (p q r s : ℕ) : Prop :=
  ∃ P Q R T : Finset V, P ⊆ X ∧ Q ⊆ Y ∧ R ⊆ Z ∧ T ⊆ W ∧
    P.card = p ∧ Q.card = q ∧ R.card = r ∧ T.card = s ∧
    (P ∪ Q ∪ R ∪ T).card = p+q+r+s

def OutQuad (A : V → V → Prop) (U : Finset V) (p q r s : ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U, A x y ∧ A y z ∧ A z w ∧ x ≠ w ∧
    QuadBlocks (U.filter (A x) \ {x,y,z,w}) (U.filter (A y) \ {x,y,z,w})
      (U.filter (A z) \ {x,y,z,w}) (U.filter (A w) \ {x,y,z,w}) p q r s

theorem QuadBlocks.choose (hx : p ≤ X.card) (hy : p+q ≤ Y.card)
    (hz : p+q+r ≤ Z.card) (hw : p+q+r+s ≤ W.card) : QuadBlocks X Y Z W p q r s := by
  obtain ⟨P,i,l⟩ := exists_subset_card_eq hx
  obtain ⟨Q,j,k,e⟩ := selectBlock Y P q (by omega)
  obtain ⟨R,f,g,t⟩ := selectBlock Z (P ∪ Q) r (by omega)
  obtain ⟨T,u,v,h⟩ := selectBlock W (P ∪ Q ∪ R) s (by omega)
  exact ⟨P,Q,R,T,i,j,f,u,l,k,g,v,by omega⟩

theorem quadRoom {D T : Finset V}
    (d : n + T.card ≤ (U.filter (A x)).card)
    (cut : ∀ u ∈ D, A x u → u ∈ T) : n ≤ (U.filter (A x) \ D).card := by
  have h : U.filter (A x) ∩ D ⊆ T := by
    intro u m
    obtain ⟨a,b⟩ := mem_inter.mp m
    exact cut _ b (mem_filter.mp a).2
  have := card_le_card h
  have := card_sdiff_add_card_inter (U.filter (A x)) D
  omega

theorem highQuad (o : Asym A) (sum : p+q+r+s = m) (hs : 0 < s)
    (u : x ∈ U) (v : y ∈ U) (t : z ∈ U) (l : w ∈ U)
    (xy : A x y) (yz : A y z) (zw : A z w) (ne : x ≠ w)
    (dx : p = 0 ∨ p+3 ≤ (U.filter (A x)).card)
    (dy : m+1 ≤ (U.filter (A y)).card)
    (dz : m+1 ≤ (U.filter (A z)).card ∨ m ≤ (U.filter (A z)).card ∧ ¬A z x)
    (dw : m ≤ (U.filter (A w) \ {x,y,z,w}).card) : OutQuad A U p q r s := by
  refine ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,QuadBlocks.choose ?_ ?_ ?_ (sum.le.trans dw)⟩
  · rcases dx with rfl|dx
    · exact Nat.zero_le _
    apply quadRoom (T := {y,z,w})
    · have := card_insert_le y {z,w}
      have := card_insert_le z {w}
      rw [card_singleton] at this
      omega
    intro j a g
    exact (mem_insert.mp a).resolve_left (o.ne g).symm
  · apply quadRoom (T := {z,w})
    · have := card_insert_le z {w}
      rw [card_singleton] at this
      omega
    intro j a g
    rcases mem_insert.mp a with rfl | h
    · exact (o _ _ xy g).elim
    exact (mem_insert.mp h).resolve_left (o.ne g).symm
  rcases dz with k | ⟨k,b⟩
  · apply quadRoom (T := {x,w})
    · have := card_insert_le x {w}
      rw [card_singleton] at this
      omega
    intro j a g
    simp only [mem_insert,mem_singleton] at a ⊢
    rcases a with h|rfl|rfl|h
    · exact .inl h
    · exact (o _ _ yz g).elim
    · exact (o.ne g rfl).elim
    exact .inr h
  apply quadRoom (T := {w})
  · rw [card_singleton]; omega
  intro j a g
  simp only [mem_insert,mem_singleton] at a ⊢
  rcases a with rfl|rfl|rfl|h
  · exact (b g).elim
  · exact (o _ _ yz g).elim
  · exact (o.ne g rfl).elim
  exact h

theorem lastQuadRoom (o : Asym A) (zw : A z w)
    (dw : m+1 ≤ (U.filter (A w)).card) (miss : ¬A w x ∨ ¬A w y) :
    m ≤ (U.filter (A w) \ {x,y,z,w}).card := by
  rcases miss with h|h
  · apply quadRoom (T := {y}) (by rwa [card_singleton])
    intro j a g
    simp only [mem_insert,mem_singleton] at a ⊢
    rcases a with rfl|e|rfl|rfl
    · exact (h g).elim
    · exact e
    · exact (o _ _ zw g).elim
    exact (o.ne g rfl).elim
  apply quadRoom (T := {x}) (by rwa [card_singleton])
  intro j a g
  simp only [mem_insert,mem_singleton] at a ⊢
  rcases a with e|rfl|rfl|rfl
  · exact e
  · exact (h g).elim
  · exact (o _ _ zw g).elim
  exact (o.ne g rfl).elim

theorem quadTurn (o : Asym A) (sum : p+q+r+s = m) (hs : 0 < s)
    (sub : B ⊆ U) (big : ∀ x ∈ B, m+1 ≤ (U.filter (A x)).card)
    (start : ∀ x ∈ B, p = 0 ∨ p+3 ≤ (U.filter (A x)).card)
    (u : x ∈ B) (v : y ∈ B) (t : z ∈ B) (l : w ∈ B)
    (xy : A x y) (yz : A y z) (zw : A z w) (ne : x ≠ w) : OutQuad A U p q r s := by
  by_cases back : A w x ∧ A w y
  · exact highQuad o sum hs (sub t) (sub l) (sub u) (sub v) zw back.1 xy
        (o.ne yz).symm (start _ t) (big _ l) (.inl (big _ u))
        (lastQuadRoom o xy (big _ v) (.inr (o _ _ back.2)))
  exact highQuad o sum hs (sub u) (sub v) (sub t) (sub l) xy yz zw ne
    (start _ u) (big _ v) (.inl (big _ t))
    (lastQuadRoom o zw (big _ l) (not_and_or.mp back))


/-- A three-coloring in which each higher color carries a certificate
of an incoming walk. Remove sinks. In the sinkless case each walk of
length three closes, forcing each vertex to have a unique successor. -/
theorem quadClasses (o : Asym A)
    (close : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, A x y → A y z → A z w → x = w) :
    ∃ f : V → ℕ, (∀ x ∈ B, f x < 3) ∧
      (∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y) ∧
      (∀ y ∈ B, 1 ≤ f y → ∃ x ∈ B, A x y) ∧
      (∀ z ∈ B, 2 ≤ f z → ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z) := by
  induction B using Finset.strongInduction with
  | H B ih =>
  by_cases live : ∀ x ∈ B, ∃ y ∈ B, A x y
  · have back (x) (u : x ∈ B) : ∃ y ∈ B, ∃ z ∈ B, A y z ∧ A z x := by
      obtain ⟨y,v,e⟩ := live x u
      obtain ⟨z,t,g⟩ := live y v
      obtain ⟨w,l,i⟩ := live z t
      obtain rfl := close x u y v z t w l e g i
      exact ⟨y,v,z,t,g,i⟩
    have small (x) (u : x ∈ B) : (B.filter (A x)).card ≤ 1 := by
      obtain ⟨y,v,z,t,g,i⟩ := back x u
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ma,ea⟩ := mem_filter.mp ha
      obtain ⟨mb,eb⟩ := mem_filter.mp hb
      exact (close y v z t x u a ma g i ea).symm.trans (close y v z t x u b mb g i eb)
    obtain ⟨f,b,h⟩ := boundedOutPaint o small
    refine ⟨f,b,h,?_,fun x u _ => back x u⟩
    intro x u _
    obtain ⟨y,_,z,t,_,e⟩ := back x u
    exact ⟨z,t,e⟩
  push Not at live
  obtain ⟨w,t,sink⟩ := live
  let D := B.erase w
  have sub : D ⊆ B := erase_subset _ _
  obtain ⟨f,b,h,i,j⟩ := ih D (erase_ssubset t)
    (fun x u y v z r a l => close x (sub u) y (sub v) z (sub r) a (sub l))
  let k : ℕ := if ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y w then 2
    else if ∃ y ∈ B, A y w then 1 else 0
  have lim : k < 3 := by unfold k; split_ifs <;> omega
  have avoid (y) (v : y ∈ D) (e : A y w) : f y ≠ k := by
    intro eq
    by_cases high : 2 ≤ f y
    · obtain ⟨a,u,z,l,az,zy⟩ := j y v high
      have aw := close a (sub u) z (sub l) y (sub v) w t az zy e
      exact sink z (sub l) (aw ▸ az)
    unfold k at eq
    split at eq
    · omega
    next no =>
      rw [if_pos ⟨y,sub v,e⟩] at eq
      obtain ⟨a,u,g⟩ := i y v (by omega)
      exact no ⟨a,sub u,y,sub v,g,e⟩
  refine ⟨Function.update f w k,?_,?_,?_,?_⟩
  · intro y v
    by_cases d : y = w
    · subst y; rwa [Function.update_self]
    rw [Function.update_of_ne d]
    exact b y (mem_erase.mpr ⟨d,v⟩)
  · intro x u y v e
    have d : x ≠ w := fun a => sink y v (a ▸ e)
    have l : x ∈ D := mem_erase.mpr ⟨d,u⟩
    rw [Function.update_of_ne d]
    by_cases a : y = w
    · subst y; rw [Function.update_self]; exact avoid _ l e
    rw [Function.update_of_ne a]
    exact h _ l _ (mem_erase.mpr ⟨a,v⟩) e
  · intro y v e
    by_cases a : y = w
    · subst y
      rw [Function.update_self] at e
      unfold k at e
      split at e
      next g =>
        obtain ⟨_,_,z,l,_,r⟩ := g
        exact ⟨z,l,r⟩
      split at e
      · assumption
      omega
    rw [Function.update_of_ne a] at e
    obtain ⟨z,l,r⟩ := i y (mem_erase.mpr ⟨a,v⟩) e
    exact ⟨z,sub l,r⟩
  intro y v e
  by_cases a : y = w
  · subst y
    rw [Function.update_self] at e
    unfold k at e
    split_ifs at e <;> first | assumption | omega
  rw [Function.update_of_ne a] at e
  obtain ⟨x,u,z,l,r,g⟩ := j y (mem_erase.mpr ⟨a,v⟩) e
  exact ⟨x,sub u,z,sub l,r,g⟩


/-- If every vertex of a set of maximum out-degree m with all m exits
internal avoids contact with the third color, failure of 2m+2 colors
forces a closed m-regular set fed by the second color. -/
theorem quadContact (o : Asym A) (pos : 0 < m) (sub : B ⊆ U)
    {f : V → ℕ} (lim : ∀ x ∈ B, f x < 3)
    (good : ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y)
    (low : ∀ x ∈ U \ B, (U.filter (A x)).card ≤ m)
    (safe : ∀ w ∈ U \ B, m ≤ ((U \ B).filter (A w)).card →
      ∀ z ∈ B, 2 ≤ f z → ¬ A z w)
    (bad : ¬Paint A U (2*m+2)) :
    ∃ K ⊆ U \ B, K.Nonempty ∧ ∀ z ∈ K,
      (K.filter (A z)).card = m ∧ ∃ y ∈ B, 1 ≤ f y ∧ A y z := by
  let C := U \ B
  let touch (x : V) (k : ℕ) := ∃ y ∈ B, k ≤ f y ∧ (A x y ∨ A y x)
  let L (x : V) := if touch x 2 then 2*m-1 else if touch x 1 then 2*m else 2*m+1
  have no : ¬RestrictedColor A C L := by
    rintro ⟨g,b,h⟩
    have diff (x) (u : x ∈ C) (y) (v : y ∈ B) (e : A x y ∨ A y x) :
        g x ≠ 2*m+1-f y := by
      have := lim _ v
      have t := b _ u
      unfold L at t
      by_cases d : 2 ≤ f y
      · rw [if_pos (show touch x 2 from ⟨y,v,d,e⟩)] at t; omega
      by_cases i : 1 ≤ f y
      · rw [if_pos (show touch x 1 from ⟨y,v,i,e⟩)] at t
        split at t <;> omega
      split_ifs at t <;> omega
    apply bad
    refine ⟨fun x => if x ∈ B then 2*m+1-f x else g x,?_,?_⟩
    · intro x u
      dsimp only
      split
      · omega
      next a =>
        have := b x (mem_sdiff.mpr ⟨u,a⟩)
        unfold L at this
        split_ifs at this <;> omega
    intro x u y v e
    dsimp only
    split_ifs with a d d
    · have := good x a y d e
      have := lim x a
      have := lim y d
      omega
    · exact (diff y (mem_sdiff.mpr ⟨v,d⟩) x a (.inr e)).symm
    · exact diff x (mem_sdiff.mpr ⟨u,a⟩) y d (.inl e)
    exact h _ (mem_sdiff.mpr ⟨u,a⟩) _ (mem_sdiff.mpr ⟨v,d⟩) e
  obtain ⟨K,s,hard,deg⟩ := restrictedCore o no
  have ku : K ⊆ U := s.trans sdiff_subset
  have cap (x) (u : x ∈ K) : (K.filter (A x)).card ≤ m :=
    (card_le_card (filter_subset_filter _ ku)).trans (low _ (s u))
  have away (x) (u : x ∈ K) (full : m ≤ (K.filter (A x)).card)
      (z) (v : z ∈ B) : ¬A x z := by
    intro e
    have same := eq_of_subset_of_card_le (filter_subset_filter (A x) ku)
      ((low _ (s u)).trans full)
    have t : z ∈ U.filter (A x) := mem_filter.mpr ⟨sub v,e⟩
    rw [← same] at t
    exact (mem_sdiff.mp (s (mem_filter.mp t).1)).2 v
  have weak (x) (u : x ∈ K) (h : touch x 2) : (K.filter (A x)).card < m := by
    by_contra! full
    obtain ⟨z,v,r,e|e⟩ := h
    · exact away x u full z v e
    exact safe _ (s u) (full.trans (card_le_card (filter_subset_filter _ s))) z v r e
  have le (x) (u : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x := by
    apply le_trans _ (deg x u)
    have := cap x u
    unfold L
    split
    next a => have := weak x u a; omega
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
  next a => have := weak x u a; omega
  split at h
  next a =>
    have full : (K.filter (A x)).card = m := by omega
    obtain ⟨y,v,i,e⟩ := a
    exact ⟨full,y,v,i,e.resolve_left (away x u full.symm.le y v)⟩
  omega

theorem outerRoom {K : Finset V} (o : Asym A) (g : K ⊆ U) (u : x ∉ K) (v : y ∉ K)
    (t : z ∉ K ∨ A z w) (full : m ≤ (K.filter (A w)).card) :
    m ≤ (U.filter (A w) \ {x,y,z,w}).card := by
  apply full.trans
  apply card_le_card
  intro a h
  obtain ⟨l,e⟩ := mem_filter.mp h
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨g l,e⟩,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl|rfl)
  · exact u l
  · exact v l
  · exact t.elim (fun b => b l) (fun b => o _ _ e b)
  exact o.ne e rfl


theorem quadWidePaint (o : Asym A) (sum : p+q+r+s = m) (hs : 0 < s)
    (hp : p = 0 ∨ p+2 ≤ m) (miss : ¬OutQuad A U p q r s) :
    Paint A U (2*m+2) := by
  let B := U.filter fun x => m+1 ≤ (U.filter (A x)).card
  have sub : B ⊆ U := filter_subset _ _
  have big (x) (u : x ∈ B) : m+1 ≤ (U.filter (A x)).card := (mem_filter.mp u).2
  have start (x) (u : x ∈ B) : p = 0 ∨ p+3 ≤ (U.filter (A x)).card := by
    have := big _ u
    omega
  have low (x) (u : x ∈ U \ B) : (U.filter (A x)).card ≤ m := by
    obtain ⟨a,b⟩ := mem_sdiff.mp u
    by_contra! e
    exact b (mem_filter.mpr ⟨a,e⟩)
  have close (x) (u : x ∈ B) (y) (v : y ∈ B) (z) (t : z ∈ B) (w) (l : w ∈ B)
      (xy : A x y) (yz : A y z) (zw : A z w) : x = w := by
    by_contra ne
    exact miss (quadTurn o sum hs sub big start u v t l xy yz zw ne)
  obtain ⟨f,lim,good,one,two⟩ := quadClasses o close
  have safe (w) (l : w ∈ U \ B) (full : m ≤ ((U \ B).filter (A w)).card)
      (z) (t : z ∈ B) (h : 2 ≤ f z) (zw : A z w) : False := by
    obtain ⟨x,u,y,v,xy,yz⟩ := two z t h
    have ne : x ≠ w := fun e => (mem_sdiff.mp l).2 (e ▸ u)
    exact miss (highQuad o sum hs (sub u) (sub v) (sub t) (mem_sdiff.mp l).1
      xy yz zw ne (start _ u) (big _ v) (.inl (big _ t))
      (outerRoom o sdiff_subset (fun h => (mem_sdiff.mp h).2 u)
        (fun h => (mem_sdiff.mp h).2 v) (.inr zw) full))
  by_contra bad
  obtain ⟨K,ku,⟨z,t⟩,reg⟩ := quadContact o (by omega) sub lim good low safe bad
  obtain ⟨size,y,v,l,yz⟩ := reg z t
  obtain ⟨x,u,xy⟩ := one y v l
  obtain ⟨w,r⟩ := card_pos.mp (show 0 < (K.filter (A z)).card by omega)
  obtain ⟨a,zw⟩ := mem_filter.mp r
  have subK : K ⊆ U := ku.trans sdiff_subset
  have away {x} (u : x ∈ B) : x ∉ K := fun b => (mem_sdiff.mp (ku b)).2 u
  have same := eq_of_subset_of_card_le (filter_subset_filter (A z) subK)
    ((low _ (ku t)).trans size.ge)
  have zx : ¬A z x := by
    intro e
    have j : x ∈ U.filter (A z) := mem_filter.mpr ⟨sub u,e⟩
    rw [← same] at j
    exact away u (mem_filter.mp j).1
  exact miss (highQuad o sum hs (sub u) (sub v) (subK t) (subK a) xy yz zw
    (fun e => away u (e.symm ▸ a)) (start _ u) (big _ v)
    (.inr ⟨size.ge.trans (card_le_card (filter_subset_filter _ subK)),zx⟩)
    (outerRoom o subK (away u) (away v) (.inr zw) (reg w a).1.ge))


/-- Three independent sets cost only one color for the vertices with
m remaining exits, provided they only see the first of the three sets. -/
theorem quadShare (o : Asym A) (pos : 0 < m)
    (FI : ∀ x ∈ F, ∀ y ∈ F, ¬A x y) (GI : ∀ x ∈ G, ∀ y ∈ G, ¬A x y)
    (HI : ∀ x ∈ H, ∀ y ∈ H, ¬A x y)
    (cap : ∀ x ∈ U \ (F ∪ G ∪ H), m ≤ ((U \ (F ∪ G ∪ H)).filter (A x)).card →
      (U.filter (A x)).card ≤ m ∧ ∀ y ∈ G ∪ H, ¬A y x) :
    Paint A U (2*m+2) := by
  let D := F ∪ G ∪ H
  let C := U \ D
  let L (x : V) := if m ≤ (C.filter (A x)).card then 2*m+1 else 2*m-1
  have col : RestrictedColor A C L := by
    by_contra no
    obtain ⟨K,s,hard,deg⟩ := restrictedCore o no
    have live : K.Nonempty := by
      by_contra! empty
      subst K
      exact hard ⟨fun _ => 0,by simp,by simp⟩
    have strict (x) (u : x ∈ K) : 2*(K.filter (A x)).card < bothDeg A K x := by
      apply lt_of_lt_of_le _ (deg x u)
      have a := card_le_card (filter_subset_filter (A x) s)
      unfold L
      split
      next h =>
        have t := (cap _ (s u) h).1
        have := card_le_card (filter_subset_filter (A x) (show C ⊆ U from sdiff_subset))
        omega
      omega
    have h := sum_lt_sum_of_nonempty live strict
    rw [← mul_sum,bothMass] at h
    exact (lt_irrefl _ h)
  obtain ⟨f,lim,good⟩ := col
  have base (x) (u : x ∈ C) : f x < 2*m+1 := by
    have := lim x u
    unfold L at this
    split at this <;> omega
  have away (x) (u : x ∈ C) (y) (v : y ∈ U) (i : y ∈ G ∪ H)
      (e : A x y ∨ A y x) : f x < 2*m-1 := by
    have h := lim x u
    unfold L at h
    split at h
    next a =>
      obtain ⟨l,k⟩ := cap x u a
      have sub : C ⊆ U := sdiff_subset
      have same := eq_of_subset_of_card_le (filter_subset_filter (A x) sub) (l.trans a)
      have t : y ∈ U.filter (A x) := mem_filter.mpr ⟨v,e.resolve_right (k y i)⟩
      rw [← same] at t
      exact ((mem_sdiff.mp (mem_filter.mp t).1).2 (by
        rcases mem_union.mp i with g|g
        · exact mem_union_left _ (mem_union_right _ g)
        exact mem_union_right _ g)).elim
    exact h
  have rest (x) (u : x ∈ U) (a : x ∉ F) (b : x ∉ G) (c : x ∉ H) : x ∈ C := by
    exact mem_sdiff.mpr ⟨u,by simp [D,a,b,c]⟩
  refine ⟨fun x => if x ∈ F then 2*m+1 else if x ∈ G then 2*m else
      if x ∈ H then 2*m-1 else f x,?_,?_⟩
  · intro x u
    dsimp only
    split_ifs with a b c <;> try omega
    exact (base _ (rest _ u a b c)).trans (by omega)
  intro x u y v e
  dsimp only
  split_ifs with a d g h b d g h c d g h d g h <;> try omega
  · exact (FI _ a _ d e).elim
  · exact (base _ (rest _ v d g h)).ne.symm
  · exact (GI _ b _ g e).elim
  · have := away _ (rest _ v d g h) _ u (mem_union_left _ b) (.inr e)
    omega
  · exact (HI _ c _ h e).elim
  · exact (away _ (rest _ v d g h) _ u (mem_union_right _ c) (.inr e)).ne.symm
  · exact (base _ (rest _ u a b c)).ne
  · have := away _ (rest _ u a b c) _ v (mem_union_left _ g) (.inl e)
    omega
  · exact (away _ (rest _ u a b c) _ v (mem_union_right _ h) (.inl e)).ne
  exact good _ (rest _ u a b c) _ (rest _ v d g h) e


theorem QuadRealized.rev (h : QuadRealized A S p q r s a b c d) :
    QuadRealized (flip A) S d c b a s r q p := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,I,J,K,L,
    i,j,k,hT,f,g,h,hL,hp,hq,hr,hs,ha,hb,hc,hd,size⟩ := h
  refine ⟨w,l,z,t,y,v,x,u,zw,yz,xy,ne.symm,L,K,J,I,T,R,Q,P,?_⟩
  rw [show ({w,z,y,x} : Finset V) = {x,y,z,w} by ext; simp; tauto]
  refine ⟨hL,h,g,f,hT,k,j,i,hd,hc,hb,ha,hs,hr,hq,hp,?_⟩
  rw [show L ∪ K ∪ J ∪ I ∪ T ∪ R ∪ Q ∪ P = P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K ∪ L by
    ac_rfl, size]
  omega

theorem OutQuad.complete (o : Asym A) (sub : U ⊆ S) (h : OutQuad A U p q r s)
    (deg : ∀ i ∈ U, p+q+r+s+(a+b+c+d)+3 ≤ (S.filter (flip A i)).card) :
    QuadRealized A S p q r s a b c d := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,size⟩ := h
  let D : Finset V := {x,y,z,w}
  have inc (a) : U.filter (A a) \ D ⊆ S.filter (A a) \ D := by
    intro b h
    obtain ⟨r,g⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨filter_subset_filter _ sub r,g⟩
  have room (b') (t' : b' ∈ U) (e : b' ∈ D) :
      p+q+r+s+(a+b+c+d) ≤ (S.filter (flip A b') \ D).card := by
    apply quadRoom (T := D.erase b')
    · have := deg b' t'
      rw [card_erase_of_mem e]
      have bound : D.card ≤ 4 := by
        unfold D
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    intro j l e
    exact mem_erase.mpr ⟨o.ne e,l⟩
  have dx := room x u (by simp [D])
  have dy := room y v (by simp [D])
  have dz := room z t (by simp [D])
  have dw := room w l (by simp [D])
  obtain ⟨I,hI,sI,dI⟩ := selectBlock (S.filter (flip A x) \ D) (P ∪ Q ∪ R ∪ T) a (by omega)
  obtain ⟨J,hJ,sJ,dJ⟩ := selectBlock (S.filter (flip A y) \ D) (P ∪ Q ∪ R ∪ T ∪ I) b (by omega)
  obtain ⟨K,hK,sK,dK⟩ := selectBlock (S.filter (flip A z) \ D) (P ∪ Q ∪ R ∪ T ∪ I ∪ J) c (by omega)
  obtain ⟨L,hL,sL,dL⟩ := selectBlock (S.filter (flip A w) \ D) (P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K) d
    (by omega)
  exact ⟨x,sub u,y,sub v,z,sub t,w,sub l,xy,yz,zw,ne,P,Q,R,T,I,J,K,L,
    i.trans (inc x),j.trans (inc y),k.trans (inc z),hT.trans (inc w),hI,hJ,hK,hL,
    hp,hq,hr,hs,sI,sJ,sK,sL,by omega⟩

theorem QuadRealized.out (h : QuadRealized A S p q r s a b c d) :
    OutQuad A S p q r s := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,I,J,K,L,
    i,j,k,hT,_,_,_,_,hp,hq,hr,hs,ha,hb,hc,hd,size⟩ := h
  refine ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,?_⟩
  have := card_union_le P Q
  have := card_union_le (P ∪ Q) R
  have := card_union_le (P ∪ Q ∪ R) T
  have := card_union_le (P ∪ Q ∪ R ∪ T) I
  have := card_union_le (P ∪ Q ∪ R ∪ T ∪ I) J
  have := card_union_le (P ∪ Q ∪ R ∪ T ∪ I ∪ J) K
  have := card_union_le (P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K) L
  omega

/-- A terminal vertex without requests may be taken from its predecessor's
outgoing block. This works even for an empty profile elsewhere. -/
theorem AllRealized.takeLast (h : AllRealized A S (r+1) q p c b a) :
    QuadRealized A S p q r 0 a b c 0 := by
  obtain ⟨z,t,y,v,x,u,xy,yz,R,Q,P,K,J,I,k,j,i,hK,hJ,hI,hr,hq,hp,hc,hb,ha,size⟩ := h
  obtain ⟨w,l⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨mt,away⟩ := mem_sdiff.mp (k l)
  obtain ⟨mw,zw⟩ := mem_filter.mp mt
  have ne : x ≠ w := by rintro rfl; exact away (by simp)
  let B := P ∪ Q ∪ I ∪ J ∪ K
  have du : R ∪ Q ∪ P ∪ K ∪ J ∪ I = B ∪ R := by unfold B; ac_rfl
  rw [du] at size
  have bd : B.card ≤ p+q+a+b+c := by
    unfold B
    have := card_union_le P Q
    have := card_union_le (P ∪ Q) I
    have := card_union_le (P ∪ Q ∪ I) J
    have := card_union_le (P ∪ Q ∪ I ∪ J) K
    omega
  have ds : Disjoint B R := card_union_eq_card_add_card.mp
    (by have := card_union_le B R; omega)
  have cut {E Y : Finset V} (sub : E ⊆ B) (h : E ⊆ Y \ {x,z,y}) : E ⊆ Y \ {x,y,z,w} := by
    intro j a
    obtain ⟨m,n⟩ := mem_sdiff.mp (h a)
    have f : j ≠ w := by rintro rfl; exact disjoint_left.mp ds (sub a) l
    exact mem_sdiff.mpr ⟨m,by simp at n ⊢; tauto⟩
  have cutR : R.erase w ⊆ S.filter (A z) \ {x,y,z,w} := by
    intro j a
    obtain ⟨f,g⟩ := mem_erase.mp a
    obtain ⟨m,n⟩ := mem_sdiff.mp (k g)
    exact mem_sdiff.mpr ⟨m,by simp at n ⊢; tauto⟩
  have red : (R.erase w).card = r := by rw [card_erase_of_mem l,hr]; omega
  refine ⟨x,u,y,v,z,t,w,mw,xy,yz,zw,ne,P,Q,R.erase w,∅,I,J,K,∅,
    cut ?_ i,cut ?_ j,cutR,empty_subset _,cut ?_ hI,cut ?_ hJ,cut ?_ hK,
    empty_subset _,hp,hq,red,rfl,ha,hb,hc,rfl,?_⟩
  all_goals try intro a g; simp [B,g]
  rw [union_empty,union_empty,show P ∪ Q ∪ R.erase w ∪ I ∪ J ∪ K = B ∪ R.erase w by
    unfold B; ac_rfl,card_union_of_disjoint (ds.mono_right (erase_subset _ _)),red]
  have := card_union_le B R
  omega

theorem quadEndPaint (o : Asym A) (miss : ¬OutQuad A U p q r 0) :
    Paint A U (2*(p+q+r)+3) := by
  have no : ¬OutChain A U (r+1) q p := by
    rintro ⟨z,t,y,v,x,u,xy,yz,R,Q,P,k,j,i,hr,hq,hp,size⟩
    have h : AllRealized A U (r+1) q p 0 0 0 :=
      ⟨z,t,y,v,x,u,xy,yz,R,Q,P,∅,∅,∅,k,j,i,empty_subset _,empty_subset _,empty_subset _,
        hr,hq,hp,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩
    exact miss h.takeLast.out
  exact (outPaint o (by omega) no).mono Subset.rfl (by omega)


theorem OutQuad.trimLast (h : OutQuad A U p q r (s+1)) : OutQuad A U p q r s := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,size⟩ := h
  obtain ⟨a,b⟩ := card_pos.mp (show 0 < T.card by omega)
  refine ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T.erase a,i,j,k,(erase_subset _ _).trans hT,
    hp,hq,hr,by rw [card_erase_of_mem b]; omega,?_⟩
  have := card_union_le P Q
  have := card_union_le (P ∪ Q) R
  have := card_union_le (P ∪ Q ∪ R) (T.erase a)
  have := card_insert_le a (P ∪ Q ∪ R ∪ T.erase a)
  rw [← union_insert,insert_erase b] at this
  have := card_erase_of_mem b
  omega

theorem quadAnyPaint (o : Asym A) (miss : ¬OutQuad A U p q r s) :
    Paint A U (2*(p+q+r+s)+4) := by
  by_cases h : s = 0
  · subst s
    exact (quadEndPaint o miss).mono Subset.rfl (by omega)
  have no : ¬OutQuad A U p q r (s+1) := fun t => miss t.trimLast
  exact (quadWidePaint o rfl (by omega) (.inr (by omega)) no).mono Subset.rfl (by omega)

theorem quadAlone (o : Asym A) (p q r s : ℕ)
    (high : ¬Paint A S (2*(p+q+r+s)+4)) : QuadRealized A S p q r s 0 0 0 0 := by
  have h : OutQuad A S p q r s := by
    by_contra miss
    exact high (quadAnyPaint o miss)
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,size⟩ := h
  exact ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,∅,∅,∅,∅,i,j,k,hT,
    empty_subset _,empty_subset _,empty_subset _,empty_subset _,hp,hq,hr,hs,
    rfl,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩

/-- Any two one-sided bounds whose sum fits the budget can be used in
the degree partition. Each side completes one fixed realization. -/
theorem quadLayer (o : Asym A)
    (first : ∀ U, ¬OutQuad A U p q r s → Paint A U m)
    (second : ∀ U, ¬OutQuad (flip A) U d c b a → Paint (flip A) U n)
    (budget : m+n ≤ 2*(p+q+r+s+(a+b+c+d))+5)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    QuadRealized A S p q r s a b c d := by
  obtain ⟨D,sub,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+q+r+s+(a+b+c+d)+2)
  have rev : Asym (flip A) := fun i j => o j i
  by_contra no
  have start : Paint A U m := by
    apply first
    intro copied
    apply no
    apply OutQuad.complete o ((filter_subset _ _).trans sub) copied
    intro x l
    obtain ⟨u,t⟩ := mem_filter.mp l
    have i := deg x u
    unfold bothDeg at i
    have := card_le_card (filter_subset_filter (flip A x) sub)
    omega
  have finish : Paint (flip A) (D \ U) n := by
    apply second
    intro copied
    apply no
    apply QuadRealized.rev (A := flip A)
    apply OutQuad.complete rev (sdiff_subset.trans sub) copied
    intro x l
    obtain ⟨u,t⟩ := mem_sdiff.mp l
    have i : ¬(D.filter (A x)).card ≤ p+q+r+s+(a+b+c+d)+2 :=
      fun e => t (mem_filter.mpr ⟨u,e⟩)
    have := card_le_card (filter_subset_filter (A x) sub)
    change d+c+b+a+(s+r+q+p)+3 ≤ (S.filter (A x)).card
    omega
  exact h ((splitColors start finish.rev).mono Subset.rfl budget)

def QuadStrong (p q r s : ℕ) : Prop := 0 < s ∧ (p = 0 ∨ p+2 ≤ p+q+r+s)

def QuadKnown (p q r s a b c d : ℕ) : Prop :=
  (QuadStrong p q r s ∧ (a = 0 ∨ QuadStrong d c b a)) ∨
  (QuadStrong d c b a ∧ s = 0) ∨
  p+q+r+s = 0 ∨ a+b+c+d = 0 ∨ p+a = 0 ∨ s+d = 0

theorem quadStrongPaint (o : Asym A) (h : QuadStrong p q r s)
    (miss : ¬OutQuad A U p q r s) : Paint A U (2*(p+q+r+s)+2) :=
  quadWidePaint o rfl h.1 h.2 miss

theorem quadSpine (o : Asym A) (p q r s a b c d : ℕ)
    (ok : QuadKnown p q r s a b c d)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    QuadRealized A S p q r s a b c d := by
  have rev : Asym (flip A) := fun i j => o j i
  rcases ok with ⟨h,u|u⟩|⟨h,u⟩|u|u|u|u
  · subst a
    exact quadLayer o (fun _ => quadStrongPaint o h) (fun _ => quadEndPaint rev)
      (by omega) high
  · exact quadLayer o (fun _ => quadStrongPaint o h) (fun _ => quadStrongPaint rev u)
      (by omega) high
  · subst s
    exact quadLayer o (fun _ => quadEndPaint o) (fun _ => quadStrongPaint rev h)
      (by omega) high
  · obtain ⟨l,rfl⟩ := Nat.add_eq_zero_iff.mp u
    obtain ⟨l₁,rfl⟩ := Nat.add_eq_zero_iff.mp l
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp l₁
    exact (quadAlone rev d c b a (S := S) (fun h => high (h.rev.mono Subset.rfl
      (by omega)))).rev
  · obtain ⟨l,rfl⟩ := Nat.add_eq_zero_iff.mp u
    obtain ⟨l₁,rfl⟩ := Nat.add_eq_zero_iff.mp l
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp l₁
    exact quadAlone o p q r s fun h => high (h.mono Subset.rfl (by omega))
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp u
    exact (uniformSpine rev (b+1) c d q r s (S := S)
      (fun h => high (h.rev.mono Subset.rfl (by omega)))).takeLast.rev
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp u
  exact (uniformSpine o (r+1) q p c b a (S := S)
    (fun h => high (h.mono Subset.rfl (by omega)))).takeLast

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B C K X Y Z : Finset V}
 {x y z w t u : V} {p q r s a b c d m n : ℕ}

/-- A distinguished point of X not available to either other request
can be used first, even if Y is short by one. -/
theorem Blocks.firstFree (hx : p ≤ X.card) (hy : p+q ≤ Y.card+1)
    (hz : p+q+r ≤ Z.card+1) (hp : 0 < p) (i : w ∈ X) (j : w ∉ Y) (k : w ∉ Z) :
    Blocks Z Y X r q p := by
  have u : Blocks Z Y (X.erase w) r q (p-1) := Blocks.greedy (by omega)
    (by omega) (by rw [card_erase_of_mem i]; omega)
  obtain ⟨R,Q,P,l,t,h,d,f,g,e⟩ := u
  have miss : w ∉ R ∪ Q ∪ P := by
    have a : w ∉ R := fun v => k (l v)
    have b : w ∉ Q := fun v => j (t v)
    have c : w ∉ P := fun v => (mem_erase.mp (h v)).1 rfl
    simp [a,b,c]
  have a : w ∉ P := fun v => (mem_erase.mp (h v)).1 rfl
  refine ⟨R,Q,insert w P,l,t,insert_subset i (h.trans (erase_subset _ _)),d,f,?_,?_⟩
  · rw [card_insert_of_notMem a]; omega
  rw [union_insert,card_insert_of_notMem miss]
  omega

theorem OutChain.addLast (h : OutChain A U (r+1) q p) : OutQuad A U p q r 0 := by
  obtain ⟨z,t,y,v,x,u,xy,yz,R,Q,P,k,j,i,hr,hq,hp,size⟩ := h
  have l : AllRealized A U (r+1) q p 0 0 0 :=
    ⟨z,t,y,v,x,u,xy,yz,R,Q,P,∅,∅,∅,k,j,i,empty_subset _,empty_subset _,empty_subset _,
      hr,hq,hp,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩
  exact l.takeLast.out

/-- A finite support with a forbidden mixed request and a chosen high set. -/
structure Mixed (A : V → V → Prop) (U B : Finset V) (p q r m : ℕ) : Prop where
  ori : Asym A
  hp : 0 < p
  mix : p < m
  sum : p+q+r = m
  miss : ¬OutChain A U (r+1) q p
  sub : B ⊆ U
  high : ∀ x ∈ B, m+1 ≤ (U.filter (A x)).card
  low : ∀ x ∈ U \ B, (U.filter (A x)).card ≤ m

theorem mixedSetup (o : Asym A) (hp : 0 < p) (mix : 0 < q+r)
    (miss : ¬OutQuad A U p q r 0) :
    ∃ B, Mixed A U B p q r (p+q+r) := by
  refine ⟨U.filter (fun x => p+q+r+1 ≤ (U.filter (A x)).card),
    o,hp,by omega,rfl,fun h => miss h.addLast,filter_subset _ _,
    fun _ h => (mem_filter.mp h).2,?_⟩
  intro x h
  obtain ⟨v,i⟩ := mem_sdiff.mp h
  by_contra! j
  exact i (mem_filter.mpr ⟨v,j⟩)

namespace Mixed
variable (h : Mixed A U B p q r m)
include h

theorem firstCapacity (hx : x ∈ B) :
    m-1 ≤ (U.filter (A x) \ {x,z,y}).card := by
  rw [insert_comm x z]
  have := h.high _ hx
  have := h.hp
  have := h.mix
  exact roomTwo h.ori _ (by omega)

theorem middleCapacity (hy : y ∈ B) (xy : A x y) :
    m ≤ (U.filter (A y) \ {x,z,y}).card := by
  rw [show ({x,z,y} : Finset V) = {z,y,x} by ext; simp; tauto]
  have := h.high _ hy
  exact threeRoom h.ori xy (by omega) (by omega)

theorem closes (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : A x y) (yz : A y z) : A z x := by
  by_contra back
  have a := h.firstCapacity (z := z) (y := y) hx
  have b := h.middleCapacity (z := z) hy xy
  have c : m+1 ≤ (U.filter (A z) \ {x,z,y}).card :=
    threeRoom h.ori yz (h.high z hz) (fun _ => back)
  have := h.sum
  have := h.mix
  exact h.miss ⟨z,h.sub hz,y,h.sub hy,x,h.sub hx,xy,yz,
    Blocks.greedy (by omega) (by omega) (by omega)⟩

theorem contains (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ U) (xy : A x y) (yz : A y z)
    (full : m ≤ (U.filter (A z) \ {x,z,y}).card) :
    U.filter (A x) \ {x,z,y} ⊆ U.filter (A z) \ {x,z,y} := by
  intro w i
  by_contra v
  have a := h.firstCapacity (z := z) (y := y) hx
  have b := h.middleCapacity (z := z) hy xy
  have := h.sum
  have := h.mix
  have l : Blocks (U.filter (A y) \ {x,z,y}) (U.filter (A z) \ {x,z,y})
      (U.filter (A x) \ {x,z,y}) q (r+1) p :=
    Blocks.reserve (by omega) (by omega) (by omega) h.hp i v
  exact h.miss ⟨z,hz,y,h.sub hy,x,h.sub hx,xy,yz,l.rotate.rotate.swapXZ⟩

theorem triangle (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : A x y) (yz : A y z) :
    (U.filter (A z) \ {x,z,y}).card = m ∧
    U.filter (A x) \ {x,z,y} = U.filter (A z) \ {x,z,y} := by
  have zx := h.closes hx hy hz xy yz
  have a : m ≤ (U.filter (A x) \ {x,z,y}).card := by
    rw [show ({x,z,y} : Finset V) = {y,x,z} by ext; simp; tauto]
    have := h.high _ hx
    exact threeRoom h.ori zx (by omega) (by omega)
  have b := h.middleCapacity (z := z) hy xy
  have c : m ≤ (U.filter (A z) \ {x,z,y}).card := by
    have := h.high _ hz
    exact threeRoom h.ori yz (by omega) (by omega)
  have d : (U.filter (A z) \ {x,z,y}).card ≤ m := by
    by_contra! big
    have := h.sum
    exact h.miss ⟨z,h.sub hz,y,h.sub hy,x,h.sub hx,xy,yz,
      Blocks.greedy (by omega) (by omega) (by omega)⟩
  exact ⟨le_antisymm d c,eq_of_subset_of_card_le (h.contains hx hy (h.sub hz) xy yz c)
    (d.trans a)⟩

theorem short (x) (hx : x ∈ B) (y) (hy : y ∈ B) (z) (hz : z ∈ B) (w) (hw : w ∈ B)
    (xy : A x y) (yz : A y z) (zw : A z w) : x = w := by
  by_contra ne
  have zx := h.closes hx hy hz xy yz
  have wy := h.closes hy hz hw yz zw
  have hit : w ∈ U.filter (A z) \ {z,y,x} :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.sub hw,zw⟩,by
      simp [Ne.symm ne,h.ori.ne wy,(h.ori.ne zw).symm]⟩
  rw [(h.triangle hz hx hy zx xy).2] at hit
  exact h.ori _ _ wy (mem_filter.mp (mem_sdiff.mp hit).1).2


theorem internal (ku : K ⊆ U \ B) (ht : t ∈ K) (full : m ≤ (K.filter (A t)).card) :
    U.filter (A t) ⊆ K := by
  have sub : K ⊆ U := ku.trans sdiff_subset
  have eq := eq_of_subset_of_card_le (filter_subset_filter (A t) sub)
    ((h.low _ (ku ht)).trans full)
  rw [← eq]
  exact filter_subset _ _

theorem lastCapacity (ku : K ⊆ U \ B) (hx : x ∈ B) (hz : z ∈ K)
    (yz : A y z) (full : m ≤ (K.filter (A z)).card) :
    m ≤ (U.filter (A z) \ {x,z,y}).card := by
  have off : x ∉ K := fun e => (mem_sdiff.mp (ku e)).2 hx
  have zx : ¬A z x := fun e => off (h.internal ku hz full (mem_filter.mpr ⟨h.sub hx,e⟩))
  exact threeRoom h.ori yz (full.trans (card_le_card (filter_subset_filter _
    (ku.trans sdiff_subset)))) (fun _ => zx)

theorem follow (ku : K ⊆ U \ B) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ K)
    (xy : A x y) (yz : A y z) (full : m ≤ (K.filter (A z)).card) :
    ∃ t ∈ K, A z t ∧ A x t := by
  have a := h.firstCapacity (z := z) (y := y) hx
  have := h.mix
  have := h.hp
  obtain ⟨t,i⟩ := card_pos.mp (show 0 < (U.filter (A x) \ {x,z,y}).card by omega)
  have j := h.contains hx hy (mem_sdiff.mp (ku hz)).1 xy yz
    (h.lastCapacity ku hx hz yz full) i
  exact ⟨t,h.internal ku hz full (mem_sdiff.mp j).1,(mem_filter.mp (mem_sdiff.mp j).1).2,
    (mem_filter.mp (mem_sdiff.mp i).1).2⟩

/-- A high successor y can be reserved as a leaf at x when walking instead
from x through t to u. All requests at t are selected inside K. -/
theorem escapes (ku : K ⊆ U \ B) (hx : x ∈ B) (hy : y ∈ B) (ht : t ∈ K) (hu : u ∈ K)
    (xy : A x y) (xt : A x t) (tu : A t u)
    (enough : p+q ≤ (K.filter (A t)).card) (full : m ≤ (K.filter (A u)).card) : False := by
  have sub : K ⊆ U := ku.trans sdiff_subset
  have off {i} (v : i ∈ B) : i ∉ K := fun e => (mem_sdiff.mp (ku e)).2 v
  let Y := K.filter (A t) \ {x,u,t}
  have cap : p+q ≤ Y.card+1 := by
    have := h.hp
    have f : p+q-1 ≤ Y.card := by
      unfold Y
      apply quadRoom (T := {u})
      · rw [card_singleton]; omega
      intro i l e
      simp only [mem_insert,mem_singleton] at l ⊢
      rcases l with rfl|g|rfl
      · exact (h.ori _ _ xt e).elim
      · exact g
      exact (h.ori.ne e rfl).elim
    omega
  have a := h.firstCapacity (z := u) (y := t) hx
  have c := h.lastCapacity ku hx hu tu full
  have yx : y ∈ U.filter (A x) \ {x,u,t} := by
    have yu : y ≠ u := fun e => off hy (e.symm ▸ hu)
    have yt : y ≠ t := fun e => off hy (e.symm ▸ ht)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.sub hy,xy⟩,by simp [yu,yt,(h.ori.ne xy).symm]⟩
  have yt : y ∉ Y := fun e => off hy (mem_filter.mp (mem_sdiff.mp e).1).1
  have yu : y ∉ U.filter (A u) \ {x,u,t} :=
    fun e => off hy (h.internal ku hu full (mem_sdiff.mp e).1)
  have := h.mix
  have := h.sum
  have copy : Blocks (U.filter (A u) \ {x,u,t}) Y (U.filter (A x) \ {x,u,t}) (r+1) q p :=
    Blocks.firstFree (by omega) cap (by omega) h.hp yx yt yu
  obtain ⟨R,Q,P,i,j,k,l,f,g,size⟩ := copy
  refine h.miss ⟨u,sub hu,t,sub ht,x,h.sub hx,xt,tu,R,Q,P,i,?_,k,l,f,g,size⟩
  intro v e
  obtain ⟨m,n⟩ := mem_sdiff.mp (j e)
  exact mem_sdiff.mpr ⟨filter_subset_filter _ sub m,n⟩

theorem noRegular (ku : K ⊆ U \ B) (live : K.Nonempty)
    (reg : ∀ z ∈ K, (K.filter (A z)).card = m ∧
      ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z) : False := by
  obtain ⟨z,v⟩ := live
  obtain ⟨full,x,hx,y,hy,xy,yz⟩ := reg z v
  obtain ⟨t,ht,_,xt⟩ := h.follow ku hx hy v xy yz full.ge
  have sz := (reg _ ht).1
  have := h.mix
  have := h.sum
  obtain ⟨u,g⟩ := card_pos.mp (show 0 < (K.filter (A t)).card by omega)
  obtain ⟨hu,tu⟩ := mem_filter.mp g
  exact h.escapes ku hx hy ht hu xy xt tu (by omega) (reg _ hu).1.ge

theorem noMiddleContact (hq : 0 < q) (z) (hz : z ∈ U \ B)
    (full : m ≤ ((U \ B).filter (A z)).card)
    (hx : x ∈ B) (hy : y ∈ B) (hv : w ∈ B)
    (xy : A x y) (yw : A y w) (wx : A w x) (yz : A y z) : False := by
  have a := h.firstCapacity (z := z) (y := y) hx
  have b := h.middleCapacity (z := z) hy xy
  have c := h.lastCapacity Subset.rfl hx hz yz full
  have wz : w ≠ z := fun e => (mem_sdiff.mp hz).2 (e ▸ hv)
  have wy : w ∈ U.filter (A y) \ {x,z,y} :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.sub hv,yw⟩,by
      simp [h.ori.ne wx,wz,(h.ori.ne yw).symm]⟩
  have nox : w ∉ U.filter (A x) \ {x,z,y} :=
    fun e => h.ori _ _ wx (mem_filter.mp (mem_sdiff.mp e).1).2
  have noz : w ∉ U.filter (A z) \ {x,z,y} :=
    fun e => (mem_sdiff.mp (h.internal Subset.rfl hz full (mem_sdiff.mp e).1)).2 hv
  have := h.sum
  have := h.mix
  have copy : Blocks (U.filter (A y) \ {x,z,y}) (U.filter (A x) \ {x,z,y})
      (U.filter (A z) \ {x,z,y}) q p (r+1) :=
    Blocks.extra (by omega) (by omega) (by omega) hq wy nox noz
  exact h.miss ⟨z,(mem_sdiff.mp hz).1,y,h.sub hy,x,h.sub hx,xy,yz,copy.rotate.rotate⟩

theorem middlePaint (hq : 0 < q) : Paint A U (2*m+2) := by
  obtain ⟨f,lim,good,one,two⟩ := quadClasses h.ori h.short
  by_contra bad
  have := h.mix
  have safe (z) (hz : z ∈ U \ B) (full : m ≤ ((U \ B).filter (A z)).card)
      (y) (hy : y ∈ B) (color : 2 ≤ f y) (yz : A y z) : False := by
    obtain ⟨w,hv,x,hx,wx,xy⟩ := two y hy color
    exact h.noMiddleContact hq z hz full hx hy hv xy (h.closes hv hx hy wx xy) wx yz
  obtain ⟨K,ku,live,reg⟩ := quadContact h.ori (by omega) h.sub lim good h.low safe bad
  apply h.noRegular ku live
  intro z hz
  obtain ⟨l,y,hy,e,yz⟩ := reg z hz
  obtain ⟨x,hx,xy⟩ := one y hy e
  exact ⟨l,x,hx,y,hy,xy,yz⟩

end Mixed


/-- Weight each arc by a function of its head. If every vertex sends at
most the weight that it receives, equality holds at each vertex. -/
theorem weightBalance (A : V → V → Prop) (K : Finset V) (W : V → ℕ)
    (le : ∀ x ∈ K, (∑ y ∈ K.filter (A x), W y) ≤ (K.filter (flip A x)).card * W x) :
    ∀ x ∈ K, (∑ y ∈ K.filter (A x), W y) = (K.filter (flip A x)).card * W x := by
  apply (sum_eq_sum_iff_of_le le).mp
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter]
  exact sum_const_nat (fun _ _ => rfl)

/-- In minimum degree 2m-1 and maximum outdegree m, assume that a full
vertex of minimum degree has no full successor. Then every nonfull vertex
sends exactly m-1 arcs, all to full vertices. -/
theorem fullBalance (A : V → V → Prop) (K : Finset V) (size : 2 ≤ m)
    (cap : ∀ x ∈ K, (K.filter (A x)).card ≤ m)
    (deg : ∀ x ∈ K, 2*m-1 ≤ bothDeg A K x)
    (avoid : ∀ x ∈ K, m ≤ (K.filter (A x)).card → bothDeg A K x < 2*m →
      ∀ y ∈ K, A x y → (K.filter (A y)).card < m) :
    ∀ x ∈ K, (K.filter (A x)).card < m →
      (K.filter (A x)).card = m-1 ∧ ∀ y ∈ K, A x y → m ≤ (K.filter (A y)).card := by
  let W (y : V) := if m ≤ (K.filter (A y)).card then m else m-1
  have bound (x) (y) (_ : y ∈ K.filter (A x)) : W y ≤ m := by
    unfold W
    split <;> omega
  have out (x) : (∑ y ∈ K.filter (A x), W y) ≤ (K.filter (A x)).card * m := by
    exact (sum_le_sum (bound x)).trans_eq (by rw [sum_const,smul_eq_mul])
  have wt (x) (hx : x ∈ K) :
      (∑ y ∈ K.filter (A x), W y) ≤ (K.filter (flip A x)).card * W x := by
    have a := cap x hx
    have b := deg x hx
    unfold bothDeg at b
    by_cases c : m ≤ (K.filter (A x)).card
    · rw [show W x = m from if_pos c]
      by_cases low : bothDeg A K x < 2*m
      · have t : (∑ y ∈ K.filter (A x), W y) = (K.filter (A x)).card * (m-1) := by
          apply sum_const_nat
          intro y v
          obtain ⟨hy,e⟩ := mem_filter.mp v
          exact if_neg (not_le.mpr (avoid x hx c low y hy e))
        rw [t,mul_comm]
        exact Nat.mul_le_mul (by omega) a
      unfold bothDeg at low
      exact (out x).trans (Nat.mul_le_mul_right _ (by omega))
    rw [show W x = m-1 from if_neg c,mul_comm (K.filter (flip A x)).card]
    exact (out x).trans (Nat.mul_le_mul (by omega) (by omega))
  intro x hx low
  have eq := weightBalance A K W wt x hx
  have b := deg x hx
  unfold bothDeg at b
  have ge : (m-1)*m ≤ ∑ y ∈ K.filter (A x), W y := by
    rw [eq,show W x = m-1 from if_neg (not_le.mpr low),mul_comm (K.filter (flip A x)).card]
    exact Nat.mul_le_mul_left _ (by omega)
  have g : m-1 ≤ (K.filter (A x)).card :=
    Nat.le_of_mul_le_mul_right (ge.trans (out x)) (by omega)
  refine ⟨by omega,?_⟩
  intro y hy e
  have t : W y = m := by
    apply (sum_eq_sum_iff_of_le (bound x)).mp _ y (mem_filter.mpr ⟨hy,e⟩)
    rw [sum_const,smul_eq_mul]
    exact (out x).antisymm ((Nat.mul_le_mul_right _ (by omega)).trans ge)
  unfold W at t
  split at t <;> omega


/-- The same lists as in quadContact, retaining vertices of internal
degree 2m-1 and recording the colors that can account for this deficit. -/
theorem mixedCore (o : Asym A) (pos : 0 < m) (sub : B ⊆ U)
    {f : V → ℕ} (lim : ∀ x ∈ B, f x < 3)
    (good : ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y)
    (low : ∀ x ∈ U \ B, (U.filter (A x)).card ≤ m)
    (bad : ¬Paint A U (2*m+2)) :
    ∃ K ⊆ U \ B, K.Nonempty ∧ ∀ x ∈ K, 2*m-1 ≤ bothDeg A K x ∧
      (m ≤ (K.filter (A x)).card → bothDeg A K x ≤ 2*m →
        ∃ y ∈ B, 1 ≤ f y ∧ A y x ∧ (bothDeg A K x < 2*m → 2 ≤ f y)) := by
  let C := U \ B
  let touch (x : V) (k : ℕ) := ∃ y ∈ B, k ≤ f y ∧ (A x y ∨ A y x)
  let L (x : V) := if touch x 2 then 2*m-1 else if touch x 1 then 2*m else 2*m+1
  have no : ¬RestrictedColor A C L := by
    rintro ⟨g,b,h⟩
    have diff (x) (u : x ∈ C) (y) (v : y ∈ B) (e : A x y ∨ A y x) :
        g x ≠ 2*m+1-f y := by
      have := lim _ v
      have t := b _ u
      unfold L at t
      by_cases d : 2 ≤ f y
      · rw [if_pos (show touch x 2 from ⟨y,v,d,e⟩)] at t; omega
      by_cases i : 1 ≤ f y
      · rw [if_pos (show touch x 1 from ⟨y,v,i,e⟩)] at t
        split at t <;> omega
      split_ifs at t <;> omega
    apply bad
    refine ⟨fun x => if x ∈ B then 2*m+1-f x else g x,?_,?_⟩
    · intro x u
      dsimp only
      split
      · omega
      next a =>
        have := b x (mem_sdiff.mpr ⟨u,a⟩)
        unfold L at this
        split_ifs at this <;> omega
    intro x u y v e
    dsimp only
    split_ifs with a d d
    · have := good x a y d e
      have := lim x a
      have := lim y d
      omega
    · exact (diff y (mem_sdiff.mpr ⟨v,d⟩) x a (.inr e)).symm
    · exact diff x (mem_sdiff.mpr ⟨u,a⟩) y d (.inl e)
    exact h _ (mem_sdiff.mpr ⟨u,a⟩) _ (mem_sdiff.mpr ⟨v,d⟩) e
  obtain ⟨K,s,hard,deg⟩ := restrictedCore o no
  have ku : K ⊆ U := s.trans sdiff_subset
  have away (x) (u : x ∈ K) (full : m ≤ (K.filter (A x)).card)
      (z) (v : z ∈ B) : ¬A x z := by
    intro e
    have same := eq_of_subset_of_card_le (filter_subset_filter (A x) ku)
      ((low _ (s u)).trans full)
    have t : z ∈ U.filter (A x) := mem_filter.mpr ⟨sub v,e⟩
    rw [← same] at t
    exact (mem_sdiff.mp (s (mem_filter.mp t).1)).2 v
  refine ⟨K,s,?_,?_⟩
  · by_contra! empty
    subst K
    exact hard ⟨fun _ => 0,by simp,by simp⟩
  intro x u
  have h := deg x u
  unfold L at h
  constructor
  · split_ifs at h <;> omega
  intro full small
  split at h
  next a =>
    obtain ⟨y,v,i,e⟩ := a
    exact ⟨y,v,by omega,e.resolve_left (away x u full y v),fun _ => i⟩
  split at h
  next a =>
    obtain ⟨y,v,i,e⟩ := a
    exact ⟨y,v,i,e.resolve_left (away x u full y v),by omega⟩
  omega

theorem Mixed.lastPaint (h : Mixed A U B p q r m) (hr : 0 < r) : Paint A U (2*m+2) := by
  obtain ⟨f,lim,good,one,two⟩ := quadClasses h.ori h.short
  have hp := h.hp
  have hm := h.sum
  by_contra bad
  obtain ⟨K,ku,live,core⟩ := mixedCore h.ori (by omega) h.sub lim good h.low bad
  have sub : K ⊆ U := ku.trans sdiff_subset
  have cap (z) (hz : z ∈ K) : (K.filter (A z)).card ≤ m :=
    (card_le_card (filter_subset_filter _ sub)).trans (h.low _ (ku hz))
  have cert (z) (hz : z ∈ K) (full : m ≤ (K.filter (A z)).card)
      (low : bothDeg A K z < 2*m) :
      ∃ w ∈ B, ∃ x ∈ B, ∃ y ∈ B, A w x ∧ A x y ∧ A y w ∧ A y z := by
    obtain ⟨y,hy,_,yz,col⟩ := (core _ hz).2 full low.le
    obtain ⟨w,hw,x,hx,wx,xy⟩ := two y hy (col low)
    exact ⟨w,hw,x,hx,y,hy,wx,xy,h.closes hw hx hy wx xy,yz⟩
  have avoid (z) (hz : z ∈ K) (full : m ≤ (K.filter (A z)).card)
      (low : bothDeg A K z < 2*m) (t) (ht : t ∈ K) (zt : A z t) :
      (K.filter (A t)).card < m := by
    obtain ⟨w,hw,_,_,y,hy,_,_,yw,yz⟩ := cert z hz full low
    by_contra! ft
    exact h.escapes ku hy hw hz ht yw yz zt (by omega) ft
  have force := fullBalance A K (by omega : 2 ≤ m) cap (fun _ hz => (core _ hz).1) avoid
  have safe (z) (hz : z ∈ K) (full : m ≤ (K.filter (A z)).card) :
      2*m ≤ bothDeg A K z := by
    by_contra! low
    obtain ⟨_,_,x,hx,y,hy,_,xy,_,yz⟩ := cert z hz full low
    obtain ⟨t,ht,zt,xt⟩ := h.follow ku hx hy hz xy yz full
    obtain ⟨out,hits⟩ := force t ht (avoid z hz full low t ht zt)
    obtain ⟨u,i⟩ := card_pos.mp (show 0 < (K.filter (A t)).card by omega)
    obtain ⟨hu,tu⟩ := mem_filter.mp i
    exact h.escapes ku hx hy ht hu xy xt tu (by omega) (hits u hu tu)
  have le (z) (hz : z ∈ K) : 2*(K.filter (A z)).card ≤ bothDeg A K z := by
    have := cap z hz
    have := safe z hz
    have := (core z hz).1
    omega
  apply h.noRegular ku live
  intro z hz
  have eq : 2*(K.filter (A z)).card = bothDeg A K z := by
    apply (sum_eq_sum_iff_of_le le).mp _ z hz
    rw [← mul_sum,bothMass]
    rfl
  have := cap z hz
  have := (core z hz).1
  obtain ⟨y,hy,v,yz,_⟩ := (core z hz).2 (by omega) (by omega)
  obtain ⟨x,hx,xy⟩ := one y hy v
  exact ⟨by omega,x,hx,y,hy,xy,yz⟩

/-- Save one color whenever the initial and at least one intermediate
vertex carry a positive outgoing request and the last carries none. -/
theorem quadMixedPaint (o : Asym A) (hp : 0 < p) (mix : 0 < q+r)
    (miss : ¬OutQuad A U p q r 0) : Paint A U (2*(p+q+r)+2) := by
  obtain ⟨B,h⟩ := mixedSetup o hp mix miss
  by_cases hq : 0 < q
  · exact h.middlePaint hq
  exact h.lastPaint (by omega)

/-- At the Burr threshold, the mixed case permits arbitrary incoming
requests except at the initial vertex. -/
theorem quadMixedSpine (o : Asym A) (p q r b c d : ℕ) (hp : 0 < p) (mix : 0 < q+r)
    (high : ¬Paint A S (2*(p+q+r+(b+c+d))+5)) :
    QuadRealized A S p q r 0 0 b c d := by
  have rev : Asym (flip A) := fun i j => o j i
  exact quadLayer o (fun _ => quadMixedPaint o hp mix) (fun _ => quadEndPaint rev)
    (by omega) (fun e => high (e.mono Subset.rfl (by omega)))

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S W : Finset V} {p q r d : ℕ}

/-- A length-two path in the high outdegree part can be replaced by
a length-three path ending at a vertex with enough predecessors. -/
theorem highTail {n : ℕ} (sub : W ⊆ S)
    (hi : ∀ z ∈ W, n+2 ≤ (S.filter (A z)).card)
    (lo : ∀ z ∈ S, (S.filter (flip A z)).card ≤ n → z ∈ W)
    (bad : ¬Paint A W 2) :
    ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, ∃ w ∈ S, A x y ∧ A y z ∧ A z w ∧ x ≠ w ∧
      n+1 ≤ (S.filter (flip A w)).card := by
  let E (z : V) := ∃ x ∈ W, ∃ y ∈ W, A x y ∧ A y z
  let L := W.filter (fun z => E z ∧ (S.filter (flip A z)).card ≤ n)
  by_contra no
  have grow (z) (hz : z ∈ W) (e : E z) : n+1 ≤ (L.filter (A z)).card := by
    obtain ⟨x,u,y,v,xy,yz⟩ := e
    have inc : S.filter (A z) ⊆ insert x (L.filter (A z)) := by
      intro w i
      obtain ⟨j,zw⟩ := mem_filter.mp i
      by_cases h : x = w
      · exact mem_insert.mpr (.inl h.symm)
      have small : (S.filter (flip A w)).card ≤ n := by
        by_contra! t
        exact no ⟨x,u,y,v,z,hz,w,j,xy,yz,zw,h,t⟩
      exact mem_insert.mpr (.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨lo w j small,⟨y,v,z,hz,yz,zw⟩,small⟩,zw⟩))
    have := (hi z hz).trans ((card_le_card inc).trans (card_insert_le _ _))
    omega
  have start : ∃ z ∈ W, E z := by
    by_contra none
    apply bad
    refine ⟨fun y => if ∃ x ∈ W, A x y then 1 else 0, fun x _ => ?_, ?_⟩
    · dsimp only; split <;> decide
    intro y v z t yz
    have h : ¬∃ x ∈ W, A x y := fun ⟨x,u,xy⟩ => none ⟨z,t,x,u,y,v,xy,yz⟩
    simp [h,show ∃ x ∈ W, A x z from ⟨y,v,yz⟩]
  obtain ⟨z,t,e⟩ := start
  obtain ⟨w,i⟩ := card_pos.mp (show 0 < (L.filter (A z)).card from
    lt_of_lt_of_le (Nat.succ_pos n) (grow z t e))
  have less : arcs (flip A) L L < arcs A L L := by
    apply sum_lt_sum_of_nonempty (show L.Nonempty from ⟨w,(mem_filter.mp i).1⟩)
    intro a ha
    obtain ⟨u,v,g⟩ := mem_filter.mp ha
    exact lt_of_le_of_lt ((card_le_card (filter_subset_filter (flip A a)
      ((show L ⊆ W from filter_subset _ _).trans sub))).trans g) (grow a u v)
  exact (reverseCount A L L).symm.not_lt less


theorem tailSpine (o : Asym A) (p q r d : ℕ) (pos : 0 < p+q+r)
    (high : ¬Paint A S (2*(p+q+r+d)+5)) :
    QuadRealized A S p q r 0 0 0 0 d := by
  obtain ⟨D,sub,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+q+r+d+2)
  let W := D \ U
  have sw : W ⊆ D := sdiff_subset
  have big (x) (u : x ∈ W) : p+q+r+d+3 ≤ (D.filter (A x)).card := by
    obtain ⟨i,j⟩ := mem_sdiff.mp u
    exact Nat.lt_of_not_ge (fun t => j (mem_filter.mpr ⟨i,t⟩))
  by_contra miss
  have bad : ¬Paint A W 2 := by
    intro f
    have col : Paint A U (2*(p+q+r)+3) := by
      apply quadEndPaint (p := p) (q := q) (r := r) o
      intro copy
      apply miss
      apply OutQuad.complete o ((filter_subset _ _).trans sub) copy
      intro x i
      obtain ⟨u,t⟩ := mem_filter.mp i
      have j := deg x u
      unfold bothDeg at j
      have := card_le_card (filter_subset_filter (flip A x) sub)
      omega
    exact h ((splitColors col f).mono Subset.rfl (by omega))
  have lo (x) (i : x ∈ D) (g : (D.filter (flip A x)).card ≤ d+2) : x ∈ W := by
    have j := deg x i
    unfold bothDeg at j
    exact mem_sdiff.mpr ⟨i,fun e => by have := (mem_filter.mp e).2; omega⟩
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,b⟩ :=
    highTail sw (fun a i => by have := big a i; omega) lo bad
  let F : Finset V := {x,y,z,w}
  have room {a : V} {R : V → V → Prop} {n : ℕ} (o' : Asym R) (i : a ∈ F)
      (g : n+3 ≤ (D.filter (R a)).card) : n ≤ (S.filter (R a) \ F).card := by
    apply quadRoom (T := F.erase a)
    · have := card_le_card (filter_subset_filter (R a) sub)
      rw [card_erase_of_mem i]
      have bound : F.card ≤ 4 := by
        unfold F
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    exact fun j k e => mem_erase.mpr ⟨(o'.ne e).symm,k⟩
  have dx := room o (by simp [F] : x ∈ F) (big x u)
  have dy := room o (by simp [F] : y ∈ F) (big y v)
  have dz := room o (by simp [F] : z ∈ F) (big z t)
  have dw := room (R := flip A) (n := d) (fun i j => o j i) (by simp [F] : w ∈ F) b
  obtain ⟨L,hL,sL⟩ := exists_subset_card_eq dw
  obtain ⟨P,hP,sP,cP⟩ := selectBlock (S.filter (A x) \ F) L p (by omega)
  obtain ⟨Q,hQ,sQ,cQ⟩ := selectBlock (S.filter (A y) \ F) (L ∪ P) q (by omega)
  obtain ⟨R,hR,sR,cR⟩ := selectBlock (S.filter (A z) \ F) (L ∪ P ∪ Q) r (by omega)
  apply miss
  refine ⟨x,sub (sw u),y,sub (sw v),z,sub (sw t),w,sub l,xy,yz,zw,ne,P,Q,R,∅,∅,∅,∅,L,
    hP,hQ,hR,empty_subset _,empty_subset _,empty_subset _,empty_subset _,hL,
    sP,sQ,sR,rfl,rfl,rfl,rfl,sL,?_⟩
  simp only [union_empty,Nat.add_zero]
  rw [union_comm _ L, ← union_assoc, ← union_assoc]
  omega

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U B K : Finset V}
  {x y z w t : V} {p m : ℕ}

theorem edgeLock (o : Asym A) (miss : ¬OutQuad A U p 0 0 1)
    (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U) (k : t ∈ U)
    (xy : A x y) (yz : A y z) (zw : A z w) (wt : A w t)
    (xw : x ≠ w) (xt : x ≠ t) (yt : y ≠ t)
    (big : p+3 ≤ (U.filter (A x)).card) :
    A x z ∧ A x w ∧ A x t ∧ (U.filter (A x)).card = p+3 := by
  have fail : ¬p ≤ (U.filter (A x) \ {x,y,z,w,t}).card := by
    intro h
    obtain ⟨P,s,c⟩ := exists_subset_card_eq h
    have a : t ∉ P := fun j => (mem_sdiff.mp (s j)).2 (by simp)
    have b : t ∈ U.filter (A w) \ {x,y,z,w} := by
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨k,wt⟩,by
        simp [xt.symm,yt.symm,(o.ne wt).symm,show t ≠ z from fun e => o _ _ zw (e ▸ wt)]⟩
    apply miss
    refine ⟨x,u,y,v,z,i,w,l,xy,yz,zw,xw,P,∅,∅,{t},?_,empty_subset _,empty_subset _,
      singleton_subset_iff.mpr b,c,rfl,rfl,card_singleton _,?_⟩
    · intro j h'
      obtain ⟨g,r⟩ := mem_sdiff.mp (s h')
      exact mem_sdiff.mpr ⟨g,fun e => r (by simp at e ⊢; tauto)⟩
    simp [a,c]
  have useT (T : Finset V) (bound : p+T.card ≤ (U.filter (A x)).card)
      (a : y ∈ T) (b : A x z → z ∈ T) (c : A x w → w ∈ T) (d : A x t → t ∈ T) : False := by
    apply fail
    apply quadRoom bound
    intro j h g
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact (o.ne g rfl).elim
    · exact a
    · exact b g
    · exact c g
    · exact d g
  have three (a b c : V) : p+({a,b,c} : Finset V).card ≤ (U.filter (A x)).card := by
    have := card_insert_le a {b,c}
    have := card_insert_le b {c}
    rw [card_singleton] at this
    omega
  refine ⟨?_,?_,?_,?_⟩
  · by_contra e
    exact useT _ (three y w t) (by simp) (fun h => (e h).elim) (by simp) (by simp)
  · by_contra e
    exact useT _ (three y z t) (by simp) (by simp) (fun h => (e h).elim) (by simp)
  · by_contra e
    exact useT _ (three y z w) (by simp) (by simp) (by simp) (fun h => (e h).elim)
  by_contra e
  apply useT {y,z,w,t} _ (by simp) (by simp) (by simp) (by simp)
  have := card_insert_le y {z,w,t}
  have := card_insert_le z {w,t}
  have := card_insert_le w {t}
  rw [card_singleton] at this
  omega

theorem edgeClose (o : Asym A) (miss : ¬OutQuad A U p 0 0 1)
    (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U)
    (xy : A x y) (yz : A y z) (zw : A z w)
    (big : p+3 ≤ (U.filter (A x)).card)
    (last : p+3 ≤ (U.filter (A w)).card) : x = w := by
  by_contra ne
  have get (j : V) (e : j ∈ U.filter (A w)) (a : x ≠ j) (b : y ≠ j) :=
    edgeLock o miss u v i l (mem_filter.mp e).1 xy yz zw (mem_filter.mp e).2 ne a b big
  obtain ⟨j,h,g⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < (U.filter (A w)).card by
      have := card_insert_le x {y}; rw [card_singleton] at this; omega)
  obtain ⟨_,xw,_,sz⟩ := get j h (fun e => g (by simp [e])) (fun e => g (by simp [e]))
  have sub : U.filter (A w) ⊆ U.filter (A x) := by
    intro b r
    by_cases e : y = b
    · subst b
      exact mem_filter.mpr ⟨v,xy⟩
    exact mem_filter.mpr ⟨(mem_filter.mp r).1,(get b r
      (fun a => o _ _ xw (a.symm ▸ (mem_filter.mp r).2)) e).2.2.1⟩
  have eq := eq_of_subset_of_card_le sub (by omega)
  have a : w ∈ U.filter (A x) := mem_filter.mpr ⟨l,xw⟩
  rw [← eq] at a
  exact o.ne (mem_filter.mp a).2 rfl


theorem fixedCore (o : Asym A) {f : V → ℕ} {n : ℕ}
    (lim : ∀ x ∈ B, f x < n) (good : ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y)
    (bad : ¬Paint A U n) :
    ∃ K ⊆ U \ B, K.Nonempty ∧ ∀ x ∈ K, ∀ T : Finset ℕ,
      (∀ y ∈ B, A x y ∨ A y x → f y ∈ T) → n ≤ bothDeg A K x + T.card := by
  let col (C : Finset V) := ∃ g : V → ℕ, (∀ x ∈ C, g x < n) ∧
    (∀ x ∈ C, ∀ y ∈ C, A x y → g x ≠ g y) ∧
    ∀ x ∈ C, ∀ y ∈ B, A x y ∨ A y x → g x ≠ f y
  have no : ¬col (U \ B) := by
    rintro ⟨g,h,e,b⟩
    apply bad
    refine ⟨fun x => if x ∈ B then f x else g x,?_,?_⟩
    · intro x u
      dsimp only
      split
      next i => exact lim x i
      next i => exact h x (mem_sdiff.mpr ⟨u,i⟩)
    intro x u y v a
    dsimp only
    split_ifs with i j j
    · exact good x i y j a
    · exact (b y (mem_sdiff.mpr ⟨v,j⟩) x i (.inr a)).symm
    · exact b x (mem_sdiff.mpr ⟨u,i⟩) y j (.inl a)
    exact e x (mem_sdiff.mpr ⟨u,i⟩) y (mem_sdiff.mpr ⟨v,j⟩) a
  obtain ⟨C,u,mini⟩ := exists_min_image ((U \ B).powerset.filter fun Z => ¬col Z)
    Finset.card ⟨_,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,no⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have inc := mem_powerset.mp s
  refine ⟨C,inc,?_,?_⟩
  · by_contra! h
    subst C
    exact q ⟨fun _ => 0,by simp,by simp,by simp⟩
  intro x m T cover
  have small : col (C.erase x) := by
    by_contra h
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans inc),h⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  obtain ⟨g,b,h,e⟩ := small
  let D := C.filter (A x) ∪ C.filter (flip A x)
  by_contra! a
  have bound : (D.image g ∪ T).card < (range n).card := by
    rw [card_range]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (card_union_le _ _)) _)) a
  obtain ⟨j,t,k⟩ := exists_mem_notMem_of_card_lt_card bound
  have ok (z) (v : z ∈ D) : g z ≠ j := fun eq =>
    k (mem_union_left _ (mem_image.mpr ⟨z,v,eq⟩))
  apply q
  refine ⟨Function.update g x j,?_,?_,?_⟩
  · intro y u
    by_cases d : y = x
    · subst y; rw [Function.update_self]; exact mem_range.mp t
    rw [Function.update_of_ne d]
    exact b _ (mem_erase.mpr ⟨d,u⟩)
  · intro y u z v r
    by_cases d : y = x
    · subst y
      rw [Function.update_self,Function.update_of_ne (o.ne r).symm]
      exact (ok z (mem_union_left _ (mem_filter.mpr ⟨v,r⟩))).symm
    rw [Function.update_of_ne d]
    by_cases i : z = x
    · subst z
      rw [Function.update_self]
      exact ok y (mem_union_right _ (mem_filter.mpr ⟨u,r⟩))
    rw [Function.update_of_ne i]
    exact h _ (mem_erase.mpr ⟨d,u⟩) _ (mem_erase.mpr ⟨i,v⟩) r
  intro y u z v r
  by_cases d : y = x
  · subst y
    rw [Function.update_self]
    exact fun eq => k (mem_union_right _ (eq.symm ▸ cover z v r))
  rw [Function.update_of_ne d]
  exact e _ (mem_erase.mpr ⟨d,u⟩) z v r


/-- In a deficient vertex all outgoing arcs lead to light vertices and
at least one to a sink. Weight an arc by the type of its head. -/
theorem edgeBalance (A : V → V → Prop) (K : Finset V) (hm : 2 ≤ m)
    (deg : ∀ z ∈ K, 2*m ≤ bothDeg A K z)
    (cap : ∀ z ∈ K, (K.filter (A z)).card ≤ m+1)
    (drop : ∀ z ∈ K, bothDeg A K z < 2*(K.filter (A z)).card →
      (∀ w ∈ K, A z w → (K.filter (A w)).card < m) ∧
       ∃ w ∈ K, (K.filter (A w)).card = 0) :
    ∀ z ∈ K, bothDeg A K z = 2*(K.filter (A z)).card := by
  let W (x : V) := if (K.filter (A x)).card < m then m-1 else m+1
  let O (x : V) := ∑ y ∈ K.filter (A x), W y
  let I (x : V) := (K.filter (flip A x)).card * W x
  have top (x : V) : O x ≤ (K.filter (A x)).card * (m+1) := by
    calc
      _ ≤ ∑ _y ∈ K.filter (A x), (m+1) := by
        apply sum_le_sum
        intro y _
        unfold W
        split <;> omega
      _ = _ := by rw [sum_const,smul_eq_mul]
  have light (x) (u : x ∈ K) (l : (K.filter (A x)).card < m) :
      O x ≤ I x ∧ (O x = I x → 0 < (K.filter (A x)).card) := by
    have h := deg x u
    unfold bothDeg at h
    unfold I W
    rw [if_pos l]
    have i := Nat.mul_le_mul_right (m-1) (show m+1 ≤ (K.filter (flip A x)).card by omega)
    rw [mul_comm (m+1)] at i
    refine ⟨(top x).trans ((Nat.mul_le_mul_right _ (by omega : (K.filter (A x)).card ≤ m-1)).trans i),?_⟩
    intro e
    have j := top x
    have := Nat.mul_pos (by omega : 0 < m-1) (by omega : 0 < m+1)
    by_contra! t
    rw [show (K.filter (A x)).card = 0 by omega,zero_mul] at j
    omega
  have le (x) (u : x ∈ K) : O x ≤ I x := by
    by_cases l : (K.filter (A x)).card < m
    · exact (light x u l).1
    unfold I W
    rw [if_neg l]
    by_cases b : bothDeg A K x < 2*(K.filter (A x)).card
    · have h := deg x u
      have c := cap x u
      unfold bothDeg at h b
      have a : O x = (K.filter (A x)).card * (m-1) := by
        unfold O W
        rw [← smul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro y v
        exact if_pos ((drop x u b).1 _ (mem_filter.mp v).1 (mem_filter.mp v).2)
      rw [a]
      apply (Nat.mul_le_mul_right _ c).trans
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    unfold bothDeg at b
    exact (top x).trans (Nat.mul_le_mul_right _ (by omega))
  have eq := weightBalance A K W le
  have ok (x) (u : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x := by
    by_contra! b
    obtain ⟨y,v,j⟩ := (drop x u b).2
    have := (light y v (by omega)).2 (eq y v)
    omega
  intro z t
  symm
  apply (sum_eq_sum_iff_of_le ok).mp _ z t
  rw [← mul_sum,bothMass]
  rfl


theorem edgePaint (o : Asym A) (hp : 0 < p) (miss : ¬OutQuad A U p 0 0 1) :
    Paint A U (2*(p+1)+3) := by
  let m := p+1
  have hm : 2 ≤ m := by omega
  let B := U.filter fun x => p+3 ≤ (U.filter (A x)).card
  have sub : B ⊆ U := filter_subset _ _
  have big (x) (i : x ∈ B) : p+3 ≤ (U.filter (A x)).card := (mem_filter.mp i).2
  obtain ⟨f,lim,good,one,_⟩ := quadClasses (B := B) o
    (fun x u y v z i w l xy yz zw => edgeClose o miss (sub u) (sub v) (sub i) (sub l)
      xy yz zw (big x u) (big w l))
  by_contra bad
  obtain ⟨K,s,⟨z₀,g₀⟩,list⟩ := fixedCore o (fun x i => (lim x i).trans_le
    (show 3 ≤ 2*(p+1)+3 by omega)) good bad
  have ku : K ⊆ U := s.trans sdiff_subset
  have diff {x y} (u : x ∈ B) (v : y ∈ K) : x ≠ y := fun e => (mem_sdiff.mp (s v)).2 (e ▸ u)
  have deg (z) (i : z ∈ K) : 2*m ≤ bothDeg A K z := by
    have := list z i (range 3) (fun y v _ => mem_range.mpr (lim y v))
    rw [card_range] at this
    omega
  have cap (z) (i : z ∈ K) : (U.filter (A z)).card ≤ m+1 := by
    by_contra! e
    exact (mem_sdiff.mp (s i)).2 (mem_filter.mpr ⟨ku i,by omega⟩)
  have small (z) (i : z ∈ K) := (card_le_card (filter_subset_filter (A z) ku)).trans (cap z i)
  have hit (z) (i : z ∈ K) (g : bothDeg A K z + (m+1-(K.filter (A z)).card) ≤ 2*m+1) :
      ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z := by
    let D := (U.filter (A z)) \ (K.filter (A z))
    have h : D.card = (U.filter (A z)).card - (K.filter (A z)).card :=
      card_sdiff_of_subset (filter_subset_filter _ ku)
    by_contra no
    have b := list z i (insert 0 (D.image f)) (by
      intro y v a
      rcases a with e|e
      · exact mem_insert.mpr (.inr (mem_image.mpr ⟨y,mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨sub v,e⟩,fun j => diff v (mem_filter.mp j).1 rfl⟩,rfl⟩))
      by_cases t : 1 ≤ f y
      · obtain ⟨x,u,xy⟩ := one y v t
        exact (no ⟨x,u,y,v,xy,e⟩).elim
      exact mem_insert.mpr (.inl (by omega)))
    have := card_insert_le 0 (D.image f)
    have : (D.image f).card ≤ D.card := card_image_le
    have := cap z i
    omega
  have lock (x) (u : x ∈ B) (y) (v : y ∈ B) (z) (i : z ∈ K)
      (xy : A x y) (yz : A y z) (w) (l : w ∈ K) (zw : A z w)
      (live : 0 < (K.filter (A w)).card) :
      (K.filter (A w)).card < m ∧ A x w ∧ A x z ∧ (U.filter (A x)).card = p+3 := by
    have get (t) (a : t ∈ K.filter (A w)) :=
      edgeLock o miss (sub u) (sub v) (ku i) (ku l) (ku (mem_filter.mp a).1) xy yz zw
        (mem_filter.mp a).2 (diff u l) (diff u (mem_filter.mp a).1)
        (diff v (mem_filter.mp a).1) (big x u)
    obtain ⟨t,a⟩ := card_pos.mp live
    obtain ⟨xz,xw,_,sz⟩ := get t a
    refine ⟨?_,xw,xz,sz⟩
    have inc : insert y (insert z (insert w (K.filter (A w)))) ⊆ U.filter (A x) := by
      apply insert_subset (mem_filter.mpr ⟨sub v,xy⟩)
      apply insert_subset (mem_filter.mpr ⟨ku i,xz⟩)
      apply insert_subset (mem_filter.mpr ⟨ku l,xw⟩)
      exact fun t r => mem_filter.mpr ⟨ku (mem_filter.mp r).1,(get t r).2.2.1⟩
    have b := card_le_card inc
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem] at b
    · omega
    · exact fun j => o.ne (mem_filter.mp j).2 rfl
    · simp only [mem_insert,not_or]
      exact ⟨o.ne zw,fun h => o _ _ zw (mem_filter.mp h).2⟩
    simp only [mem_insert,not_or]
    exact ⟨diff v i,diff v l,fun h => diff v (mem_filter.mp h).1 rfl⟩
  have drop (z) (i : z ∈ K) (b : bothDeg A K z < 2*(K.filter (A z)).card) :
      (∀ w ∈ K, A z w → (K.filter (A w)).card < m) ∧
       ∃ w ∈ K, (K.filter (A w)).card = 0 := by
    have := small z i
    have := deg z i
    obtain ⟨x,u,y,v,xy,yz⟩ := hit z i (by omega)
    constructor
    · intro w l zw
      by_cases a : 0 < (K.filter (A w)).card
      · exact (lock x u y v z i xy yz w l zw a).1
      omega
    by_contra! all
    have h (w) (j : w ∈ K.filter (A z)) :=
      lock x u y v z i xy yz w (mem_filter.mp j).1 (mem_filter.mp j).2
        (Nat.pos_of_ne_zero (all w (mem_filter.mp j).1))
    obtain ⟨w,j⟩ := card_pos.mp (show 0 < (K.filter (A z)).card by omega)
    obtain ⟨_,_,xz,sz⟩ := h w j
    have inc : insert y (insert z (K.filter (A z))) ⊆ U.filter (A x) := by
      apply insert_subset (mem_filter.mpr ⟨sub v,xy⟩)
      apply insert_subset (mem_filter.mpr ⟨ku i,xz⟩)
      exact fun t r => mem_filter.mpr ⟨ku (mem_filter.mp r).1,(h t r).2.1⟩
    have e := card_le_card inc
    rw [card_insert_of_notMem,card_insert_of_notMem] at e
    · omega
    · exact fun j => o.ne (mem_filter.mp j).2 rfl
    simp only [mem_insert,not_or]
    exact ⟨diff v i,fun r => diff v (mem_filter.mp r).1 rfl⟩
  have eq := edgeBalance A K hm deg small drop
  have full (z) (i : z ∈ K) : (K.filter (A z)).card = m+1 := by
    have := deg z i
    have := small z i
    have := eq z i
    by_contra b
    obtain ⟨x,u,y,v,xy,yz⟩ := hit z i (by omega)
    obtain ⟨w,j⟩ := card_pos.mp (show 0 < (K.filter (A z)).card by omega)
    obtain ⟨l,zw⟩ := mem_filter.mp j
    have := deg w l
    have := eq w l
    have := (lock x u y v z i xy yz w l zw (by omega)).1
    omega

  have first : ∃ x ∈ B, A x z₀ := by
    by_contra none
    have same := eq_of_subset_of_card_le (filter_subset_filter (A z₀) ku)
      ((cap z₀ g₀).trans (full z₀ g₀).ge)
    have e := list z₀ g₀ ∅ (by
      intro y v r
      rcases r with a|a
      · have j : y ∈ U.filter (A z₀) := mem_filter.mpr ⟨sub v,a⟩
        rw [← same] at j
        exact (diff v (mem_filter.mp j).1 rfl).elim
      exact (none ⟨y,v,a⟩).elim)
    rw [card_empty,eq z₀ g₀,full z₀ g₀] at e
    omega
  obtain ⟨x,u,xz⟩ := first
  obtain ⟨w,j⟩ := card_pos.mp (show 0 < (K.filter (A z₀)).card by rw [full z₀ g₀]; omega)
  obtain ⟨l,zw⟩ := mem_filter.mp j
  have get (t) (a : t ∈ K.filter (A w)) :
      A x w ∧ A x t ∧ (U.filter (A x)).card = p+3 := by
    obtain ⟨i,wt⟩ := mem_filter.mp a
    obtain ⟨r,b,c⟩ := exists_mem_notMem_of_card_lt_card
      (show ({z₀} : Finset V).card < (K.filter (A t)).card by rw [card_singleton,full t i]; omega)
    obtain ⟨v,tr⟩ := mem_filter.mp b
    obtain ⟨xw,xt,_,sz⟩ := edgeLock o miss (sub u) (ku g₀) (ku l) (ku i) (ku v)
      xz zw wt tr (diff u i) (diff u v) (fun e => c (by simp [e])) (big x u)
    exact ⟨xw,xt,sz⟩
  obtain ⟨t,a⟩ := card_pos.mp (show 0 < (K.filter (A w)).card by rw [full w l]; omega)
  obtain ⟨xw,_,sz⟩ := get t a
  have inc : insert z₀ (insert w (K.filter (A w))) ⊆ U.filter (A x) := by
    apply insert_subset (mem_filter.mpr ⟨ku g₀,xz⟩)
    apply insert_subset (mem_filter.mpr ⟨ku l,xw⟩)
    exact fun r e => mem_filter.mpr ⟨ku (mem_filter.mp e).1,(get r e).2.1⟩
  have e := card_le_card inc
  rw [card_insert_of_notMem,card_insert_of_notMem,full w l] at e
  · omega
  · exact fun j => o.ne (mem_filter.mp j).2 rfl
  simp only [mem_insert,not_or]
  exact ⟨o.ne zw,fun h => o _ _ zw (mem_filter.mp h).2⟩

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B K : Finset V}
  {x y z w t : V} {p m : ℕ}

theorem fixedLists (o : Asym A) {f : V → ℕ} {R : V → ℕ}
    (lim : ∀ x ∈ B, f x < R x) (good : ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y)
    (bad : ¬RestrictedColor A U R) :
    ∃ K ⊆ U \ B, K.Nonempty ∧ ∀ x ∈ K, ∀ T : Finset ℕ,
      (∀ y ∈ B, A x y ∨ A y x → f y ∈ T) → R x ≤ bothDeg A K x + T.card := by
  let col (C : Finset V) := ∃ g : V → ℕ, (∀ x ∈ C, g x < R x) ∧
    (∀ x ∈ C, ∀ y ∈ C, A x y → g x ≠ g y) ∧
    ∀ x ∈ C, ∀ y ∈ B, A x y ∨ A y x → g x ≠ f y
  have no : ¬col (U \ B) := by
    rintro ⟨g,h,e,b⟩
    apply bad
    refine ⟨fun x => if x ∈ B then f x else g x,?_,?_⟩
    · intro x u
      dsimp only
      split
      next i => exact lim x i
      next i => exact h x (mem_sdiff.mpr ⟨u,i⟩)
    intro x u y v a
    dsimp only
    split_ifs with i j j
    · exact good x i y j a
    · exact (b y (mem_sdiff.mpr ⟨v,j⟩) x i (.inr a)).symm
    · exact b x (mem_sdiff.mpr ⟨u,i⟩) y j (.inl a)
    exact e x (mem_sdiff.mpr ⟨u,i⟩) y (mem_sdiff.mpr ⟨v,j⟩) a
  obtain ⟨C,u,mini⟩ := exists_min_image ((U \ B).powerset.filter fun Z => ¬col Z)
    Finset.card ⟨_,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,no⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have inc := mem_powerset.mp s
  refine ⟨C,inc,?_,?_⟩
  · by_contra! h
    subst C
    exact q ⟨fun _ => 0,by simp,by simp,by simp⟩
  intro x m T cover
  have small : col (C.erase x) := by
    by_contra h
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans inc),h⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  obtain ⟨g,b,h,e⟩ := small
  let D := C.filter (A x) ∪ C.filter (flip A x)
  by_contra! a
  have bound : (D.image g ∪ T).card < (range (R x)).card := by
    rw [card_range]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (card_union_le _ _)) _)) a
  obtain ⟨j,t,k⟩ := exists_mem_notMem_of_card_lt_card bound
  have ok (z) (v : z ∈ D) : g z ≠ j := fun eq =>
    k (mem_union_left _ (mem_image.mpr ⟨z,v,eq⟩))
  apply q
  refine ⟨Function.update g x j,?_,?_,?_⟩
  · intro y u
    by_cases d : y = x
    · subst y; rw [Function.update_self]; exact mem_range.mp t
    rw [Function.update_of_ne d]
    exact b _ (mem_erase.mpr ⟨d,u⟩)
  · intro y u z v r
    by_cases d : y = x
    · subst y
      rw [Function.update_self,Function.update_of_ne (o.ne r).symm]
      exact (ok z (mem_union_left _ (mem_filter.mpr ⟨v,r⟩))).symm
    rw [Function.update_of_ne d]
    by_cases i : z = x
    · subst z
      rw [Function.update_self]
      exact ok y (mem_union_right _ (mem_filter.mpr ⟨u,r⟩))
    rw [Function.update_of_ne i]
    exact h _ (mem_erase.mpr ⟨d,u⟩) _ (mem_erase.mpr ⟨i,v⟩) r
  intro y u z v r
  by_cases d : y = x
  · subst y
    rw [Function.update_self]
    exact fun eq => k (mem_union_right _ (eq.symm ▸ cover z v r))
  rw [Function.update_of_ne d]
  exact e _ (mem_erase.mpr ⟨d,u⟩) z v r



def Secure (A : V → V → Prop) (S U : Finset V) (x : V) : Prop :=
  (∀ y ∈ S, A x y → y ∈ U) ∧ ∃ y ∈ U, ∃ z ∈ U, A x y ∧ A y z

noncomputable def Highest (A : V → V → Prop) (S U : Finset V) (m : ℕ) :=
  U.filter fun x => m+2 ≤ (S.filter (A x)).card ∧ m+1 ≤ (U.filter (A x)).card

def PureLock (A : V → V → Prop) (S U : Finset V) (m : ℕ) : Prop :=
  ∀ x ∈ Highest A S U m, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
    A x y → A y z → A z w → x ≠ w →
    A x z ∧ A x w ∧ (S.filter (A x)).card = m+2

def LastLock (A : V → V → Prop) (S U : Finset V) (m : ℕ) : Prop :=
  ∀ x ∈ Highest A S U m, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U, ∀ t ∈ S,
    A x y → A y z → A z w → A w t → x ≠ w → x ≠ t → y ≠ t →
    A x z ∧ A x w ∧ A x t ∧ (S.filter (A x)).card = m+2

theorem shareClose (hm : 0 < m) (o : Asym A) (sub : U ⊆ S)
    (rule : PureLock A S U m ∨ LastLock A S U m)
    (u : x ∈ Highest A S U m) (v : y ∈ Highest A S U m)
    (i : z ∈ Highest A S U m) (l : w ∈ Highest A S U m)
    (xy : A x y) (yz : A y z) (zw : A z w) : x = w := by
  by_contra ne
  have bu : Highest A S U m ⊆ U := filter_subset _ _
  have last := (mem_filter.mp l).2.1
  rcases rule with h|h
  · obtain ⟨xz,_,sz⟩ := h x u y (bu v) z (bu i) w (bu l) xy yz zw ne
    have inc : insert y (insert z (U.filter (A z))) ⊆ S.filter (A x) := by
      apply insert_subset (mem_filter.mpr ⟨sub (bu v),xy⟩)
      apply insert_subset (mem_filter.mpr ⟨sub (bu i),xz⟩)
      intro b j
      obtain ⟨a,e⟩ := mem_filter.mp j
      exact mem_filter.mpr ⟨sub a,(h x u y (bu v) z (bu i) b a xy yz e
        (fun t => o _ _ xz (t.symm ▸ e))).2.1⟩
    have a := card_le_card inc
    rw [card_insert_of_notMem,card_insert_of_notMem] at a
    · have := (mem_filter.mp i).2.2; omega
    · exact fun j => o.ne (mem_filter.mp j).2 rfl
    simp only [mem_insert,not_or]
    exact ⟨o.ne yz,fun j => o _ _ yz (mem_filter.mp j).2⟩
  have get (j : V) (e : j ∈ S.filter (A w)) (a : x ≠ j) (b : y ≠ j) :=
    h x u y (bu v) z (bu i) w (bu l) j (mem_filter.mp e).1 xy yz zw (mem_filter.mp e).2 ne a b
  obtain ⟨j,h,g⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < (S.filter (A w)).card by
      have := card_insert_le x {y}; rw [card_singleton] at this; omega)
  obtain ⟨_,xw,_,sz⟩ := get j h (fun e => g (by simp [e])) (fun e => g (by simp [e]))
  have sub2 : S.filter (A w) ⊆ S.filter (A x) := by
    intro b r
    by_cases e : y = b
    · subst b
      exact mem_filter.mpr ⟨sub (bu v),xy⟩
    exact mem_filter.mpr ⟨(mem_filter.mp r).1,(get b r
      (fun a => o _ _ xw (a.symm ▸ (mem_filter.mp r).2)) e).2.2.1⟩
  have eq := eq_of_subset_of_card_le sub2 (by omega)
  have a : w ∈ S.filter (A x) := mem_filter.mpr ⟨sub (bu l),xw⟩
  rw [← eq] at a
  exact o.ne (mem_filter.mp a).2 rfl

theorem relay (sub : U ⊆ S)
    (rule : PureLock A S U m ∨ LastLock A S U m)
    (u : x ∈ Highest A S U m) (v : y ∈ Highest A S U m)
    (i : z ∈ U) (l : w ∈ U) (k : t ∈ U)
    (xy : A x y) (yz : A y z) (zw : A z w) (wt : A w t)
    (xw : x ≠ w) (xt : x ≠ t) (yt : y ≠ t) :
    A x z ∧ A x w ∧ A x t ∧ (S.filter (A x)).card = m+2 := by
  have j := (mem_filter.mp v).1
  rcases rule with h|h
  · obtain ⟨xz,xw',sz⟩ := h x u y j z i w l xy yz zw xw
    have yw := (h y v z i w l t k yz zw wt yt).1
    have xw'' := (h x u y j w l t k xy yw wt xt).2.1
    exact ⟨xz,xw',xw'',sz⟩
  exact h x u y j z i w l t (sub k) xy yz zw wt xw xt yt

theorem relayLimit (o : Asym A) (sub : U ⊆ S)
    (rule : PureLock A S U m ∨ LastLock A S U m)
    (u : x ∈ Highest A S U m) (v : y ∈ Highest A S U m)
    (i : z ∈ U) (l : w ∈ U) (xy : A x y) (yz : A y z) (zw : A z w)
    (xw : x ≠ w) (yw : y ≠ w) (k : K ⊆ U)
    (avoid : ∀ t ∈ K, x ≠ t ∧ y ≠ t)
    (live : 0 < (K.filter (A w)).card) :
    (K.filter (A w)).card < m ∧ A x w ∧ A x z ∧ (S.filter (A x)).card = m+2 := by
  have get (t) (a : t ∈ K.filter (A w)) :=
    relay sub rule u v i l (k (mem_filter.mp a).1) xy yz zw (mem_filter.mp a).2 xw
      (avoid t (mem_filter.mp a).1).1 (avoid t (mem_filter.mp a).1).2
  obtain ⟨t,a⟩ := card_pos.mp live
  obtain ⟨xz,xw',_,sz⟩ := get t a
  refine ⟨?_,xw',xz,sz⟩
  have inc : insert y (insert z (insert w (K.filter (A w)))) ⊆ S.filter (A x) := by
    apply insert_subset (mem_filter.mpr ⟨sub (mem_filter.mp v).1,xy⟩)
    apply insert_subset (mem_filter.mpr ⟨sub i,xz⟩)
    apply insert_subset (mem_filter.mpr ⟨sub l,xw'⟩)
    exact fun t r => mem_filter.mpr ⟨sub (k (mem_filter.mp r).1),(get t r).2.2.1⟩
  have b := card_le_card inc
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem] at b
  · omega
  · exact fun j => o.ne (mem_filter.mp j).2 rfl
  · simp only [mem_insert,not_or]
    exact ⟨o.ne zw,fun h => o _ _ zw (mem_filter.mp h).2⟩
  simp only [mem_insert,not_or]
  exact ⟨o.ne yz,yw,fun h => (avoid _ (mem_filter.mp h).1).2 rfl⟩

noncomputable def Tint (A : V → V → Prop) (S U : Finset V) (m : ℕ) (x : V) : ℕ :=
  if Secure A S U x then 2*m+3 else 2*m+2

theorem sharedList (sz : PureLock A S U m ∨ 2 ≤ m) (o : Asym A) (sub : U ⊆ S) (hm : 0 < m)
    (rule : PureLock A S U m ∨ LastLock A S U m) :
    RestrictedColor A U (Tint A S U m) := by
  let B := Highest A S U m
  have bu : B ⊆ U := filter_subset _ _
  obtain ⟨f,lim,good,one,two⟩ := quadClasses (B := B) o
    (fun _ u _ v _ i _ l => shareClose hm o sub rule u v i l)
  by_contra bad
  obtain ⟨K,s,live,list⟩ := fixedLists o (fun x i => (lim x i).trans_le
    (show 3 ≤ Tint A S U m x by unfold Tint; split <;> omega)) good bad
  have ku : K ⊆ U := s.trans sdiff_subset
  have diff {x y} (u : x ∈ B) (v : y ∈ K) : x ≠ y := fun e => (mem_sdiff.mp (s v)).2 (e ▸ u)
  let d (z : V) := (K.filter (A z)).card
  have deg (z) (i : z ∈ K) : 2*m ≤ bothDeg A K z + 1 := by
    have a := list z i (range 3) (fun y v _ => mem_range.mpr (lim y v))
    rw [card_range] at a
    unfold Tint at a
    split at a <;> omega
  have ext (z) (i : z ∈ K) (g : m+1 ≤ (U.filter (A z)).card) :
      (U.filter (A z)).card ≤ m+1 ∧ ∀ y ∈ S, A z y → y ∈ U := by
    have h : (S.filter (A z)).card ≤ m+1 := by
      by_contra! e
      exact (mem_sdiff.mp (s i)).2 (mem_filter.mpr ⟨ku i,by omega,g⟩)
    have inc := filter_subset_filter (A z) sub
    have eq := eq_of_subset_of_card_le inc (h.trans g)
    refine ⟨(card_le_card inc).trans h,?_⟩
    intro y v a
    have j : y ∈ S.filter (A z) := mem_filter.mpr ⟨v,a⟩
    rw [← eq] at j
    exact (mem_filter.mp j).1
  have cap (z) (i : z ∈ K) : (U.filter (A z)).card ≤ m+1 := by
    by_contra! h
    exact h.not_ge (ext z i h.le).1
  have small (z) (i : z ∈ K) : d z ≤ m+1 :=
    (card_le_card (filter_subset_filter _ ku)).trans (cap z i)
  have away (z) (i : z ∈ K) (h : m+1 ≤ d z) (y) (v : y ∈ B) (a : A z y) : False := by
    have eq := eq_of_subset_of_card_le (filter_subset_filter (A z) ku) ((cap z i).trans h)
    have j : y ∈ U.filter (A z) := mem_filter.mpr ⟨bu v,a⟩
    rw [← eq] at j
    exact diff v (mem_filter.mp j).1 rfl
  have noTwo (z) (i : z ∈ K) (h : m ≤ d z) (y) (v : y ∈ B) (a : A y z) (b : 2 ≤ f y) : False := by
    obtain ⟨x,u,t,j,xt,ty⟩ := two y v b
    have := (relayLimit o sub rule u j (bu v) (ku i) xt ty a (diff u i) (diff j i)
      ku (fun _ l => ⟨diff u l,diff j l⟩) (lt_of_lt_of_le hm h)).1
    exact h.not_gt this
  have hard (z) (i : z ∈ K) (h : m ≤ d z) : 2*m ≤ bothDeg A K z := by
    have a := list z i (range 3) (fun y v _ => mem_range.mpr (lim y v))
    rw [card_range] at a
    by_cases b : m+1 ≤ (U.filter (A z)).card
    · by_cases e : ∃ y ∈ U, ∃ t ∈ U, A z y ∧ A y t
      · rw [Tint,if_pos (show Secure A S U z from ⟨(ext z i b).2,e⟩)] at a
        omega
      have g := list z i (range 2) (by
        intro y v r
        apply mem_range.mpr
        by_contra! t
        rcases r with r|r
        · obtain ⟨w,j⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos m) (mem_filter.mp v).2.2)
          exact e ⟨y,bu v,w,(mem_filter.mp j).1,r,(mem_filter.mp j).2⟩
        exact noTwo z i h y v r t)
      rw [card_range] at g
      unfold Tint at g
      split at g <;> omega
    have eq := eq_of_subset_of_card_le (filter_subset_filter (A z) ku)
      ((show (U.filter (A z)).card ≤ m by omega).trans h)
    have g := list z i (range 2) (by
      intro y v r
      apply mem_range.mpr
      by_contra! t
      rcases r with r|r
      · have j : y ∈ U.filter (A z) := mem_filter.mpr ⟨bu v,r⟩
        rw [← eq] at j
        exact diff v (mem_filter.mp j).1 rfl
      exact noTwo z i h y v r t)
    rw [card_range] at g
    unfold Tint at g
    split at g <;> omega

  let W (x : V) := if 0 < d x then 1 else 0
  let out (x : V) := ∑ y ∈ K.filter (A x), W y
  let inn (x : V) := (K.filter (flip A x)).card
  have cnt (x) : out x = ((K.filter (A x)).filter (fun y => 0 < d y)).card := by
    simp only [out,W,card_filter]
  have weak (x) : out x ≤ d x := by rw [cnt]; exact card_filter_le _ _
  have strict (z) (i : z ∈ K) (b : d z = m+1) (a : inn z ≤ m) :
      0 < inn z ∧ out z ≤ inn z ∧
      (out z = inn z → ∃ w ∈ K, 0 < d w ∧ d w < m) := by
    have hi : m+1 ≤ (U.filter (A z)).card := b.ge.trans (card_le_card (filter_subset_filter _ ku))
    have h := list z i (range 2) (by
      intro y v e
      apply mem_range.mpr
      by_contra! g
      exact noTwo z i (by omega) y v (e.resolve_left (away z i b.ge y v)) g)
    rw [card_range] at h
    change Tint A S U m z ≤ d z + inn z + 2 at h
    have contact (g : Tint A S U m z > d z + inn z + 1) :
        ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z := by
      by_contra none
      have l := list z i (range 1) (by
        intro y v e
        apply mem_range.mpr
        by_contra! t
        obtain ⟨x,u,xy⟩ := one y v t
        exact none ⟨x,u,y,v,xy,e.resolve_left (away z i b.ge y v)⟩)
      rw [card_range] at l
      exact g.not_ge l
    let J := (K.filter (A z)).filter (fun w => 0 < d w)
    have key (g : Tint A S U m z > d z + inn z + 1) (e : 0 < out z ∨ PureLock A S U m) :
        out z ≤ m ∧ (0 < out z → ∃ w ∈ K, 0 < d w ∧ d w < m) ∧ ¬PureLock A S U m := by
      obtain ⟨x,u,y,v,xy,yz⟩ := contact g
      have bound (T : Finset V) (f : T ⊆ K.filter (A z))
          (r : ∀ w ∈ T, A x w) (xz : A x z) (q : (S.filter (A x)).card = m+2) : T.card ≤ m := by
        have inc : insert y (insert z T) ⊆ S.filter (A x) := by
          apply insert_subset (mem_filter.mpr ⟨sub (bu v),xy⟩)
          apply insert_subset (mem_filter.mpr ⟨sub (ku i),xz⟩)
          exact fun t j => mem_filter.mpr ⟨sub (ku (mem_filter.mp (f j)).1),r t j⟩
        have c := card_le_card inc
        rw [card_insert_of_notMem,card_insert_of_notMem] at c
        · omega
        · exact fun j => o.ne (mem_filter.mp (f j)).2 rfl
        simp only [mem_insert,not_or]
        exact ⟨diff v i,fun j => diff v (mem_filter.mp (f j)).1 rfl⟩
      have nope : ¬PureLock A S U m := by
        intro pure
        have hit (w) (j : w ∈ K.filter (A z)) := pure x u y (bu v) z (ku i) w
          (ku (mem_filter.mp j).1) xy yz (mem_filter.mp j).2 (diff u (mem_filter.mp j).1)
        obtain ⟨w,j⟩ := card_pos.mp (show 0 < d z by omega)
        obtain ⟨xz,_,q⟩ := hit w j
        have l : d z ≤ m := bound _ Subset.rfl (fun t k => (hit t k).2.1) xz q
        omega
      have hit (w) (j : w ∈ J) :=
        relayLimit o sub rule u v (ku i) (ku (mem_filter.mp (mem_filter.mp j).1).1)
          xy yz (mem_filter.mp (mem_filter.mp j).1).2
          (diff u (mem_filter.mp (mem_filter.mp j).1).1) (diff v (mem_filter.mp (mem_filter.mp j).1).1)
          ku (fun _ t => ⟨diff u t,diff v t⟩) (mem_filter.mp j).2
      have jpos : 0 < J.card := by rw [← show out z = J.card from cnt z]; exact e.resolve_right nope
      obtain ⟨w,j⟩ := card_pos.mp jpos
      obtain ⟨l,_,xz,q⟩ := hit w j
      rw [cnt]
      exact ⟨bound J (filter_subset _ _) (fun t k => (hit t k).2.1) xz q,
        fun _ => ⟨w,(mem_filter.mp (mem_filter.mp j).1).1,(mem_filter.mp j).2,l⟩,nope⟩
    by_cases j : 0 < out z
    · obtain ⟨w,r⟩ := card_pos.mp (show 0 < J.card by rw [← show out z = J.card from cnt z]; exact j)
      obtain ⟨l,g⟩ := mem_filter.mp r
      obtain ⟨t,k⟩ := card_pos.mp g
      have sec : Secure A S U z := ⟨(ext z i hi).2,w,ku (mem_filter.mp l).1,t,ku (mem_filter.mp k).1,
        (mem_filter.mp l).2,(mem_filter.mp k).2⟩
      have val : Tint A S U m z = 2*m+3 := if_pos sec
      obtain ⟨q,ex,_⟩ := key (by omega) (.inl j)
      exact ⟨by omega,by omega,fun _ => ex j⟩
    have min : 2*m+2 ≤ Tint A S U m z := by unfold Tint; split <;> omega
    have ip : 0 < inn z := by
      by_contra! b'
      have pure := sz.resolve_right (by omega)
      exact (key (by omega) (.inr pure)).2.2 pure
    exact ⟨ip,by omega,by intro; omega⟩
  have le (x) (i : x ∈ K) : out x ≤ inn x * W x := by
    unfold W
    have h := weak x
    split
    · rw [mul_one]
      have g : 2*m ≤ d x + inn x + 1 := deg x i
      by_cases b : m ≤ d x
      · have : 2*m ≤ d x + inn x := hard x i b
        have := small x i
        by_cases j : inn x < d x
        · exact (strict x i (by omega) (by omega)).2.1
        omega
      omega
    omega
  have eq (x) (i : x ∈ K) (a : 0 < d x) : out x = inn x := by
    have e : out x = inn x * W x := weightBalance A K W le x i
    simpa [W,a] using e
  have heavy (x) (i : x ∈ K) (a : 0 < d x) : m ≤ d x := by
    have g : 2*m ≤ d x + inn x + 1 := deg x i
    have := eq x i a
    have := weak x
    omega
  have bal (x) (i : x ∈ K) (a : 0 < d x) : d x = inn x := by
    have g : 2*m ≤ d x + inn x := hard x i (heavy x i a)
    have h := small x i
    have e := eq x i a
    have := weak x
    by_contra b
    obtain ⟨w,v,l,r⟩ := (strict x i (by omega) (by omega)).2.2 e
    exact r.not_ge (heavy w v l)
  have pos (x) (i : x ∈ K) : 0 < d x := by
    by_contra! h
    have g : 2*m ≤ d x + inn x + 1 := deg x i
    obtain ⟨y,j⟩ := card_pos.mp (show 0 < inn x by omega)
    obtain ⟨v,yx⟩ := mem_filter.mp j
    have a : 0 < d y := card_pos.mpr ⟨x,mem_filter.mpr ⟨i,yx⟩⟩
    have q := (eq y v a).trans (bal y v a).symm
    rw [cnt] at q
    have same := eq_of_subset_of_card_le (filter_subset _ (K.filter (A y))) q.ge
    have l : x ∈ K.filter (A y) := mem_filter.mpr ⟨i,yx⟩
    rw [← same] at l
    exact h.not_gt (mem_filter.mp l).2

  have full (z) (i : z ∈ K) : d z = m+1 := by
    have g := heavy z i (pos z i)
    have l := small z i
    have e := bal z i (pos z i)
    by_contra b
    have val : bothDeg A K z = 2*m := show d z + inn z = 2*m by omega
    have hit : ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z := by
      by_contra none
      let D := (U.filter (A z)) \ (K.filter (A z))
      have j : D.card = (U.filter (A z)).card - d z :=
        card_sdiff_of_subset (filter_subset_filter _ ku)
      have t := list z i (insert 0 (D.image f)) (by
        intro y v a
        rcases a with a|a
        · exact mem_insert.mpr (.inr (mem_image.mpr ⟨y,mem_sdiff.mpr
            ⟨mem_filter.mpr ⟨bu v,a⟩,fun k => diff v (mem_filter.mp k).1 rfl⟩,rfl⟩))
        by_cases h : 1 ≤ f y
        · obtain ⟨x,u,xy⟩ := one y v h
          exact (none ⟨x,u,y,v,xy,a⟩).elim
        exact mem_insert.mpr (.inl (by omega)))
      have := card_insert_le 0 (D.image f)
      have : (D.image f).card ≤ D.card := card_image_le
      have := cap z i
      by_cases h : m+1 ≤ (U.filter (A z)).card
      · obtain ⟨w,v⟩ := card_pos.mp (pos z i)
        obtain ⟨a,r⟩ := mem_filter.mp v
        obtain ⟨y,u⟩ := card_pos.mp (pos w a)
        rw [Tint,if_pos (show Secure A S U z from
          ⟨(ext z i h).2,w,ku a,y,ku (mem_filter.mp u).1,r,(mem_filter.mp u).2⟩)] at t
        omega
      unfold Tint at t
      split at t <;> omega
    obtain ⟨x,u,y,v,xy,yz⟩ := hit
    obtain ⟨w,j⟩ := card_pos.mp (pos z i)
    obtain ⟨a,zw⟩ := mem_filter.mp j
    exact (relayLimit o sub rule u v (ku i) (ku a) xy yz zw (diff u a) (diff v a)
      ku (fun _ t => ⟨diff u t,diff v t⟩) (pos w a)).1.not_ge (heavy w a (pos w a))
  obtain ⟨z,i⟩ := live
  obtain ⟨w,j⟩ := card_pos.mp (pos z i)
  obtain ⟨l,zw⟩ := mem_filter.mp j
  have first : ∃ x ∈ B, A x z := by
    by_contra none
    have e := list z i ∅ (by
      intro y v r
      exact (none ⟨y,v,r.resolve_left (away z i (full z i).ge y v)⟩).elim)
    obtain ⟨t,k⟩ := card_pos.mp (pos w l)
    have hi := (full z i).ge.trans (card_le_card (filter_subset_filter (A z) ku))
    rw [Tint,if_pos (show Secure A S U z from ⟨(ext z i hi).2,w,ku l,t,ku (mem_filter.mp k).1,
      zw,(mem_filter.mp k).2⟩),card_empty] at e
    change 2*m+3 ≤ d z + inn z + 0 at e
    have := bal z i (pos z i)
    have := full z i
    omega
  obtain ⟨x,u,xz⟩ := first
  have get (t) (a : t ∈ K.filter (A w)) :
      A x w ∧ A x t ∧ (S.filter (A x)).card = m+2 := by
    obtain ⟨v,wt⟩ := mem_filter.mp a
    rcases rule with h|h
    · exact h x u z (ku i) w (ku l) t (ku v) xz zw wt (diff u v)
    obtain ⟨r,b,c⟩ := exists_mem_notMem_of_card_lt_card
      (show ({z} : Finset V).card < (K.filter (A t)).card by
        rw [card_singleton]; exact lt_of_lt_of_eq (by omega : 1 < m+1) (full t v).symm)
    obtain ⟨a,tr⟩ := mem_filter.mp b
    obtain ⟨xw,xt,_,q⟩ := h x u z (ku i) w (ku l) t (ku v) r (sub (ku a))
      xz zw wt tr (diff u v) (diff u a) (fun e => c (by simp [e]))
    exact ⟨xw,xt,q⟩
  obtain ⟨t,a⟩ := card_pos.mp (pos w l)
  obtain ⟨xw,_,q⟩ := get t a
  have inc : insert z (insert w (K.filter (A w))) ⊆ S.filter (A x) := by
    apply insert_subset (mem_filter.mpr ⟨sub (ku i),xz⟩)
    apply insert_subset (mem_filter.mpr ⟨sub (ku l),xw⟩)
    exact fun r e => mem_filter.mpr ⟨sub (ku (mem_filter.mp e).1),(get r e).2.1⟩
  have e := card_le_card inc
  rw [card_insert_of_notMem,card_insert_of_notMem] at e
  · change d w + 1 + 1 ≤ _ at e
    rw [full w l] at e
    omega
  · exact fun j => o.ne (mem_filter.mp j).2 rfl
  simp only [mem_insert,not_or]
  exact ⟨o.ne zw,fun h => o _ _ zw (mem_filter.mp h).2⟩

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B C F G H X Y Z W : Finset V}
 {x y z w : V} {p q r s a b c d m n : ℕ}

def LocalQuad (A : V → V → Prop) (S U : Finset V) (p q r s : ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U, A x y ∧ A y z ∧ A z w ∧ x ≠ w ∧
    QuadBlocks (S.filter (A x) \ {x,y,z,w}) (S.filter (A y) \ {x,y,z,w})
      (S.filter (A z) \ {x,y,z,w}) (S.filter (A w) \ {x,y,z,w}) p q r s

theorem LocalQuad.complete (o : Asym A) (sub : U ⊆ S) (h : LocalQuad A S U p q r s)
    (deg : ∀ i ∈ U, p+q+r+s+(a+b+c+d)+3 ≤ (S.filter (flip A i)).card) :
    QuadRealized A S p q r s a b c d := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,size⟩ := h
  let D : Finset V := {x,y,z,w}
  have room (b') (t' : b' ∈ U) (e : b' ∈ D) :
      p+q+r+s+(a+b+c+d) ≤ (S.filter (flip A b') \ D).card := by
    apply quadRoom (T := D.erase b')
    · have := deg b' t'
      rw [card_erase_of_mem e]
      have bound : D.card ≤ 4 := by
        unfold D
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    intro j l e
    exact mem_erase.mpr ⟨o.ne e,l⟩
  have dx := room x u (by simp [D])
  have dy := room y v (by simp [D])
  have dz := room z t (by simp [D])
  have dw := room w l (by simp [D])
  obtain ⟨I,hI,sI,dI⟩ := selectBlock (S.filter (flip A x) \ D) (P ∪ Q ∪ R ∪ T) a (by omega)
  obtain ⟨J,hJ,sJ,dJ⟩ := selectBlock (S.filter (flip A y) \ D) (P ∪ Q ∪ R ∪ T ∪ I) b (by omega)
  obtain ⟨K,hK,sK,dK⟩ := selectBlock (S.filter (flip A z) \ D) (P ∪ Q ∪ R ∪ T ∪ I ∪ J) c (by omega)
  obtain ⟨L,hL,sL,dL⟩ := selectBlock (S.filter (flip A w) \ D) (P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K) d
    (by omega)
  exact ⟨x,sub u,y,sub v,z,sub t,w,sub l,xy,yz,zw,ne,P,Q,R,T,I,J,K,L,
    i,j,k,hT,hI,hJ,hK,hL,
    hp,hq,hr,hs,sI,sJ,sK,sL,by omega⟩

theorem localLast (o : Asym A) (miss : ¬LocalQuad A S U p 0 0 1)
    (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U) (k : t ∈ S)
    (xy : A x y) (yz : A y z) (zw : A z w) (wt : A w t)
    (xw : x ≠ w) (xt : x ≠ t) (yt : y ≠ t)
    (big : p+3 ≤ (S.filter (A x)).card) :
    A x z ∧ A x w ∧ A x t ∧ (S.filter (A x)).card = p+3 := by
  have fail : ¬p ≤ (S.filter (A x) \ {x,y,z,w,t}).card := by
    intro h
    obtain ⟨P,s,c⟩ := exists_subset_card_eq h
    have a : t ∉ P := fun j => (mem_sdiff.mp (s j)).2 (by simp)
    have b : t ∈ S.filter (A w) \ {x,y,z,w} := by
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨k,wt⟩,by
        simp [xt.symm,yt.symm,(o.ne wt).symm,show t ≠ z from fun e => o _ _ zw (e ▸ wt)]⟩
    apply miss
    refine ⟨x,u,y,v,z,i,w,l,xy,yz,zw,xw,P,∅,∅,{t},?_,empty_subset _,empty_subset _,
      singleton_subset_iff.mpr b,c,rfl,rfl,card_singleton _,?_⟩
    · intro j h'
      obtain ⟨g,r⟩ := mem_sdiff.mp (s h')
      exact mem_sdiff.mpr ⟨g,fun e => r (by simp at e ⊢; tauto)⟩
    simp [a,c]
  have useT (T : Finset V) (bound : p+T.card ≤ (S.filter (A x)).card)
      (a : y ∈ T) (b : A x z → z ∈ T) (c : A x w → w ∈ T) (d : A x t → t ∈ T) : False := by
    apply fail
    apply quadRoom bound
    intro j h g
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact (o.ne g rfl).elim
    · exact a
    · exact b g
    · exact c g
    · exact d g
  have three (a b c : V) : p+({a,b,c} : Finset V).card ≤ (S.filter (A x)).card := by
    have := card_insert_le a {b,c}
    have := card_insert_le b {c}
    rw [card_singleton] at this
    omega
  refine ⟨?_,?_,?_,?_⟩
  · by_contra e
    exact useT _ (three y w t) (by simp) (fun h => (e h).elim) (by simp) (by simp)
  · by_contra e
    exact useT _ (three y z t) (by simp) (by simp) (fun h => (e h).elim) (by simp)
  · by_contra e
    exact useT _ (three y z w) (by simp) (by simp) (by simp) (fun h => (e h).elim)
  by_contra e
  apply useT {y,z,w,t} _ (by simp) (by simp) (by simp) (by simp)
  have := card_insert_le y {z,w,t}
  have := card_insert_le z {w,t}
  have := card_insert_le w {t}
  rw [card_singleton] at this
  omega


theorem localPure (o : Asym A) (miss : ¬LocalQuad A S U p 0 0 0) :
    PureLock A S U p := by
  intro x u y v z i w l xy yz zw xw
  have big := (mem_filter.mp u).2.1
  have fail : ¬p ≤ (S.filter (A x) \ {x,y,z,w}).card := by
    intro h
    obtain ⟨P,k,e⟩ := exists_subset_card_eq h
    exact miss ⟨x,(mem_filter.mp u).1,y,v,z,i,w,l,xy,yz,zw,xw,P,∅,∅,∅,k,
      empty_subset _,empty_subset _,empty_subset _,e,rfl,rfl,rfl,by simp [e]⟩
  have useT (T : Finset V) (g : p+T.card ≤ (S.filter (A x)).card)
      (a : y ∈ T) (b : A x z → z ∈ T) (c : A x w → w ∈ T) : False := by
    apply fail
    apply quadRoom g
    intro j h e
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact (o.ne e rfl).elim
    · exact a
    · exact b e
    · exact c e
  refine ⟨?_,?_,?_⟩
  · by_contra h
    apply useT {y,w} _ (by simp) (fun e => (h e).elim) (by simp)
    have := card_insert_le y {w}; rw [card_singleton] at this; omega
  · by_contra h
    apply useT {y,z} _ (by simp) (by simp) (fun e => (h e).elim)
    have := card_insert_le y {z}; rw [card_singleton] at this; omega
  by_contra h
  apply useT {y,z,w} _ (by simp) (by simp) (by simp)
  have := card_insert_le y {z,w}
  have := card_insert_le z {w}; rw [card_singleton] at this; omega

theorem noEnds (o : Asym A) (sub : U ⊆ S) (hp : 0 < p) (hs : s ≤ 1)
    (deg : ∀ i ∈ U, p+s+(a+d)+3 ≤ (S.filter (flip A i)).card)
    (miss : ¬QuadRealized A S p 0 0 s a 0 0 d) :
    RestrictedColor A U (Tint A S U (p+s)) := by
  have no : ¬LocalQuad A S U p 0 0 s := fun h => miss
    (h.complete o sub (fun i u => by have := deg i u; omega))
  rcases (by omega : s = 0 ∨ s = 1) with rfl|rfl
  · exact sharedList (.inl (localPure o no)) o sub hp (.inl (localPure o no))
  apply sharedList (.inr (by omega)) o sub (by omega)
  right
  intro x u y v z i w l t k xy yz zw wt xw xt yt
  exact localLast o no (mem_filter.mp u).1 v i l k xy yz zw wt xw xt yt (mem_filter.mp u).2.1


theorem crossEnds (o : Asym A) (sub : U ⊆ S) (sub' : W ⊆ S) (dis : Disjoint U W)
    (hs : s ≤ 1) (ha : a ≤ 1)
    (out : ∀ i ∈ W, p+s+(a+d)+3 ≤ (S.filter (A i)).card)
    (inn : ∀ i ∈ U, p+s+(a+d)+3 ≤ (S.filter (flip A i)).card)
    (v : y ∈ W) (i : z ∈ U) (sy : Secure (flip A) S W y) (sz : Secure A S U z)
    (yz : A y z) : QuadRealized A S p 0 0 s a 0 0 d := by
  obtain ⟨x,u,t,j,xy,tx⟩ := sy.2
  obtain ⟨w,l,r,k,zw,wr⟩ := sz.2
  change A x y at xy
  change A t x at tx
  have diff {b c : V} (h : b ∈ W) (g : c ∈ U) : b ≠ c :=
    fun e => disjoint_left.mp dis g (e ▸ h)
  let D : Finset V := {x,y,z,w}
  have t' : t ∈ S.filter (flip A x) \ D := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub' j,tx⟩,?_⟩
    simp [D,o.ne tx,show t ≠ y from fun e => o _ _ xy (e ▸ tx),diff j i,diff j l]
  have r' : r ∈ S.filter (A w) \ D := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub k,wr⟩,?_⟩
    simp [D,(diff u k).symm,(diff v k).symm,show r ≠ z from fun e => o _ _ zw (e ▸ wr),
      (o.ne wr).symm]
  have room {b : V} {R : V → V → Prop} {n : ℕ} (o' : Asym R) (e : b ∈ D)
      (g : n+3 ≤ (S.filter (R b)).card) : n ≤ (S.filter (R b) \ D).card := by
    apply quadRoom (T := D.erase b)
    · rw [card_erase_of_mem e]
      have bound : D.card ≤ 4 := by
        unfold D
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    exact fun j k e => mem_erase.mpr ⟨(o'.ne e).symm,k⟩
  have dx := room o (by simp [D] : x ∈ D) (out x u)
  have dw := room (R := flip A) (fun i j => o j i) (by simp [D] : w ∈ D) (inn w l)
  obtain ⟨I,hI,cI⟩ := exists_subset_card_eq (show a ≤ ({t} : Finset V).card by simpa using ha)
  obtain ⟨T,hT,cT⟩ := exists_subset_card_eq (show s ≤ ({r} : Finset V).card by simpa using hs)
  have dis' : Disjoint T I := Disjoint.mono hT hI (by simp [(diff j k).symm])
  have c := card_union_of_disjoint dis'
  obtain ⟨P,hP,cP,lP⟩ := selectBlock (S.filter (A x) \ D) (T ∪ I) p (by omega)
  obtain ⟨L,hL,cL,lL⟩ := selectBlock (S.filter (flip A w) \ D) (T ∪ I ∪ P) d (by omega)
  refine ⟨x,sub' u,y,sub' v,z,sub i,w,sub l,xy,yz,zw,diff u l,P,∅,∅,T,I,∅,∅,L,
    hP,empty_subset _,empty_subset _,hT.trans (singleton_subset_iff.mpr r'),
    hI.trans (singleton_subset_iff.mpr t'),empty_subset _,empty_subset _,hL,
    cP,rfl,rfl,cT,cI,rfl,rfl,cL,?_⟩
  simp only [union_empty,Nat.add_zero]
  rw [union_assoc P T I,union_comm P (T ∪ I)]
  omega

theorem endSpine (o : Asym A) (p s a d : ℕ) (hp : 0 < p) (hd : 0 < d)
    (hs : s ≤ 1) (ha : a ≤ 1) (high : ¬Paint A S (2*(p+s+(a+d))+5)) :
    QuadRealized A S p 0 0 s a 0 0 d := by
  obtain ⟨D,sub,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+s+(a+d)+2)
  let W := D \ U
  have us : U ⊆ S := (filter_subset _ _).trans sub
  have ws : W ⊆ S := sdiff_subset.trans sub
  have inn (x) (i : x ∈ U) : p+s+(a+d)+3 ≤ (S.filter (flip A x)).card := by
    obtain ⟨u,t⟩ := mem_filter.mp i
    have j := deg x u
    unfold bothDeg at j
    have := card_le_card (filter_subset_filter (flip A x) sub)
    omega
  have out (x) (i : x ∈ W) : p+s+(a+d)+3 ≤ (S.filter (A x)).card := by
    obtain ⟨u,t⟩ := mem_sdiff.mp i
    have j : ¬(D.filter (A x)).card ≤ p+s+(a+d)+2 := fun l => t (mem_filter.mpr ⟨u,l⟩)
    have := card_le_card (filter_subset_filter (A x) sub)
    omega
  by_contra miss
  have rev : Asym (flip A) := fun x y => o y x
  obtain ⟨f,b,c⟩ := noEnds o us hp hs inn miss
  have no : ¬QuadRealized (flip A) S d 0 0 a s 0 0 p := fun r => miss r.rev
  obtain ⟨g,e,j⟩ := noEnds rev ws hd ha (fun x u => by
    change d+a+(s+p)+3 ≤ (S.filter (A x)).card
    have := out x u
    omega) no
  have bound (x) (i : x ∈ U) : f x ≤ 2*(p+s)+2 := by
    have k := b x i; unfold Tint at k; split at k <;> omega
  have bound' (x) (i : x ∈ W) : g x ≤ 2*(d+a)+2 := by
    have k := e x i; unfold Tint at k; split at k <;> omega
  let N := 2*(p+s+(a+d))+4
  have separate (y) (v : y ∈ W) (z) (i : z ∈ U) (adj : A y z ∨ A z y) :
      N - g y ≠ f z := by
    intro eq
    have := bound z i
    have := bound' y v
    unfold N at eq
    have sy : Secure (flip A) S W y := by
      by_contra t
      have r := e y v; rw [Tint,if_neg t] at r; omega
    have sz : Secure A S U z := by
      by_contra t
      have r := b z i; rw [Tint,if_neg t] at r; omega
    rcases adj with r|r
    · exact miss (crossEnds o us ws (disjoint_left.mpr (fun _ t l => (mem_sdiff.mp l).2 t)) hs ha out inn v i sy sz r)
    exact (mem_sdiff.mp v).2 (sz.1 y (ws v) r)
  apply h
  refine ⟨fun x => if x ∈ U then f x else N - g x,?_,?_⟩
  · intro x i
    dsimp only
    split
    next a => have := bound x a; omega
    unfold N; omega
  intro x i y l r
  dsimp only
  split_ifs with u v v
  · exact c x u y v r
  · exact (separate y (mem_sdiff.mpr ⟨l,v⟩) x u (.inr r)).symm
  · exact separate x (mem_sdiff.mpr ⟨i,u⟩) y v (.inl r)
  have xw : x ∈ W := mem_sdiff.mpr ⟨i,u⟩
  have yw : y ∈ W := mem_sdiff.mpr ⟨l,v⟩
  have := j y yw x xw r
  have := bound' x xw
  have := bound' y yw
  unfold N
  omega

theorem sourcePalette (o : Asym A) (sz : 0 < n)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      n < (U.filter (A y)).card → n < (U.filter (A z)).card →
      (U.filter (A x)).card ≤ n ∧ (n ≤ (U.filter (A x)).card → A x z))
    (stop : ∀ K ⊆ U, LeafCore A K K n n → False) :
    ∃ F : Finset V, (∀ x ∈ F, n < (U.filter (A x)).card) ∧ Paint A F 1 ∧
      Paint A (U \ F) (2*n) := by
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
  refine ⟨F,fun x u => (mem_filter.mp (mem_filter.mp u).1).2,first,?_⟩
  by_contra failed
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
  exact stop K (hK.trans small) core


theorem centerPalette (o : Asym A) (m₀ : 0 < q+r) (miss : ¬OutQuad A U 0 q r 0) :
    RestrictedColor A U (fun x => if q+r+1 < (U.filter (A x)).card then 2*(q+r)+3 else 2*(q+r)+2) := by
  have no : ¬OutChain A U (r+1) q 0 := by
    rintro ⟨z,t,y,v,x,u,xy,yz,R,Q,P,k,j,i,hr,hq,hp,size⟩
    have h : AllRealized A U (r+1) q 0 0 0 0 :=
      ⟨z,t,y,v,x,u,xy,yz,R,Q,P,∅,∅,∅,k,j,i,empty_subset _,empty_subset _,empty_subset _,
        hr,hq,hp,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩
    exact miss h.takeLast.out
  have stop (K) (inc : K ⊆ U) (c : LeafCore A K K (q+r+1) (q+r+1)) : False := by
    obtain ⟨x,u,y,v,z,w,e,f,h⟩ := c.backward o (by omega) (by omega)
    have l := (c.regular u).1
    have t := (c.regular v).1
    have back : ¬A x z := h.elim (by omega) (fun i => i.2)
    have xc : q+r+1 ≤ (K.filter (A x) \ {z,x,y}).card := threeRoom o e l.ge (fun _ => back)
    have yc : q ≤ (K.filter (A y) \ {z,x,y}).card := by
      rw [show ({z,x,y} : Finset V) = {x,y,z} by ext; simp; tauto]
      exact threeRoom o f (by omega) (by omega)
    apply no
    apply OutChain.mono _ inc
    exact ⟨x,u,y,v,z,w,f,e,Blocks.greedy (by omega) (by omega) (by omega)⟩
  obtain ⟨F,lim,⟨f,b,h⟩,g,c,j⟩ := sourcePalette o (by omega : 0 < q+r+1)
    (sparseOutRule o (by omega : r+1+q+0 = q+r+1) (by omega) no) stop
  refine ⟨fun x => if x ∈ F then 2*(q+r)+2 else g x,?_,?_⟩
  · intro x u
    dsimp only
    split
    next i => rw [if_pos (lim x i)]; omega
    next i =>
      have := c x (mem_sdiff.mpr ⟨u,i⟩)
      split <;> omega
  intro x u y v xy
  dsimp only
  split_ifs with i l l
  · have := h x i y l xy; have := b x i; have := b y l; omega
  · have := c y (mem_sdiff.mpr ⟨v,l⟩); omega
  · have := c x (mem_sdiff.mpr ⟨u,i⟩); omega
  exact j x (mem_sdiff.mpr ⟨u,i⟩) y (mem_sdiff.mpr ⟨v,l⟩) xy

theorem crossCenter (o : Asym A) (sub : U ⊆ S) (sub' : W ⊆ S) (dis : Disjoint U W)
    (out : ∀ i ∈ W, p+1+(b+c)+3 ≤ (S.filter (A i)).card)
    (inn : ∀ i ∈ U, p+1+(b+c)+3 ≤ (S.filter (flip A i)).card)
    (v : y ∈ W) (i : z ∈ U) (sy : c+b+1 < (W.filter (flip A y)).card)
    (sz : Secure A S U z) (yz : A y z) : QuadRealized A S p 0 0 1 0 b c 0 := by
  obtain ⟨x,j⟩ := card_pos.mp (show 0 < (W.filter (flip A y)).card by omega)
  obtain ⟨u,xy⟩ := mem_filter.mp j
  obtain ⟨w,l,r,k,zw,wr⟩ := sz.2
  change A x y at xy
  have diff {b c : V} (h : b ∈ W) (g : c ∈ U) : b ≠ c :=
    fun e => disjoint_left.mp dis g (e ▸ h)
  let D : Finset V := {x,y,z,w}
  have r' : r ∈ S.filter (A w) \ D := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub k,wr⟩,?_⟩
    simp [D,(diff u k).symm,(diff v k).symm,show r ≠ z from fun e => o _ _ zw (e ▸ wr),
      (o.ne wr).symm]
  have room {b : V} {R : V → V → Prop} {n : ℕ} (o' : Asym R) (e : b ∈ D)
      (g : n+3 ≤ (S.filter (R b)).card) : n ≤ (S.filter (R b) \ D).card := by
    apply quadRoom (T := D.erase b)
    · rw [card_erase_of_mem e]
      have bound : D.card ≤ 4 := by
        unfold D
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    exact fun j k e => mem_erase.mpr ⟨(o'.ne e).symm,k⟩
  have dx := room o (by simp [D] : x ∈ D) (out x u)
  have dz := room (R := flip A) (fun i j => o j i) (by simp [D] : z ∈ D) (inn z i)
  obtain ⟨J,hJ,cJ⟩ := exists_subset_card_eq (show b ≤ ((W.filter (flip A y)).erase x).card by
    rw [card_erase_of_mem j]; omega)
  have hJ' : J ⊆ S.filter (flip A y) \ D := by
    intro t a
    obtain ⟨ne,e⟩ := mem_erase.mp (hJ a)
    obtain ⟨m,g⟩ := mem_filter.mp e
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub' m,g⟩,by
      simp [D,ne,o.ne (show A t y from g),diff m i,diff m l]⟩
  have no : r ∉ J := fun e => diff (mem_filter.mp (mem_erase.mp (hJ e)).2).1 k rfl
  have e : (({r} : Finset V) ∪ J).card = b+1 := by simp [no,cJ]
  obtain ⟨P,hP,cP,lP⟩ := selectBlock (S.filter (A x) \ D) ({r} ∪ J) p (by omega)
  obtain ⟨L,hL,cL,lL⟩ := selectBlock (S.filter (flip A z) \ D) ({r} ∪ J ∪ P) c (by omega)
  refine ⟨x,sub' u,y,sub' v,z,sub i,w,sub l,xy,yz,zw,diff u l,P,∅,∅,{r},∅,J,L,∅,
    hP,empty_subset _,empty_subset _,singleton_subset_iff.mpr r',
    empty_subset _,hJ',hL,empty_subset _,cP,rfl,rfl,card_singleton _,rfl,cJ,cL,rfl,?_⟩
  simp only [union_empty,Nat.add_zero]
  rw [union_assoc P {r} J,union_comm P ({r} ∪ J)]
  omega

theorem centerSpine (o : Asym A) (p b c : ℕ) (hp : 0 < p) (pos : 0 < b+c)
    (high : ¬Paint A S (2*(p+1+(b+c))+5)) :
    QuadRealized A S p 0 0 1 0 b c 0 := by
  obtain ⟨D,sub,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+1+(b+c)+2)
  let W := D \ U
  have us : U ⊆ S := (filter_subset _ _).trans sub
  have ws : W ⊆ S := sdiff_subset.trans sub
  have inn (x) (i : x ∈ U) : p+1+(b+c)+3 ≤ (S.filter (flip A x)).card := by
    obtain ⟨u,t⟩ := mem_filter.mp i
    have j := deg x u
    unfold bothDeg at j
    have := card_le_card (filter_subset_filter (flip A x) sub)
    omega
  have out (x) (i : x ∈ W) : p+1+(b+c)+3 ≤ (S.filter (A x)).card := by
    obtain ⟨u,t⟩ := mem_sdiff.mp i
    have j : ¬(D.filter (A x)).card ≤ p+1+(b+c)+2 := fun l => t (mem_filter.mpr ⟨u,l⟩)
    have := card_le_card (filter_subset_filter (A x) sub)
    omega
  by_contra miss
  have rev : Asym (flip A) := fun x y => o y x
  have no : ¬LocalQuad A S U p 0 0 1 := fun g => miss
    (g.complete o us (fun i u => by have := inn i u; omega))
  have rule : LastLock A S U (p+1) := by
    intro x u y v z i w l t k xy yz zw wt xw xt yt
    exact localLast o no (mem_filter.mp u).1 v i l k xy yz zw wt xw xt yt (mem_filter.mp u).2.1
  obtain ⟨f,bnd,col⟩ := sharedList (.inr (by omega)) o us (by omega) (.inr rule)
  have no' : ¬OutQuad (flip A) W 0 c b 0 := fun g => miss
    (OutQuad.complete (a := 1) (b := 0) (c := 0) (d := p) rev ws g
      (fun i u => by have := out i u; change _ ≤ (S.filter (A i)).card; omega)).rev
  obtain ⟨g,e,j⟩ := centerPalette rev (by omega : 0 < c+b) no'
  have bound (x) (i : x ∈ U) : f x ≤ 2*(p+1)+2 := by
    have k := bnd x i; unfold Tint at k; split at k <;> omega
  have bound' (x) (i : x ∈ W) : g x ≤ 2*(c+b)+2 := by
    have k := e x i; dsimp only at k; split at k <;> omega
  let N := 2*(p+1+(b+c))+4
  have separate (y) (v : y ∈ W) (z) (i : z ∈ U) (adj : A y z ∨ A z y) :
      N - g y ≠ f z := by
    intro eq
    have := bound z i
    have := bound' y v
    unfold N at eq
    have sy : c+b+1 < (W.filter (flip A y)).card := by
      by_contra t
      have r := e y v; dsimp only at r; rw [if_neg t] at r; omega
    have sz : Secure A S U z := by
      by_contra t
      have r := bnd z i; rw [Tint,if_neg t] at r; omega
    rcases adj with r|r
    · exact miss (crossCenter o us ws (disjoint_left.mpr (fun _ t l => (mem_sdiff.mp l).2 t)) out inn v i sy sz r)
    exact (mem_sdiff.mp v).2 (sz.1 y (ws v) r)
  apply h
  refine ⟨fun x => if x ∈ U then f x else N - g x,?_,?_⟩
  · intro x i
    dsimp only
    split
    next a => have := bound x a; omega
    unfold N; omega
  intro x i y l r
  dsimp only
  split_ifs with u v v
  · exact col x u y v r
  · exact (separate y (mem_sdiff.mpr ⟨l,v⟩) x u (.inr r)).symm
  · exact separate x (mem_sdiff.mpr ⟨i,u⟩) y v (.inl r)
  have xw : x ∈ W := mem_sdiff.mpr ⟨i,u⟩
  have yw : y ∈ W := mem_sdiff.mpr ⟨l,v⟩
  have := j y yw x xw r
  have := bound' x xw
  have := bound' y yw
  unfold N
  omega


def CheapFour (p q r s : ℕ) : Prop :=
  QuadStrong p q r s ∨ (0 < p ∧ 0 < q+r ∧ s = 0)

theorem fourBudget (o : Asym A) (no : ¬OutQuad A U p q r s) :
    Paint A U (2*(p+q+r+s)+3) := by
  by_cases t : QuadStrong p q r s
  · exact (quadStrongPaint o t no).mono Subset.rfl (by omega)
  unfold QuadStrong at t
  by_cases u : s = 0
  · subst s; exact quadEndPaint (p := p) (q := q) (r := r) o no
  have : q = 0 := by omega
  subst q
  have : r = 0 := by omega
  subst r
  have : s = 1 := by omega
  subst s
  exact edgePaint o (by omega) no

theorem cheapBudget (o : Asym A) (l : CheapFour p q r s) (no : ¬OutQuad A U p q r s) :
    Paint A U (2*(p+q+r+s)+2) := by
  rcases l with h|⟨u,v,rfl⟩
  · exact quadStrongPaint o h no
  exact quadMixedPaint (p := p) (q := q) (r := r) o u v no

/-- Burr's bound for every directed spine on four positions.
The order is p+q+r+s+a+b+c+d+4, the color threshold twice the order minus two. -/
theorem directedFour (o : Asym A) (p q r s a b c d : ℕ)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    QuadRealized A S p q r s a b c d := by
  have rev : Asym (flip A) := fun i j => o j i
  by_cases ok : QuadKnown p q r s a b c d
  · exact quadSpine o p q r s a b c d ok high
  by_cases left : CheapFour p q r s
  · exact quadLayer o (fun _ => cheapBudget o left) (fun _ => fourBudget rev) (by omega) high
  by_cases right : CheapFour d c b a
  · exact quadLayer o (fun _ => fourBudget o) (fun _ => cheapBudget rev right) (by omega) high
  have nz : 0 < p+q+r+s ∧ 0 < a+b+c+d ∧ 0 < p+a ∧ 0 < s+d := by
    unfold QuadKnown at ok
    omega
  unfold CheapFour QuadStrong at left right
  by_cases hp : p = 0
  · subst p
    have : s = 0 := by omega
    subst s
    have : a = 1 := by omega
    subst a
    have : b = 0 := by omega
    subst b
    have : c = 0 := by omega
    subst c
    exact (centerSpine rev d r q (by omega) (by omega) (S := S)
      (fun e => high (e.rev.mono Subset.rfl (by omega)))).rev
  by_cases hd : d = 0
  · subst d
    have : a = 0 := by omega
    subst a
    have : s = 1 := by omega
    subst s
    have : q = 0 := by omega
    subst q
    have : r = 0 := by omega
    subst r
    exact centerSpine o p b c (by omega) (by omega) (fun e => high (e.mono Subset.rfl (by omega)))
  have : q = 0 := by omega
  subst q
  have : r = 0 := by omega
  subst r
  have : b = 0 := by omega
  subst b
  have : c = 0 := by omega
  subst c
  exact endSpine o p s a d (by omega) (by omega) (by omega) (by omega) high

end ChainStar
