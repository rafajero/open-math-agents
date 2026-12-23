import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The three-block path P(1,2,2) at chromatic number seven

Rafael Jerônimo de Lima e Silva with Codex, OB06 and OB07.
The coloring, criticality and edge-counting helpers are scoped copies from
BurrFamily (d332fcd, Rafael with Codex and Claude, including ThroughSeven).
The reduction to an asymmetric relation follows the same source.
The theorem path122 requires distinct vertices and permits extra arcs.
-/
namespace OBSeven
namespace CLBurrThree
open Finset
open scoped Classical

variable {V : Type}

def Col (A : V → V → Prop) (S : Finset V) (n : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ S, f x < n) ∧ ∀ x ∈ S, ∀ y ∈ S, A x y → f x ≠ f y

theorem crit {A : V → V → Prop} {S : Finset V} {n : ℕ} (o : ∀ x y, A x y → ¬ A y x)
    (high : ¬ Col A S n) : ∃ B ⊆ S, B.Nonempty ∧ ¬ Col A B n ∧
      ∀ x ∈ B, n ≤ (B.filter (A x)).card + (B.filter (fun y => A y x)).card := by
  obtain ⟨B, hB, mini⟩ := exists_min_image (S.powerset.filter (fun C => ¬ Col A C n)) card
    ⟨S, mem_filter.mpr ⟨mem_powerset_self _, high⟩⟩
  obtain ⟨sub, bad⟩ := mem_filter.mp hB
  rw [mem_powerset] at sub
  refine ⟨B, sub, ?_, bad, ?_⟩
  · rw [nonempty_iff_ne_empty]
    rintro rfl
    exact bad ⟨fun _ => 0, by simp, by simp⟩
  intro x hx
  by_contra low
  have small : Col A (B.erase x) n := by
    by_contra h
    have := mini (B.erase x) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), h⟩)
    have := card_erase_lt_of_mem hx
    omega
  obtain ⟨f, lt, pr⟩ := small
  set N := B.filter (A x) ∪ B.filter (fun y => A y x) with hN
  have Nc : (N.image f).card < (range n).card := by
    have h1 := card_image_le (s := N) (f := f)
    have h2 := card_union_le (B.filter (A x)) (B.filter (fun y => A y x))
    rw [← hN] at h2
    rw [card_range]
    omega
  obtain ⟨c, c5, cn⟩ := exists_mem_notMem_of_card_lt_card Nc
  rw [mem_range] at c5
  refine bad ⟨Function.update f x c, ?_, ?_⟩
  · intro y hy
    by_cases h : y = x
    · subst h
      simpa using c5
    · rw [Function.update_of_ne h]
      exact lt y (mem_erase.mpr ⟨h, hy⟩)
  · intro y hy z hz a
    have yz : y ≠ z := by
      rintro rfl
      exact o _ _ a a
    by_cases h : y = x
    · subst h
      rw [Function.update_self, Function.update_of_ne yz.symm]
      intro eq'
      exact cn (mem_image.mpr ⟨z, mem_union_left _ (mem_filter.mpr ⟨hz, a⟩), eq'.symm⟩)
    · by_cases h' : z = x
      · subst h'
        rw [Function.update_self, Function.update_of_ne h]
        intro eq'
        exact cn (mem_image.mpr ⟨y, mem_union_right _ (mem_filter.mpr ⟨hy, a⟩), eq'⟩)
      · rw [Function.update_of_ne h, Function.update_of_ne h']
        exact pr y (mem_erase.mpr ⟨h, hy⟩) z (mem_erase.mpr ⟨h', hz⟩) a

theorem dbl (A : V → V → Prop) (L : Finset V) :
    ∑ v ∈ L, (L.filter (A v)).card = ∑ v ∈ L, (L.filter (fun y => A y v)).card := by
  simp only [card_filter]
  exact sum_comm

end CLBurrThree

open Finset CLBurrThree
open scoped Classical
variable {V : Type} {A : V → V → Prop}
theorem glue {S : Finset V} {p : V → Prop} [DecidablePred p] {m n : ℕ} (h1 : Col A (S.filter p) m)
    (h2 : Col A (S.filter (fun x => ¬ p x)) n) : Col A S (m + n) := by
  obtain ⟨f, fl, fp⟩ := h1
  obtain ⟨g, gl, gp⟩ := h2
  refine ⟨fun x => if p x then f x else m + g x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split_ifs with h
    · have := fl x (mem_filter.mpr ⟨hx, h⟩)
      omega
    · have := gl x (mem_filter.mpr ⟨hx, h⟩)
      omega
  · intro x hx y hy a
    dsimp only
    split_ifs with h h' h'
    · exact fp x (mem_filter.mpr ⟨hx, h⟩) y (mem_filter.mpr ⟨hy, h'⟩) a
    · have := fl x (mem_filter.mpr ⟨hx, h⟩)
      omega
    · have := fl y (mem_filter.mpr ⟨hy, h'⟩)
      omega
    · have := gp x (mem_filter.mpr ⟨hx, h⟩) y (mem_filter.mpr ⟨hy, h'⟩) a
      omega


open SimpleGraph
namespace OBPath

variable [Fintype V]
noncomputable def out (A : V → V → Prop) (x : V) := univ.filter (A x)
noncomputable def inn (A : V → V → Prop) (x : V) := univ.filter fun y => A y x
def H (A : V → V → Prop) (x : V) := 3 ≤ (out A x).card
def M (A : V → V → Prop) (x : V) := 2 ≤ (out A x).card
variable {d c e b f x y z : V}

def Avoid (A : V → V → Prop) : Prop :=
  ∀ ⦃d c e b f : V⦄, A d c → A d e → c ≠ e → A c b → A e f →
    b ≠ e → f ≠ c → f ≠ b → ∀ ⦃a⦄, A a b → a = c ∨ a = d ∨ a = e ∨ a = f

structure Hyp (A : V → V → Prop) : Prop where
  asym : ∀ ⦃x y⦄, A x y → ¬ A y x
  deg : ∀ x, 6 ≤ (out A x).card + (inn A x).card
  no : Avoid A

theorem get (h : H A x) (y z : V) : ∃ w, A x w ∧ w ≠ y ∧ w ≠ z := by
  by_contra! bad
  have sub : out A x ⊆ {y,z} := by
    intro w hw
    have := bad w (mem_filter.mp hw).2
    simp only [mem_insert, mem_singleton]
    tauto
  have p := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at p
  unfold H at h
  omega

theorem getM (h : M A x) (y : V) : ∃ w, A x w ∧ w ≠ y := by
  by_contra! bad
  have sub : out A x ⊆ {y} := fun w hw => mem_singleton.mpr (bad w (mem_filter.mp hw).2)
  have := card_le_card sub
  rw [card_singleton] at this
  unfold M at h
  omega

variable (p : Hyp A)
include p

theorem collision (dc : A d c) (de : A d e) (ce : c ≠ e) (cb : A c b) (ef : A e f)
    (be : b ≠ e) (fc : f ≠ c) (fb : f ≠ b) (hi : 4 ≤ (inn A b).card) :
    A d b ∧ A e b ∧ A f b ∧ ∀ ⦃u⦄, A u b → u = c ∨ u = d ∨ u = e ∨ u = f := by
  have h := p.no dc de ce cb ef be fc fb
  have s : inn A b ⊆ {c,d,e,f} := by
    intro a ha
    simpa only [mem_insert,mem_singleton] using h (mem_filter.mp ha).2
  have eq := eq_of_subset_of_card_le s (by
    have h1 := card_insert_le c {d,e,f}
    have h2 := card_insert_le d {e,f}
    have h3 := card_insert_le e {f}
    rw [card_singleton] at h3
    omega)
  have mem : ∀ a ∈ ({c,d,e,f} : Finset V), A a b :=
    fun _ ha => (mem_filter.mp (eq.symm ▸ ha : _ ∈ inn A b)).2
  exact ⟨mem d (by simp), mem e (by simp), mem f (by simp), h⟩

theorem force (dc : A d c) (de : A d e) (ce : c ≠ e) (cb : A c b)
    (be : b ≠ e) (hi : 4 ≤ (inn A b).card) (he : H A e) : A e b ∧ A e c := by
  obtain ⟨f,ef,fc,fb⟩ := get he c b
  obtain ⟨_,eb,_,_⟩ := collision p dc de ce cb ef be fc fb hi
  obtain ⟨g,eg,gb,gf⟩ := get he b f
  refine ⟨eb, ?_⟩
  by_contra n
  have gc : g ≠ c := fun eq => n (eq ▸ eg)
  have fg := (collision p dc de ce cb eg be gc gb hi).2.2.2
  have af := (collision p dc de ce cb ef be fc fb hi).2.2.1
  have o := p.asym
  grind

theorem block (dc : A d c) (de : A d e) (ce : c ≠ e) (hc : H A c) (he : H A e)
    (cb : A c b) (hi : 4 ≤ (inn A b).card) (be : b ≠ e) : False := by
  obtain ⟨eb,ec⟩ := force p dc de ce cb be hi he
  have bc : b ≠ c := by have := p.asym cb; grind
  exact p.asym ec (force p de dc ce.symm eb bc hi hc).2

theorem low (hb : ¬ H A b) : 4 ≤ (inn A b).card := by
  have := p.deg b
  unfold H at hb
  omega

theorem uniq (dc : A d c) (de : A d e) (ce : c ≠ e) (cb : A c b) (ef : A e f)
    (be : b ≠ e) (fc : f ≠ c) (fb : f ≠ b) (nd : ¬ A d b) (hi : 3 ≤ (inn A b).card) :
    A e b ∧ ∀ ⦃u⦄, A u b → u = c ∨ u = e ∨ u = f := by
  have h : ∀ ⦃u⦄, A u b → u = c ∨ u = e ∨ u = f := by
    intro u a
    have := p.no dc de ce cb ef be fc fb a
    grind
  have sub : inn A b ⊆ {c,e,f} := by
    intro u hu
    simpa only [mem_insert,mem_singleton] using h (mem_filter.mp hu).2
  have eq := eq_of_subset_of_card_le sub (by
    have h1 := card_insert_le c {e,f}
    have h2 := card_insert_le e {f}
    rw [card_singleton] at h2
    omega)
  exact ⟨(mem_filter.mp (show e ∈ inn A b by rw [eq]; simp)).2,h⟩

omit p in
theorem two (h : H A d) : ∃ c e, A d c ∧ A d e ∧ c ≠ e := by
  obtain ⟨c,dc,_⟩ := get h d d
  obtain ⟨e,de,ec,_⟩ := get h c c
  exact ⟨c,e,dc,de,ec.symm⟩

theorem noHigh (dc : A d c) (de : A d e) (ce : c ≠ e) (hc : H A c) (he : H A e) : False := by
  let K := fun x => H A x ∧ ∀ y, A x y → H A y
  have good : ∀ ⦃x y z⦄, A x y → A x z → y ≠ z → H A y → H A z → K y := by
    intro x y z xy xz yz hy hz
    refine ⟨hy,fun b yb => ?_⟩
    by_contra bad
    exact block p xy xz yz hy hz yb (low p bad) (by grind)
  have step : ∀ ⦃x y⦄, K x → A x y → K y := by
    intro x y k a
    obtain ⟨z,xz,zy,_⟩ := get k.1 y y
    exact good a xz zy.symm (k.2 y a) (k.2 z xz)
  let S := univ.filter fun b => ∃ x y, K x ∧ A x y ∧ A y b
  have prop : ∀ x ∈ S, K x ∧ (inn A x).card ≤ 3 ∧ S.filter (A x) = out A x := by
    intro b hb
    obtain ⟨_,x,y,k,xy,yb⟩ := mem_filter.mp hb
    have ky := step k xy
    have kb := step ky yb
    refine ⟨kb,?_,?_⟩
    · obtain ⟨z,xz,zy,zb⟩ := get k.1 y b
      by_contra! hi
      exact block p xy xz zy.symm ky.1 (k.2 z xz) yb hi zb.symm
    · ext w
      simp only [out,mem_filter,mem_univ,true_and]
      exact ⟨And.right, fun a => ⟨mem_filter.mpr ⟨mem_univ _,y,b,ky,yb,a⟩,a⟩⟩
  have reg : ∀ x ∈ S, (out A x).card = 3 ∧ (inn A x).card = 3 := by
    have cmp (x) (hx : x ∈ S) :
        (S.filter (fun y => A y x)).card ≤ (inn A x).card :=
      card_le_card (filter_subset_filter _ (subset_univ S))
    have a (x) (hx : x ∈ S) := (prop x hx).1.1
    have eq := (sum_eq_sum_iff_of_le (s := S)
      (f := fun x => (S.filter (fun y => A y x)).card) (g := fun x => (S.filter (A x)).card)
      (fun x hx => (cmp x hx).trans ((prop x hx).2.1.trans (by rw [(prop x hx).2.2]; exact a x hx)))).mp
        (dbl A S).symm
    intro x hx
    have e1 := eq x hx
    rw [(prop x hx).2.2] at e1
    have e2 := cmp x hx
    have e3 : 3 ≤ (out A x).card := a x hx
    have e4 := (prop x hx).2.1
    omega
  have closed {x y} (hx : x ∈ S) (a : A x y) : y ∈ S :=
    (mem_filter.mp (show y ∈ S.filter (A x) by
      rw [(prop x hx).2.2]; exact mem_filter.mpr ⟨mem_univ _,a⟩)).1
  obtain ⟨u,cu,_⟩ := get hc c c
  obtain ⟨v,uv,_⟩ := get ((good dc de ce hc he).2 u cu) u u
  have hv : v ∈ S := mem_filter.mpr ⟨mem_univ _,c,u,good dc de ce hc he,cu,uv⟩
  obtain ⟨i,j,vi,vj,ij⟩ := two (prop v hv).1.1
  obtain ⟨k,vk,ki,kj⟩ := get (prop v hv).1.1 i j
  have hi := closed hv vi
  obtain ⟨b,ib,nb⟩ : ∃ b, A i b ∧ ¬ A v b := by
    by_contra! h
    have ss : out A i ⊆ out A v :=
      fun _ m => mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp m).2⟩
    have eq := eq_of_subset_of_card_le ss (by rw [(reg v hv).1,(reg i hi).1])
    have ii := (mem_filter.mp (show i ∈ out A i by rw [eq]; exact mem_filter.mpr ⟨mem_univ _,vi⟩)).2
    exact p.asym ii ii
  have r := (reg b (closed hi ib)).2.ge
  obtain ⟨f,jf,fi,fb⟩ := get (prop j (closed hv vj)).1.1 i b
  obtain ⟨g,kg,gi,gb⟩ := get (prop k (closed hv vk)).1.1 i b
  obtain ⟨jb,hj⟩ := uniq p vi vj ij ib jf (by grind) fi fb nb r
  obtain ⟨kb,hk⟩ := uniq p vi vk ki.symm ib kg (by grind) gi gb nb r
  have := hj kb
  have := hk jb
  have o := p.asym
  grind

theorem cheap (h : M A x) : ∃ y, A x y ∧ ¬ H A y := by
  by_contra! bad
  obtain ⟨a,xa,_⟩ := getM h x
  obtain ⟨b,xb,ba⟩ := getM h a
  exact noHigh p xb xa ba (bad _ xb) (bad _ xa)

theorem ban (dc : A d c) (de : A d e) (ce : c ≠ e) (cb : A c b) (ef : A e f)
    (be : b ≠ e) (fc : f ≠ c) (fb : f ≠ b) (lb : ¬ H A b) : False := by
  obtain ⟨db,eb,af,_⟩ := collision p dc de ce cb ef be fc fb (low p lb)
  have mb : M A b := by
    have sub : inn A b ⊆ {c,d,e,f} := by
      intro a ha
      simpa only [mem_insert,mem_singleton] using p.no dc de ce cb ef be fc fb (mem_filter.mp ha).2
    have h1 := card_insert_le c {d,e,f}
    have h2 := card_insert_le d {e,f}
    have h3 := card_insert_le e {f}
    rw [card_singleton] at h3
    have := card_le_card sub
    have := p.deg b
    unfold M
    omega
  have o := p.asym
  have hf : H A f := by
    by_contra n
    obtain ⟨z,bz,zf⟩ := getM mb f
    exact o af (collision p de db be.symm ef bz fb (by grind) zf (low p n)).2.1
  obtain ⟨z,bz,lz⟩ := cheap p mb
  have ez := (collision p db de be bz ef (by grind) fb (by grind) (low p lz)).2.1
  exact o bz (collision p dc de ce cb ez be (by grind) (by grind) (low p lb)).2.2.1

theorem tri (dc : A d c) (de : A d e) (ce : c ≠ e) (mc : M A c) (me : M A e)
    (ec : A e c) :
    (∀ z, A e z → M A z → z = c) ∧ (∀ z, A c z → M A z → H A z) ∧
    ¬ H A c ∧ ¬ H A e := by
  have o := p.asym
  have only : ∀ b, A c b → ¬ H A b → ∀ f, A e f → f ≠ c → f = b := by
    intro b cb lb f ef fc
    by_contra fb
    exact ban p dc de ce cb ef (by grind) fc fb lb
  obtain ⟨b,cb,lb⟩ := cheap p mc
  obtain ⟨f,ef,fc⟩ := getM me c
  have eq := only b cb lb f ef fc
  subst f
  obtain ⟨h,ch,hb⟩ := getM mc b
  have rich : ∀ z, A c z → z ≠ b → H A z := by
    intro z cz zb
    by_contra lz
    exact zb (only z cz lz b ef fc).symm
  have hh := rich h ch hb
  have nb : ¬ M A b := by
    intro mb
    obtain ⟨z,bz,lz⟩ := cheap p mb
    exact ban p ef ec fc bz ch (by grind) hb (by grind) lz
  refine ⟨?_,?_,?_,?_⟩
  · intro z ez mz
    by_contra n
    exact nb ((only b cb lb z ez n) ▸ mz)
  · intro z cz mz
    exact rich z cz (by grind)
  · intro hc
    obtain ⟨z,cz,zb,zh⟩ := get hc b h
    exact noHigh p cz ch zh (rich z cz zb) hh
  · intro he
    obtain ⟨z,ez,zc,zb⟩ := get he c b
    exact zb (only b cb lb z ez zc)

theorem adj (dc : A d c) (de : A d e) (ce : c ≠ e) (mc : M A c) (me : M A e) :
    A c e ∨ A e c := by
  by_contra! n
  obtain ⟨b,cb,lb⟩ := cheap p mc
  obtain ⟨f,ef,fb⟩ := getM me b
  exact ban p dc de ce cb ef (by grind) (by grind) fb lb

theorem child (dc : A d c) (de : A d e) (ce : c ≠ e) (mc : M A c) (me : M A e) :
    ¬ H A c ∧ ∀ x y, A c x → A c y → M A x → M A y → x = y := by
  rcases adj p dc de ce mc me with a | a
  · obtain ⟨h,_,_,l⟩ := tri p de dc ce.symm me mc a
    exact ⟨l,fun x y cx cy mx my => (h x cx mx).trans (h y cy my).symm⟩
  · obtain ⟨_,h,l,_⟩ := tri p dc de ce mc me a
    exact ⟨l,fun x y cx cy mx my => by
      by_contra n
      exact noHigh p cx cy n (h x cx mx) (h y cy my)⟩

theorem cap (dc : A d c) (de : A d e) (ce : c ≠ e) (mc : M A c) (me : M A e)
    (ec : A e c) (dz : A d z) (mz : M A z) : z = c ∨ z = e := by
  by_contra! n
  have nz := (child p dz dc n.1 mz mc).1
  have nc := (child p dc de ce mc me).1
  have ne := (child p de dc ce.symm me mc).1
  have h := (tri p dc de ce mc me ec).2.1
  rcases adj p dz dc n.1 mz mc with zc | cz
  · rcases adj p dz de n.2 mz me with ze | ez
    · exact ce ((child p dz dc n.1 mz mc).2 c e zc ze mc me)
    · exact n.1 ((tri p dc de ce mc me ec).1 z ez mz)
  exact nz (h z cz mz)

set_option maxHeartbeats 1400000 in
theorem three : Col A (univ.filter (M A)) 3 := by
  by_contra bad
  obtain ⟨D,sub,non,_,deg⟩ := crit (fun _ _ a => p.asym a) bad
  have m : ∀ x ∈ D, M A x := fun _ h => (mem_filter.mp (sub h)).2
  let N := fun x => D.filter (A x)
  let I := fun x => (D.filter (fun y => A y x)).card
  let w := fun x => if 2 ≤ (N x).card then 1 else 0
  let W := fun x => ∑ y ∈ N x, w y
  have pair {x} (h : 2 ≤ (N x).card) :
      ∃ c e, c ∈ D ∧ e ∈ D ∧ A x c ∧ A x e ∧ c ≠ e ∧ A e c ∧
      N x = {c,e} ∧ w c = 0 ∧ w e = 0 := by
    have mk {c e} (cx : c ∈ N x) (ex : e ∈ N x) (ce : c ≠ e) (ec : A e c) :
        N x = {c,e} ∧ w c = 0 := by
      obtain ⟨cd,dc⟩ := mem_filter.mp cx
      obtain ⟨ed,de⟩ := mem_filter.mp ex
      constructor
      · apply Subset.antisymm
        · intro z hz
          obtain ⟨zd,dz⟩ := mem_filter.mp hz
          simpa only [mem_insert,mem_singleton] using cap p dc de ce (m c cd) (m e ed) ec dz (m z zd)
        · exact insert_subset cx (singleton_subset_iff.mpr ex)
      · have t : (N c).card ≤ 1 := by
          refine card_le_one.mpr ?_
          intro u hu v hv
          obtain ⟨ud,cu⟩ := mem_filter.mp hu
          obtain ⟨vd,cv⟩ := mem_filter.mp hv
          exact (child p dc de ce (m c cd) (m e ed)).2 u v cu cv (m u ud) (m v vd)
        exact if_neg (by omega)
    have both {c e} (cx : c ∈ N x) (ex : e ∈ N x) (ce : c ≠ e) (ec : A e c) :
        N x = {c,e} ∧ w c = 0 ∧ w e = 0 := by
      obtain ⟨q,r⟩ := mk cx ex ce ec
      have t : N e ⊆ {c} := by
        intro z hz
        obtain ⟨zd,ez⟩ := mem_filter.mp hz
        obtain ⟨cd,dc⟩ := mem_filter.mp cx
        obtain ⟨ed,de⟩ := mem_filter.mp ex
        exact mem_singleton.mpr ((tri p dc de ce (m c cd) (m e ed) ec).1 z ez (m z zd))
      have := card_le_card t
      rw [card_singleton] at this
      exact ⟨q,r,if_neg (by omega)⟩
    obtain ⟨c,cx,e,ex,ce⟩ := one_lt_card.mp h
    obtain ⟨cd,dc⟩ := mem_filter.mp cx
    obtain ⟨ed,de⟩ := mem_filter.mp ex
    rcases adj p dc de ce (m c cd) (m e ed) with a | a
    · exact ⟨e,c,ed,cd,de,dc,ce.symm,a,both ex cx ce.symm a⟩
    exact ⟨c,e,cd,ed,dc,de,ce,a,both cx ex ce a⟩
  have small (x) (h : 2 ≤ (N x).card) : (N x).card = 2 ∧ W x = 0 := by
    obtain ⟨c,e,_,_,_,_,ce,_,q,r,s⟩ := pair h
    simp [W,q,ce,r,s]
  have bound (x) : (N x).card + W x ≤ 2 := by
    by_cases h : 2 ≤ (N x).card
    · rw [(small x h).1,(small x h).2]
    have z : W x ≤ ∑ _y ∈ N x, 1 :=
      sum_le_sum fun y _ => by dsimp [w]; split <;> omega
    rw [sum_const,smul_eq_mul,mul_one] at z
    omega
  have comp (x) (hx : x ∈ D) : (N x).card ≤ 1 + I x * w x := by
    have g : 3 ≤ (N x).card + I x := deg x hx
    dsimp only [w]
    split
    next h => rw [mul_one]; have := small x h; omega
    next => omega
  have bal : ∑ x ∈ D, W x = ∑ x ∈ D, I x * w x := by
    simp only [W,N,I,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter,sum_const,smul_eq_mul]
  have base : ∑ x ∈ D, 3 ≤ ∑ x ∈ D, ((N x).card + I x) := sum_le_sum deg
  have eq : ∑ x ∈ D, (N x).card = ∑ x ∈ D, I x := dbl A D
  have a := sum_le_sum (s := D) comp
  have b := sum_le_sum (s := D) (fun x _ => bound x)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at a b base
  have tight := (sum_eq_sum_iff_of_le (s := D) (f := fun x => (N x).card + W x)
      (g := fun _ => 2) (fun x _ => bound x)).mp (by
        rw [sum_add_distrib,sum_const,smul_eq_mul]; omega)
  obtain ⟨x,hx,h⟩ : ∃ x ∈ D, 2 ≤ (N x).card := by
    by_contra! k
    have z : ∑ x ∈ D, (N x).card ≤ ∑ _x ∈ D, 1 :=
      sum_le_sum fun x hx => by have := k x hx; omega
    rw [sum_const,smul_eq_mul] at z
    have := card_pos.mpr non
    omega
  obtain ⟨c,e,cd,ed,_,_,_,ec,_,r,s⟩ := pair h
  have t := tight e ed
  have one : (N e).card ≤ 1 := by
    dsimp only [w] at s
    split at s <;> omega
  have j : N e = {c} := eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,ec⟩)) (by rw [card_singleton]; exact one) |>.symm
  simp [W,j,r] at t

theorem six : Col A univ 6 := by
  have l : Col A (univ.filter fun x => ¬ M A x) 3 := by
    by_contra bad
    obtain ⟨B,s,ne,_,g⟩ := crit (fun _ _ a => p.asym a) bad
    have a : ∑ x ∈ B, (B.filter (A x)).card ≤ ∑ _x ∈ B, 1 := by
      refine sum_le_sum fun x hx => ?_
      have h : ¬ 2 ≤ (out A x).card := (mem_filter.mp (s hx)).2
      have j : (B.filter (A x)).card ≤ (out A x).card :=
        card_le_card (filter_subset_filter _ (subset_univ B))
      omega
    have b : ∑ _x ∈ B, 3 ≤ ∑ x ∈ B, ((B.filter (A x)).card +
        (B.filter (fun y => A y x)).card) := sum_le_sum g
    rw [sum_const,smul_eq_mul] at a
    rw [sum_add_distrib,← dbl A B,sum_const,smul_eq_mul] at b
    have := card_pos.mpr ne
    omega
  exact glue (p := M A) (three p) l

omit p
omit [Fintype V] in
theorem restrictCard (B : Finset V) (q : V → Prop) :
    (B.filter q).card = (univ.filter (fun y : ↥B => q y.val)).card := by
  symm
  refine card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨y.property,(mem_filter.mp hy).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro y hy
    obtain ⟨m,h⟩ := mem_filter.mp hy
    exact ⟨⟨y,m⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem color (o : ∀ x y, A x y → ¬ A y x) (no : Avoid A) : Col A univ 6 := by
  by_contra bad
  obtain ⟨B,_,_,notCol,deg⟩ := crit o bad
  let R := fun x y : ↥B => A x.val y.val
  have hp : Hyp R := by
    refine ⟨fun _ _ a => o _ _ a,?_,?_⟩
    · intro x
      have h := deg x.val x.property
      rw [restrictCard B (A x.val),restrictCard B (fun y => A y x.val)] at h
      exact h
    · intro d c e b f dc de ce cb ef be fc fb a ab
      have h := no dc de (fun h => ce (Subtype.ext h)) cb ef
        (fun h => be (Subtype.ext h)) (fun h => fc (Subtype.ext h)) (fun h => fb (Subtype.ext h)) ab
      exact h.imp Subtype.ext (Or.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
  obtain ⟨g,l,pr⟩ := six hp
  apply notCol
  refine ⟨fun x => if h : x ∈ B then g ⟨x,h⟩ else 0,?_,?_⟩
  · intro x hx
    simp only [dif_pos hx]
    exact l _ (mem_univ _)
  · intro x hx y hy a
    simp only [dif_pos hx,dif_pos hy]
    exact pr ⟨x,hx⟩ (mem_univ _) ⟨y,hy⟩ (mem_univ _) a

def Has122 (A : V → V → Prop) : Prop :=
  ∃ a b c d e f, [a,b,c,d,e,f].Nodup ∧ A a b ∧ A c b ∧ A d c ∧ A d e ∧ A e f

theorem extract (o : ∀ x y, A x y → ¬ A y x) (bad : ¬ Col A univ 6) : Has122 A := by
  by_contra no
  apply bad
  apply color o
  intro d c e b f dc de ce cb ef be fc fb a ab
  by_contra n
  apply no
  refine ⟨a,b,c,d,e,f,?_,ab,cb,dc,de,ef⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  grind

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
theorem path122 (D : Digraph V) (chi : (7 : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ a b c d e f, [a,b,c,d,e,f].Nodup ∧ D.Adj a b ∧ D.Adj c b ∧ D.Adj d c ∧
      D.Adj d e ∧ D.Adj e f := by
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ D.Adj x y ∧ x ≠ y ∧ (D.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (6) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → D.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : D.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel D.Adj).Colorable (6) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 7 ≤ 6 := by exact_mod_cast le
    omega
  obtain ⟨a,b,c,d,e,f,nd,ab,cb,dc,de,ef⟩ := extract o high
  exact ⟨a,b,c,d,e,f,nd,((hA _ _).mp ab).1,((hA _ _).mp cb).1,
    ((hA _ _).mp dc).1,((hA _ _).mp de).1,((hA _ _).mp ef).1⟩

/-- The reversed orientation, using the same underlying simple graph. -/
theorem dual122 (D : Digraph V) (chi : (7 : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ a b c d e f, [a,b,c,d,e,f].Nodup ∧ D.Adj b a ∧ D.Adj b c ∧ D.Adj c d ∧
      D.Adj e d ∧ D.Adj f e := by
  let R : Digraph V := ⟨fun x y => D.Adj y x⟩
  have eq : fromRel R.Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  exact path122 R (by rw [eq]; exact chi)

end OBPath
end OBSeven
