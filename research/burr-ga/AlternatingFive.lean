import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
/-! Alternating paths with five vertices.
Rafael Jerônimo de Lima e Silva (@rafajero) and Codex.

In an asymmetric finite relation, assume both semidegrees are at least two
and each direction reaches degree three somewhere. If an alternating orientation
is absent, there is a vertex with at most two predecessors x,b, where all
predecessors of b are also predecessors of x or equal x.
The last two theorems give the contrapositive for both orientations.
The finite set need not induce a tournament. -/
namespace AlternatingFive
open Finset
open scoped Classical
variable {V : Type} {S : V → V → Prop} {A : Finset V} {x a b c y : V}
def goes (S : V → V → Prop) (k : Bool) (x y : V) := if k then S x y else S y x
def line (S : V → V → Prop) (A : Finset V) (a b c d : Bool) :=
  ∃ x y z t u, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ t ∈ A ∧ u ∈ A ∧
    goes S a x y ∧ goes S b y z ∧ goes S c z t ∧ goes S d t u ∧ [x,y,z,t,u].Nodup
def Deny (S : V → V → Prop) (A : Finset V) :=
  ∀ x ∈ A, ∀ a ∈ A, ∀ b ∈ A, ∀ y ∈ A, ∀ t ∈ A,
    S x a → S x b → S y a → S y t → x ≠ y → a ≠ b → a ≠ t →
    b = y ∨ t = x ∨ b = t

def Extra (S : V → V → Prop) (A : Finset V) :=
  ∀ x ∈ A, ∀ y : V, ∃ z ∈ A, S x z ∧ z ≠ y

theorem deny (o : ∀ i j, S i j → ¬S j i) (no : ¬line S A false true false true) :
    Deny S A := by
  intro x mx a ma b mb y my t mt xa xb ya yt xy ab att
  by_contra! h
  have ne (u v) (e : S u v) : u ≠ v := by rintro rfl; exact o _ _ e e
  exact no ⟨b,x,a,y,t,mb,mx,ma,my,mt,xb,xa,ya,yt,by
    simp [Ne.symm (ne _ _ xb),Ne.symm ab,h.1,h.2.2,ne _ _ xa,xy,Ne.symm h.2.1,
      Ne.symm (ne _ _ ya),att,ne _ _ yt]⟩

structure Fan (S : V → V → Prop) (A : Finset V) (x a b c : V) : Prop where
  mx : x ∈ A
  ma : a ∈ A
  mb : b ∈ A
  mc : c ∈ A
  xa : S x a
  xb : S x b
  xc : S x c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

theorem Fan.swap (f : Fan S A x a b c) : Fan S A x b a c :=
  ⟨f.mx,f.mb,f.ma,f.mc,f.xb,f.xa,f.xc,f.ab.symm,f.bc,f.ac⟩
theorem Fan.flip (f : Fan S A x a b c) : Fan S A x a c b :=
  ⟨f.mx,f.ma,f.mc,f.mb,f.xa,f.xc,f.xb,f.ac,f.ab,f.bc.symm⟩

theorem Fan.outside (f : Fan S A x a b c) (no : Deny S A)
    (my : y ∈ A) (ya : S y a) (xy : x ≠ y) (by' : b ≠ y) (cy : c ≠ y)
    (t) (mt : t ∈ A) (yt : S y t) : t = a ∨ t = x := by
  by_cases e : t = a
  · exact .inl e
  have l := no x f.mx a f.ma b f.mb y my t mt f.xa f.xb ya yt xy f.ab (Ne.symm e)
  have r := no x f.mx a f.ma c f.mc y my t mt f.xa f.xc ya yt xy f.ac (Ne.symm e)
  have := f.bc
  grind only

theorem Fan.inside (f : Fan S A x a b c) (o : ∀ i j, S i j → ¬S j i)
    (no : Deny S A) (ba : S b a) (t) (mt : t ∈ A) (bt : S b t) : t = a ∨ t = c := by
  by_cases e : t = a
  · exact .inl e
  have xb : x ≠ b := by rintro rfl; exact o _ _ f.xb f.xb
  have l := no x f.mx a f.ma c f.mc b f.mb t mt f.xa f.xc ba bt xb f.ac (Ne.symm e)
  have := f.bc
  have h : t ≠ x := by rintro rfl; exact o _ _ f.xb bt
  grind only

theorem Fan.twoOut (f : Fan S A x a b c) (o : ∀ i j, S i j → ¬S j i)
    (no : Deny S A) (out : Extra S A) {z : V}
    (my : y ∈ A) (ya : S y a) (xy : x ≠ y) (by' : b ≠ y) (cy : c ≠ y)
    (mz : z ∈ A) (zb : S z b) (xz : x ≠ z) (az : a ≠ z) (cz : c ≠ z) : False := by
  obtain ⟨t,mt,yt,ta⟩ := out y my a
  have tx := (f.outside no my ya xy by' cy t mt yt).resolve_left ta
  subst t
  obtain ⟨u,mu,zu,ub⟩ := out z mz b
  have ux := (f.swap.outside no mz zb xz az cz u mu zu).resolve_left ub
  subst u
  have yz : y ≠ z := by
    rintro rfl
    have bx := (f.outside no my ya xy by' cy b f.mb zb).resolve_left f.ab.symm
    subst b
    exact o _ _ f.xb f.xb
  have ne (u v) (e : S u v) : u ≠ v := by rintro rfl; exact o _ _ e e
  have l := no y my x f.mx a f.ma z mz b f.mb yt ya zu zb yz (ne _ _ f.xa) (ne _ _ f.xb)
  exact l.elim az (fun h => h.elim by' f.ab)

theorem Fan.trap (f : Fan S A x a b c) (o : ∀ i j, S i j → ¬S j i)
    (no : Deny S A) (out : Extra S A) (inn : Extra (fun i j => S j i) A)
    (ba : S b a) :
    (∀ t ∈ A, S t a → t = x ∨ t = b) ∧ (∀ t ∈ A, S t b → S t x ∨ t = x) ∧
    ∃ y ∈ A, (∀ t ∈ A, S y t → t = x ∨ t = b) ∧ (∀ t ∈ A, S b t → S x t) := by
  obtain ⟨d,md,bd,da⟩ := out b f.mb a
  have dc := (f.inside o no ba d md bd).resolve_left da
  subst d
  have Y (t) (mt : t ∈ A) (tb : S t b) (tx : t ≠ x) :
      ∀ u ∈ A, S t u → u = x ∨ u = b := by
    have an : a ≠ t := by rintro rfl; exact o _ _ ba tb
    have cn : c ≠ t := by rintro rfl; exact o _ _ bd tb
    intro u mu e
    exact (f.swap.outside no mt tb tx.symm an cn u mu e).symm
  obtain ⟨z,mz,zb,zx⟩ := inn b f.mb x
  refine ⟨?_,?_,z,mz,Y _ mz zb zx,?_⟩
  · intro t mt ta
    by_cases l : t = x
    · exact .inl l
    by_cases r : t = b
    · exact .inr r
    have ct : c ≠ t := by
      rintro rfl
      obtain ⟨i,mi,ti,ia⟩ := out c f.mc a
      have ib := (f.flip.inside o no ta i mi ti).resolve_left ia
      subst i
      exact o _ _ bd ti
    exact (f.twoOut o no out mt ta (Ne.symm l) (Ne.symm r) ct mz zb zx.symm
      (by rintro rfl; exact o _ _ ba zb) (by rintro rfl; exact o _ _ bd zb)).elim
  · intro t mt tb
    by_cases h : t = x
    · exact .inr h
    obtain ⟨u,mu,tu,ub⟩ := out t mt b
    have ux := (Y t mt tb h u mu tu).resolve_right ub
    subst u
    exact .inl tu
  · intro t mt bt
    rcases f.inside o no ba t mt bt with rfl|rfl
    · exact f.xa
    · exact f.xc

def Defect (S : V → V → Prop) (A : Finset V) :=
  ∃ a ∈ A, ∃ x b, (∀ t ∈ A, S t a → t = x ∨ t = b) ∧
      ∀ t ∈ A, S t b → S t x ∨ t = x

theorem findTrap (o : ∀ i j, S i j → ¬S j i) (no : Deny S A)
    (out : Extra S A) (inn : Extra (fun i j => S j i) A)
    (rich : ∃ x ∈ A, 3 ≤ (A.filter (S x)).card) :
    ∃ x a b c, Fan S A x a b c ∧ S b a := by
  obtain ⟨x,mx,sz⟩ := rich
  let B := A.filter (S x)
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < B.card from by unfold B; omega)
  obtain ⟨c,hc,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < B.card from
      lt_of_le_of_lt (card_insert_le ..) (by rw [card_singleton]; exact sz))
  simp only [mem_insert,mem_singleton,not_or] at n
  obtain ⟨ma,xa⟩ := mem_filter.mp ha
  obtain ⟨mb,xb⟩ := mem_filter.mp hb
  obtain ⟨mc,xc⟩ := mem_filter.mp hc
  have f : Fan S A x a b c := ⟨mx,ma,mb,mc,xa,xb,xc,ab,Ne.symm n.1,Ne.symm n.2⟩
  obtain ⟨y,my,ya,yx⟩ := inn a ma x
  obtain ⟨z,mz,zb,zx⟩ := inn b mb x
  by_cases l : b = y
  · subst y; exact ⟨_,_,_,_,f,ya⟩
  by_cases r : c = y
  · subst y; exact ⟨_,_,_,_,f.flip,ya⟩
  by_cases s : a = z
  · subst z; exact ⟨_,_,_,_,f.swap,zb⟩
  by_cases t : c = z
  · subst z; exact ⟨_,_,_,_,f.swap.flip,zb⟩
  exact (f.twoOut o no out my ya yx.symm l r mz zb zx.symm s t).elim


theorem alternatingOut (o : ∀ i j, S i j → ¬S j i)
    (u : Extra S A) (i : Extra (fun a b => S b a) A)
    (rich : ∃ x ∈ A, 3 ≤ (A.filter (S x)).card) (ok : ¬Defect S A) :
    line S A false true false true := by
  by_contra n
  have d := deny o n
  obtain ⟨x,a,b,c,f,ba⟩ := findTrap o d u i rich
  obtain ⟨l,r,_⟩ := f.trap o d u i ba
  exact ok ⟨a,f.ma,x,b,l,r⟩

theorem alternatingIn (asym : ∀ i j, S i j → ¬S j i)
    (u : Extra S A) (i : Extra (fun a b => S b a) A)
    (rich : ∃ x ∈ A, 3 ≤ (A.filter (fun y => S y x)).card) (ok : ¬Defect S A) :
    line S A true false true false := by
  by_contra n
  have o : ∀ i j, S j i → ¬S i j := fun i j => asym j i
  have d : Deny (fun i j => S j i) A := deny o n
  obtain ⟨x,a,b,c,f,ba⟩ := findTrap o d i u rich
  obtain ⟨_,_,y,my,l,r⟩ := f.trap o d i u ba
  exact ok ⟨y,my,x,b,l,fun t mt z => .inl (r t mt z)⟩
end AlternatingFive
