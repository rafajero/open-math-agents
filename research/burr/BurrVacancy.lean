import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Hall.Finite

/-!
# A one-hole obstruction for injective assignments with incidence constraints

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, December 2026.

The assigned sites may change, as may the charged sites. Permitted values for
the hole depend on all current incidences. A strict cardinal budget is imposed
on the set of charged sites, never on a count of moves.

For a fixed partial assignment with role u missing, if there is no full
assignment, there is a nonempty H containing u such that every candidate in
every H-state is occupied inside H. For each proper G inside H containing u,
some G-state admits an actual move into an exterior site of H. On the
original support the union of all H-offers consists of exactly |H|-1 sites.
The state-specific bound also applies when new sites are used.

This is a necessary obstruction. Existence of a global assignment does not
require that a particular frozen exterior be extendible.
-/

namespace BurrVacancy
open Finset
open scoped Classical

variable {ι V : Type} [DecidableEq ι] {D H G E : Finset ι} {S N : Finset V} {ρ : ℕ}
variable {L : ι → V → Prop} {B : ι → ι → V → V → Prop}
variable {u i j : ι} {e f : ι → V} {w : V}

/-- A placement on the retained roles. The binary conditions may be directed. -/
def Fit (L : ι → V → Prop) (B : ι → ι → V → V → Prop)
    (S N : Finset V) (ρ : ℕ) (D : Finset ι) (f : ι → V) :=
  (∀ i ∈ D, f i ∈ S ∧ L i (f i)) ∧ Set.InjOn f D ∧
  (∀ i ∈ D, ∀ j ∈ D, i ≠ j → B i j (f i) (f j)) ∧ (N ∩ D.image f).card < ρ

def State (L : ι → V → Prop) (B : ι → ι → V → V → Prop)
    (S N : Finset V) (ρ : ℕ) (D : Finset ι) (f : ι → V)
    (H : Finset ι) (i : ι) (e : ι → V) :=
  i ∈ H ∧ Fit L B S N ρ (D.erase i) e ∧ ∀ j ∈ D \ H, e j = f j

/-- This test checks both directions against the current neighbors. An
occupied site is tested before its occupant is displaced. -/
noncomputable def Options (L : ι → V → Prop) (B : ι → ι → V → V → Prop)
    (S N : Finset V) (ρ : ℕ) (D : Finset ι) (i : ι) (e : ι → V) :=
  S.filter fun w => L i w ∧
    (∀ j ∈ D.erase i, B i j w (e j) ∧ B j i (e j) w) ∧
    (N ∩ insert w ((D.erase i).image e)).card < ρ

def Closed (L : ι → V → Prop) (B : ι → ι → V → V → Prop)
    (S N : Finset V) (ρ : ℕ) (D : Finset ι) (f : ι → V) (H : Finset ι) :=
  ∀ i e, State L B S N ρ D f H i e → Options L B S N ρ D i e ⊆ (H.erase i).image e

theorem State.up (m : State L B S N ρ D f G i e) (inc : G ⊆ H) :
    State L B S N ρ D f H i e :=
  ⟨inc m.1,m.2.1,fun _ h => m.2.2 _ (mem_sdiff.mpr
    ⟨(mem_sdiff.mp h).1,fun t => (mem_sdiff.mp h).2 (inc t)⟩)⟩

theorem Fit.place (m : Fit L B S N ρ (D.erase i) e)
    (opt : w ∈ Options L B S N ρ D i e)
    (sub : E ⊆ D.erase i) (free : w ∉ E.image e) :
    ∃ d, Fit L B S N ρ (insert i E) d ∧ d i = w ∧ ∀ j ∈ E, d j = e j := by
  obtain ⟨s,l,b,c⟩ := mem_filter.mp opt
  let d := fun j => if j = i then w else e j
  have di : d i = w := if_pos rfl
  have eq (j) (u : j ∈ E) : d j = e j := if_neg (mem_erase.mp (sub u)).1
  have ne (j) (u : j ∈ E) : w ≠ e j :=
    fun v => free (mem_image.mpr ⟨j,u,v.symm⟩)
  refine ⟨d,⟨?_,?_,?_,lt_of_le_of_lt (card_le_card (inter_subset_inter Subset.rfl ?_)) c⟩,di,eq⟩
  · intro j hj
    rcases mem_insert.mp hj with z|z
    · subst j; rw [di]; exact ⟨s,l⟩
    rw [eq j z]
    exact m.1 j (sub z)
  · intro j hj a ha t
    rcases mem_insert.mp hj with rfl|x <;> rcases mem_insert.mp ha with rfl|y
    · rfl
    · rw [di,eq a y] at t; exact (ne a y t).elim
    · rw [eq j x,di] at t; exact (ne j x t.symm).elim
    · rw [eq j x,eq a y] at t; exact m.2.1 (sub x) (sub y) t
  · intro j hj a ha t
    rcases mem_insert.mp hj with rfl|x <;> rcases mem_insert.mp ha with rfl|y
    · exact (t rfl).elim
    · rw [di,eq a y]; exact (b a (sub y)).1
    · rw [eq j x,di]; exact (b j (sub x)).2
    · rw [eq j x,eq a y]; exact m.2.2.1 j (sub x) a (sub y) t
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  rcases mem_insert.mp hj with h|h
  · subst j; exact mem_insert.mpr (.inl di)
  exact mem_insert_of_mem (mem_image.mpr ⟨j,sub h,(eq j h).symm⟩)

theorem fullClosed (no : ¬∃ d, Fit L B S N ρ D d) (f : ι → V) :
    Closed L B S N ρ D f D := by
  intro i e v w m
  by_contra n
  obtain ⟨d,t,_⟩ := v.2.1.place m Subset.rfl n
  rw [insert_erase v.1] at t
  exact no ⟨d,t⟩

theorem State.trade (m : State L B S N ρ D f G i e) (sub : G ⊆ D) (hj : j ∈ D \ G)
    (t : f j ∈ Options L B S N ρ D i e) :
    ∃ d, State L B S N ρ D f (insert j G) j d ∧ d i = f j ∧
      ∀ a ∈ (D.erase i).erase j, d a = e a := by
  obtain ⟨mj,n⟩ := mem_sdiff.mp hj
  have ne : j ≠ i := fun u => n (u.symm ▸ m.1)
  have mi := sub m.1
  have j0 := mem_erase.mpr ⟨ne,mj⟩
  have free : f j ∉ ((D.erase i).erase j).image e := by
    intro eq
    obtain ⟨a,ma,ea⟩ := mem_image.mp eq
    obtain ⟨z,v⟩ := mem_erase.mp ma
    exact z (m.2.1.2.1 v j0 (ea.trans (m.2.2 j hj).symm))
  obtain ⟨d,r,di,agr⟩ := m.2.1.place t (erase_subset _ _) free
  have eq : insert i ((D.erase i).erase j) = D.erase j := by
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨ne.symm,mi⟩)]
  rw [eq] at r
  refine ⟨d,⟨mem_insert_self _ _,r,?_⟩,di,agr⟩
  intro a ma
  obtain ⟨s,n⟩ := mem_sdiff.mp ma
  have z : a ∉ G := fun w => n (mem_insert_of_mem w)
  exact (agr a (mem_erase.mpr ⟨fun u => n (mem_insert.mpr (.inl u)),
    mem_erase.mpr ⟨fun u => z (u.symm ▸ m.1),s⟩⟩)).trans
    (m.2.2 _ (mem_sdiff.mpr ⟨s,z⟩))

/-- Every strict subfamily containing u can open a previously fixed role.
An iteration may first rearrange the currently open roles. -/
def Opens (L : ι → V → Prop) (B : ι → ι → V → V → Prop)
    (S N : Finset V) (ρ : ℕ) (D : Finset ι) (f : ι → V) (u : ι) (H : Finset ι) :=
  ∀ G ⊂ H, u ∈ G →
    ∃ j ∈ H \ G, ∃ i e, State L B S N ρ D f G i e ∧
      f j ∈ Options L B S N ρ D i e ∧
      ∃ d, State L B S N ρ D f (insert j G) j d ∧ d i = f j ∧
        ∀ a ∈ (D.erase i).erase j, d a = e a

theorem closedCore (no : ¬∃ d, Fit L B S N ρ D d) (f : ι → V) (hu : u ∈ D) :
    ∃ H ⊆ D, u ∈ H ∧ Closed L B S N ρ D f H ∧ Opens L B S N ρ D f u H := by
  let F := D.powerset.filter fun G => u ∈ G ∧ Closed L B S N ρ D f G
  obtain ⟨H,m,opt⟩ := exists_min_image F Finset.card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hu,fullClosed no f⟩⟩
  obtain ⟨s,h,b⟩ := mem_filter.mp m
  have sub := mem_powerset.mp s
  refine ⟨H,sub,h,b,?_⟩
  intro G z l
  have fail : ¬Closed L B S N ρ D f G := fun a =>
    (card_lt_card z).not_ge (opt G (mem_filter.mpr ⟨mem_powerset.mpr (z.1.trans sub),l,a⟩))
  unfold Closed at fail
  push Not at fail
  obtain ⟨i,e,v,t⟩ := fail
  obtain ⟨w,good,out⟩ := not_subset.mp t
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (b i e (v.up z.1) good)
  obtain ⟨ne,jh⟩ := mem_erase.mp hj
  have jg : j ∉ G := fun q => out (mem_image_of_mem _ (mem_erase.mpr ⟨ne,q⟩))
  have jd := mem_sdiff.mpr ⟨sub jh,jg⟩
  rw [v.2.2 j jd] at good
  exact ⟨j,mem_sdiff.mpr ⟨jh,jg⟩,i,e,v,good,v.trade (z.1.trans sub) jd good⟩

noncomputable def Original (L : ι → V → Prop) (B : ι → ι → V → V → Prop)
    (S N : Finset V) (ρ : ℕ) (D : Finset ι) (f : ι → V) (u : ι) (H : Finset ι) :=
  ((D.erase u).image f).filter fun w =>
    ∃ i e, State L B S N ρ D f H i e ∧ w ∈ Options L B S N ρ D i e

theorem Closed.original (c : Closed L B S N ρ D f H) (o : Opens L B S N ρ D f u H)
    (sub : H ⊆ D) (hu : u ∈ H) :
    Original L B S N ρ D f u H = (H.erase u).image f := by
  ext w
  constructor
  · intro t
    obtain ⟨m,i,e,v,z⟩ := mem_filter.mp t
    obtain ⟨j,mj,rfl⟩ := mem_image.mp m
    obtain ⟨n,a⟩ := mem_erase.mp mj
    by_cases h : j ∈ H
    · exact mem_image_of_mem _ (mem_erase.mpr ⟨n,h⟩)
    obtain ⟨b,mb,t⟩ := mem_image.mp (c _ _ v z)
    obtain ⟨bi,bh⟩ := mem_erase.mp mb
    have ji : j ≠ i := fun r => h (r.symm ▸ v.1)
    have bj := v.2.1.2.1 (mem_erase.mpr ⟨bi,sub bh⟩) (mem_erase.mpr ⟨ji,a⟩)
      (t.trans (v.2.2 _ (mem_sdiff.mpr ⟨a,h⟩)).symm)
    exact (h (bj ▸ bh)).elim
  intro t
  obtain ⟨j,mj,rfl⟩ := mem_image.mp t
  obtain ⟨ne,m⟩ := mem_erase.mp mj
  obtain ⟨x,z,i,e,v,t,_⟩ := o (H.erase j) (erase_ssubset m) (mem_erase.mpr ⟨ne.symm,hu⟩)
  obtain ⟨r,b⟩ := mem_sdiff.mp z
  have xj : x = j := of_not_not fun a => b (mem_erase.mpr ⟨a,r⟩)
  subst x
  exact mem_filter.mpr ⟨mem_image_of_mem f (mem_erase.mpr ⟨ne,sub m⟩),
    i,e,v.up (erase_subset _ _),t⟩

/-- The first state is an actual partial placement. Every allowed replacement
of any state is internal. Only the union restricted to old sites has the
stated exact cardinality. -/
theorem deficit (no : ¬∃ d, Fit L B S N ρ D d) (hu : u ∈ D)
    (seed : Fit L B S N ρ (D.erase u) f) :
    ∃ H ⊆ D, u ∈ H ∧ State L B S N ρ D f H u f ∧
      Closed L B S N ρ D f H ∧ Opens L B S N ρ D f u H ∧
      Original L B S N ρ D f u H = (H.erase u).image f ∧
      (Original L B S N ρ D f u H).card+1 = H.card ∧
      ∀ i e, State L B S N ρ D f H i e → (Options L B S N ρ D i e).card < H.card := by
  obtain ⟨H,s,m,c,o⟩ := closedCore no f hu
  have eq := c.original o s m
  refine ⟨H,s,m,⟨m,seed,fun _ _ => rfl⟩,c,o,eq,?_,?_⟩
  · have sm := erase_subset_erase u s
    have inj : Set.InjOn f (H.erase u) := fun _ a _ b => seed.2.1 (sm a) (sm b)
    rw [eq,card_image_of_injOn inj,card_erase_add_one m]
  intro i e v
  exact lt_of_le_of_lt ((card_le_card (c _ _ v)).trans card_image_le)
    (card_lt_card (erase_ssubset v.1))

end BurrVacancy
