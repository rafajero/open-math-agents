import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Splitting a vertex to repair repeated leaf parents in a tree packing
Erdős 743, E743-P1. Credit: @rafajero. Context: @davmy #1128883,
@PanPapag #163146 and @minimumnz #2537794 on Left to Solve.
Sufficient condition only. The unrestricted problem remains open here.
Related project ideas: XG01, DR10 (shared lists), RI02–03 (reachability).

Remove one leaf from each tree. Suppose the remaining cores already pack
on the old host, with b ≥ 1 parents at x and the other parents distinct.
There are b-1 unmarked ordinary vertices if the host has size n-1.
If each of these vertices is outside every core marked at x, commonHoles
packs the original trees. splitPacking allows nonidentical lists. singleHole
tests a *specified* extra recipient when b = 2. It concerns a fixed layout
and the prescribed split, not impossibility of packing the trees.

Old host: Option A, with none = x. New host: A ⊕ Bool. For a ≠ x let c(a)
own xa. A noncentral mark at a goes to the side opposite c(a). Choose the
side of its core to be c(a)'s side so the leaf is new. Central requests
take either the bridge between the copies or an unoccupied spoke at a
hole. Orient dependencies by removing a root avoided by remaining owners.

Example from the obstruction in #163146. Cores in K7, ordered by size 2..7:
23 / 01 02 / 03 04 05 / 12 13 34 45 / 14 15 56 62 63 / 06 61 64 42 25 53.
Choose old parents 2,0,0,1,4,3 respectively and 5 for the singleton.
Split 0 into 0,7. The resulting trees in K8, ordered by size 2..8:
57 / 23 02 / 17 27 67 / 03 04 05 07 / 12 13 34 45 01 /
14 15 56 62 63 47 / 06 61 64 42 25 53 37.
This illustrative certificate was checked separately by finite computation.
The index type may include T₂, represented by a one-vertex core.
-/

namespace E743
open Finset Function SimpleGraph
open scoped Classical
variable {I A : Type}

/-- A component label constant along a functional graph. It fixes each fixed point.
Components without fixed points may share one label. -/
theorem collapse (f : I → I) (base : I) :
    ∃ g : I → I, (∀ i, g (f i) = g i) ∧ ∀ i, f i = i → g i = i := by
  let R : I → I → Prop := fun i j => f i = j
  let Q := Relation.ReflTransGen R
  have stable {i j} (hi : f i = i) (e : Q i j) : i = j := by
    induction e with
    | refl => rfl
    | tail _ step ih => exact hi.symm.trans ((congrArg f ih).trans step)
  have uniq {a b c} (u : Q a b) (v : Q a c) (hb : f b = b) (hc : f c = c) : b = c := by
    have hR : Relator.RightUnique R := fun _ _ _ l r => Eq.trans (Eq.symm l) r
    rcases Relation.ReflTransGen.total_of_right_unique hR u v with w|w
    · exact stable hb w
    · exact (stable hc w).symm
  let P := fun i j => Q i j ∧ f j = j
  let g := fun i => if h : ∃ j, P i j then h.choose else base
  have hit {i j} (r : P i j) : g i = j := by
    have h : ∃ k, P i k := ⟨j,r⟩
    rw [show g i = h.choose by simp [g,h]]
    exact uniq h.choose_spec.1 r.1 h.choose_spec.2 r.2
  have eqp (i j : I) : P (f i) j ↔ P i j := by
    constructor
    · exact fun h => ⟨Relation.ReflTransGen.head (show R i (f i) from rfl) h.1,h.2⟩
    · intro h
      rcases Relation.ReflTransGen.cases_head h.1 with e | ⟨k,ik,kj⟩
      · subst j
        rw [h.2]
        exact h
      · change f i = k at ik
        rw [ik]
        exact ⟨kj,h.2⟩
  refine ⟨g,?_,fun i hi => hit ⟨.refl,hi⟩⟩
  intro i
  by_cases h : ∃ j, P i j
  · obtain ⟨j,hj⟩ := h
    exact (hit ((eqp i j).mpr hj)).trans (hit hj).symm
  · have hn : ¬ ∃ j, P (f i) j := fun ⟨j,hj⟩ => h ⟨j,(eqp i j).mp hj⟩
    simp [g,h,hn]

/-- For each nonempty subfamily of holes, at most its size many roots
are owners or cannot receive any hole of the subfamily. -/
def Peelable (R : Finset I) (H : Finset A) (owner : A → I) (ok : I → A → Prop) : Prop :=
  ∀ S ⊆ H, S.Nonempty → ∃ U : Finset I, U.card ≤ S.card ∧
    ∀ i ∈ R, i ∉ U → (∀ a ∈ S, owner a ≠ i) ∧ ∃ a ∈ S, ok i a

theorem common (R : Finset I) (H : Finset A) (owner : A → I) (ok : I → A → Prop)
    (hc : ∀ i ∈ R, ∀ a ∈ H, ok i a) : Peelable R H owner ok := by
  intro S hs hS
  refine ⟨S.image owner, card_image_le, ?_⟩
  intro i hi hn
  obtain ⟨a,ha⟩ := hS
  exact ⟨fun y hy eq => hn (mem_image.mpr ⟨y,hy,eq⟩),a,ha,hc i hi a (hs ha)⟩

/-- Assign one bridge (none) and all other distinct holes, simultaneously
choosing opposite sides for each receiving root and the owner of its hole. -/
theorem orient (owner : A → I) (ok : I → A → Prop) (R : Finset I) (H : Finset A)
    (size : R.card = H.card + 1) (hp : Peelable R H owner ok) :
    ∃ t : I → Option A, ∃ s : I → Bool, Set.InjOn t ↑R ∧
      ∀ i ∈ R, ∀ a, t i = some a → a ∈ H ∧ ok i a ∧ s i ≠ s (owner a) := by
  induction H using Finset.strongInductionOn generalizing R with
  | _ H ih =>
    by_cases hH : H.Nonempty
    · obtain ⟨U,hu,good⟩ := hp H (by rfl) hH
      obtain ⟨r,hr,nr⟩ := exists_mem_notMem_of_card_lt_card (show U.card < R.card by omega)
      obtain ⟨no,a,ha,ra⟩ := good r hr nr
      have small : (R.erase r).card = (H.erase a).card + 1 := by
        rw [card_erase_of_mem hr,card_erase_of_mem ha]
        have := card_pos.mpr hH
        omega
      have step : Peelable (R.erase r) (H.erase a) owner ok := by
        intro S hS ne
        obtain ⟨W,hw,hw'⟩ := hp S (Subset.trans hS (erase_subset _ _)) ne
        exact ⟨W,hw,fun i hi => hw' i (mem_erase.mp hi).2⟩
      obtain ⟨t,s,inj,legal⟩ := ih (H.erase a) (erase_ssubset ha) (R.erase r) small step
      let t' := fun i => if i = r then some a else t i
      let s' := fun i => if i = r then !s (owner a) else s i
      have fresh (i) (hi : i ∈ R) (ne : i ≠ r) : t i ≠ some a := by
        intro eq
        exact (mem_erase.mp (legal i (mem_erase.mpr ⟨ne,hi⟩) a eq).1).1 rfl
      refine ⟨t',s',?_,?_⟩
      · intro i hi j hj eq
        change i ∈ R at hi
        change j ∈ R at hj
        by_cases ei : i = r <;> by_cases ej : j = r
        · exact ei.trans ej.symm
        · exact (fresh j hj ej (by simpa [t',ei,ej] using eq.symm)).elim
        · exact (fresh i hi ei (by simpa [t',ei,ej] using eq)).elim
        · exact inj (mem_erase.mpr ⟨ei,hi⟩) (mem_erase.mpr ⟨ej,hj⟩) (by simpa [t',ei,ej] using eq)
      · intro i hi b e
        by_cases ei : i = r
        · subst i
          have ab : a = b := by simpa [t'] using e
          subst b
          exact ⟨ha,ra,by simp [s',no a ha]⟩
        · obtain ⟨hb,ib,bs⟩ := legal i (mem_erase.mpr ⟨ei,hi⟩) b (by simpa [t',ei] using e)
          have hb' := (mem_erase.mp hb).2
          exact ⟨hb',ib,by simpa [s',ei,no b hb'] using bs⟩
    · have h : H = ∅ := not_nonempty_iff_eq_empty.mp hH
      subst H
      simp at size
      exact ⟨fun _ => none, fun _ => false,
        fun i hi j hj _ => card_le_one.mp size.le i hi j hj, by simp⟩

/-- A request at x (none) can receive a free hole or the bridge. A request
elsewhere must use the free copy of its own spoke. -/
structure Plan (p : I → Option A) (c : A → I) (ok : I → A → Prop) where
  t : I → Option A
  s : I → Bool
  inj : Injective t
  single : ∀ i a, p i = some a → t i = some a ∧ s i = s (c a)
  group : ∀ i a, p i = none → t i = some a → ok i a ∧ s i ≠ s (c a)

def next (p : I → Option A) (c : A → I) (i : I) : I :=
  (p i).elim i c

/-- Only parents at x may be repeated. It suffices to have b-1 common
unused holes for b of them. The more general hypothesis allows different lists. -/
theorem makePlan (p : I → Option A) (c : A → I) (ok : I → A → Prop)
    (R : Finset I) (H : Finset A)
    (hr : ∀ i, i ∈ R ↔ p i = none)
    (uniq : ∀ i j a, p i = some a → p j = some a → i = j)
    (unused : ∀ i a, a ∈ H → p i ≠ some a)
    (size : R.card = H.card + 1)
    (good : ∀ g : I → I, (∀ i, g (next p c i) = g i) → (∀ i ∈ R, g i = i) →
        Peelable R H (g ∘ c) ok) :
    Nonempty (Plan p c ok) := by
  have hrpos : 0 < R.card := by omega
  obtain ⟨b,_⟩ := card_pos.mp hrpos
  obtain ⟨g,hg,fixg⟩ := collapse (next p c) b
  have fx : ∀ i ∈ R, g i = i := by
    intro i hi
    exact fixg i (by simp [next,(hr i).mp hi])
  obtain ⟨u,d,inj,hs⟩ := orient (g ∘ c) ok R H size (good g hg fx)
  let t := fun i => if p i = none then u i else p i
  refine ⟨⟨t,d ∘ g,?_,?_,?_⟩⟩
  · intro i j e
    cases ei : p i with
    | none =>
      cases ej : p j with
      | none => exact inj ((hr i).mpr ei) ((hr j).mpr ej) (by simpa [t,ei,ej] using e)
      | some a =>
        have h : u i = some a := by simpa [t,ei,ej] using e
        exact (unused j a (hs i ((hr i).mpr ei) a h).1 ej).elim
    | some a =>
      cases ej : p j with
      | none =>
        have h : u j = some a := by simpa [t,ei,ej] using e.symm
        exact (unused i a (hs j ((hr j).mpr ej) a h).1 ei).elim
      | some v =>
        have ev : a = v := by simpa [t,ei,ej] using e
        subst v
        exact uniq i j a ei ej
  · intro i a hi
    have eg : g (c a) = g i := by simpa [next,hi] using hg i
    simp [t,hi,eg]
  · intro i a hi he
    have mem := (hr i).mpr hi
    obtain ⟨_,h1,h2⟩ := hs i mem a (by simpa [t,hi] using he)
    exact ⟨h1,by simpa [fx i mem] using h2⟩

/-- In the old host x is none. In the new host it has two copies. -/
def liftV (b : Bool) : Option A → A ⊕ Bool
  | none => .inr b
  | some a => .inl a

def project : A ⊕ Bool → Option A
  | .inl a => some a
  | .inr _ => none

@[simp] theorem project_lift (b : Bool) (v : Option A) : project (liftV b v) = v := by
  cases v <;> rfl

variable {p : I → Option A} {c : A → I} {ok : I → A → Prop}

def dest (P : Plan p c ok) (i : I) : A ⊕ Bool :=
  match p i with
  | some _ => .inr (!P.s i)
  | none => liftV (!P.s i) (P.t i)

theorem leaf_proj (P : Plan p c ok) (i : I) :
    (p i = none ∧ project (dest P i) = P.t i) ∨
    (p i = P.t i ∧ project (dest P i) = none) := by
  cases h : p i with
  | none => simp [dest,h]
  | some a => simp [dest,h,project,(P.single i a h).1]

theorem leaf_spoke (P : Plan p c ok) (i : I) {a : A} (e : P.t i = some a) :
    (liftV (P.s i) (p i) = Sum.inr (!P.s (c a)) ∧ dest P i = Sum.inl a) ∨
    (liftV (P.s i) (p i) = Sum.inl a ∧ dest P i = Sum.inr (!P.s (c a))) := by
  cases h : p i with
  | none =>
    have z := Bool.eq_not_of_ne (P.group i a h e).2
    exact Or.inl ⟨by simp [liftV,z], by simp [dest,h,e,liftV]⟩
  | some b =>
    obtain ⟨w,k⟩ := P.single i b h
    have ba := Option.some.inj (w.symm.trans e)
    subst b
    exact Or.inr ⟨rfl, by simp [dest,h,k]⟩

theorem dest_fresh (P : Plan p c ok) (i : I) (u : Option A)
    (free : ∀ a, ok i a → u ≠ some a) : liftV (P.s i) u ≠ dest P i := by
  cases e : p i with
  | some b => cases u <;> simp [dest,e,liftV]
  | none =>
    cases h : P.t i with
    | none => cases u <;> simp [dest,e,h,liftV]
    | some a =>
      have ne := free a (P.group i a e h).1
      intro he
      apply ne
      simpa [dest,e,h] using congrArg project he

/-- An ordered old edge in color j lifts either to two ordinary vertices
or to the occupied copy of a spoke, never to the free copy. -/
def Core (c : A → I) (j : I) (u v : Option A) : Prop :=
  u ≠ v ∧ (∀ a, u = none → v = some a → c a = j) ∧
          (∀ a, v = none → u = some a → c a = j)

theorem core_flip {j : I} {u v : Option A} (h : Core c j u v) : Core c j v u :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

theorem spoke_safe (P : Plan p c ok) {j : I} {u v : Option A}
    (h : Core c j u v) (a : A)
    (l : liftV (P.s j) u = Sum.inr (!P.s (c a))) (r : liftV (P.s j) v = Sum.inl a) :
    False := by
  have hu : u = none := (project_lift (P.s j) u).symm.trans (congrArg project l)
  have hv : v = some a := (project_lift (P.s j) v).symm.trans (congrArg project r)
  have own := h.2.1 a hu hv
  simp [hu,own,liftV] at l

theorem leaf_safe (P : Plan p c ok) {j : I} {u v : Option A}
    (h : Core c j u v) (i : I)
    (l : liftV (P.s j) u = liftV (P.s i) (p i)) (r : liftV (P.s j) v = dest P i) :
    False := by
  cases e : P.t i with
  | none =>
    have hu : u = p i := by simpa using congrArg project l
    have hv : v = project (dest P i) := by simpa using congrArg project r
    have D := h.1
    rcases leaf_proj P i with ⟨h1,h2⟩|⟨h1,h2⟩ <;> exact D (by rw [hu,hv,h1,h2,e])
  | some a =>
    rcases leaf_spoke P i e with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact spoke_safe P h a (l.trans h1) (r.trans h2)
    · exact spoke_safe P (core_flip h) a (r.trans h2) (l.trans h1)

theorem leaves_disjoint (P : Plan p c ok) {i j : I}
    (l : liftV (P.s i) (p i) = liftV (P.s j) (p j)) (r : dest P i = dest P j) :
    i = j := by
  have hp : p i = p j := by simpa using congrArg project l
  have hd := congrArg project r
  apply P.inj
  rcases leaf_proj P i with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases leaf_proj P j with ⟨k1,k2⟩|⟨k1,k2⟩ <;> grind

theorem leaves_cross (P : Plan p c ok) {i j : I}
    (l : liftV (P.s i) (p i) = dest P j) (r : dest P i = liftV (P.s j) (p j)) :
    i = j := by
  have hp : p i = project (dest P j) := by simpa using congrArg project l
  have hd : project (dest P i) = p j := by simpa using congrArg project r
  apply P.inj
  rcases leaf_proj P i with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases leaf_proj P j with ⟨k1,k2⟩|⟨k1,k2⟩ <;> grind

/-- Core images are required only off the removed leaf. The edge owner
condition concerns only edges through x. The old packing need not be spanning. -/
structure Layout {V : I → Type} (G : ∀ i, SimpleGraph (V i)) (A : Type) where
  leaf : ∀ i, V i
  f : ∀ i, V i → Option A
  p : I → Option A
  c : A → I
  parent : ∀ i u, (G i).Adj u (leaf i) → f i u = p i
  inject : ∀ i u v, u ≠ leaf i → v ≠ leaf i → f i u = f i v → u = v
  owner : ∀ i u v, u ≠ leaf i → v ≠ leaf i → (G i).Adj u v →
    ∀ a, f i u = none → f i v = some a → c a = i
  old : ∀ i j u v w z, u ≠ leaf i → v ≠ leaf i → w ≠ leaf j → z ≠ leaf j →
    (G i).Adj u v → (G j).Adj w z → f i u = f j w → f i v = f j z → i = j

namespace Layout
variable {V : I → Type} {G : ∀ i, SimpleGraph (V i)}
variable (L : Layout G A)

def free (i : I) (a : A) : Prop := ∀ u, u ≠ L.leaf i → L.f i u ≠ some a

variable (P : Plan L.p L.c L.free)

noncomputable def place (i : I) (u : V i) : A ⊕ Bool :=
  if u = L.leaf i then dest P i else liftV (P.s i) (L.f i u)

theorem place_inj (i : I) : Injective (L.place P i) := by
  intro u v eq
  by_cases eu : u = L.leaf i <;> by_cases ev : v = L.leaf i
  · exact eu.trans ev.symm
  · exact (dest_fresh P i (L.f i v) (fun _ h => h v ev) (by simpa [place,eu,ev] using eq.symm)).elim
  · exact (dest_fresh P i (L.f i u) (fun _ h => h u eu) (by simpa [place,eu,ev] using eq)).elim
  · exact L.inject i u v eu ev (by simpa [place,eu,ev] using congrArg project eq)

theorem classified {i : I} {u v : V i} (e : (G i).Adj u v) :
    (u ≠ L.leaf i ∧ v ≠ L.leaf i ∧ Core L.c i (L.f i u) (L.f i v) ∧
      L.place P i u = liftV (P.s i) (L.f i u) ∧ L.place P i v = liftV (P.s i) (L.f i v)) ∨
    (L.place P i u = liftV (P.s i) (L.p i) ∧ L.place P i v = dest P i) ∨
    (L.place P i v = liftV (P.s i) (L.p i) ∧ L.place P i u = dest P i) := by
  by_cases eu : u = L.leaf i
  · subst u
    exact Or.inr (Or.inr ⟨by simp [place,e.ne.symm,L.parent i v e.symm],by simp [place]⟩)
  by_cases ev : v = L.leaf i
  · subst v
    exact Or.inr (Or.inl ⟨by simp [place,eu,L.parent i u e],by simp [place]⟩)
  exact Or.inl ⟨eu,ev,⟨fun eq => e.ne (L.inject i u v eu ev eq),L.owner i u v eu ev e,
    L.owner i v u ev eu e.symm⟩,by simp [place,eu],by simp [place,ev]⟩

theorem place_unique {i j : I} {u v : V i} {w z : V j}
    (e : (G i).Adj u v) (d : (G j).Adj w z)
    (h : L.place P i u = L.place P j w) (k : L.place P i v = L.place P j z) :
    i = j := by
  rcases L.classified P e with ⟨eu,ev,co,hu,hv⟩|⟨hu,hv⟩|⟨hv,hu⟩ <;>
    rcases L.classified P d with ⟨ew,ez,co',hw,hz⟩|⟨hw,hz⟩|⟨hz,hw⟩ <;>
    rw [hu,hw] at h <;> rw [hv,hz] at k
  · exact L.old i j u v w z eu ev ew ez e d (by simpa using congrArg project h)
      (by simpa using congrArg project k)
  · exact (leaf_safe P co j h k).elim
  · exact (leaf_safe P (core_flip co) j k h).elim
  · exact (leaf_safe P co' i h.symm k.symm).elim
  · exact leaves_disjoint P h k
  · exact leaves_cross P h k
  · exact (leaf_safe P (core_flip co') i k.symm h.symm).elim
  · exact leaves_cross P k h
  · exact leaves_disjoint P k h

theorem pack {W : Type} (e : A ⊕ Bool ↪ W) (cert : Nonempty (Plan L.p L.c L.free)) :
    ∃ f : ∀ i, V i → W, (∀ i, Injective (f i)) ∧ ∀ i j, i ≠ j →
      Disjoint ((G i).map (f i)).edgeSet ((G j).map (f j)).edgeSet := by
  obtain ⟨Q⟩ := cert
  refine ⟨fun i => e ∘ L.place Q i,fun i => e.injective.comp (L.place_inj Q i),?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro edge he hd
  induction edge using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet,map_adj'] at he hd
    obtain ⟨_,u,v,hu,lu,lv⟩ := he
    obtain ⟨_,w,z,hw,lw,lz⟩ := hd
    exact hij (L.place_unique Q hu hw (e.injective (lu.trans lw.symm))
      (e.injective (lv.trans lz.symm)))

end Layout

/-- Directly the unfolded IsPacking from formal-conjectures 9097e2f90e66,
FormalConjectures/ErdosProblems/743.lean. The hypotheses are additional.
All indices 2 through n, including T₂, are treated together. -/
theorem splitPacking {n : ℕ} (T : ∀ k : ℕ, SimpleGraph (Fin k))
    (e : A ⊕ Bool ↪ Fin n)
    (L : Layout (fun i : Set.Icc 2 n => T i) A)
    (R : Finset (Set.Icc 2 n)) (H : Finset A)
    (hr : ∀ i, i ∈ R ↔ L.p i = none)
    (uniq : ∀ i j a, L.p i = some a → L.p j = some a → i = j)
    (unused : ∀ i a, a ∈ H → L.p i ≠ some a)
    (size : R.card = H.card + 1)
    (good : ∀ g, (∀ i, g (next L.p L.c i) = g i) → (∀ i ∈ R, g i = i) →
        Peelable R H (g ∘ L.c) L.free) :
    ∃ f : (k : Set.Icc 2 n) → Fin k → Fin n, (∀ k, Injective (f k)) ∧
      ∀ k l : Set.Icc 2 n, (k : ℕ) < (l : ℕ) →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet := by
  obtain ⟨f,hi,h⟩ := L.pack e (makePlan L.p L.c L.free R H hr uniq unused size good)
  exact ⟨f,hi,fun k l kl => h k l (fun eq => kl.ne (congrArg Subtype.val eq))⟩

theorem commonHoles {n : ℕ} (T : ∀ k : ℕ, SimpleGraph (Fin k))
    (e : A ⊕ Bool ↪ Fin n)
    (L : Layout (fun i : Set.Icc 2 n => T i) A)
    (R : Finset (Set.Icc 2 n)) (H : Finset A)
    (hr : ∀ i, i ∈ R ↔ L.p i = none)
    (uniq : ∀ i j a, L.p i = some a → L.p j = some a → i = j)
    (unused : ∀ i a, a ∈ H → L.p i ≠ some a)
    (size : R.card = H.card + 1)
    (hc : ∀ i ∈ R, ∀ a ∈ H, L.free i a) :
    ∃ f : (k : Set.Icc 2 n) → Fin k → Fin n, (∀ k, Injective (f k)) ∧
      ∀ k l : Set.Icc 2 n, (k : ℕ) < (l : ℕ) →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet :=
  splitPacking T e L R H hr uniq unused size
    (fun g _ _ => common R H (g ∘ L.c) L.free hc)

end E743

namespace E743
open Function SimpleGraph
open scoped Classical
variable {I A : Type}

/-- The functional dependency from a noncentral parent to the color
occupying the old spoke at that parent. Central requests point to themselves. -/
def Reaches (p : I → Option A) (c : A → I) (i j : I) : Prop :=
  Relation.ReflTransGen (fun k l => next p c k = l) i j

/-- Exact test for a prescribed recipient of a single spare spoke. Only
one other request may be at the center. Necessity is for this Plan model. -/
theorem singleHole (p : I → Option A) (c : A → I) (ok : I → A → Prop)
    (i : I) (a : A) (hi : p i = none)
    (two : ∀ j k, j ≠ i → k ≠ i → p j = none → p k = none → j = k)
    (uniq : ∀ j k b, p j = some b → p k = some b → j = k)
    (unused : ∀ j, p j ≠ some a) :
    (∃ P : Plan p c ok, P.t i = some a) ↔ ok i a ∧ ¬ Reaches p c (c a) i := by
  constructor
  · rintro ⟨P,h⟩
    obtain ⟨avail,ne⟩ := P.group i a hi h
    refine ⟨avail, fun r => ne ?_⟩
    have step (j : I) : P.s (next p c j) = P.s j := by
      cases hj : p j with
      | none => simp [next,hj]
      | some b => simpa [next,hj] using (P.single j b hj).2.symm
    have agree (j k : I) (z : Reaches p c j k) : P.s k = P.s j := by
      induction z with
      | refl => rfl
      | @tail u v _ edge ih =>
        change next p c u = v at edge
        exact (congrArg P.s edge.symm).trans ((step u).trans ih)
    exact agree _ _ r
  · rintro ⟨avail,avoid⟩
    let t : I → Option A := fun j => if j = i then some a else p j
    let s : I → Bool := fun j => decide (Reaches p c j i)
    have inj : Injective t := by
      intro j k eq
      by_cases ej : j = i <;> by_cases ek : k = i
      · exact ej.trans ek.symm
      · exact (unused k (by simpa [t,ej,ek] using eq.symm)).elim
      · exact (unused j (by simpa [t,ej,ek] using eq)).elim
      · have same : p j = p k := by simpa [t,ej,ek] using eq
        cases hj : p j with
        | none => exact two j k ej ek hj (same.symm.trans hj)
        | some b => exact uniq j k b hj (same.symm.trans hj)
    have single : ∀ j b, p j = some b → t j = some b ∧ s j = s (c b) := by
      intro j b hj
      have ne : j ≠ i := by rintro rfl; simp [hi] at hj
      have edge : next p c j = c b := by simp [next,hj]
      have eq : Reaches p c j i ↔ Reaches p c (c b) i := by
        constructor
        · intro r
          rcases Relation.ReflTransGen.cases_head r with h|⟨k,hk,hki⟩
          · exact (ne h).elim
          · change next p c j = k at hk
            rw [← edge,hk]
            exact hki
        · exact fun r => Relation.ReflTransGen.head edge r
      exact ⟨by simp [t,ne,hj],by simp [s,eq]⟩
    have group : ∀ j b, p j = none → t j = some b → ok j b ∧ s j ≠ s (c b) := by
      intro j b hj h
      by_cases ej : j = i
      · subst j
        have ab : a = b := by simpa [t] using h
        subst b
        have yes : Reaches p c i i := .refl
        exact ⟨avail,by simp [s,yes,avoid]⟩
      · simp [t,ej,hj] at h
    exact ⟨⟨t,s,inj,single,group⟩,by simp [t]⟩

end E743
