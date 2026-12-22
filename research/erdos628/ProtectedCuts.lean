import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation

/- Rafael Jerônimo de Lima e Silva with Codex. Erdős 628, partial auxiliary results.
   Classical implication graph criterion for finite 2-SAT, internal obstructions
   after unit propagation, and a protected-cut test for progress under changes.
   A forbidden pair (l,l) encodes a unit. There is no empty clause.
   These statements do not imply that a suitable recolouring exists in every graph. -/
namespace E628.P98
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]
section Binary
open Relation
abbrev Lit (V : Type) := V × Bool
def flip (l : Lit V) : Lit V := (l.1,!l.2)
variable {ban : Lit V → Lit V → Prop} {l m n : Lit V} {X : Lit V → Prop}

omit [Fintype V] [DecidableEq V] in
theorem flipFlip (l : Lit V) : flip (flip l) = l := by simp [flip]

def Arc (ban : Lit V → Lit V → Prop) (l m : Lit V) := ban l (flip m)
abbrev PathB (ban : Lit V → Lit V → Prop) := ReflTransGen (Arc ban)

def Cons (X : Lit V → Prop) := ∀ l, X l → ¬ X (flip l)
def Shut (ban : Lit V → Lit V → Prop) (X : Lit V → Prop) :=
  ∀ ⦃l m⦄, X l → Arc ban l m → X m
def Sol (ban : Lit V → Lit V → Prop) (X : Lit V → Prop) :=
  Cons X ∧ Shut ban X ∧ ∀ l, X l ∨ X (flip l)
def Clash (ban : Lit V → Lit V → Prop) (l : Lit V) :=
  PathB ban l (flip l) ∧ PathB ban (flip l) l

omit [Fintype V] [DecidableEq V] in
theorem follow (h : Shut ban X) (a : X l) (p : PathB ban l m) : X m := by
  induction p with
  | refl => exact a
  | tail _ e ih => exact h ih e

omit [Fintype V] [DecidableEq V] in
theorem reversePath (sym : ∀ i j, ban i j → ban j i) (p : PathB ban l m) :
    PathB ban (flip m) (flip l) := by
  induction p with
  | refl => exact .refl
  | @tail i j _ e ih =>
    apply ReflTransGen.head _ ih
    rw [Arc,flipFlip]
    exact sym _ _ e

omit [Fintype V] [DecidableEq V] in
theorem addPath (sym : ∀ i j, ban i j → ban j i)
    (c : Cons X) (h : Shut ban X) (free : ¬ X (flip l))
    (safe : ¬ PathB ban l (flip l)) :
    Cons (fun m => X m ∨ PathB ban l m) ∧ Shut ban (fun m => X m ∨ PathB ban l m) := by
  constructor
  · rintro m (a|a) (b|b)
    · exact c m a b
    · have p := reversePath sym b
      rw [flipFlip] at p
      exact free (follow h a p)
    · exact free (follow h b (reversePath sym a))
    exact safe (b.trans (reversePath sym a))
  rintro i j (a|a) e
  · exact .inl (h a e)
  exact .inr (a.tail e)

omit [Fintype V] in
theorem grow (sym : ∀ i j, ban i j → ban j i) (ok : ∀ l, ¬ Clash ban l)
    (S : Finset (Lit V)) :
    ∃ X, Cons X ∧ Shut ban X ∧ ∀ l ∈ S, X l ∨ X (flip l) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => False,fun _ h => h.elim,fun _ _ h => h.elim,by simp⟩
  | @insert l S _ ih =>
    obtain ⟨X,c,h,d⟩ := ih
    suffices ∃ Y, Cons Y ∧ Shut ban Y ∧ (∀ m, X m → Y m) ∧ (Y l ∨ Y (flip l)) by
      obtain ⟨Y,a,b,k,t⟩ := this
      refine ⟨Y,a,b,?_⟩
      intro i j
      rcases mem_insert.mp j with rfl|u
      · exact t
      exact (d i u).imp (k _) (k _)
    by_cases i : X l ∨ X (flip l)
    · exact ⟨X,c,h,fun _ => id,i⟩
    by_cases r : PathB ban l (flip l)
    · have s : ¬ PathB ban (flip l) (flip (flip l)) := by
        rw [flipFlip]
        exact fun a => ok l ⟨r,a⟩
      obtain ⟨a,b⟩ := addPath sym c h (by rw [flipFlip];exact fun u => i (.inl u)) s
      exact ⟨_,a,b,fun _ => Or.inl,.inr (.inr .refl)⟩
    obtain ⟨a,b⟩ := addPath sym c h (fun u => i (.inr u)) r
    exact ⟨_,a,b,fun _ => Or.inl,.inl (.inr .refl)⟩

omit [DecidableEq V] in
theorem contradictionIff (sym : ∀ i j, ban i j → ban j i) :
    (¬ ∃ X, Sol ban X) ↔ ∃ l, Clash ban l := by
  classical
  constructor
  · intro u
    by_contra! n
    obtain ⟨X,c,h,d⟩ := grow sym n Finset.univ
    exact u ⟨X,c,h,fun l => d l (mem_univ _)⟩
  rintro ⟨l,i,j⟩ ⟨X,c,h,d⟩
  rcases d l with a|a
  · exact c l a (follow h a i)
  exact c l (follow h a j) a

def UnitReach (ban : Lit V → Lit V → Prop) (l : Lit V) :=
  ∃ m, ban m m ∧ PathB ban (flip m) l

def Loose (ban : Lit V → Lit V → Prop) (l : Lit V) :=
  ¬ UnitReach ban l ∧ ¬ UnitReach ban (flip l)

omit [Fintype V] [DecidableEq V] in
theorem forceClosed : Shut ban (UnitReach ban) := by
  rintro i j ⟨m,h,p⟩ e
  exact ⟨m,h,p.tail e⟩

omit [Fintype V] [DecidableEq V] in
theorem signDichotomy (sym : ∀ i j, ban i j → ban j i) (no : ¬ ∃ X, Sol ban X) :
    (∃ l, UnitReach ban l ∧ UnitReach ban (flip l)) ∨
      ∀ h : Bool, ∃ l m, Loose ban l ∧ Loose ban m ∧
        l.2 = h ∧ m.2 = h ∧ l ≠ m ∧ ban l m := by
  by_cases c : Cons (UnitReach ban)
  · right
    intro h
    by_contra bad
    let X := fun l => UnitReach ban l ∨ (Loose ban l ∧ l.2 = h)
    have total (l) : X l ∨ X (flip l) := by
      by_cases a : UnitReach ban l
      · exact .inl (.inl a)
      by_cases b : UnitReach ban (flip l)
      · exact .inr (.inl b)
      by_cases e : l.2 = h
      · exact .inl (.inr ⟨⟨a,b⟩,e⟩)
      exact .inr (.inr ⟨⟨b,by rwa [flipFlip]⟩,by simp [flip];grind⟩)
    have con : Cons X := by
      rintro l (a|⟨⟨_,a⟩,e⟩) (b|⟨⟨_,b⟩,f⟩)
      · exact c _ a b
      · rw [flipFlip] at b; exact b a
      · exact a b
      simp [flip,e] at f
    have legal (i j) (a : X i) (b : X j) (e : ban i j) : False := by
      have imp (i j) (t : UnitReach ban i) (v : ban i j) : UnitReach ban (flip j) :=
        forceClosed t (by rwa [Arc,flipFlip])
      rcases a with a|a
      · exact con _ b (.inl (imp _ _ a e))
      rcases b with b|b
      · exact a.1.2 (imp _ _ b (sym _ _ e))
      exact bad ⟨i,j,a.1,b.1,a.2,b.2,by
        rintro rfl
        exact a.1.2 ⟨i,e,.refl⟩,e⟩
    exact no ⟨X,con,fun i j a e => (total j).resolve_right fun b => legal _ _ a b e,total⟩
  left
  unfold Cons at c
  push Not at c
  exact c

noncomputable def clashes (ban : Lit V → Lit V → Prop) (S : Finset (Lit V)) : Finset (Lit V) := by
  classical
  exact S.filter (Clash ban)

omit [Fintype V] [DecidableEq V] in
theorem drop {new : Lit V → Lit V → Prop} (S : Finset (Lit V)) (i : l ∈ S)
    (old : Clash ban l) (sim : ∀ r s, Arc new r s → PathB ban r s)
    (h : Shut new X) (a : X l) (b : ¬ X (flip l)) :
    (clashes new S).card < (clashes ban S).card := by
  classical
  have includePath (r s) (p : PathB new r s) : PathB ban r s := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans (sim _ _ e)
  apply card_lt_card
  refine ⟨?_,fun sub => ?_⟩
  · intro r z
    obtain ⟨m,j,k⟩ := mem_filter.mp z
    exact mem_filter.mpr ⟨m,includePath _ _ j,includePath _ _ k⟩
  exact b (follow h a (mem_filter.mp (sub (mem_filter.mpr ⟨i,old⟩))).2.1)

end Binary
end E628.P98
namespace E628.P99
open Finset P98
variable {V : Type} [DecidableEq V] [Fintype V]
section Protection
variable {ban next : Lit V → Lit V → Prop} {lit : Lit V}
def SepLit (ban : Lit V → Lit V → Prop) (lit : Lit V) :=
  ∃ X, Shut ban X ∧ X lit ∧ ¬ X (P98.flip lit)

omit [Fintype V] [DecidableEq V] in
theorem protectedIff : ¬ Clash ban lit ↔ SepLit ban lit ∨ SepLit ban (P98.flip lit) := by
  have aux (l' : Lit V) : ¬ PathB ban l' (P98.flip l') ↔ SepLit ban l' := by
    constructor
    · intro n'
      exact ⟨PathB ban l',fun _ _ a e => a.tail e,.refl,n'⟩
    rintro ⟨X,c,i,j⟩ h
    exact j (follow c i h)
  rw [← aux,← aux,flipFlip]
  unfold Clash
  tauto

omit [Fintype V] [DecidableEq V] in
theorem protectDrop (S : Finset (Lit V)) (i : lit ∈ S) (bad : Clash ban lit)
    (keep : ∀ l' ∈ S, ¬ Clash ban l' → SepLit next l' ∨ SepLit next (P98.flip l'))
    (gain : SepLit next lit ∨ SepLit next (P98.flip lit)) :
    (clashes next S).card < (clashes ban S).card := by
  classical
  apply card_lt_card
  refine ⟨?_,fun sub => protectedIff.mpr gain (mem_filter.mp
    (sub (mem_filter.mpr ⟨i,bad⟩))).2⟩
  intro r j
  obtain ⟨a,b⟩ := mem_filter.mp j
  exact mem_filter.mpr ⟨a,Classical.byContradiction fun n' => protectedIff.mpr (keep _ a n') b⟩

omit [Fintype V] [DecidableEq V] in
theorem breach {X : Lit V → Prop} (h : Shut ban X) (a : X lit) (b : ¬ X (P98.flip lit))
    (bad : Clash next lit) :
    ∃ r s, X r ∧ ¬ X s ∧ Arc next r s ∧ ¬ Arc ban r s := by
  by_contra! no
  apply b
  refine follow (ban := next) ?_ a bad.1
  intro r s i e
  exact Classical.byContradiction fun j => j (h i (no r s i j e))
end Protection
end E628.P99
