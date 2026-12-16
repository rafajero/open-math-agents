import BZBundle
/- Burr • P02.1.4 L13.5 • CA • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- CAMixed
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {b m l j : ℕ}
set_option maxHeartbeats 2400000

/-- For a pair both parents must be free on the full segment. For a
single target v, an external parent is to be added later. Either one
free parent or two candidates tested on the shorter segment suffice
as input for that later step. -/
def MixedSuccess (S : Finset V) (g : V → V) (b l j : ℕ) (x v : V) (pair : Prop) : Prop :=
  (pair ∧ ∃ y∈Free A S (Segment g l x) b x,
    ∃ z∈Free A S (Segment g l x) b (g x), y≠z) ∨
  (¬pair ∧ ((Free A S (Segment g l x) b v).Nonempty ∨
    2 ≤ (Eligible A S (Segment g l x) (Segment g j x) b v).card))

/-- On failure select a target for the weighted count. Its candidate
bound uses j, but the collision rule uses the full segment of length l. -/
theorem chooseMixed (S : Finset V) (g : V → V) (x v : V) (pair : Prop)
    (double : pair → 2≤l ∧ j=l)
    (single : ¬pair → (v=x ∧ 0<l) ∨ (v=g x ∧ 2≤l))
    (fail : ¬ MixedSuccess A S g b l j x v pair) :
    ∃ t : V, (t=x ∨ t=g x) ∧ t∈Segment g l x ∧
      (Eligible A S (Segment g l x) (Segment g j x) b t).card ≤ 1 ∧
      ∀ y∈Free A S (Segment g l x) b t, t=g x ∧ A y x := by
  by_cases r : pair
  · obtain ⟨len,same⟩ := double r
    obtain ⟨t,aim,sz,rule⟩ := chooseTarget A S (Segment g l x) b x g
      (fun p => fail (.inl ⟨r,p⟩))
    refine ⟨t,aim,?_,?_,rule⟩
    · rcases aim with eq|eq
      · exact mem_image.mpr ⟨0,mem_range.mpr (by omega),eq.symm⟩
      exact mem_image.mpr ⟨1,mem_range.mpr len,eq.symm⟩
    rw [same]
    exact sz
  have aim := single r
  refine ⟨v,aim.imp And.left And.left,?_,?_,?_⟩
  · rcases aim with ⟨eq,len⟩|⟨eq,len⟩
    · exact mem_image.mpr ⟨0,mem_range.mpr len,eq.symm⟩
    exact mem_image.mpr ⟨1,mem_range.mpr len,eq.symm⟩
  · exact le_of_not_gt (fun many => fail (.inr ⟨r,.inr many⟩))
  exact fun y hy => (fail (.inr ⟨r,.inl ⟨y,hy⟩⟩)).elim
#print axioms chooseMixed

/- Each source has its own demand. A single target can be x or g(x).
It belongs to the real segment, even if the shorter segment is empty. -/
include ori in
theorem fundedMixed (S : Finset V) (low : ∀ x∈S, m ≤ (inc A S x).card)
    (g : V → V) (move : ∀ x∈S, g x∈S ∧ A x (g x))
    (simple : ∀ x∈S, ∀ i k : ℕ, i<m → k<m → g^[i] x=g^[k] x → i=k)
    (L J : V → ℕ) (R : V → Prop) (v : V → V)
    (double : ∀ x∈Surplus A S, R x → 2≤L x ∧ J x=L x)
    (single : ∀ x∈Surplus A S, ¬R x → (v x=x ∧ 0<L x) ∨ (v x=g x ∧ 2≤L x))
    (room : ∀ x∈Surplus A S, L x+b+2≤m)
    (score : ∀ x∈Surplus A S, excess A S x+J x+b≤m+1)
    (cut : ∀ x∈Surplus A S, J x≤L x)
    (ne : (Surplus A S).Nonempty) :
    ∃ x∈Surplus A S, MixedSuccess A S g b (L x) (J x) x (v x) (R x) := by
  by_contra no
  let X := Surplus A S
  have sub : X ⊆ S := filter_subset _ _
  have get (x : V) : ∃ t : V, x∈X → (t=x ∨ t=g x) ∧ t∈Segment g (L x) x ∧
      (Eligible A S (Segment g (L x) x) (Segment g (J x) x) b t).card ≤ 1 ∧
      ∀ y∈Free A S (Segment g (L x) x) b t, t=g x ∧ A y x := by
    by_cases hx : x∈X
    · obtain ⟨t,ok⟩ := chooseMixed A S g x (v x) (R x) (double x hx) (single x hx)
        (fun p => no ⟨x,hx,p⟩)
      exact ⟨t,fun _ => ok⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose t ok using get
  have cross (x) (hx : x∈X) (y) (hy : y∈X) : L x+b ≤ (out A S y).card := by
    have := room x hx
    exact (show L x+b ≤ m by omega).trans ((low y (sub hy)).trans (le_of_lt (mem_filter.mp hy).2))
  have step (x) (hx : x∈X) := (ok x hx).1
  have inj := distinctVar A ori S X sub g t L step cross
    (fun x hx => by have := room x hx;omega) (fun x hx => (move x hx).2)
    simple (fun x hx => (ok x hx).2.2.2)
  exact weightedObstruction A ori S low g (fun x h => (move x h).1) simple t inj step L J
    room score cut (fun x hx => (ok x hx).2.1) (fun x hx => (ok x hx).2.2.1) ne
#print axioms fundedMixed

/- Shorten the charge by one for the mixed case only. The second
length plays no role in the pair branch of MixedSuccess. -/
include ori in
theorem fundedShift (S : Finset V) (low : ∀ x∈S, m ≤ (inc A S x).card)
    (g : V → V) (move : ∀ x∈S, g x∈S ∧ A x (g x))
    (simple : ∀ x∈S, ∀ i k : ℕ, i<m → k<m → g^[i] x=g^[k] x → i=k)
    (L : V → ℕ) (R : V → Prop) (v : V → V)
    (double : ∀ x∈Surplus A S, R x → 2≤L x ∧ excess A S x+L x+b≤m+1)
    (single : ∀ x∈Surplus A S, ¬R x →
      ((v x=x ∧ 0<L x) ∨ (v x=g x ∧ 2≤L x)) ∧ excess A S x+L x+b≤m+2)
    (room : ∀ x∈Surplus A S, L x+b+2≤m)
    (ne : (Surplus A S).Nonempty) :
    ∃ x∈Surplus A S, MixedSuccess A S g b (L x) (L x-1) x (v x) (R x) := by
  let J (x) := if R x then L x else L x-1
  have both (x) (hx : x∈Surplus A S) (r : R x) : 2≤L x ∧ J x=L x :=
    ⟨(double x hx r).1,if_pos r⟩
  have score (x) (hx : x∈Surplus A S) : excess A S x+J x+b≤m+1 := by
    unfold J
    split
    · exact (double x hx ‹_›).2
    obtain ⟨pos,h⟩ := single x hx ‹_›
    rcases pos with ⟨_,p⟩|⟨_,p⟩ <;> omega
  obtain ⟨x,hx,ok⟩ := fundedMixed A ori S low g move simple L J R v both
    (fun z hz h => (single z hz h).1) room score (fun _ _ => by unfold J;split <;> omega) ne
  refine ⟨x,hx,?_⟩
  rcases ok with a|⟨h,a⟩
  · exact .inl a
  rw [show J x=L x-1 from if_neg h] at a
  exact .inr ⟨h,a⟩
#print axioms fundedShift
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CAShrink
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b m l d : ℕ}
set_option maxHeartbeats 2600000
theorem oneLoss (S : Finset V) (g : V → V) (x y : V)
    (near : l≤d+1) (plenty : b ≤ (out A S y \ Segment g d x).card) :
    b-1 ≤ (out A S y \ Segment g l x).card := by
  have sub : out A S y \ Segment g d x ⊆
      insert (g^[d] x) (out A S y \ Segment g l x) := by
    intro z hz
    obtain ⟨a,h⟩ := mem_sdiff.mp hz
    by_cases e : z=g^[d] x
    · exact mem_insert.mpr (.inl e)
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨a,?_⟩)
    intro m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    have := mem_range.mp hi
    have ne : i≠d := by rintro rfl;exact e rfl
    exact h (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
  have h := (plenty.trans (card_le_card sub)).trans (card_insert_le _ _)
  omega
#print axioms oneLoss
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
