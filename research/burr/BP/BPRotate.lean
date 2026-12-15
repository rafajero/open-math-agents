import BPLine
namespace BurrP1.Batch.LocalMove.Distance
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {k n : ℕ} {V : Type}

variable (D : Digraph V) {r : ℕ}

def Tour := (∀ x y,D.Adj x y → ¬ D.Adj y x) ∧
  (∀ x y,x ≠ y → D.Adj x y ∨ D.Adj y x)

def Seq (r : ℕ) (f : ℕ → V) :=
  (∀ i, i<r → ∀ j, j<r → f i=f j → i=j) ∧
  (∀ i, i+1<r → D.Adj (f i) (f (i+1)))

def move (f : ℕ → V) (a b : ℕ) (x : ℕ) :=
  if x<a then f x else if x<b then f (x+1) else if x=b then f a else f x

set_option maxHeartbeats 1400000
/-- If a later vertex dominates an earlier one, move the earliest such
victim behind its last dominator. Both boundary arcs are guaranteed. -/
theorem rotate (tour : Tour D) (g : ℕ → V) (ok : Seq D r g)
    (rev : ∃ a b, a+1<b ∧ b<r ∧ D.Adj (g b) (g a)) :
    ∃ a b, a+1<b ∧ b<r ∧ D.Adj (g b) (g a) ∧ Seq D r (move g a b) := by
  let R := fun a => ∃ b, a+1<b ∧ b<r ∧ D.Adj (g b) (g a)
  have ex : ∃ a, R a := rev
  let a := Nat.find ex
  have amin : ∀ i, R i → a ≤ i := fun i hi => Nat.find_min' ex hi
  obtain ⟨v,av,hv,e⟩ := (show R a from Nat.find_spec ex)
  let B := (range r).filter fun i => a+1 < i ∧ D.Adj (g i) (g a)
  have ne : B.Nonempty := ⟨v,mem_filter.mpr ⟨mem_range.mpr hv,av,e⟩⟩
  let b := B.max' ne
  obtain ⟨hm,ab,ba⟩ := mem_filter.mp (B.max'_mem ne)
  have br : b<r := mem_range.mp hm
  change a+1<b at ab
  change D.Adj (g b) (g a) at ba
  have left (i : ℕ) (hi : i+1=a) : D.Adj (g i) (g (a+1)) := by
    rcases tour.2 (g i) (g (a+1)) (fun h => by have := ok.1 _ (by omega) _ (by omega) h;omega) with q|q
    · exact q
    have := amin i ⟨a+1,by omega,by omega,q⟩;omega
  have right (h : b+1<r) : D.Adj (g a) (g (b+1)) := by
    rcases tour.2 (g a) (g (b+1)) (fun q => by have := ok.1 _ (by omega) _ h q;omega) with q|q
    · exact q
    have : b+1≤b := le_max' B _ (mem_filter.mpr ⟨mem_range.mpr h,by omega,q⟩)
    omega
  refine ⟨a,b,ab,br,ba,?_,?_⟩
  · intro i hi j hj eq
    unfold move at eq
    split_ifs at eq <;> (have := ok.1 _ (by omega) _ (by omega) eq;omega)
  intro i hi
  unfold move
  split_ifs
  all_goals first
    | exact ok.2 _ (by omega)
    | (rw [show i+1=a by omega];exact left i (by omega))
    | (rw [show i+1=b by omega];exact ba)
    | (rw [show i=b by omega];exact right (by omega))
    | omega

def slot (f : ℕ → V) (y : V) (s i : ℕ) :=
  if i<s then f i else if i=s then y else f (i-1)

/-- Insert a prescribed free vertex immediately after its last predecessor. -/
theorem enter (tour : Tour D) (f : ℕ → V) (ok : Seq D r f)
    (y : V) (free : ∀ i, i<r → f i ≠ y) :
    ∃ s≤r, Seq D (r+1) (slot f y s) := by
  let B := (range r).filter fun i => D.Adj (f i) y
  obtain ⟨s,sr,left,right⟩ : ∃ s≤r, (∀ i,i+1=s → D.Adj (f i) y) ∧
      (s<r → D.Adj y (f s)) := by
    by_cases ne : B.Nonempty
    · let a := B.max' ne
      obtain ⟨m,e⟩ := mem_filter.mp (B.max'_mem ne)
      have ar : a<r := mem_range.mp m
      refine ⟨a+1,ar,fun i eq => by rw [show i=a by omega];exact e,?_⟩
      intro h
      rcases tour.2 _ _ (free _ h) with z|z
      · have : a+1≤a := le_max' B _ (mem_filter.mpr ⟨mem_range.mpr h,z⟩)
        omega
      exact z
    refine ⟨0,by omega,fun i hi => by omega,?_⟩
    intro h
    rcases tour.2 _ _ (free _ h) with z|z
    · exact (ne ⟨0,mem_filter.mpr ⟨mem_range.mpr h,z⟩⟩).elim
    exact z
  refine ⟨s,sr,?_,?_⟩
  · intro i hi j hj eq
    unfold slot at eq
    split_ifs at eq
    all_goals first
      | (have := ok.1 _ (by omega) _ (by omega) eq;omega)
      | exact (free _ (by omega) eq).elim
      | exact (free _ (by omega) eq.symm).elim
      | omega
  intro i hi
  unfold slot
  split_ifs
  all_goals first
    | exact ok.2 _ (by omega)
    | exact left _ (by omega)
    | (rw [show i+1-1=s by omega];exact right (by omega))
    | (rw [show i+1-1=(i-1)+1 by omega];exact ok.2 _ (by omega))
    | omega

#print axioms rotate
#print axioms enter
end BurrP1.Batch.LocalMove.Distance
