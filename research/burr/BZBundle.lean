import BYBundle
/- Burr • P02.1.4 L13.5 • BZ • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- BZFault
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [DecidableEq V] {b : ℕ}
set_option maxHeartbeats 2200000

/-- Removing one candidate from a large list can make the union too
small only if the two remaining lists coincide. -/
theorem equalAfterErase (D E : Finset V) (y : V) (big : b ≤ D.card)
    (near : b-1 ≤ E.card) (fail : (D.erase y ∪ E).card < b) :
    y∈D ∧ D.card=b ∧ E.card=b-1 ∧ D.erase y=E := by
  have ld : (D.erase y).card ≤ (D.erase y ∪ E).card := card_le_card subset_union_left
  have le : E.card ≤ (D.erase y ∪ E).card := card_le_card subset_union_right
  have hit : y∈D := by
    by_contra h
    rw [erase_eq_of_notMem h] at ld fail
    omega
  have := card_erase_add_one hit
  refine ⟨hit,by omega,by omega,?_⟩
  exact (eq_of_subset_of_card_le subset_union_left (by omega :
    (D.erase y ∪ E).card ≤ (D.erase y).card)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega : (D.erase y ∪ E).card ≤ E.card)).symm
#print axioms equalAfterErase

/-- Every two failed candidates would have to point to each other.
Here E may be any family of lists contained in their outneighbourhoods. -/
theorem oneException (A : V → V → Prop) (ori : ∀ x y, A x y → ¬ A y x)
    (D Y : Finset V) (E : V → Finset V) (big : b ≤ D.card)
    (near : ∀ y∈Y, b-1 ≤ (E y).card) (edge : ∀ y∈Y, ∀ z∈E y, A y z) :
    (Y.filter fun y => (D.erase y ∪ E y).card < b).card ≤ 1 := by
  let bad := Y.filter fun y => (D.erase y ∪ E y).card < b
  have form (y) (hy : y∈bad) : y∈D ∧ D.erase y=E y := by
    obtain ⟨mem,fail⟩ := mem_filter.mp hy
    obtain ⟨hit,_,_,eq⟩ := equalAfterErase D (E y) y big (near y mem) fail
    exact ⟨hit,eq⟩
  have arrow (y z) (hy : y∈bad) (hz : z∈bad) (ne : y≠z) : A y z := by
    apply edge y (mem_filter.mp hy).1
    rw [← (form y hy).2]
    exact mem_erase.mpr ⟨ne.symm,(form z hz).1⟩
  apply card_le_one.mpr
  intro y hy z hz
  by_contra ne
  exact ori _ _ (arrow y z hy hz ne) (arrow z y hz hy (Ne.symm ne))
#print axioms oneException

/-- For a fixed first parent f, two candidates suffice to attain all
three Hall bounds after deleting the spine and both parents. -/
theorem spareMixed [Fintype V] (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y,A x y → ¬ A y x) (P : Finset V) (f : V) (Y : Finset V)
    (two : 2≤Y.card) (big : b≤(out A univ f \ P).card)
    (near : ∀ y∈Y,b-1≤(out A univ y \ insert f P).card) :
    ∃ y∈Y, b-1≤(out A univ f \ insert y (insert f P)).card ∧
      b-1≤(out A univ y \ insert y (insert f P)).card ∧
      b≤((out A univ f \ insert y (insert f P)) ∪
          (out A univ y \ insert y (insert f P))).card := by
  let D := out A univ f \ P
  let E (y : V) := out A univ y \ insert f P
  have cap := oneException A ori D Y E big near
    (fun _ _ _ h => (mem_filter.mp (mem_sdiff.mp h).1).2)
  obtain ⟨y,hy,ok⟩ := exists_mem_notMem_of_card_lt_card (cap.trans_lt two)
  have good : b ≤ (D.erase y ∪ E y).card :=
    le_of_not_gt (fun h => ok (mem_filter.mpr ⟨hy,h⟩))
  have alone : b-1 ≤ (D.erase y).card := by
    have large : b ≤ D.card := big
    by_cases h : y∈D
    · have := card_erase_add_one h;omega
    rw [erase_eq_of_notMem h];omega
  have left : out A univ f \ insert y (insert f P) = D.erase y := by
    ext z
    simp only [D,mem_erase,mem_sdiff,mem_insert]
    have ne (h : z ∈ out A univ f) : z ≠ f := by
      rintro rfl
      exact ori _ _ (mem_filter.mp h).2 (mem_filter.mp h).2
    tauto
  have right : out A univ y \ insert y (insert f P) = E y := by
    ext z
    simp only [E,mem_sdiff,mem_insert]
    have ne (h : z ∈ out A univ y) : z ≠ y := by
      rintro rfl
      exact ori _ _ (mem_filter.mp h).2 (mem_filter.mp h).2
    tauto
  refine ⟨y,hy,?_⟩
  rw [left,right]
  exact ⟨alone,near y hy,good⟩
#print axioms spareMixed
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BZHall
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
theorem mixedHall (P : Finset V) (g : Fin 2 → V) (w : Fin b → Fin 2)
    (onto : Function.Surjective w) (L : Fin 2 → Finset V)
    (ok : ∀ z, L z ⊆ out A univ (g z) \ (P ∪ univ.image g))
    (few : ∀ z,b-1≤(L z).card) (all : b≤(univ.biUnion L).card) :
    ∃ l : Fin b → V, Seats A P g w l := by
  have hall (J : Finset (Fin b)) : J.card ≤ (J.biUnion (L ∘ w)).card := by
    by_cases ne : J.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp ne]
    by_cases full : J=univ
    · rw [full,card_univ,Fintype.card_fin]
      apply all.trans
      apply card_le_card
      intro v hv
      obtain ⟨z,_,hz⟩ := mem_biUnion.mp hv
      obtain ⟨i,rfl⟩ := onto z
      exact mem_biUnion.mpr ⟨i,mem_univ _,hz⟩
    obtain ⟨i,hi⟩ := ne
    have small : J.card < b := by
      simpa using card_lt_card (show J ⊂ univ from Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,full⟩)
    exact le_trans ((show J.card≤b-1 by omega).trans (few (w i))) (card_le_card
      (fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩))
  obtain ⟨l,li,hl⟩ := (all_card_le_biUnion_card_iff_existsInjective' (L ∘ w)).mp hall
  refine ⟨l,li,?_⟩
  intro y
  obtain ⟨a,e⟩ := mem_sdiff.mp (ok (w y) (hl y))
  exact ⟨e,(mem_filter.mp a).2⟩
#print axioms mixedHall
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BZSeats
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 2200000
include ori in
theorem seatFinish (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i j,i.val+1=j.val → A (p i) (p j))
    (big : ∀ i, c+b+2 ≤ (inc A univ (p i)).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (g : Fin 2 → V) (gi : Function.Injective g)
    (att : ∀ z, A (g z) (p (a z)) ∧ g z ∉ univ.image p)
    (seated : ∃ l, Seats A (univ.image p) g w l) : Placed A a w := by
  obtain ⟨l,seats⟩ := seated
  let P := univ.image p
  have hc := (a 0).isLt
  let o : Fin c := ⟨0,by omega⟩
  let K := univ.image g ∪ univ.image l
  have small : K.card ≤ 2+b := (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
  have := outside A ori univ p o
  have := big o
  obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < (inc A univ (p o) \ P).card by unfold P;omega)
  obtain ⟨incoming,miss⟩ := mem_sdiff.mp hv
  exact fromParts A p pi a w Fin.elim0 path g l v gi att seats o rfl (mem_filter.mp incoming).2 miss
    (fun j h => off (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,h⟩)))
    (fun j h => off (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,h⟩)))
#print axioms seatFinish
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BZEnd
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
include ori in
theorem mixedEnd (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i j,i.val+1=j.val → A (p i) (p j))
    (big : ∀ i, c+b+2 ≤ (inc A univ (p i)).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (u v : Fin 2) (ne : u≠v) (f : V) (Y : Finset V) (two : 2≤Y.card)
    (fa : A f (p (a u))) (fp : f∉univ.image p)
    (good : ∀ y∈Y, A y (p (a v)) ∧ y∉univ.image p ∧ f≠y)
    (hf : b≤(out A univ f \ univ.image p).card)
    (hy : ∀ y∈Y,b-1≤(out A univ y \ insert f (univ.image p)).card) :
    Placed A a w := by
  obtain ⟨y,hy',cf,cy,cu⟩ := spareMixed A ori _ _ _ two hf hy
  obtain ⟨ya,yp,sep⟩ := good y hy'
  let g (z : Fin 2) := if z=u then f else y
  let L (z : Fin 2) := out A univ (g z) \ insert y (insert f (univ.image p))
  have either (z : Fin 2) : z=u ∨ z=v := by omega
  have gu : g u = f := by simp [g]
  have gv : g v = y := by simp [g,Ne.symm ne]
  have gi : Function.Injective g := by
    intro i j h
    rcases either i with rfl|rfl <;> rcases either j with rfl|rfl
    · rfl
    · rw [gu,gv] at h;exact (sep h).elim
    · rw [gu,gv] at h;exact (sep h.symm).elim
    rfl
  have att (z) : A (g z) (p (a z)) ∧ g z ∉ univ.image p := by
    rcases either z with rfl|rfl
    · rw [gu];exact ⟨fa,fp⟩
    rw [gv];exact ⟨ya,yp⟩
  apply seatFinish A ori p pi path big a w g gi att
  apply mixedHall A _ g w onto L
  · intro z l hl
    obtain ⟨a0,h0⟩ := mem_sdiff.mp hl
    refine mem_sdiff.mpr ⟨a0,fun h => h0 ?_⟩
    rcases mem_union.mp h with h|h
    · exact mem_insert_of_mem (mem_insert_of_mem h)
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rcases either i with rfl|rfl <;> simp [gu,gv]
  · intro z
    unfold L
    rcases either z with rfl|rfl
    · rw [gu];exact cf
    rw [gv];exact cy
  apply cu.trans
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with h|h
  · exact mem_biUnion.mpr ⟨u,mem_univ _,by unfold L;rw [gu];exact h⟩
  exact mem_biUnion.mpr ⟨v,mem_univ _,by unfold L;rw [gv];exact h⟩
#print axioms mixedEnd
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
