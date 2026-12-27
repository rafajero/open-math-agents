import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Basic
/-!
# Reassignment of tree columns after freeing a row
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
-/
open Finset
namespace ColumnRepair
variable {I V : Type} [Finite I] [DecidableEq V]

def Place (A : I → Finset V) (D : Finset V) : Prop :=
  ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ A i ∧ f i ∉ D

theorem test (A : I → Finset V) (D : Finset V) :
    Place A D ↔ ∀ S : Finset I, S.card ≤ (S.biUnion A \ D).card := by
  have eq (S : Finset I) : S.biUnion (fun i => A i \ D) = S.biUnion A \ D := by
    ext x
    simp only [mem_biUnion,mem_sdiff]
    constructor
    · rintro ⟨i,h,m,n⟩
      exact ⟨⟨i,h,m⟩,n⟩
    rintro ⟨⟨i,h,m⟩,n⟩
    exact ⟨i,h,m,n⟩
  simp only [Place, ← eq, all_card_le_biUnion_card_iff_existsInjective',mem_sdiff]

theorem spare (A : I → Finset V) (x : V) (free : Place A {x}) (S : Finset I)
    (hx : x ∈ S.biUnion A) : S.card + 1 ≤ (S.biUnion A).card := by
  have h := (test A _).mp free S
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx),card_singleton] at h
  have := card_pos.mpr ⟨x,hx⟩
  omega

theorem member (A : I → Finset V) (x y : V) (fy : Place A {y})
    (S : Finset I) (h : (S.biUnion A \ {x,y}).card < S.card) : x ∈ S.biUnion A := by
  by_contra hn
  apply h.not_ge
  apply ((test A _).mp fy S).trans
  apply card_le_card
  intro v hv
  simp only [mem_sdiff,mem_insert,mem_singleton] at hv ⊢
  exact ⟨hv.1,fun o => o.elim (fun e => hn (e ▸ hv.1)) hv.2⟩
theorem pair (A : I → Finset V) (x y : V) (ne : x ≠ y)
    (fx : Place A {x}) (fy : Place A {y}) :
    ¬ Place A {x,y} ↔ ∃ S : Finset I, x ∈ S.biUnion A ∧ y ∈ S.biUnion A ∧
      (S.biUnion A).card = S.card + 1 := by
  rw [test]
  constructor
  · intro fail
    push Not at fail
    obtain ⟨S,h⟩ := fail
    have hx := member A x y fy S h
    have hy := member A y x fx S (by rwa [pair_comm])
    have := spare A x fx S hx
    rw [card_sdiff_of_subset (show ({x,y} : Finset V) ⊆ S.biUnion A by
      exact insert_subset hx (singleton_subset_iff.mpr hy)),card_pair ne] at h
    exact ⟨S,hx,hy,by omega⟩
  rintro ⟨S,hx,hy,sz⟩ ok
  have h := ok S
  have sub : ({x,y} : Finset V) ⊆ S.biUnion A := by exact insert_subset hx (singleton_subset_iff.mpr hy)
  have := card_le_card sub
  rw [card_pair ne] at this
  rw [card_sdiff_of_subset sub,card_pair ne] at h
  omega
theorem trans (A : I → Finset V) (x y z : V) (ne : x ≠ z)
    (fx : Place A {x}) (fy : Place A {y}) (fz : Place A {z})
    (xy : ¬ Place A {x,y}) (yz : ¬ Place A {y,z}) : ¬ Place A {x,z} := by
  classical
  by_cases e : x = y
  · rwa [e]
  by_cases q : y = z
  · rwa [← q]
  obtain ⟨S,hx,hy,cs⟩ := (pair A x y e fx fy).mp xy
  obtain ⟨T,ky,kz,ct⟩ := (pair A y z q fy fz).mp yz
  have sub : (S ∩ T).biUnion A \ {y} ⊆ (S.biUnion A ∩ T.biUnion A).erase y := by
    intro v hv
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hv
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hh
    exact mem_erase.mpr ⟨fun eq => hn (mem_singleton.mpr eq),mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,vi⟩,mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,vi⟩⟩⟩
  have l := ((test A _).mp fy (S ∩ T)).trans (card_le_card sub)
  have mem := mem_inter.mpr (show y ∈ S.biUnion A ∧ y ∈ T.biUnion A from ⟨hy,ky⟩)
  have p := card_pos.mpr ⟨y,mem⟩
  rw [card_erase_of_mem mem] at l
  have a := card_union_add_card_inter S T
  have b := card_union_add_card_inter (S.biUnion A) (T.biUnion A)
  have j : x ∈ (S ∪ T).biUnion A := by rw [union_biUnion]; exact mem_union_left _ hx
  have k := spare A x fx _ j
  apply (pair A x z ne fx fz).mpr
  refine ⟨S ∪ T,j,by rw [union_biUnion]; exact mem_union_right _ kz,?_⟩
  rw [union_biUnion] at k ⊢
  omega

/-- A candidate pays one connector and the missing high row. -/
def Edge (G : SimpleGraph V) (H F : Finset V) (ok : V → Prop) (y u : V) : Prop :=
  ok y ∧ y ∉ F ∧ u ∈ H ∧ u ∉ F ∧ G.Adj y u

/-- All remaining columns must be assigned by a single injection. -/
def Repair (A : I → Finset V) (G : SimpleGraph V) (H F : Finset V) (ok : V → Prop) : Prop :=
  ∃ y u, Edge G H F ok y u ∧ ∃ f : I → V, Function.Injective f ∧
    ∀ i, f i ∈ A i ∧ f i ∉ F ∧ f i ≠ y ∧ f i ≠ u

omit [Finite I] in
theorem install (A : I → Finset V) (G : SimpleGraph V) (H F : Finset V) (ok : V → Prop)
    (outside : ∀ i, Disjoint (A i) F) {y u : V}
    (p : Edge G H F ok y u) (a : Place A {y,u}) : Repair A G H F ok := by
  obtain ⟨f,hf,h⟩ := a
  refine ⟨y,u,p,f,hf,fun i => ⟨(h i).1,disjoint_left.mp (outside i) (h i).1,?_⟩⟩
  simpa only [mem_insert, mem_singleton, not_or] using (h i).2

/-- Recognize repair using a path of individually releasable positions.
Only the endpoints have to be free together at the start. -/
theorem path (A : I → Finset V) (G : SimpleGraph V) (H F : Finset V) (ok : V → Prop)
    (outside : ∀ i, Disjoint (A i) F) {x z : V} (ne : x ≠ z) (ends : Place A {x,z})
    (walk : Relation.ReflTransGen (fun y u => Place A {y} ∧ Place A {u} ∧
      (Edge G H F ok y u ∨ Edge G H F ok u y)) x z) :
    Repair A G H F ok := by
  by_contra no
  have block : ∀ y u, (Edge G H F ok y u ∨ Edge G H F ok u y) → ¬ Place A {y,u} := by
    intro y u step h
    rcases step with e | e
    · exact no (install A G H F ok outside e h)
    rw [pair_comm] at h
    exact no (install A G H F ok outside e h)
  have fx : Place A {x} := by
    obtain ⟨f,hf,h⟩ := ends
    exact ⟨f,hf,fun i => ⟨(h i).1,fun e => (h i).2
      (mem_insert.mpr (.inl (mem_singleton.mp e)))⟩⟩
  suffices z = x ∨ ¬ Place A {x,z} from this.elim (fun e => ne e.symm) (fun b => b ends)
  clear ends ne
  induction walk with
  | refl => exact .inl rfl
  | @tail y u _ step ih =>
    obtain ⟨fy,fu,e⟩ := step
    by_cases eq : x = u
    · exact .inl eq.symm
    right
    rcases ih with rfl | bad
    · exact block _ _ e
    exact trans A x y u eq fx fy fu bad (block _ _ e)

/-- A family of possible pivots with a common reserve set and a
common initial assignment. The column lists may depend on the pivot.
If no pivot works, every eligible connector with two initially free
ends is compulsory in every compatible reassignment at that pivot. -/
theorem forced {P : Type} (A : P → I → Finset V) (G : SimpleGraph V)
    (H F : Finset V) (ok : P → V → Prop)
    (outside : ∀ p i, Disjoint (A p i) F)
    (f : I → V) (inj : Function.Injective f) (old : ∀ p i, f i ∈ A p i)
    (fail : ∀ p, ¬ Repair (A p) G H F (ok p))
    (p : P) (y u v : V) (eu : Edge G H F (ok p) y u) (ev : Edge G H F (ok p) y v)
    (ne : u ≠ v) (free : ∀ i, f i ≠ u ∧ f i ≠ v) :
    ∃ S : Finset I, y ∈ S.biUnion (A p) ∧ (S.biUnion (A p)).card = S.card := by
  have ends : Place (A p) {u,v} := by
    refine ⟨f,inj,fun i => ⟨old p i,?_⟩⟩
    simpa only [mem_insert,mem_singleton,not_or] using free i
  have no : ¬ Place (A p) {y} := by
    intro fy
    have fu : Place (A p) {u} :=
      ⟨f,inj,fun i => ⟨old p i,fun e => (free i).1 (mem_singleton.mp e)⟩⟩
    have fv : Place (A p) {v} :=
      ⟨f,inj,fun i => ⟨old p i,fun e => (free i).2 (mem_singleton.mp e)⟩⟩
    apply fail p
    apply path (A p) G H F (ok p) (outside p) ne ends
    exact .tail (.single ⟨fu,fy,.inr eu⟩) ⟨fy,fv,.inl ev⟩
  rw [test] at no
  push Not at no
  obtain ⟨S,lt⟩ := no
  have base : Place (A p) ∅ := ⟨f,inj,fun i => ⟨old p i,notMem_empty _⟩⟩
  have ge := (test _ _).mp base S
  rw [sdiff_empty] at ge
  have mem : y ∈ S.biUnion (A p) := by
    by_contra hn
    apply lt.not_ge
    apply ge.trans
    apply card_le_card
    intro x hx
    exact mem_sdiff.mpr ⟨hx,fun h => hn ((mem_singleton.mp h) ▸ hx)⟩
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr mem),card_singleton] at lt
  exact ⟨S,mem,by omega⟩

end ColumnRepair
