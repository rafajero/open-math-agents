import TurnRemote
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

noncomputable def lows (R : Finset V) := R.filter fun x => (nb G R x).card = 5

omit [Fintype V] in
theorem fiveLow (h : Rich G R 6) (thin : Thin G R) (p : Link.Paint G R) (n : R.card = 14) :
    5 ≤ (lows G R).card := by
  have no : ¬ Link.Pressure G R := fun pr => Link.impossible G h thin p pr n
  unfold Link.Pressure at no
  push Not at no
  obtain ⟨y,yr,d,small⟩ := no
  obtain ⟨v,vr,vy,yv,e⟩ := remoteLow G h thin n yr d
  let A := nb G R y
  let L := A \ Link.high G R A
  have hl : Link.high G R A ⊆ A := filter_subset _ _
  have l : 3 ≤ L.card := by
    unfold L A
    rw [card_sdiff_of_subset hl,d]
    unfold A
    omega
  have sub : L ⊆ lows G R := by
    intro t i
    obtain ⟨a,b⟩ := mem_sdiff.mp i
    have lo := (h t (included G a)).1
    have hi : ¬ 6 ≤ (nb G R t).card := fun q => b (mem_filter.mpr ⟨a,q⟩)
    exact mem_filter.mpr ⟨included G a,by omega⟩
  have dis : Disjoint ({v,y} : Finset V) L := by
    apply disjoint_left.mpr
    intro w i j
    have yw := ((nbMem G).mp (mem_sdiff.mp j).1).2
    rcases mem_insert.mp i with rfl|k
    · exact yv yw
    exact yw.ne (mem_singleton.mp k).symm
  have b := card_le_card (union_subset
    (show ({v,y} : Finset V) ⊆ lows G R from insert_subset (mem_filter.mpr ⟨vr,e⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨yr,d⟩))) sub)
  rw [card_union_of_disjoint dis,card_pair vy] at b
  omega

omit [Fintype V] in
/-- Degree sum on an arbitrary finite induced domain, in the local nb notation. -/
theorem parity (R : Finset V) : ∃ k : ℕ, (∑ t ∈ R, (nb G R t).card) = 2*k := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x R no ih =>
    obtain ⟨k,e⟩ := ih
    have row (t : V) : (nb G (insert x R) t).card = (nb G R t).card + (nb G {x} t).card := by
      have eq : nb G (insert x R) t = nb G R t ∪ nb G {x} t := by
        ext y
        simp only [nbMem,mem_insert,mem_union,mem_singleton]
        tauto
      have dis : Disjoint (nb G R t) (nb G {x} t) :=
        disjoint_left.mpr fun _ i j => no ((mem_singleton.mp (included G j)) ▸ included G i)
      rw [eq,card_union_of_disjoint dis]
    have a : nb G {x} x = ∅ := eq_empty_iff_forall_notMem.mpr fun t i =>
      ((nbMem G).mp i).2.ne (mem_singleton.mp (included G i)).symm
    refine ⟨k + (nb G R x).card,?_⟩
    simp_rw [row]
    rw [sum_insert no,a,card_empty,sum_add_distrib,e,Link.incidences G R {x},sum_singleton]
    omega

omit [Fintype V] in
theorem sixLow (h : Rich G R 6) (thin : Thin G R) (p : Link.Paint G R) (n : R.card = 14) :
    6 ≤ (lows G R).card := by
  classical
  have l := fiveLow G h thin p n
  obtain ⟨k,e⟩ := parity G R
  have step : ∀ t ∈ R, (nb G R t).card + (if (nb G R t).card = 5 then 1 else 0) = 6 := by
    intro t i
    have u := (h t i).1
    have b := Sync.eight G h thin i n.ge
    split <;> omega
  have d := sum_congr (s₁:=R) rfl step
  rw [sum_add_distrib,e,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,n] at d
  unfold lows at *
  omega

#print axioms fiveLow
#print axioms parity
#print axioms sixLow
end E628.Turn
