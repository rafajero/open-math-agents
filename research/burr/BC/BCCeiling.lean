import BCChords
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


omit [Fintype V] in
/-- The last admissible chord may lie at or beyond c. Its predecessor
bound is now compared with the full interval ending at c+s. -/
theorem ceilingGap {δ e : ℕ} (P : Fin n → V) (x j : Fin n) (xj : x.val+1=j.val)
    (arc : A (P j) (P x)) (sm : x.val+1<c) (span : x.val+1+δ<c+s)
    (all : ∀ y : Fin n,x.val<y.val → y.val≤x.val+1+δ → A (P y) (P x) →
      Entry A P x y ((c-1-x.val)+a) (c+s+(y.val-x.val-1)) e) :
    a+δ≤s+e := by
  have far := (all j (by omega) (by omega) arc).2
  rw [show j.val-x.val-1=0 by omega,Nat.add_zero] at far
  let C := univ.filter fun y : Fin n => x.val<y.val ∧ y.val≤x.val+1+δ ∧ A (P y) (P x)
  obtain ⟨y,hy,mx⟩ := C.exists_max_image Fin.val
    ⟨j,mem_filter.mpr ⟨mem_univ _,by omega,by omega,arc⟩⟩
  obtain ⟨_,xy,ly,ay⟩ := mem_filter.mp hy
  have many := (all y xy ly ay).1
  let T := univ.filter fun z : Fin n =>
    y.val≤z.val ∧ z.val<c+s+(y.val-x.val-1) ∧ A (P z) (P x)
  let F := univ.filter fun z : Fin n => x.val+1+δ<z.val ∧ z.val<c+s
  let K := univ.filter fun z : Fin n => c+s≤z.val ∧ A (P z) (P x)
  change K.card≤e at far
  change (c-1-x.val)+a≤T.card at many
  have sub : T⊆insert y (F ∪ K) := by
    intro z hz
    obtain ⟨_,yz,_,az⟩ := mem_filter.mp hz
    by_cases le : z.val≤x.val+1+δ
    · have := mx z (mem_filter.mpr ⟨mem_univ _,by omega,le,az⟩)
      exact mem_insert.mpr (.inl (Fin.ext (by omega)))
    apply mem_insert_of_mem
    by_cases first : z.val<c+s
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by omega,first⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,az⟩)
  have := (card_le_card sub).trans (card_insert_le _ _)
  have := card_union_le F K
  have := Ascent.width F (x.val+1+δ+1) (c+s) (fun _ h => (mem_filter.mp h).2)
  omega
#print axioms ceilingGap

end BurrP1.Twin.Spine.Packing
