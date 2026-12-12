import BroomPath
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanReservoir
open Degrees
variable {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

/-- O is the successor set of the proposed center. The remaining usable
predecessors P may be a strict subset, for example after reserving sources. -/
theorem entry_supply (tour : G.IsTournament) (S : Finset V) (z : V) (zs : z ∈ S)
    (best : ∀ x ∈ S, #(out G.Adj S x) ≤ #(out G.Adj S z))
    (P : Finset V) (sub : P ⊆ inc G.Adj S z) (y : V) (yp : y ∈ P) :
    #(out G.Adj P y) + 1 ≤ #(inc G.Adj (out G.Adj S z) y) := by
  let O := out G.Adj S z
  have ys := (mem_filter.mp (sub yp)).1
  have yz := (mem_filter.mp (sub yp)).2
  have ne : y ≠ z := fun e => tour.1 z (e ▸ yz)
  have yo : y ∉ O := fun h => (tour.2 y z ne).mp yz (mem_filter.mp h).2
  have cover : O ⊆ inc G.Adj O y ∪ out G.Adj O y := by
    intro x hx
    by_cases a : G.Adj x y
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,a⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,(tour.2 y x (fun e => yo (e ▸ hx))).mpr a⟩)
  have lo := (card_le_card cover).trans (card_union_le _ _)
  have dis : Disjoint (out G.Adj P y) (out G.Adj O y) := by
    apply disjoint_left.mpr
    intro x hp ho
    have h := (mem_filter.mp (sub (mem_filter.mp hp).1)).2
    exact (tour.2 x z (fun e => tour.1 z (e ▸ h))).mp h
      (mem_filter.mp (mem_filter.mp ho).1).2
  have nz : z ∉ out G.Adj P y ∪ out G.Adj O y := by
    intro h
    rcases mem_union.mp h with a|a
    · exact tour.1 z (mem_filter.mp (sub (mem_filter.mp a).1)).2
    · exact tour.1 z (mem_filter.mp (mem_filter.mp a).1).2
  have union : insert z (out G.Adj P y ∪ out G.Adj O y) ⊆ out G.Adj S y :=
    insert_subset (mem_filter.mpr ⟨zs,yz⟩) (union_subset
      (filter_subset_filter _ (sub.trans (filter_subset _ _)))
      (filter_subset_filter _ (filter_subset _ _)))
  have hi := (card_le_card union).trans (best y ys)
  rw [card_insert_of_notMem nz,card_union_of_disjoint dis] at hi
  change _ ≤ O.card at hi
  change _ ≤ #(inc G.Adj O y)
  omega

/-- A complete arm is split into two consecutive nonempty directed paths
on a total of ten vertices. The second ends at the parent of five sinks. -/
def SplitArm (G : Digraph V) (X Y : Finset V) : Prop :=
  ∃ (l r : ℕ) (lp : 0 < l) (rp : 0 < r), l+r=10 ∧
  ∃ (a : Fin l → V) (b : Fin r → V), Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧
    (∀ i j, i.val+1=j.val → G.Adj (a i) (a j)) ∧
    (∀ i j, i.val+1=j.val → G.Adj (b i) (b j)) ∧
    G.Adj (a ⟨l-1,by omega⟩) (b ⟨0,rp⟩) ∧
    ∃ F : Finset V, F ⊆ Y ∧ F.card = 5 ∧ (∀ i, b i ∉ F) ∧
      ∀ x ∈ F, G.Adj (b ⟨r-1,by omega⟩) x

inductive Batch (G : Digraph V) : ℕ → Finset V → Finset V → Prop
| empty : Batch G 0 ∅ ∅
| add {m : ℕ} {A B X Y : Finset V} : Batch G m A B → SplitArm G X Y →
    Disjoint X A → Disjoint Y B → Batch G (m+1) (X ∪ A) (Y ∪ B)

#print axioms entry_supply

/-- Fill the predecessor side first. Prefixes on the successor side are
allocated in reverse order. At most five extra prefix vertices are needed. -/
theorem mixed_batch (tour : G.IsTournament) (O P : Finset V) (g : ℕ)
    (supply : ∀ T ⊆ P, ∀ y ∈ T, #(out G.Adj T y)+1 ≤ #(inc G.Adj O y)) :
    ∃ (m : ℕ) (A B : Finset V), Batch G m A B ∧ A ⊆ O ∧ B ⊆ P ∧
      m ≤ g ∧ A.card+B.card=15*m ∧ A.card ≤ m+5 ∧
      (m = g ∨ P.card ≤ B.card+12) := by
  classical
  induction g generalizing P with
  | zero => exact ⟨0,∅,∅,.empty,empty_subset _,empty_subset _,by simp⟩
  | succ g ih =>
    by_cases small : P.card ≤ 12
    · exact ⟨0,∅,∅,.empty,empty_subset _,empty_subset _,by simp [small]⟩
    let l := max 1 (19-P.card)
    let r := 10-l
    have lp : 0 < l := by unfold l; omega
    have rp : 0 < r := by unfold r l; omega
    have len : l+r=10 := by unfold r l; omega
    obtain ⟨b,bi,bp,bc,half,last⟩ := exists_broom_path_with_initial_degree
      tour P rp (show 0 < 5 by omega) (by unfold r l; omega)
    obtain ⟨F,fs,fc⟩ := exists_subset_card_eq last
    let J := univ.image b
    let Y := J ∪ F
    have js : J ⊆ P := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact bp i
    have fj (x : V) (hx : x ∈ F) : x ∈ P \ J := (mem_filter.mp (fs hx)).1
    have ys : Y ⊆ P := union_subset js (fun x hx => (mem_sdiff.mp (fj x hx)).1)
    have jf : Disjoint J F := disjoint_left.mpr fun x hj hf => (mem_sdiff.mp (fj x hf)).2 hj
    have yc : Y.card = r+5 := by
      rw [show Y = J ∪ F from rfl,card_union_of_disjoint jf,fc]
      simp [J,card_image_of_injective _ bi]
    let T := P \ Y
    have tc : T.card = P.card-Y.card := card_sdiff_of_subset ys
    have ts : T ⊆ P := sdiff_subset
    obtain ⟨m,A,B,batch,ao,bt,mg,sz,ac,rest⟩ := ih T
      (fun E sub => supply E (sub.trans ts))
    let y := b ⟨0,rp⟩
    have ent : #(out G.Adj P y)+1 ≤ #(inc G.Adj O y) := supply P Subset.rfl y (bp _)
    change P.card ≤ 2 * #(out G.Adj P y)+1 at half
    have bs := card_le_card bt
    have cap : l+2*1-1 ≤ (inc G.Adj O y \ A).card := by
      have lo := card_sdiff_add_card_inter (inc G.Adj O y) A
      have up := card_le_card (show inc G.Adj O y ∩ A ⊆ A from inter_subset_right)
      unfold l at *
      omega
    obtain ⟨a,ai,ax,chain,_⟩ := exists_broom_path tour (inc G.Adj O y \ A)
      lp (show 0 < 1 by omega) cap
    let X := univ.image a
    have xc : X.card = l := by simp [X,card_image_of_injective _ ai]
    have xs : X ⊆ inc G.Adj O y \ A := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ax i
    have xa : Disjoint X A := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (xs hx)).2
    have yb : Disjoint Y B := disjoint_left.mpr fun _ hy hb => (mem_sdiff.mp (bt hb)).2 hy
    have piece : SplitArm G X Y := by
      refine ⟨l,r,lp,rp,len,a,b,ai,bi,fun i => mem_image_of_mem _ (mem_univ i),
        fun i => mem_union_left _ (mem_image_of_mem b (mem_univ i)),chain,bc,
        (mem_filter.mp (mem_sdiff.mp (ax _)).1).2,F,subset_union_right,fc,?_,?_⟩
      · exact fun i h => disjoint_left.mp jf (mem_image_of_mem b (mem_univ i)) h
      · exact fun x hx => (mem_filter.mp (fs hx)).2
    refine ⟨m+1,X ∪ A,Y ∪ B,.add batch piece xa yb,
      union_subset (fun x hx => (mem_filter.mp (mem_sdiff.mp (xs hx)).1).1) ao,
      union_subset ys (bt.trans ts),?_⟩
    rw [card_union_of_disjoint xa,card_union_of_disjoint yb]
    unfold l at *
    omega

#print axioms mixed_batch
end SumnerLowDegree.FanReservoir
