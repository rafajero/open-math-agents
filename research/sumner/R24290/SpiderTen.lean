import Spokes
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Spider
open Degrees FanReservoir
variable {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem path_start (tour : G.IsTournament) (S : Finset V) {r : ℕ}
    (hr : 1 < r) (size : r ≤ S.card) :
    ∃ f : Fin r → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      (∀ i j, i.val+1=j.val → G.Adj (f i) (f j)) ∧
      S.card ≤ 2 * #(out G.Adj S (f ⟨0,by omega⟩)) + 1 := by
  obtain ⟨b,bi,bp,bc,half,last⟩ := exists_broom_path_with_initial_degree
    tour S (show 0 < r-1 by omega) (show 0 < 1 by omega) (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp last
  obtain ⟨mem,edge⟩ := mem_filter.mp hx
  obtain ⟨xs,fresh⟩ := mem_sdiff.mp mem
  have ne (i : Fin (r-1)) : b i ≠ x := fun h => fresh (mem_image.mpr ⟨i,mem_univ i,h⟩)
  let f (i : Fin r) := if h : i.val < r-1 then b ⟨i.val,h⟩ else x
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i j eq
    unfold f at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (@Fin.val (r-1)) (bi eq))
    · exact (ne _ eq).elim
    · exact (ne _ eq.symm).elim
    · exact Fin.ext (by omega)
  · intro i
    unfold f
    split
    · exact bp _
    · exact xs
  · intro i j hij
    unfold f
    rw [dif_pos (show i.val < r-1 by omega)]
    split
    · exact bc _ _ hij
    · have eq : (⟨i.val,by omega⟩ : Fin (r-1)) = ⟨r-1-1,by omega⟩ := Fin.ext (by change i.val = r-1-1; omega)
      rw [eq]
      exact edge
  · simpa [f,show 0 < r-1 by omega] using half

#print axioms path_start
def SplitArm (G : Digraph V) (X Y : Finset V) : Prop :=
  ∃ (l r : ℕ) (lp : 0 < l) (rp : 0 < r), l+r=10 ∧
  ∃ (a : Fin l → V) (b : Fin r → V), Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧
    (∀ i j, i.val+1=j.val → G.Adj (a i) (a j)) ∧
    (∀ i j, i.val+1=j.val → G.Adj (b i) (b j)) ∧
    G.Adj (a ⟨l-1,by omega⟩) (b ⟨0,rp⟩) 

inductive Batch (G : Digraph V) : ℕ → Finset V → Finset V → Prop
| empty : Batch G 0 ∅ ∅
| add {m : ℕ} {A B X Y : Finset V} : Batch G m A B → SplitArm G X Y →
    Disjoint X A → Disjoint Y B → Batch G (m+1) (X ∪ A) (Y ∪ B)

theorem mixed_batch (tour : G.IsTournament) (O P : Finset V) (g : ℕ)
    (supply : ∀ T ⊆ P, ∀ y ∈ T, #(out G.Adj T y)+1 ≤ #(inc G.Adj O y)) :
    ∃ (m : ℕ) (A B : Finset V), Batch G m A B ∧ A ⊆ O ∧ B ⊆ P ∧
      m ≤ g ∧ A.card+B.card=10*m ∧ A.card ≤ m+3 ∧
      (m = g ∨ P.card ≤ B.card+5) := by
  classical
  induction g generalizing P with
  | zero => exact ⟨0,∅,∅,.empty,empty_subset _,empty_subset _,by simp⟩
  | succ g ih =>
    by_cases small : P.card ≤ 5
    · exact ⟨0,∅,∅,.empty,empty_subset _,empty_subset _,by simp [small]⟩
    let l := max 1 (10-P.card)
    let r := 10-l
    have lp : 0 < l := by unfold l; omega
    have rp : 0 < r := by unfold r l; omega
    have len : l+r=10 := by unfold r l; omega
    obtain ⟨b,bi,bp,bc,half⟩ := path_start tour P (show 1 < r by unfold r l; omega) (by unfold r l; omega)
    let Y := univ.image b
    have ys : Y ⊆ P := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact bp i
    have yc : Y.card = r := by simp [Y,card_image_of_injective _ bi]
    let T := P \ Y
    have tc : T.card = P.card-Y.card := card_sdiff_of_subset ys
    have ts : T ⊆ P := sdiff_subset
    obtain ⟨m,A,B,batch,ao,bt,mg,sz,ac,rest⟩ := ih T
      (fun E sub => supply E (sub.trans ts))
    let y := b ⟨0,rp⟩
    have ent : #(out G.Adj P y)+1 ≤ #(inc G.Adj O y) := supply P Subset.rfl y (bp _)
    change P.card ≤ 2 * #(out G.Adj P y)+1 at half
    have bs := card_le_card bt
    have cap : l ≤ (inc G.Adj O y \ A).card := by
      have lo := card_sdiff_add_card_inter (inc G.Adj O y) A
      have up := card_le_card (show inc G.Adj O y ∩ A ⊆ A from inter_subset_right)
      unfold l at *
      omega
    obtain ⟨a,ai,ax,chain⟩ : ∃ a : Fin l → V, Function.Injective a ∧
        (∀ i, a i ∈ inc G.Adj O y \ A) ∧ (∀ i j, i.val+1=j.val → G.Adj (a i) (a j)) := by
      by_cases big : 1 < l
      · obtain ⟨a,ai,ax,chain,_⟩ := path_start tour _ big cap
        exact ⟨a,ai,ax,chain⟩
      · obtain ⟨x,hx⟩ := card_pos.mp (lp.trans_le cap)
        exact ⟨fun _ => x, fun i j _ => Fin.ext (by omega), fun _ => hx, fun i j h => by omega⟩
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
        fun i => mem_image_of_mem _ (mem_univ i),chain,bc,
        (mem_filter.mp (mem_sdiff.mp (ax _)).1).2⟩
    refine ⟨m+1,X ∪ A,Y ∪ B,.add batch piece xa yb,
      union_subset (fun x hx => (mem_filter.mp (mem_sdiff.mp (xs hx)).1).1) ao,
      union_subset ys (bt.trans ts),?_⟩
    rw [card_union_of_disjoint xa,card_union_of_disjoint yb]
    unfold l at *
    omega

#print axioms mixed_batch
end SumnerLowDegree.Spider
