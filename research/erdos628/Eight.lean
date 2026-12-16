import Merge
import Contact
import Fold

/- Erdős 628 P23. Rafael Jerônimo (@rafajero) with Codex.
   Minimality ranges over all smaller graphs on subsets of the ambient type. -/
namespace E628.Eight
open Finset E628.Block E628.Fold E628.UniformCut
open TihanySeparator (paint lower)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B S X : Finset V} {h : V} {k : ℕ}

omit [Fintype V] in
theorem pull (out : h ∉ B) (st : Stable G S) (cover : X ⊆ B ∪ S)
    {f : V → Fin k} (hf : TihanySeparator.Proper (collapse G S h) (insert h B) f) :
    ∃ g : V → Fin k, TihanySeparator.Proper G X g ∧ ∀ x ∈ S, g x = f h := by
  let g := fun x => if x ∈ S then f h else f x
  refine ⟨g,?_,fun x hx => if_pos hx⟩
  have bx {x : V} (hx : x ∈ X) (no : x ∉ S) := (mem_union.mp (cover hx)).resolve_right no
  have nh {x : V} (hx : x ∈ B) : x ≠ h := fun e => out (e ▸ hx)
  intro x hx y hy e
  by_cases xs : x ∈ S <;> by_cases ys : y ∈ S
  · exact False.elim (st x xs y ys e)
  · have yb := bx hy ys
    simpa only [g,if_pos xs,if_neg ys] using
      hf h (mem_insert_self _ _) y (mem_insert_of_mem yb) (Or.inr (Or.inl ⟨rfl,nh yb,x,xs,e.symm⟩))
  · have xb := bx hx xs
    simpa only [g,if_neg xs,if_pos ys] using
      hf x (mem_insert_of_mem xb) h (mem_insert_self _ _) (Or.inr (Or.inr ⟨rfl,nh xb,y,ys,e⟩))
  · have xb := bx hx xs
    have yb := bx hy ys
    simpa only [g,if_neg xs,if_neg ys] using
      hf x (mem_insert_of_mem xb) y (mem_insert_of_mem yb) (Or.inl ⟨nh xb,nh yb,e⟩)

theorem rankFold (out : h ∉ B) (st : Stable G S) (cover : X ⊆ B ∪ S)
    (rb : rk G B ≤ 7)
    (forced : ∀ f : V → Fin 7, TihanySeparator.Proper G X f → ¬ ∃ c, ∀ x ∈ S, f x = c) :
    rk (collapse G S h) (insert h B) = 8 := by
  let H := collapse G S h
  have nh {x : V} (hx : x ∈ B) : x ≠ h := fun e => out (e ▸ hx)
  have small : rk H B ≤ 7 := by
    obtain ⟨f,hf,_,_⟩ := paint G (by decide : 0 < 7) univ (S:=B) (by simpa [rk] using rb)
    exact lower H (f:=f) (fun x hx y hy e => hf _ hx _ hy ((off G (nh hx) (nh hy)).mp e))
  have one : rk H {h} ≤ 1 := stableLow H (by
    intro x hx y hy e
    exact e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm))
  have u := runion H {h} B
  rw [singleton_union] at u
  change rk H (insert h B) = 8
  by_contra bad
  have low : rk H (insert h B) ≤ 7 := by omega
  obtain ⟨f,hf,_,_⟩ := paint H (by decide : 0 < 7) univ (S:=insert h B)
    (by simpa [rk] using low)
  obtain ⟨g,hg,eq⟩ := pull G out st cover hf
  exact forced g hg ⟨f h,eq⟩

def Minimal (W : Finset V) : Prop :=
  ∀ (H : SimpleGraph V) (U : Finset V), U.card < W.card → rk H U = 8 →
    (∀ Q ⊆ U, H.IsClique (Q : Set V) → Q.card ≤ 4) → Split H U 6 3

#print axioms pull
#print axioms rankFold
#print axioms Minimal

theorem smallerCritical (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (mn : Minimal W) : ∀ u ∈ W, rk G (W.erase u) < rk G W := by
  intro u hu
  by_contra! bad
  have le := erase_subset u W
  obtain ⟨T,ss,l,r⟩ := mn G (W.erase u) (card_erase_lt_of_mem hu)
    (((rmono G le).antisymm bad).trans rank) (fun Q hq => cap Q (hq.trans le))
  exact ns ⟨T,ss.trans le,l,r.trans (rmono G (sdiff_subset_sdiff le (Subset.refl T)))⟩

theorem discardLow (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card = 7) (lo : rk G A ≤ 2) :
    False := by
  let S := W \ (A ∪ B)
  let X := W \ A
  change S.card = 7 at sz
  obtain ⟨z,za⟩ := an
  have zb := disjoint_left.mp dis za
  have xe : X ⊆ W.erase z := by
    intro x hx
    obtain ⟨xw,xa⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun e => xa (e ▸ za),xw⟩
  have drop : rk G X < 8 :=
    (rmono G xe).trans_lt ((smallerCritical G rank ns cap mn z (aw za)).trans_eq rank)
  have ds : Disjoint B S := disjoint_left.mpr fun _ b s =>
    (mem_sdiff.mp s).2 (mem_union_right _ b)
  have sx : S ⊆ X := by
    intro x hx
    simp only [X,S,mem_sdiff,mem_union] at hx ⊢
    tauto
  have bx : B ⊆ X := fun _ b => mem_sdiff.mpr ⟨bw b,disjoint_right.mp dis b⟩
  have cover : X ⊆ B ∪ S := by
    intro x hx
    simp only [X,S,mem_sdiff,mem_union] at hx ⊢
    tauto
  obtain ⟨st,rb,_⟩ := StableCut.lowSide G rank drop ns aw bw dis anti sz lo cap
  have rain := (Rain.lowRainbow G rank drop ns aw dis anti sz lo cap).2
  have unif := lowUniform G rank drop ns aw bw dis anti sz lo cap
  have contacts := contactCap G unif st sx bx ds sz (fun Q qs => cap Q (qs.trans sdiff_subset))
  have high := rankFold G zb st cover rb.le (by
    rintro f hf ⟨c,hc⟩
    have small : S.card ≤ 1 := card_le_one.mpr fun _ p _ q =>
      rain f hf p q ((hc _ p).trans (hc _ q).symm)
    omega)
  have small : (insert z B).card < W.card := by
    have bound := card_le_card ((union_subset bx sx).trans (show X ⊆ W from sdiff_subset))
    rw [card_union_of_disjoint ds] at bound
    rw [card_insert_of_notMem zb]
    omega
  have transfer := Merge.noSplit G unif sz (union_subset bx sx) sdiff_subset zb ds ns
  exact transfer (mn _ _ small high
    (capLift G (d:=3) (fun Q q => cap Q (q.trans bw)) contacts))
#print axioms smallerCritical
#print axioms discardLow

/-- Every separation of a minimum counterexample in the class with
chromatic number eight and clique number at most four has order ≥ 8. -/
theorem eight (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty) (bn : B.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    8 ≤ (W \ (A ∪ B)).card := by
  by_contra! small
  have low := High.seven G rank (smallerCritical G rank ns cap mn) ns aw bw an bn dis anti
  have sz : (W \ (A ∪ B)).card = 7 := by omega
  by_cases la : rk G A ≤ 2
  · exact discardLow G rank ns cap mn aw bw an dis anti sz la
  by_cases lb : rk G B ≤ 2
  · exact discardLow G rank ns cap mn bw aw bn dis.symm
      (fun _ b _ a e => anti _ a _ b e.symm) (by rwa [union_comm]) lb
  exact ns (Seven.highSplit G rank.ge aw bw dis anti sz.le (by omega) (by omega))
#print axioms eight
end E628.Eight
