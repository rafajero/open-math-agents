import Refine
import Connect
import LocalMerge

/- Erdős 628 P33. Rafael Jerônimo (@rafajero) with Codex.
   This combines the two-class method of P29 and P32 with the
   representative argument in Refine. The colour interfaces are
   from @rautej1 in a reduction by @yuka30240. -/
namespace E628.Ten
open Finset E628.Block E628.Eight E628.Palette
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B S U K : Finset V} {a : V → Fin 2}

/-- Restrict a restored bipartition to K and label the contact class zero. -/
theorem mono (fx : Rigid.Fixed G A) (ha : TihanySeparator.Proper G A a) (i : Fin 2)
    (eq : Side.U G A S a i = U) (low : rk G (A ∪ K) ≤ 2) :
    ∃ h : V → Fin 2, TihanySeparator.Proper G K h ∧ ∀ x ∈ U ∩ K, h x = 0 := by
  obtain ⟨g,hg,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 2) univ
    (S:=A ∪ K) (by simpa [rk] using low)
  have same := Side.same G (S:=S) fx ha i hg
  rw [eq] at same
  have pick : ∃ c : Fin 2, ∀ u ∈ U ∩ K, g u = c := by
    by_cases ne : (U ∩ K).Nonempty
    · obtain ⟨x,hx⟩ := ne
      exact ⟨g x,fun y hy => same y hy x hx⟩
    · exact ⟨0,fun y hy => False.elim (ne ⟨y,hy⟩)⟩
  obtain ⟨c,hc⟩ := pick
  let h : V → Fin 2 := fun x => if g x = c then 0 else 1
  refine ⟨h,?_,fun x hx => if_pos (hc x hx)⟩
  intro x hx y hy e
  have ne := hg x (mem_union_right _ hx) y (mem_union_right _ hy) e
  unfold h
  split_ifs <;> omega
#print axioms mono

/-- A transfer for up to ten contacts, missing at most one boundary point.
Only the case of a large remainder after deleting the two most frequent
labels needs the additional restoration hypothesis. -/
theorem ready5 (rank : rk G W = 8) (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (dis : Disjoint A B) (high : 7 ≤ rk G (W \ A))
    (fx : Rigid.Fixed G A) (ha : TihanySeparator.Proper G A a) (i : Fin 2)
    (eq : Side.U G A (W \ (A ∪ B)) a i = U) (small : U.card ≤ 10)
    (few : ((W \ (A ∪ B)) \ U).card ≤ 1) (flex : Wide.Flex G (W \ A) U)
    (restore : ∀ Y, U ⊆ Y → Y ⊆ W \ A → ∀ f : V → Fin 5,
      TihanySeparator.Proper G (A ∪ Y) f → ∀ p q : Fin 5, p ≠ q →
      5 ≤ (rest U f p q).card →
      (∀ c, (rest U f p q).card + 2 * ((rest U f p q).filter fun x => f x = c).card ≤ U.card) →
      rk G (A ∪ (Y.filter fun x => f x = p ∨ f x = q)) ≤ 2) :
    Merge.Ready G (W \ A) U 5 := by
  intro Y sy yx low
  have missing : ((W \ (A ∪ B)) \ Y).card ≤ 1 :=
    (card_le_card (sdiff_subset_sdiff (Subset.refl _) sy)).trans few
  have b := Return.putBack G rank ns aw anti dis high (yx.trans sdiff_subset) missing low
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 5) univ
    (S:=A ∪ Y) (by simpa [rk] using b)
  have proper := TihanySeparator.restrict G hf subset_union_right
  by_cases bound : (U.image f).card ≤ 4
  · exact uniformize G flex sy yx (Or.inr ⟨small,bound⟩) proper
  obtain ⟨p,ps,q,qs,ne,_,all⟩ := two (show 1 < (U.image f).card by omega)
  have improve : ∃ g : V → Fin 5, TihanySeparator.Proper G Y g ∧
      (U.image g).card < (U.image f).card := by
    by_cases smallRest : (rest U f p q).card ≤ 4
    · exact mergePair G flex sy yx proper ps qs ne smallRest
    have restored := restore Y sy yx f hf p q ne (by omega) all
    exact LocalMerge.merge G sy proper ps qs ne (mono G fx ha i eq restored)
  obtain ⟨g,hg,less⟩ := improve
  have max := card_le_univ (U.image f)
  rw [Fintype.card_fin] at max
  exact uniformize G flex sy yx (Or.inr ⟨small,by omega⟩) hg
#print axioms ready5

/-- For a contact class equal to the full boundary the required
restoration follows from the seven-colour condition alone. -/
theorem fullReady (rank : rk G W = 8) (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (dis : Disjoint A B) (high : 7 ≤ rk G (W \ A))
    (fx : Rigid.Fixed G A) (ha : TihanySeparator.Proper G A a) (i : Fin 2)
    (eq : Side.U G A (W \ (A ∪ B)) a i = W \ (A ∪ B))
    (small : (W \ (A ∪ B)).card ≤ 10)
    (flex : Wide.Flex G (W \ A) (W \ (A ∪ B)))
    (full : ∀ g : V → Fin 7, TihanySeparator.Proper G (W \ A) g →
      ((W \ (A ∪ B)).image g).card = 7) :
    Merge.Ready G (W \ A) (W \ (A ∪ B)) 5 := by
  apply ready5 G rank ns aw anti dis high fx ha i eq small (by simp) flex
  intro Y sy yx f hf p q ne big all
  exact Refine.restoreFive G rank ns aw anti full sy yx hf ne small big all
#print axioms fullReady

/-- Every separation with two nonempty interiors has order at least
ten in a minimum-order counterexample of the rank-eight profile. -/
theorem ten (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4) (mn : Minimal W)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty) (bn : B.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    10 ≤ (W \ (A ∪ B)).card := by
  by_contra! bad
  obtain ⟨D,dw,E,_,_,fx,_,ds,de,_,f,i,hf,eq,size,high,flex,_,full,no⟩ :=
    Connect.cutCase G rank ns cap mn aw bw an bn dis anti (by omega)
  exact no (fullReady G rank ns dw de ds high.ge fx hf i eq (by omega) flex full)
#print axioms ten
end E628.Ten
