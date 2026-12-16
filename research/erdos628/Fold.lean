import Shadow

/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Fold
open Finset E628.Block
open TihanySeparator (paint lower)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {B S X : Finset V} {h : V} {k : ℕ}

def collapse (S : Finset V) (h : V) : SimpleGraph V where
  Adj u v := (u ≠ h ∧ v ≠ h ∧ G.Adj u v) ∨
    (u = h ∧ v ≠ h ∧ ∃ s ∈ S, G.Adj v s) ∨
    (v = h ∧ u ≠ h ∧ ∃ s ∈ S, G.Adj u s)
  symm := by
    constructor
    intro u v e
    rcases e with ⟨a,b,c⟩ | a | a
    · exact Or.inl ⟨b,a,c.symm⟩
    · exact Or.inr (Or.inr a)
    · exact Or.inr (Or.inl a)
  loopless := by
    constructor
    intro x e
    rcases e with ⟨_,_,a⟩ | ⟨a,b,_⟩ | ⟨a,b,_⟩
    · exact a.ne rfl
    · exact b a
    · exact b a

omit [Fintype V] [DecidableEq V] in
theorem off {x y : V} (a : x ≠ h) (b : y ≠ h) :
    (collapse G S h).Adj x y ↔ G.Adj x y :=
  ⟨fun e => e.elim (fun z => z.2.2)
    (fun z => z.elim (fun w => False.elim (a w.1)) (fun w => False.elim (b w.1))),
    fun e => Or.inl ⟨a,b,e⟩⟩

omit [Fintype V] in
theorem capLift {d : ℕ}
    (cap : ∀ Q ⊆ B, G.IsClique (Q : Set V) → Q.card ≤ d+1)
    (contacts : ∀ Q ⊆ B, G.IsClique (Q : Set V) →
      (∀ x ∈ Q, ∃ s ∈ S, G.Adj x s) → Q.card ≤ d) :
    ∀ Q ⊆ insert h B, (collapse G S h).IsClique (Q : Set V) → Q.card ≤ d+1 := by
  intro Q sub cl
  have eb : Q.erase h ⊆ B := by
    intro x hx
    exact (mem_insert.mp (sub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  have cq : G.IsClique (↑(Q.erase h) : Set V) := by
    intro x hx y hy ne
    obtain ⟨xh,xq⟩ := mem_erase.mp hx
    obtain ⟨yh,yq⟩ := mem_erase.mp hy
    exact (off G xh yh (S:=S)).mp (cl xq yq ne)
  by_cases hq : h ∈ Q
  · have small := contacts _ eb cq (by
      intro x hx
      obtain ⟨xh,xq⟩ := mem_erase.mp hx
      have e := cl xq hq xh
      rcases e with ⟨_,bad,_⟩ | ⟨bad,_⟩ | good
      · exact False.elim (bad rfl)
      · exact False.elim (xh bad)
      · exact good.2.2)
    have size := card_erase_add_one hq
    omega
  · simpa only [erase_eq_of_notMem hq] using cap _ eb cq

#print axioms collapse
#print axioms off
#print axioms capLift
end E628.Fold
