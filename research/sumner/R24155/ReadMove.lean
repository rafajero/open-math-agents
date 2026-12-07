import CoreWord
open Digraph
namespace Sumner.Round55
def reverseIf (b : Bool) (D : Digraph W) : Digraph W := ⟨fun x y => if b then D.Adj y x else D.Adj x y⟩
theorem reverseTwice (b c : Bool) (D : Digraph W) : reverseIf b (reverseIf c D)=reverseIf (b^^c) D := by
  cases b <;> cases c <;> rfl

theorem readMove {p : Move} {m : ℕ} {E F : Edges} (h : p.valid m E F=true) :
    (∀ i<m,p.atV i<m) ∧ (∀ i<m,∀ j<m,p.atV i=p.atV j → i=j) ∧
    (∀ i<m,∃ j<m,p.atV j=i) ∧ (∀ i<m,∀ j<m, (i,j)∈E ↔ p.edge i j∈F) := by
  unfold Move.valid at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨⟨⟨sz,nd⟩,bound⟩,arcs⟩ := h
  have val {i : ℕ} (hi : i<m) : p.atV i=p.ren[i]'(by omega) := by simp [Move.atV,List.getElem?_eq_getElem,show i<p.ren.length by omega]
  have low (i : ℕ) (hi : i<m) : p.atV i<m := bound _ (val hi ▸ List.getElem_mem _)
  have inj (i : ℕ) (hi : i<m) (j : ℕ) (hj : j<m) (eq : p.atV i=p.atV j) : i=j := by
    rw [val hi,val hj] at eq
    exact (List.Nodup.getElem_inj_iff nd).mp eq
  let f (i : Fin m) : Fin m := ⟨p.atV i.val,low _ i.isLt⟩
  have fi : Function.Injective f := fun i j h => Fin.ext (inj _ i.isLt _ j.isLt (congrArg Fin.val h))
  refine ⟨low,inj,?_,?_⟩
  · intro i hi
    obtain ⟨j,eq⟩ := (Finite.injective_iff_surjective.mp fi) (⟨i,hi⟩ : Fin m)
    exact ⟨j.val,j.isLt,congrArg Fin.val eq⟩
  · intro i hi j hj
    have q := arcs i hi j hj
    simpa only [←List.contains_iff_mem,q]

def Label.change {W : Type} {D : Digraph W} {m : ℕ} {E F : Edges}
    (s : Label D m E) (p : Move) (ok : p.valid m E F=true) : Label (reverseIf p.flip D) m F where
  num i := p.atV (s.num i)
  lt i := (readMove ok).1 _ (s.lt i)
  inj := fun i j eq => s.inj ((readMove ok).2.1 _ (s.lt i) _ (s.lt j) eq)
  onto i hi := by
    obtain ⟨a,ha,e⟩ := (readMove ok).2.2.1 i hi
    obtain ⟨x,hx⟩ := s.onto a ha
    exact ⟨x,hx ▸ e⟩
  edges x y := by
    have T := (readMove ok).2.2.2
    cases b : p.flip
    · simpa [reverseIf,Move.edge,flipEdge,b] using (s.edges x y).trans (T _ (s.lt x) _ (s.lt y))
    · simpa [reverseIf,Move.edge,flipEdge,b] using (s.edges y x).trans (T _ (s.lt y) _ (s.lt x))

end Sumner.Round55
