import LocalMove
/- P02.1.4-L03. Splicing a whole branch, then a local theorem
for z <- p -> q <- w -> s. No global tournament assumption. -/
namespace BurrP1.Batch.LocalMove
open scoped Classical
variable {V : Type} {k : ℕ} (D : Digraph V) (T : Digraph (Fin k))

/-- The patch can reuse positions of the removed branch. Only crossing
arcs need checking. Taking p outside R fixes the parent. -/
theorem splice {A : Set V} {b : Bool} {m : ℕ} {B C R : Set (Fin k)}
    {f g : Fin k → V} (h : State D T A b m B C f)
    (patch : State D T A b m (B ∩ R) R g)
    (apart : ∀ i ∈ R, g i ∉ f '' (C \ R))
    (cross : ∀ i ∈ R, ∀ j ∈ C \ R,
      (T.Adj i j → D.Adj (g i) (f j)) ∧ (T.Adj j i → D.Adj (f j) (g i)))
    {u : V} (outside : u ∉ f '' (C \ R)) (avoid : u ∉ g '' R) :
    ∃ l, State D T A b m B C l ∧ Set.EqOn l f (C \ R) ∧ u ∉ l '' C := by
  let l := R.piecewise g f
  have old (i) (a : i ∉ R) : l i = f i := Set.piecewise_eq_of_notMem _ _ _ a
  have new (i) (a : i ∈ R) : l i = g i := Set.piecewise_eq_of_mem _ _ _ a
  refine ⟨l,⟨?_,?_,?_,?_⟩,fun i hi => old i hi.2,?_⟩
  · intro i hi j hj eq
    by_cases a : i ∈ R <;> by_cases e : j ∈ R
    · rw [new i a,new j e] at eq; exact patch.1 a e eq
    · rw [new i a,old j e] at eq; exact (apart i a ⟨j,⟨hj,e⟩,eq.symm⟩).elim
    · rw [old i a,new j e] at eq; exact (apart j e ⟨i,⟨hi,a⟩,eq⟩).elim
    · rw [old i a,old j e] at eq; exact h.1 hi hj eq
  · intro i hi
    by_cases a : i ∈ R
    · rw [new i a]; exact patch.2.1 a
    rw [old i a]; exact h.2.1 hi
  · intro i hi j hj d
    by_cases a : i ∈ R <;> by_cases e : j ∈ R
    · rw [new i a,new j e]; exact patch.2.2.1 i a j e d
    · rw [new i a,old j e]; exact (cross i a j ⟨hj,e⟩).1 d
    · rw [old i a,new j e]; exact (cross j e i ⟨hi,a⟩).2 d
    · rw [old i a,old j e]; exact h.2.2.1 i hi j hj d
  · intro i hi
    by_cases a : i ∈ R
    · rw [new i a]; exact patch.2.2.2 i ⟨hi,a⟩
    rw [old i a]; exact h.2.2.2 i hi
  · rintro ⟨i,hi,rfl⟩
    by_cases a : i ∈ R
    · rw [new i a] at avoid; exact avoid ⟨i,a,rfl⟩
    rw [old i a] at outside; exact outside ⟨i,⟨hi,a⟩,rfl⟩

def Winners (F : Set V) := {x ∈ F | ∃ y ∈ F, x ≠ y ∧ D.Adj x y}

theorem loseOne [Fintype V] (F : Set V)
    (total : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → D.Adj x y ∨ D.Adj y x) :
    F.ncard ≤ (Winners D F).ncard + 1 := by
  have small : (F \ Winners D F).ncard ≤ 1 := by
    apply (Set.ncard_le_one (Set.toFinite _)).mpr
    intro x hx y hy
    by_contra ne
    rcases total x hx.1 y hy.1 ne with a|a
    · exact hx.2 ⟨hx.1,y,hy.1,ne,a⟩
    · exact hy.2 ⟨hy.1,x,hx.1,Ne.symm ne,a⟩
  have sub : F ⊆ Winners D F ∪ (F \ Winners D F) :=
    fun x hx => or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left small _))

/-- In the ambient pool A, reserve two outgoing neighbours at every
old position. F is a free set in A. Only F and its links to q,w
need comparability. -/
def Fits (A : Set V) (p q w s z : V) :=
  [p,q,w,s,z].Nodup ∧ p ∈ A ∧ q ∈ A ∧ w ∈ A ∧ s ∈ A ∧ z ∈ A ∧
  D.Adj p z ∧ D.Adj p q ∧ D.Adj w q ∧ D.Adj w s ∧
  Ready D A true 1 p ∧ Ready D A true 1 q ∧ Ready D A true 1 w ∧ Ready D A true 1 s

theorem branchFive [Fintype V] (A F : Set V) (p q w s : V)
    (old : [p,q,w,s].Nodup) (pa : p ∈ A) (qa : q ∈ A) (wa : w ∈ A) (sa : s ∈ A)
    (rp : Ready D A true 1 p) (rq : Ready D A true 1 q)
    (rw : Ready D A true 1 w) (rs : Ready D A true 1 s)
    (pq : D.Adj p q) (pw : D.Adj p w) (ws : D.Adj w s)
    (large : 4 ≤ F.ncard) (sub : F ⊆ A)
    (free : ∀ x ∈ F, x ≠ p ∧ x ≠ q ∧ x ≠ w ∧ x ≠ s ∧ D.Adj x p)
    (total : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → D.Adj x y ∨ D.Adj y x)
    (links : ∀ x ∈ F, (D.Adj x q ∨ D.Adj q x) ∧ (D.Adj x w ∨ D.Adj w x)) :
    ∃ a b c d z, (a = p ∨ a = q) ∧ Fits D A a b c d z := by
  let G := Winners D F
  have ready (x) (hx : x ∈ G) : Ready D A true 1 x := by
    obtain ⟨xf,y,yf,_,xy⟩ := hx
    apply (Set.one_lt_ncard (Set.toFinite _)).mpr
    exact ⟨y,⟨sub yf,xy⟩,p,⟨pa,(free x xf).2.2.2.2⟩,(free y yf).1⟩
  have cnt := loseOne D F total
  have cnt' := loseOne D G (fun x hx y hy => total x hx.1 y hy.1)
  change F.ncard ≤ G.ncard + 1 at cnt
  obtain ⟨x,hx,t,ht,xt⟩ := (Set.one_lt_ncard (s:=Winners D G) (Set.toFinite _)).mp (by omega)
  have xf : x ∈ F := hx.1.1
  have tf : t ∈ F := ht.1.1
  have rx := ready x hx.1
  have fx := free x xf
  have ft := free t tf
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil, or_false,not_or] at old
  have done (i) (hi : i ∈ Winners D G) (alt : D.Adj i q ∨ D.Adj i w) :
      ∃ a b c d z, (a = p ∨ a = q) ∧ Fits D A a b c d z := by
    obtain ⟨ig,y,yg,ne,iy⟩ := hi
    have fi := free i ig.1
    have fy := free y yg.1
    rcases alt with h|h
    · refine ⟨p,q,i,y,w,Or.inl rfl,?_,pa,qa,sub ig.1,sub yg.1,wa,pw,pq,h,iy,rp,rq,ready i ig,ready y yg⟩
      simp; grind
    · refine ⟨p,w,i,y,q,Or.inl rfl,?_,pa,wa,sub ig.1,sub yg.1,qa,pq,pw,h,iy,rp,rw,ready i ig,ready y yg⟩
      simp; grind
  rcases (links x xf).1 with a|a
  · exact done x hx (.inl a)
  rcases (links x xf).2 with b|b
  · exact done x hx (.inr b)
  rcases (links t tf).1 with e|e
  · exact done t ht (.inl e)
  refine ⟨q,x,w,s,t,Or.inr rfl,?_,qa,sub xf,wa,sa,sub tf,e,a,b,ws,rq,rx,rw,rs⟩
  simp; grind

#print axioms splice
#print axioms loseOne
#print axioms branchFive
end BurrP1.Batch.LocalMove
