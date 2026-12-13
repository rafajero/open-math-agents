import LocalMove
/- BURR-P02.1.4. Short directed cycles are allowed. Only exclude
short cyclic shadows admitting a compatible five-level ranking. -/
namespace BurrP1.Batch.LocalMove
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph
open scoped Classical
variable {V : Type} {k : ℕ} (D : Digraph V) (T : Digraph (Fin k))

def Short (T : Digraph (Fin k)) :=
  ∀ i j l r, T.Adj i j → T.Adj j l → T.Adj l r → False

def RankedForest (n : ℕ) :=
  ∀ (X : Type) [Fintype X] (R : X → X → Prop) (f : X → V),
    Fintype.card X < n → Function.Injective f →
    (∀ u v, R u v → D.Adj (f u) (f v)) →
    (∃ a : X → Fin 5, ∀ u v, R u v → a u < a v) → (fromRel R).IsAcyclic

theorem shortArc (h : Short T) (b : Bool) (i j l r : Fin k) :
    arc T b i j → arc T b j l → arc T b l r → False := by
  cases b
  · exact fun a c d => h r l j i d c a
  · exact h i j l r

/-- Charge the pending edge pz, not just the already embedded tree.
All predecessors of p are sources in the chosen orientation. -/
theorem rankChord (h : Short T) (b : Bool) {p z w : Fin k} (a : arc T b p z)
    (ne : p ≠ w) (no : ¬arc T b w p) :
    ∃ g : Fin k → Fin 5, (∀ i j, arc T b i j → g i < g j) ∧ g p < g w := by
  classical
  let in1 (x) := ∃ u, arc T b u x
  let in2 (x) := ∃ u, in1 u ∧ arc T b u x
  let g (x) : Fin 5 := if arc T b x p then 0 else if x=p then 1 else
    if in2 x then 4 else if in1 x then 3 else 2
  have loop (v) : ¬arc T b v v := fun e => shortArc T h b v v v v e e e
  have gp : g p = 1 := by simp [g,loop]
  have high (v) (n : ¬arc T b v p) (d : v ≠ p) : 1 < g v := by
    simp only [g,if_neg n,if_neg d]; split_ifs <;> decide
  refine ⟨g,?_,by rw [gp]; exact high w no ne.symm⟩
  intro i j e
  have jp : ¬arc T b j p := fun t => shortArc T h b i j p z e t a
  by_cases j0 : j=p
  · subst j; rw [gp]; simp [g,e]
  have lo := high _ jp j0
  by_cases ip : arc T b i p
  · have u : g i = 0 := by simp [g,ip]
    rw [u]; exact lt_trans (by decide) lo
  by_cases i0 : i=p
  · subst i; rwa [gp]
  have low : ¬in2 i := by
    rintro ⟨u,⟨v,vu⟩,ui⟩
    exact shortArc T h b v u i j vu ui e
  have ji : in1 j := ⟨i,e⟩
  simp only [g,if_neg ip,if_neg i0,if_neg low,if_neg jp,if_neg j0,if_pos ji]
  by_cases li : in1 i
  · rw [if_pos li,if_pos (show in2 j from ⟨i,li,e⟩)]; decide
  rw [if_neg li]; split <;> decide

theorem rankedBound [Fintype V] (ht : IsOrientedTree T) (hk : 2 ≤ k)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (h : Short T) (ac : RankedForest D k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  apply viaEscape D T ht hk ori _ chi
  intro A b m B C f bc small conn s p hp z hz pending stuck w hw chord e
  exfalso
  let R (i j : ↥C) := T.Adj i.val j.val ∨
    (if b then i.val=p ∧ j.val=w else i.val=w ∧ j.val=p)
  have map (u v : ↥C) (a : R u v) : D.Adj (f u.val) (f v.val) := by
    rcases a with a|a
    · exact s.2.2.1 _ u.property _ v.property a
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at a <;> rw [a.1,a.2] <;> exact e
  have diff : p ≠ w := by
    rintro rfl
    cases b <;> exact ori _ _ e e
  obtain ⟨g,inc,extra⟩ := rankChord T h b pending diff
    (fun r => chord (arcAdj T ht r).symm)
  have ranking : ∃ a : ↥C → Fin 5, ∀ u v, R u v → a u < a v := by
    cases b
    · refine ⟨fun i => ⟨4-(g i.val).val,by omega⟩,?_⟩
      intro u v edge
      have lt : g v.val < g u.val := by
        rcases edge with old|new
        · exact inc _ _ old
        change u.val = w ∧ v.val = p at new
        rwa [new.1,new.2]
      change 4-(g u.val).val < 4-(g v.val).val
      omega
    · refine ⟨fun i => g i.val,?_⟩
      intro u v edge
      rcases edge with old|new
      · exact inc _ _ old
      change u.val=p ∧ v.val=w at new
      change g u.val < g v.val
      rwa [new.1,new.2]
  have sz := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr small)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at sz
  have forest := ac ↥C R (fun i => f i.val) (by rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq])
    (fun u v h => Subtype.ext (s.1 u.property v.property h)) map ranking
  have sub : (fromRel T.Adj).induce C ≤ fromRel R := by
    intro u v a
    refine (fromRel_adj _ _ _).mpr ⟨a.ne,?_⟩
    exact (((fromRel_adj _ _ _).mp (induce_adj.mp a)).2).imp Or.inl Or.inl
  have tree : (fromRel R).IsTree := ⟨conn.mono sub,forest⟩
  have back : fromRel R ≤ (fromRel T.Adj).induce C :=
    (isTree_iff_minimal_connected.mp tree).2 conn sub
  have diff : p ≠ w := by
    rintro rfl
    cases b <;> exact ori _ _ e e
  apply chord
  apply (induce_adj (G:=fromRel T.Adj) (s:=C) (u:=⟨p,bc hp⟩) (v:=⟨w,hw⟩)).mp
  apply back
  refine (fromRel_adj _ _ _).mpr ⟨fun h => diff (congrArg Subtype.val h),?_⟩
  cases b
  · exact .inr (.inr ⟨rfl,rfl⟩)
  · exact .inl (.inr ⟨rfl,rfl⟩)
end BurrP1.Batch.LocalMove
#print axioms BurrP1.Batch.LocalMove.shortArc
#print axioms BurrP1.Batch.LocalMove.rankChord
#print axioms BurrP1.Batch.LocalMove.rankedBound
