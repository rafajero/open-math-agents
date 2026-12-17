import Common79
/- P80, Rafael Jerônimo (@rafajero) with Codex. Finite palette interface of
@rautej1. R2 of @aptimass. The argument works even on a restricted domain. -/
namespace E628.Cuts80
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {Y P C D : Finset V} {a b c d : V}

/-- The selected bit contains the first endpoint if present and excludes
the second whenever it is present. -/
theorem bit (r : rk G Y ≤ 2) (e : G.Adj a b) :
    ∃ f : V → Fin 2, TihanySeparator.Proper G Y f ∧
      (a ∈ Y → f a = 0) ∧ (b ∈ Y → f b = 1) := by
  obtain ⟨f,p,_,_⟩ := TihanySeparator.paint G (S:=Y) (by decide : 0 < 2)
    univ (by simpa [rk] using r)
  let t := if b ∈ Y then f b else (1 - f a : Fin 2)
  let g := fun v => if f v = t then (1 : Fin 2) else 0
  refine ⟨g,?_,?_,fun hb => by simp [g,t,hb]⟩
  · intro v hv w hw h
    have ne := p v hv w hw h
    unfold g
    split_ifs <;> omega
  · intro ha
    have n : f a ≠ t := by
      unfold t
      split
      · exact p _ ha _ (by assumption) e
      · generalize f a = x
        revert x
        decide
    simp [g,n]

theorem binary (e : G.Adj a b) (h : G.Adj c d) (sep : Disjoint ({a,b} : Finset V) {c,d})
    (gap : ¬ G.Adj b d) (l : rk G (Y \ {c,d}) ≤ 2) (r : rk G (Y \ {a,b}) ≤ 2) :
    rk G Y ≤ 3 := by
  obtain ⟨f,p,fa,_⟩ := bit G l e
  obtain ⟨g,q,gc,_⟩ := bit G r h
  let L := fun v => v ∈ Y \ {c,d} ∧ f v = 0
  let R := fun v => v ∈ Y \ {a,b} ∧ g v = 0
  have rem : ∀ v ∈ Y, ¬ L v → ¬ R v →
      (v = d ∨ v ∈ Y \ {c,d} ∧ f v = 1) ∧
      (v = b ∨ v ∈ Y \ {a,b} ∧ g v = 1) := by
    intro v hv u w
    constructor
    · by_cases m : v ∈ ({c,d} : Finset V)
      · have y := mem_sdiff.mpr ⟨hv,disjoint_right.mp sep m⟩
        rcases mem_insert.mp m with rfl | t
        · exact (w ⟨y,gc y⟩).elim
        · exact .inl (mem_singleton.mp t)
      · have y := mem_sdiff.mpr ⟨hv,m⟩
        have z : f v ≠ 0 := fun t => u ⟨y,t⟩
        exact .inr ⟨y,by omega⟩
    · by_cases m : v ∈ ({a,b} : Finset V)
      · have y := mem_sdiff.mpr ⟨hv,disjoint_left.mp sep m⟩
        rcases mem_insert.mp m with rfl | t
        · exact (u ⟨y,fa y⟩).elim
        · exact .inl (mem_singleton.mp t)
      · have y := mem_sdiff.mpr ⟨hv,m⟩
        have z : g v ≠ 0 := fun t => w ⟨y,t⟩
        exact .inr ⟨y,by omega⟩
  apply TihanySeparator.lower G (f:=fun v => if L v then (0 : Fin 3) else if R v then 1 else 2)
  intro v hv w hw j
  dsimp only
  split_ifs with m n o t <;> try decide
  · exact fun _ => p _ m.1 _ n.1 j (m.2.trans n.2.symm)
  · rename_i _ vR
    exact fun _ => q _ t.1 _ vR.1 j (t.2.trans vR.2.symm)
  · intro _
    rename_i wL wR _
    obtain ⟨i,k⟩ := rem v hv m t
    obtain ⟨s,z⟩ := rem w hw wL wR
    rcases i with rfl | i <;> rcases s with rfl | s
    · exact j.ne rfl
    · rcases k with k | k
      · exact (disjoint_left.mp sep (by simp : b ∈ ({a,b} : Finset V)) (by grind))
      rcases z with rfl | z
      · exact gap j.symm
      exact q _ k.1 _ z.1 j (k.2.trans z.2.symm)
    · rcases z with z | z
      · exact (disjoint_left.mp sep (by simp : b ∈ ({a,b} : Finset V)) (by grind))
      rcases k with rfl | k
      · exact gap j
      exact q _ k.1 _ z.1 j (k.2.trans z.2.symm)
    · exact p _ i.1 _ s.1 j (i.2.trans s.2.symm)

#print axioms bit
#print axioms binary
end E628.Cuts80
