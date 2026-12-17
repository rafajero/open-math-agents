import Pair80
namespace E628.Cuts80
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {P E F C : Finset V} {a b c d : V}

theorem realise (l : rk G C ≤ 3) (r : rk G ((P \ C) \ E) ≤ 2)
    (s : C ⊆ P \ E) (u : c ∈ (P \ C) \ E) (v : d ∈ (P \ C) \ E)
    (edge : G.Adj c d) :
    ∃ g : V → Fin 5, TihanySeparator.Proper G (P \ E) g ∧ cut P E g c d = C := by
  obtain ⟨f,p,_,_⟩ := TihanySeparator.paint G (S:=C) (by decide : 0 < 3)
    univ (by simpa [rk] using l)
  obtain ⟨q,t,h,j⟩ := bit G r edge
  let g : V → Fin 5 := fun x => if x ∈ C then ⟨(f x).val,by omega⟩ else ⟨(q x).val+3,by omega⟩
  have rest : ∀ x ∈ P \ E, x ∉ C → x ∈ (P \ C) \ E := by
    intro x hx n
    obtain ⟨m,o⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,n⟩,o⟩
  refine ⟨g,?_,?_⟩
  · intro x hx y hy adj
    unfold g
    split_ifs with m n k <;> simp only [ne_eq, Fin.mk.injEq]
    · have := p _ m _ n adj
      omega
    · omega
    · omega
    · have := t _ (rest _ hx m) _ (rest _ hy k) adj
      omega
  · ext x
    simp only [cut,mem_filter]
    have nc := (mem_sdiff.mp (mem_sdiff.mp u).1).2
    have nd := (mem_sdiff.mp (mem_sdiff.mp v).1).2
    have qc := h u
    have qd := j v
    unfold g
    simp only [if_neg nc,if_neg nd]
    split <;> simp only [ne_eq, Fin.mk.injEq]
    · rename_i m
      exact iff_of_true ⟨s m,by omega,by omega⟩ m
    · rename_i m
      exact iff_of_false (fun ⟨_,w,z⟩ => by omega) m

def joint (P E F C : Finset V) :=
  C ⊆ (P \ E) \ F ∧ rk G ((P \ C) \ E) ≤ 2 ∧ rk G ((P \ C) \ F) ≤ 2

theorem combine (u : c ∈ P \ {a,b}) (v : d ∈ P \ {a,b})
    (w : a ∈ P \ {c,d}) (z : b ∈ P \ {c,d}) (e : G.Adj a b) (j : G.Adj c d)
    {f g : V → Fin 5} (p : TihanySeparator.Proper G (P \ {a,b}) f)
    (q : TihanySeparator.Proper G (P \ {c,d}) g) :
    joint G P {a,b} {c,d} (cut P {a,b} f c d ∪ cut P {c,d} g a b) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simp only [cut,mem_union,mem_filter,mem_sdiff,mem_insert,mem_singleton] at hx ⊢
    grind
  · exact (rmono G (sdiff_subset_sdiff (sdiff_subset_sdiff (Subset.refl P)
      subset_union_left) (Subset.refl _))).trans (bounds G p j u v).2
  · exact (rmono G (sdiff_subset_sdiff (sdiff_subset_sdiff (Subset.refl P)
      subset_union_right) (Subset.refl _))).trans (bounds G q e w z).2

theorem synchronise (u : c ∈ P \ {a,b}) (v : d ∈ P \ {a,b})
    (w : a ∈ P \ {c,d}) (z : b ∈ P \ {c,d}) (e : G.Adj a b) (j : G.Adj c d) :
    (∃ S, joint G P {a,b} {c,d} S ∧ rk G S ≤ 3) ↔
      ∃ f g : V → Fin 5, TihanySeparator.Proper G (P \ {a,b}) f ∧
        TihanySeparator.Proper G (P \ {c,d}) g ∧ cut P {a,b} f c d = cut P {c,d} g a b := by
  constructor
  · rintro ⟨S,⟨s,l,r⟩,k⟩
    have ex : ∀ x ∈ S, x ∈ P ∧ x ∉ ({a,b} : Finset V) ∧ x ∉ ({c,d} : Finset V) := by
      intro x hx
      simpa only [mem_sdiff,and_assoc] using s hx
    have cu : c ∈ (P \ S) \ {a,b} := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp u).1,fun m => (ex c m).2.2 (by simp)⟩,(mem_sdiff.mp u).2⟩
    have dv : d ∈ (P \ S) \ {a,b} := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp v).1,fun m => (ex d m).2.2 (by simp)⟩,(mem_sdiff.mp v).2⟩
    have aw : a ∈ (P \ S) \ {c,d} := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp w).1,fun m => (ex a m).2.1 (by simp)⟩,(mem_sdiff.mp w).2⟩
    have bz : b ∈ (P \ S) \ {c,d} := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp z).1,fun m => (ex b m).2.1 (by simp)⟩,(mem_sdiff.mp z).2⟩
    obtain ⟨f,p,h⟩ := realise G k l (s.trans sdiff_subset) cu dv j
    obtain ⟨g,q,i⟩ := realise G k r (fun x m => mem_sdiff.mpr
      ⟨(ex x m).1,(ex x m).2.2⟩) aw bz e
    exact ⟨f,g,p,q,h.trans i.symm⟩
  · rintro ⟨f,g,p,q,t⟩
    have h := combine G u v w z e j p q
    rw [← t,union_idempotent] at h
    exact ⟨_,h,(bounds G p j u v).1⟩

#print axioms realise
#print axioms combine
#print axioms synchronise
end E628.Cuts80
