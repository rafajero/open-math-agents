import GlobalScore
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P67. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}

/-- Z_ij is exactly u together with the three complementary classes.
This identifies the vertex sets before comparing any counts. -/
theorem overlapMem (ur : u ∈ common G W K) :
    x ∈ Trio.overlap G W K u f i j ↔
      x ∈ W \ K ∧ (x = u ∨ (f x ≠ i ∧ f x ≠ j)) := by
  constructor
  · intro z
    obtain ⟨l,r⟩ := mem_inter.mp z
    obtain ⟨w,p⟩ := mem_sdiff.mp l
    have q := (mem_sdiff.mp r).2
    have o : x ∈ W \ K := mem_sdiff.mpr ⟨w,fun m => p
      (mem_union_right _ (mem_union_right _ m))⟩
    refine ⟨o,?_⟩
    by_cases a : x = u
    · exact Or.inl a
    have b := mem_erase.mpr ⟨a,o⟩
    exact Or.inr ⟨fun e => p (mem_union_left _ (mem_filter.mpr ⟨b,e⟩)),
      fun e => q (mem_union_left _ (mem_filter.mpr ⟨b,e⟩))⟩
  rintro ⟨o,d⟩
  have row (a b : Fin 5) (e : x = u ∨ (f x ≠ a ∧ f x ≠ b)) :
      x ∈ zone G W K u f a b := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp o).1,?_⟩
    intro n
    rcases mem_union.mp n with l|r
    · obtain ⟨c,k'⟩ := mem_filter.mp l
      exact e.elim (mem_erase.mp c).1 fun t => t.1 k'
    rcases mem_union.mp r with r|k'
    · obtain ⟨c,k'⟩ := mem_filter.mp r
      exact e.elim (mem_erase.mp (farSub G ur c)).1 fun t => t.2 k'
    exact (mem_sdiff.mp o).2 k'
  exact mem_inter.mpr ⟨row i j d,row j i (d.imp_right And.symm)⟩

theorem domainEq (ur : u ∈ common G W K) :
    Trio.overlap G W K u f i j = insert u (strip W K u f (univ \ {i,j})) := by
  ext x
  rw [overlapMem G ur,mem_insert]
  have m := ((commonMem G).mp ur).1
  by_cases xu : x = u
  · simp [xu,m]
  simp only [strip,window,mem_sdiff,mem_filter,mem_univ,mem_insert,mem_singleton,
    xu,false_or,true_and,not_and,not_not,not_or]
  tauto

/-- The comparison works for all twenty ordered pairs. -/
theorem transfer (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (sd : Side G W K u f S h L) (n : S.card = 3) (q : Q ∈ L)
    (t : T ∈ charged G W (Trio.overlap G W K u f i j))
    (b : B ⊆ common G W T) (c : C ⊆ common G W Q)
    (m : x ∈ B ∩ C) :
    f x ∉ S ∧ f x ≠ i ∧ f x ≠ j ∧ x ≠ u := by
  obtain ⟨l,r⟩ := mem_inter.mp m
  have z := ((chargeMem G).mp t).2.2.1 (b l)
  obtain ⟨o,d⟩ := (overlapMem G ur).mp z
  have hm : h ∈ common G W Q ∩ K := by rw [(sd Q q).2.2];simp
  have ne : x ≠ h := fun e => (mem_sdiff.mp o).2 (e.symm ▸ (mem_inter.mp hm).2)
  have xi : x ∈ Sieve.region G W h L := mem_biUnion.mpr ⟨Q,q,mem_erase.mpr ⟨ne,c r⟩⟩
  have a := Sieve.location G cap sd ur hf n xi
  have f' := (mem_erase.mp a.1).1
  exact ⟨a.2.1,(d.resolve_left f').1,(d.resolve_left f').2,f'⟩

theorem noIntersection (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (sd : Side G W K u f S h L) (n : S.card = 3) (q : Q ∈ L)
    (t : T ∈ charged G W (Trio.overlap G W K u f i j))
    (pair : ∀ l, l ∉ S → l = i ∨ l = j) :
    Disjoint (common G W T) (common G W Q) := by
  apply disjoint_left.mpr
  intro v a b
  obtain ⟨d,e,g,_⟩ := transfer G cap ur hf sd n q t (Subset.refl _) (Subset.refl _)
    (mem_inter.mpr ⟨a,b⟩)
  exact (pair _ d).elim e g

#print axioms overlapMem
#print axioms domainEq
#print axioms transfer
#print axioms noIntersection
end E628.Global
