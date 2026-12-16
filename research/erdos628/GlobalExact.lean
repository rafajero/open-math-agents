import GlobalBridge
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
/-- A genuine witness passes the price test without a global system. -/
theorem costOfWitness {g : V → ℕ} (w : Witness G W T B g) : TraceOK G W T B := by
  have inj' : Set.InjOn g (B : Set V) := card_image_iff.mp (by rw [w.full,w.size,w.count])
  intro A a
  let X := common G W A \ T
  have sub : X ⊆ W \ T := fun _ i => mem_sdiff.mpr
    ⟨(mem_sdiff.mp ((commonMem G).mp (mem_sdiff.mp i).1).1).1,(mem_sdiff.mp i).2⟩
  have aw : A ⊆ W \ T := fun _ i => ((commonMem G).mp (w.inside (a i))).1
  have di : Disjoint (X.image g) (A.image g) := by
    apply disjoint_left.mpr
    intro c i j
    obtain ⟨p,pi,rfl⟩ := mem_image.mp i
    obtain ⟨q,qj,e⟩ := mem_image.mp j
    exact w.proper p (sub pi) q (aw qj)
      (((commonMem G).mp (mem_sdiff.mp pi).1).2 q qj) e.symm
  have low : rk G X ≤ (X.image g).card :=
    TihanyCompression.lower G (c:=g) (fun p i q j => w.proper p (sub i) q (sub j))
  have lim := card_le_card (union_subset (image_subset_image (f:=g) sub) (image_subset_image aw))
  have inj : Set.InjOn g (A : Set V) := fun _ i _ j => inj' (a i) (a j)
  rw [card_union_of_disjoint di,card_image_of_injOn inj,w.size] at lim
  exact (Nat.add_le_add_right low _).trans lim

theorem fromWitness (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) {g : V → ℕ} (w : Witness G W T B g) :
    B ∈ feasible G W T := by
  have c := costOfWitness G w
  have st : Stable G B := fun _ i _ j =>
    Ink.stable G t.1 t.2.1 t.2.2 cap _ (w.inside i) _ (w.inside j)
  have e := recover G t.1 w.inside w.proper w.full
  exact (feasibleMem G).mpr ⟨(priceMem G).mpr
    ⟨(globalMem G).mpr ⟨⟨w.inside,w.count⟩,st,e,costDistances G c w.count⟩,c⟩,labels G w⟩

theorem replaceLabel {g : V → ℕ} (w : Witness G W T B g) (m : h ∈ common G W T) :
    ∃ C, Witness G W T C g ∧ h ∈ C := by
  let D := B.filter fun v => g v ≠ g h
  have e : D.image g = ((W \ T).image g).erase (g h) := by
    rw [← w.full]
    ext v
    simp only [mem_image,mem_erase,mem_filter,D]
    constructor
    · rintro ⟨x,⟨b,a⟩,rfl⟩
      exact ⟨a,x,b,rfl⟩
    rintro ⟨a,x,b,rfl⟩
    exact ⟨x,⟨b,a⟩,rfl⟩
  have j := mem_image_of_mem g ((commonMem G).mp m).1
  have inj : Set.InjOn g (B : Set V) := card_image_iff.mp (by rw [w.full,w.size,w.count])
  have di : Set.InjOn g (D : Set V) := fun _ i _ k => inj (mem_filter.mp i).1 (mem_filter.mp k).1
  have no : h ∉ D := fun i => (mem_filter.mp i).2 rfl
  refine ⟨insert h D,⟨insert_subset m ((filter_subset _ _).trans w.inside),?_,
    w.proper,w.size,?_⟩,mem_insert_self _ _⟩
  · rw [card_insert_of_notMem no,← card_image_of_injOn di,e,card_erase_of_mem j,w.size]
  rw [image_insert,e,insert_erase j]

/-- Local equivalence in the actual ambient graph. Neither
nonsplitting nor any criticality is assumed. -/
theorem exactRank (rank : rk G W = 8)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) :
    (feasible G W T).Nonempty ↔ rk G (W \ T) ≤ 5 := by
  constructor
  · rintro ⟨B,b⟩
    obtain ⟨g,w⟩ := witnessOf G b
    exact (TihanyCompression.lower G (c:=g) (fun _ i _ j => w.proper _ i _ j)).trans w.size.le
  intro low
  obtain ⟨g,p,n⟩ := (OMA.R_Erdos628_erdos_628_R2.color_minimum G (W \ T)).1
  change ((W \ T).image g).card = rk G (W \ T) at n
  obtain ⟨e,d⟩ := Cross.allLabels G (s:=5) rank t.1 t.2.1 t.2.2 p (n.le.trans low)
  obtain ⟨B,b,m,r⟩ := Ink.select (show ((common G W T).image g).Nonempty by
    rw [← card_pos,d,e];decide)
  rw [d] at m r
  exact ⟨B,fromWitness G cap t (g:=g) ⟨b,m.trans e,p,e,r⟩⟩

theorem exactAnchor (rank : rk G W = 8)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) (m : h ∈ common G W T) :
    (∃ B ∈ feasible G W T, h ∈ B) ↔ rk G (W \ T) ≤ 5 := by
  rw [← exactRank G rank cap t]
  constructor
  · rintro ⟨B,b,_⟩
    exact ⟨B,b⟩
  rintro ⟨B,b⟩
  obtain ⟨g,w⟩ := witnessOf G b
  obtain ⟨C,c,i⟩ := replaceLabel G w m
  exact ⟨C,fromWitness G cap t c,i⟩

#print axioms costOfWitness
#print axioms fromWitness
#print axioms replaceLabel
#print axioms exactRank
#print axioms exactAnchor
end E628.Global
