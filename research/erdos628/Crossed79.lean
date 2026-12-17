import ColourCost79
import PinnedEdge
namespace E628.Six79
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {P C E H Y D : Finset V} {k : ℕ} {f g : V → Fin k} {s t u v : V}

def fibre (P E : Finset V) (f : V → Fin k) (v : V) :=
  (P \ E).filter fun w => f w = f v

omit [Fintype V] in
theorem fibreFacts (p : TihanySeparator.Proper G (P \ E) f) (a : v ∈ P \ E) :
    v ∈ fibre P E f v ∧ Stable G (fibre P E f v) := by
  refine ⟨mem_filter.mpr ⟨a,rfl⟩,?_⟩
  intro i hi j hj e
  obtain ⟨m,n⟩ := mem_filter.mp hi
  obtain ⟨b,c⟩ := mem_filter.mp hj
  exact p i m j b e (n.trans c.symm)

theorem sideDrop (p : TihanySeparator.Proper G (P \ {s,u}) f)
    (l : fibre P {s,u} f v ⊆ C) (h : u ∈ C) :
    rk G ((P \ C).erase s) < k := by
  apply dropOne G p (f v) (fun w a b => l (mem_filter.mpr ⟨a,b⟩))
  intro w hw ne
  rwa [mem_singleton.mp ((mem_insert.mp hw).resolve_left ne)]

theorem balance (r : rk G P = k + 2) (l : rk G C ≤ 2)
    (a : rk G ((P \ C).erase s) < k) (b : rk G ((P \ C).erase t) < k)
    (dp : D ⊆ P) (d : k + 2 ≤ rk G D) :
    rk G (D ∩ C) = 2 ∧ rk G (D \ C) = k ∧
    ∀ U ⊆ D \ C, k ≤ rk G U → s ∈ U ∧ t ∈ U := by
  have sub : D \ C ⊆ P \ C :=
    fun _ i => mem_sdiff.mpr ⟨dp (mem_sdiff.mp i).1,(mem_sdiff.mp i).2⟩
  have up := (rmono G sub).trans (upperOne G a)
  have small := (rmono G (inter_subset_right (s₁:=D))).trans l
  have cov : D ⊆ D ∩ C ∪ (D \ C) := by
    intro w hw
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have e := (rmono G cov).trans (runion G _ _)
  have dr := (rmono G dp).trans r.le
  exact ⟨by omega,by omega,fun _ h z => ⟨pin G a (h.trans sub) z,pin G b (h.trans sub) z⟩⟩

theorem crossed (r : rk G P = k + 2)
    (p : TihanySeparator.Proper G (P \ {s,u}) f)
    (q : TihanySeparator.Proper G (P \ {t,v}) g)
    (a : v ∈ P \ {s,u}) (b : u ∈ P \ {t,v})
    (eq : C = fibre P {s,u} f v ∪ fibre P {t,v} g u) :
    rk G C = 2 ∧ rk G (P \ C) = k ∧
    rk G ((P \ C).erase s) < k ∧ rk G ((P \ C).erase t) < k ∧
    ∃ U ⊆ P \ C, Critical G U k ∧ s ∈ U ∧ t ∈ U := by
  obtain ⟨va,sa⟩ := fibreFacts G p a
  obtain ⟨ub,sb⟩ := fibreFacts G q b
  subst C
  have h := sideDrop G p (v:=v) (C:=fibre P {s,u} f v ∪ fibre P {t,v} g u) subset_union_left (mem_union_right _ ub)
  have j := sideDrop G q (v:=u) (C:=fibre P {s,u} f v ∪ fibre P {t,v} g u) subset_union_right (mem_union_left _ va)
  have l := (runion G _ _).trans (Nat.add_le_add (stableLow G sa) (stableLow G sb))
  obtain ⟨z,y,all⟩ := balance G r l h j (Subset.refl _) r.ge
  have incl := rmono G (inter_subset_right (s₁:=P) (s₂:=fibre P {s,u} f v ∪ fibre P {t,v} g u))
  obtain ⟨U,w,c,_⟩ := E628.CoreIntersection.extract G (X:=P \ (fibre P {s,u} f v ∪ fibre P {t,v} g u)) (k:=k)
    (I:=∅) (by rw [sdiff_empty]; exact y.ge)
  exact ⟨le_antisymm l (z.symm.le.trans incl),y,h,j,U,w,c,all U w c.1.ge⟩

#print axioms fibreFacts
#print axioms sideDrop
#print axioms balance
#print axioms crossed
end E628.Six79
