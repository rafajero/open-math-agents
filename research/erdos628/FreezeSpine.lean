import FreezeLocal
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P64. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Freeze
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

open SimpleGraph SimpleGraph.Walk

omit [Fintype V] [DecidableEq V] in
theorem inBand (link : Relation.ReflTransGen (Kempe.Step G D g r s) u v) :
    Relation.ReflTransGen (Kempe.Step G (band D g {r,s}) g r s) u v := by
  induction link with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨a,b,c,d,k⟩ := e
    exact ih.tail ⟨mem_filter.mpr ⟨a,by simpa using c⟩,
      mem_filter.mpr ⟨b,by simpa using d⟩,c,d,k⟩

/-- One odd path whose two endpoints see the entire deleted triangle.
The same path closes through each of its three vertices. -/
def Shared (W Q : Finset V) (g : V → ℕ) (L : Finset ℕ) :=
  ∃ u ∈ common G W Q, ∃ v ∈ common G W Q, g u ≠ g v ∧
    ∃ p : G.Walk u v, p.IsPath ∧ Odd p.length ∧ 3 ≤ p.length ∧
      (∀ y ∈ p.support, y ∈ band (W \ Q) g L) ∧
      ∀ x ∈ Q, ∃ c : G.Walk x x, c.IsCycle ∧ Odd c.length ∧ 5 ≤ c.length ∧
        c.support = x :: (p.support ++ [x])

theorem shared (rank : rk G W = 8) (q : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (pg : Proper G (W \ Q) g) (sz : ((W \ Q).image g).card = 5)
    (inc : L ⊆ (W \ Q).image g) (two : L.card = 2) :
    Shared G W Q g L := by
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp two
  let D := W \ Q
  let U := band D g {i,j}
  have eq : rk G D = 5 := by
    have a := runion G Q (W \ Q)
    rw [union_sdiff_of_subset q.1,clRank G q.2.1,q.2.2,rank] at a
    have b : rk G D ≤ (D.image g).card := TihanyCompression.lower G pg
    unfold D at *
    omega
  have sub : common G W Q ⊆ D := fun _ h => ((commonMem G).mp h).1
  have hit (h : V → ℕ) (p : Proper G D h) (e : (D.image h).card ≤ 5) :
      D.image h ⊆ (common G W Q).image h :=
    (allLabels G (s:=5) rank q.1 q.2.1 q.2.2 p e).2.ge
  obtain ⟨u,a,v,b,ui,vj,k⟩ := Kempe.chain G sub eq hit pg sz.le
    (inc (show i ∈ ({i,j} : Finset ℕ) by simp)) (inc (by simp)) ne
  have ud : u ∈ U := mem_filter.mpr ⟨sub a,by simp [ui]⟩
  obtain ⟨p,t,m⟩ := connect G ud (inBand G k)
  have pu : Proper G U g := fun _ l _ r => pg _ (mem_filter.mp l).1 _ (mem_filter.mp r).1
  have small : (U.image g).card ≤ 2 := by rw [show U.image g = _ from bandImage inc,two]
  have diff : g u ≠ g v := fun e => ne (ui.symm.trans (e.trans vj))
  have z : p.length % 2 ≠ 0 := fun w => diff ((parity G pu small p m).mpr w)
  have odd : Odd p.length := ⟨p.length/2,by omega⟩
  have long : p.length ≠ 1 := fun e =>
    Ink.stable G q.1 q.2.1 q.2.2 cap _ a _ b (adj_of_length_eq_one e)
  refine ⟨u,a,v,b,diff,p,t,odd,by omega,m,?_⟩
  intro x i'
  have no : x ∉ p.support := fun w => (mem_sdiff.mp (mem_filter.mp (m _ w)).1).2 i'
  obtain ⟨r,f,_⟩ := close G p t odd (((commonMem G).mp a).2 _ i').symm
    (((commonMem G).mp b).2 _ i').symm no
  exact ⟨_,r,f,by simp only [length_cons,length_concat];omega,by rw [support_cons,support_concat]⟩

#print axioms inBand
#print axioms shared
end E628.Freeze
