import TurnCount
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

theorem sideEight (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (aw : a ∈ W) (bw : b ∈ W) (ab : G.Adj a b)
    (xr : x ∈ common G W {a,b}) (dx : (nb G (common G W {a,b}) x).card = 5) :
    8 ≤ (nb G (nb G (far G W {a,b}) a) x).card := by
  obtain ⟨xj,xk⟩ := (commonMem G).mp xr
  have xw := (mem_sdiff.mp xj).1
  have ax := (xk a (by simp)).symm
  have bx := (xk b (by simp)).symm
  have hx : x ∈ ActiveLayer.active G W a :=
    (ActiveLayer.mem G).mpr ⟨xw,ax,b,bw,ab,bx⟩
  have dat := Link.edgeInfo G rank ns cap aw hx
  rw [Link.atEdge G hx] at dat
  let L := common G W {a,x}
  have bl : b ∈ L := by
    apply (commonMem G).mpr
    refine ⟨mem_sdiff.mpr ⟨bw,by simp [ab.ne.symm,bx.ne]⟩,?_⟩
    intro c i
    rcases mem_insert.mp i with rfl|h
    · exact ab.symm
    rwa [mem_singleton.mp h]
  have link : nb G L b ⊆ nb G (common G W {a,b}) x := by
    intro y i
    obtain ⟨yl,by'⟩ := (nbMem G).mp i
    obtain ⟨p,q⟩ := (commonMem G).mp yl
    have ya := q a (by simp)
    refine (nbMem G).mpr ⟨(commonMem G).mpr ⟨mem_sdiff.mpr
      ⟨(mem_sdiff.mp p).1,by simp [ya.ne,by'.ne.symm]⟩,?_⟩,(q x (by simp)).symm⟩
    intro t m
    rcases mem_insert.mp m with rfl|z
    · exact ya
    rw [mem_singleton.mp z];exact by'.symm
  have small := (card_le_card link).trans dx.le
  have bound : 14 ≤ L.card := dat.1
  have sub : (L \ nb G L b).erase b ⊆ nb G (nb G (far G W {a,b}) a) x := by
    intro y i
    obtain ⟨yb,h⟩ := mem_erase.mp i
    obtain ⟨yl,no⟩ := mem_sdiff.mp h
    obtain ⟨p,q⟩ := (commonMem G).mp yl
    have ya := q a (by simp)
    have out : y ∈ far G W {a,b} := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,by simp [ya.ne,yb]⟩,fun r =>
       no ((nbMem G).mpr ⟨yl,(((commonMem G).mp r).2 b (by simp)).symm⟩)⟩
    exact (nbMem G).mpr ⟨(nbMem G).mpr ⟨out,ya.symm⟩,(q x (by simp)).symm⟩
  have h := card_le_card sub
  have m : b ∈ L \ nb G L b := mem_sdiff.mpr ⟨bl,fun i => ((nbMem G).mp i).2.ne rfl⟩
  rw [card_erase_of_mem m,card_sdiff_of_subset (included G)] at h
  omega

theorem bothSixteen (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (xr : x ∈ common G W K) (dx : (nb G (common G W K) x).card = 5) :
    16 ≤ (aligned G K (far G W K) x).card := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  have ma : a ∈ ({a,b} : Finset V) := by simp
  have mb : b ∈ ({a,b} : Finset V) := by simp
  have ab := ck ma mb ne
  have left := sideEight G rank ns cap (kw ma) (kw mb) ab xr dx
  have right := sideEight G rank ns cap (kw mb) (kw ma) ab.symm (x:=x) (by rw [pair_comm];exact xr)
    (by rw [pair_comm b a];exact dx)
  rw [pair_comm b a] at right
  let Y := far G W {a,b}
  let S := fun c => nb G (nb G Y c) x
  have inc (c) (i : c ∈ ({a,b} : Finset V)) : S c ⊆ aligned G {a,b} Y x := by
    intro y h
    obtain ⟨p,xy⟩ := (nbMem G).mp h
    obtain ⟨q,cy⟩ := (nbMem G).mp p
    exact (entry G).mpr ⟨q,xy,c,i,((commonMem G).mp xr).2 c i,cy.symm⟩
  have dis : Disjoint (S a) (S b) := by
    apply disjoint_left.mpr
    intro t i j
    obtain ⟨ty,at'⟩ := (nbMem G).mp (included G i)
    have bt := ((nbMem G).mp (included G j)).2
    apply (mem_sdiff.mp ty).2
    apply (commonMem G).mpr
    refine ⟨(mem_sdiff.mp ty).1,?_⟩
    intro q h
    rcases mem_insert.mp h with rfl|m
    · exact at'.symm
    rw [mem_singleton.mp m];exact bt.symm
  have h := card_le_card (union_subset (inc a ma) (inc b mb))
  rw [card_union_of_disjoint dis] at h
  exact (Nat.add_le_add left right).trans h


#print axioms sideEight
#print axioms bothSixteen
end E628.Turn
