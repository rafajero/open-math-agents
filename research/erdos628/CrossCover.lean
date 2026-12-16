import CrossMass
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

variable [Fintype V]

/-- A contact x--y with a and x on the base triangle extends to an
edge yz on the same side whose two endpoints both see x. -/
theorem extend (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (xr : x ∈ common G W K) (hy : y ∈ aligned G K (far G W K) x) :
    ∃ z ∈ aligned G K (far G W K) y, G.Adj z x := by
  obtain ⟨yy,xy,a,ak,xa,ya⟩ := (entry G).mp hy
  obtain ⟨b,bk,ne⟩ := exists_mem_ne (by omega : 1 < K.card) a
  have eq : ({a,b} : Finset V) = K :=
    eq_of_subset_of_card_le (insert_subset ak (singleton_subset_iff.mpr bk))
      (by rw [card_pair ne.symm,two])
  have ab := ck ak bk ne.symm
  have bx := (((commonMem G).mp xr).2 b bk).symm
  have xw := (mem_sdiff.mp ((commonMem G).mp xr).1).1
  have yw := (mem_sdiff.mp (mem_sdiff.mp yy).1).1
  have hx : x ∈ ActiveLayer.active G W a :=
    (ActiveLayer.mem G).mpr ⟨xw,xa.symm,b,kw bk,ab,bx⟩
  have dat := Link.edgeInfo G rank ns cap (kw ak) hx
  rw [Link.atEdge G hx] at dat
  have inc : ∀ v ∈ W, G.Adj v a → G.Adj v x → v ∈ common G W {a,x} := by
    intro v vw va vx
    refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨vw,by simp [va.ne,vx.ne]⟩,?_⟩
    intro q h
    rcases mem_insert.mp h with rfl|l
    · exact va
    rwa [mem_singleton.mp l]
  have by' : b ≠ y := fun e => (mem_sdiff.mp (mem_sdiff.mp yy).1).2 (e ▸ bk)
  obtain ⟨z,hz,bz⟩ := (dat.2.1 y (inc y yw ya xy.symm)).2 b (inc b (kw bk) ab.symm bx) by'
  obtain ⟨zl,yz⟩ := (nbMem G).mp hz
  have za := ((commonMem G).mp zl).2 a (by simp)
  have zx := ((commonMem G).mp zl).2 x (by simp)
  have zb : z ≠ b := by
    intro e
    have zy : G.Adj y b := e ▸ yz
    have yc : y ∈ common G W K := (commonMem G).mpr ⟨(mem_sdiff.mp yy).1,by
      rw [← eq];intro q i
      rcases mem_insert.mp i with rfl|l
      · exact ya
      rwa [mem_singleton.mp l]⟩
    exact (mem_sdiff.mp yy).2 yc
  have out : z ∈ far G W K := mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨(mem_sdiff.mp ((commonMem G).mp zl).1).1,by rw [← eq];simp [za.ne,zb]⟩,
    fun h => bz (((commonMem G).mp h).2 b bk).symm⟩
  exact ⟨z,(entry G).mpr ⟨out,yz,a,ak,ya,za⟩,zx⟩

theorem dual (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (hy : y ∈ far G W K) :
    (aligned G K (common G W K) y).card ≤
      ∑ z ∈ aligned G K (far G W K) y,
        (nb G (common G W K) y ∩ nb G (common G W K) z).card := by
  let R := common G W K
  let S := fun z => nb G R y ∩ nb G R z
  have sub : aligned G K R y ⊆ (aligned G K (far G W K) y).biUnion S := by
    intro x hx
    obtain ⟨xr,yx,a,ak,ya,xa⟩ := (entry G).mp hx
    obtain ⟨z,hz,zx⟩ := extend G rank ns cap kw ck two xr
      (y:=y) ((entry G).mpr ⟨hy,yx.symm,a,ak,xa,ya⟩)
    exact mem_biUnion.mpr ⟨z,hz,mem_inter.mpr ⟨(nbMem G).mpr ⟨xr,yx⟩,(nbMem G).mpr ⟨xr,zx⟩⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

#print axioms extend
#print axioms dual
end E628.Cross
