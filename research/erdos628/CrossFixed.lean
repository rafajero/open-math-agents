import LinkLoad
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

def Family (J R : Finset V) (F : V → V → Fin k) : Prop :=
  ∀ u ∈ R, TihanySeparator.Proper G (J.erase u) (F u)

/-- Intersect the admissible sets over *all* deleted points.
The label on the deleted point itself never enters a test. -/
noncomputable def room (R : Finset V) (F : V → V → Fin k) (y : V) := by
  classical
  exact R.filter fun x => ∀ u ∈ R, x ≠ u → F u x ≠ F u y

theorem insideRoom : x ∈ room R F y ↔ x ∈ R ∧ ∀ u ∈ R, x ≠ u → F u x ≠ F u y := by
  classical
  exact mem_filter

theorem within : room R F y ⊆ R := fun _ h => (insideRoom.mp h).1

theorem supports (fam : Family G J R F) (rj : R ⊆ J) (hy : y ∈ J \ R) :
    nb G R y ⊆ room R F y := by
  intro t ht
  obtain ⟨tr,yt⟩ := (nbMem G).mp ht
  obtain ⟨yj,n⟩ := mem_sdiff.mp hy
  exact insideRoom.mpr ⟨tr,fun u ur tu => fam u ur t (mem_erase.mpr ⟨tu,rj tr⟩)
    y (mem_erase.mpr ⟨fun e => n (e.symm ▸ ur),yj⟩) yt.symm⟩

theorem apartLabels (fam : Family G J R F) (hy : y ∈ J \ R) (hz : z ∈ J \ R)
    (e : G.Adj y z) (ur : u ∈ R) : F u y ≠ F u z := by
  have sub : J \ R ⊆ J.erase u := fun t i => mem_erase.mpr
    ⟨fun h => (mem_sdiff.mp i).2 (h.symm ▸ ur),(mem_sdiff.mp i).1⟩
  exact fam u ur y (sub hy) z (sub hz) e

variable [Fintype V]

/-- The same representative must be missed by every exterior point
bearing that colour, including endpoints from different exits. -/
theorem representatives {H : V → V → Fin 5} (rank : rk G W = 8)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (fam : Family G (W \ K) (common G W K) H) (ur : u ∈ common G W K) :
    ∃ t : Fin 5 → V, Function.Injective t ∧
      (∀ i, t i ∈ nb G (common G W K) u ∧ H u (t i) = i) ∧
      ∀ y, t (H u y) ∉ room (common G W K) H y := by
  choose t h a c using AllCores.force G rank kw ck two ur (fam u ur)
  refine ⟨t,fun i j e => (c i).symm.trans ((congrArg (H u) e).trans (c j)),
    fun i => ⟨(nbMem G).mpr ⟨h i,a i⟩,c i⟩,?_⟩
  exact fun y m => (insideRoom.mp m).2 u ur (a _).ne.symm (c _)

/-- Only one common base endpoint is required. -/
theorem independent (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (aw : a ∈ W) (yw : y ∈ W) (zw : z ∈ W) (ay : G.Adj a y) (az : G.Adj a z)
    (yz : G.Adj y z) (ar : R ⊆ nb G W a) :
    Stable G (nb G R y ∩ nb G R z) := by
  have s := insert_subset aw (singleton_subset_iff.mpr yw)
  have thin := noTriangle G (b:=3) s (EdgeHull.pair G ay) (by rw [card_pair ay.ne]) cap
  have inc : ∀ t ∈ nb G W a, G.Adj y t → t ∈ common G W {a,y} := by
    intro t ta yt
    obtain ⟨tw,at'⟩ := (nbMem G).mp ta
    refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨tw,by simp [at'.ne.symm,yt.ne.symm]⟩,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|h
    · exact at'.symm
    rw [mem_singleton.mp h];exact yt.symm
  have per : ∀ t ∈ nb G R y ∩ nb G R z, t ∈ common G W {a,y} ∧ G.Adj z t :=
    fun _ i => ⟨inc _ (ar (included G (mem_inter.mp i).1)) ((nbMem G).mp (mem_inter.mp i).1).2,
      ((nbMem G).mp (mem_inter.mp i).2).2⟩
  exact fun x i v j => thin z (inc _ ((nbMem G).mpr ⟨zw,az⟩) yz) x (per x i).1
    v (per v j).1 (per x i).2 (per v j).2

#print axioms insideRoom
#print axioms within
#print axioms supports
#print axioms apartLabels
#print axioms representatives
#print axioms independent
end E628.Cross
