import BoundaryWin
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   The common neighbourhood of a fixed clique, and its exterior. -/
namespace E628.EdgeHull
open Finset E628.Block E628.Partners E628.Escape
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K R D P : Finset V} {a : ℕ} {u v : V}

noncomputable def far (W K : Finset V) := (W \ K) \ common G W K

/-- A clique whose common neighbourhood is empty costs one fewer colour
than its order whenever the complement is nonempty. -/
theorem noExtension (kw : K ⊆ W) (ck : G.IsClique (K : Set V))
    (none : common G W K = ∅) (pos : 1 ≤ K.card) (lt : K.card < rk G W) :
    rk G W + 1 ≤ rk G (W \ K) + K.card := by
  by_contra! bad
  have h := faceDegree G (a:=rk G W + 1 - K.card) (b:=K.card)
    (W:=W) (by omega) pos kw ck rfl (by omega)
  rw [none,card_empty] at h
  omega

theorem parts (kw : K ⊆ W) :
    K ⊆ W \ common G W K ∧ common G W K ⊆ W \ K ∧
    (W \ common G W K) \ K = far G W K ∧
    W \ (K ∪ common G W K) = far G W K := by
  refine ⟨fun _ h => mem_sdiff.mpr ⟨kw h,fun k =>
    (mem_sdiff.mp ((commonMem G).mp k).1).2 h⟩,
    fun _ h => ((commonMem G).mp h).1,?_,?_⟩ <;>
    ext p <;> simp only [far,mem_sdiff,mem_union] <;> tauto

theorem exterior (rank : rk G W = a + 2) (kw : K ⊆ W)
    (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (small : rk G (common G W K) < a) :
    a + 1 ≤ rk G (far G W K) + rk G (common G W K) := by
  obtain ⟨s,t,e,_⟩ := parts G kw
  have empty : common G (W \ common G W K) K = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨h,k⟩ := (commonMem G).mp hx
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    exact (mem_sdiff.mp m).2 ((commonMem G).mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,n⟩,k⟩)
  have ub := runion G (common G W K) (W \ common G W K)
  rw [union_sdiff_of_subset (t.trans sdiff_subset)] at ub
  have h := noExtension G s ck empty (by omega) (by omega)
  rw [e] at h
  omega

theorem join (ck : G.IsClique (K : Set V)) (sub : P ⊆ common G W K) :
    rk G (K ∪ P) = K.card + rk G P := by
  rw [joinRank G (fun _ k _ i => (((commonMem G).mp (sub i)).2 _ k).symm),clRank G ck]

omit [Fintype V] in
theorem pair (uv : G.Adj u v) : G.IsClique (↑({u,v} : Finset V) : Set V) := by
  intro x hx y hy ne
  simp only [mem_coe,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    first | exact False.elim (ne rfl) | exact uv | exact uv.symm

theorem survives (thin : Thin G R) (ur : u ∈ R) (vr : v ∈ R)
    (uv : G.Adj u v) (big : 3 ≤ rk G R) : rk G R ≤ rk G (R \ {u,v}) + 1 := by
  have no : common G R {u,v} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨h,k⟩ := (commonMem G).mp hx
    exact thin x (mem_sdiff.mp h).1 u ur v vr (k u (by simp)) (k v (by simp)) uv
  have h := noExtension G (insert_subset ur (singleton_subset_iff.mpr vr)) (pair G uv)
    no (by rw [card_pair uv.ne];omega) (by rw [card_pair uv.ne];omega)
  rw [card_pair uv.ne] at h
  omega
#print axioms noExtension
#print axioms parts
#print axioms exterior
#print axioms join
#print axioms pair
#print axioms survives
end E628.EdgeHull
