import TurnCollect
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

/-- An incidence between a contact and a chosen representative other than u. -/
def flags (M : Finset (Finset V)) (B₀ : Finset V → Finset V) (u : V) :
    Finset (Σ _ : Finset V, V) := M.sigma fun T => (B₀ T).erase u

theorem flagCount (sys : System G W 5 3 P B₀)
    (all : ∀ T ∈ M, Hit G W K u T) (big : 192 ≤ M.card)
    {N : Finset (Finset V)} (sub : N ⊆ M) (more : 98 ≤ N.card)
    (off : ∀ T ∈ N, u ∉ common G W T) :
    866 ≤ (flags M B₀ u).card := by
  classical
  have row T (i : T ∈ M) : 4 + (if T ∈ N then 1 else 0) ≤ ((B₀ T).erase u).card := by
    have n := sys.count T (all T i).1
    split
    · rename_i t
      have e : u ∉ B₀ T := fun m => off T t (sys.inside T (all T i).1 m)
      rw [erase_eq_of_notMem e,n]
    by_cases j : u ∈ B₀ T
    · rw [card_erase_of_mem j,n]
    rw [erase_eq_of_notMem j,n];decide
  have h := sum_le_sum row
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  unfold flags
  rw [card_sigma]
  omega

def project (K : Finset V) (l : Σ _ : Finset V, V) := rotate K l.1 l.2

theorem frame (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (ur : u ∈ common G W K) (all : ∀ T ∈ M, Hit G W K u T)
    {l : Σ _ : Finset V, V} (i : l ∈ flags M B₀ u) :
    let Q := project K l
    Target G W 3 Q ∧ Q ⊆ (W \ K).erase u ∧
    ∃ x ∈ Q ∩ common G W K, ∃ y ∈ Q \ common G W K, ∃ a ∈ K,
      common G W Q ∩ K = {a} ∧ l.1 = {x,y,a} ∧ Q = {l.2,x,y} ∧ l.2 ∉ l.1 := by
  obtain ⟨t,k⟩ := mem_sigma.mp i
  obtain ⟨zu,zb⟩ := mem_erase.mp k
  have h := all l.1 t
  obtain ⟨x,m,y,yy,a,ak,_,_,_,e⟩ := h.2
  have at' : a ∈ l.1 := by rw [e];simp
  have zt := sys.inside l.1 h.1 zb
  have zn := (mem_sdiff.mp ((commonMem G).mp zt).1).2
  obtain ⟨_,q,o,_⟩ := switched G two h zt at' ak
  obtain ⟨xu,xr⟩ := mem_erase.mp m
  have xj := ((commonMem G).mp xr).1
  have yj := farSub G ur yy
  have xk := (mem_sdiff.mp xj).2
  have yk := (mem_sdiff.mp (mem_erase.mp yj).2).2
  have d : l.1 \ K = {x,y} := by
    ext w
    rw [e]
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · exact fun r => (r.1).imp_right fun z => z.resolve_right (fun v => r.2 (v.symm ▸ ak))
    rintro (rfl|rfl) <;> simp [xk,yk]
  have eq : project K l = {l.2,x,y} := by rw [project,rotate,d]
  refine ⟨q,?_,x,mem_inter.mpr ⟨?_,xr⟩,y,mem_sdiff.mpr ⟨?_,(mem_sdiff.mp yy).2⟩,a,ak,o,e,eq,zn⟩
  · rw [eq]
    exact insert_subset (mem_erase.mpr ⟨zu,offBase G h two zt⟩)
      (insert_subset (mem_erase.mpr ⟨xu,xj⟩) (singleton_subset_iff.mpr yj))
  · rw [eq];simp
  rw [eq];simp

#print axioms flagCount
#print axioms frame
end E628.Turn
