import TurnWindow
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

def rotate (K T : Finset V) (z : V) := insert z (T \ K)

theorem oneCorner (two : K.card = 2) (ht : Hit G W K u T)
    (zt : z ∈ common G W T) (at' : a ∈ T) (ak : a ∈ K) :
    rotate K T z = (insert z T).erase a ∧ common G W (rotate K T z) ∩ K = {a} := by
  obtain ⟨x,y,b,m⟩ := mark G ht
  have ab := (coord G m).2.2 a at' ak
  have key : T \ K = T.erase a := by
    ext w
    rw [mem_sdiff,mem_erase]
    exact ⟨fun i => ⟨fun e => i.2 (e.symm ▸ ak),i.1⟩,
      fun i => ⟨i.2,fun k => i.1 (((coord G m).2.2 w i.2 k).trans ab.symm)⟩⟩
  have za := ((commonMem G).mp zt).2 a at'
  refine ⟨by rw [rotate,key,erase_insert_of_ne za.ne],?_⟩
  have aff : a ∈ common G W (rotate K T z) := by
    rw [rotate,key]
    refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨ht.1.1 at',by simp [za.ne.symm]⟩,?_⟩
    intro v i
    rcases mem_insert.mp i with rfl|l
    · exact za.symm
    exact ht.1.2.1 at' (mem_erase.mp l).2 (mem_erase.mp l).1.symm
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨aff,ak⟩))
  intro w i
  obtain ⟨wc,wk⟩ := mem_inter.mp i
  apply mem_singleton.mpr
  by_contra no
  have pair : ({w,a} : Finset V) = K :=
    eq_of_subset_of_card_le (insert_subset wk (singleton_subset_iff.mpr ak))
      (by rw [two,card_pair no])
  have yy := mem_sdiff.mp m.outer
  have yq : y ∈ rotate K T z := mem_insert_of_mem
    (mem_sdiff.mpr ⟨by rw [m.eq];simp,(mem_sdiff.mp yy.1).2⟩)
  apply yy.2
  refine (commonMem G).mpr ⟨yy.1,?_⟩
  rw [← pair]
  intro v hv
  rcases mem_insert.mp hv with rfl|l
  · exact (((commonMem G).mp wc).2 _ yq).symm
  rw [mem_singleton.mp l,ab]
  exact m.sees

theorem switched (two : K.card = 2) (ht : Hit G W K u T) (zt : z ∈ common G W T)
    (at' : a ∈ T) (ak : a ∈ K) :
    Base G W {a,z} ∧ Target G W 3 (rotate K T z) ∧
    common G W (rotate K T z) ∩ K = {a} ∧
    ∀ y ∈ T \ K, y ∈ common G W {a,z} := by
  have h := complete G ht.1 zt
  have aa : a ∈ insert z T := mem_insert_of_mem at'
  have az := (((commonMem G).mp zt).2 a at').symm
  have zw := (mem_sdiff.mp ((commonMem G).mp zt).1).1
  have see : ∀ y ∈ T \ K, y ∈ common G W {a,z} := by
    intro y i
    obtain ⟨yt,yk⟩ := mem_sdiff.mp i
    have ya := ht.1.2.1 yt at' (show y ≠ a from fun e => yk (e.symm ▸ ak))
    have yz := (((commonMem G).mp zt).2 y yt).symm
    refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨ht.1.1 yt,by simp [ya.ne,yz.ne]⟩,?_⟩
    intro v j
    rcases mem_insert.mp j with rfl|l
    · exact ya
    rwa [mem_singleton.mp l]
  obtain ⟨e,s⟩ := oneCorner G two ht zt at' ak
  refine ⟨⟨⟨insert_subset (ht.1.1 at') (singleton_subset_iff.mpr zw),EdgeHull.pair G az,
    card_pair az.ne⟩,?_⟩,?_,s,see⟩
  · obtain ⟨x,y,b,m⟩ := mark G ht
    exact ⟨x,see x (mem_sdiff.mpr ⟨by rw [m.eq];simp,
      (mem_sdiff.mp ((commonMem G).mp m.inner).1).2⟩)⟩
  rw [e]
  refine ⟨(erase_subset _ _).trans h.1,?_,by rw [card_erase_of_mem aa,h.2.2]⟩
  exact fun _ i _ j => h.2.1 (mem_erase.mp i).2 (mem_erase.mp j).2

#print axioms oneCorner
#print axioms switched
end E628.Turn
