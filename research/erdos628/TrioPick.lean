import TrioHits
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]


def window (W K : Finset V) (u : V) (f : V → Fin 5) (S : Finset (Fin 5)) :=
  (W \ K).filter fun x => x = u ∨ f x ∉ S

omit [Fintype V] [DecidableEq V] in
theorem third (sz : B.card = 5) (f : V → Fin 5) (ne : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ (band B f k).card ≤ 1 := by
  let L := (univ.erase i).erase j
  have n : L.card = 3 := by
    unfold L
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
  by_contra! no
  have b := sum_le_sum (s:=L) (fun k m => Nat.succ_le_of_lt
    (no k (mem_erase.mp (mem_erase.mp m).2).1 (mem_erase.mp m).1))
  have h := b.trans (sum_le_sum_of_subset (subset_univ L))
  rw [sum_const,smul_eq_mul,n,fibres,sz] at h
  omega

theorem offBase (h : Hit G W K u T) (two : K.card = 2) :
    common G W T ⊆ W \ K := by
  obtain ⟨_,x,_,y,yy,a,ak,_,_,ya,rfl⟩ := h
  intro z m
  obtain ⟨p,q⟩ := (commonMem G).mp m
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,fun zk => (mem_sdiff.mp yy).2 ?_⟩
  have za := q a (by simp)
  have e : ({z,a} : Finset V) = K :=
    eq_of_subset_of_card_le (insert_subset zk (singleton_subset_iff.mpr ak))
      (by rw [two,card_pair za.ne])
  refine (commonMem G).mpr ⟨(mem_sdiff.mp yy).1,?_⟩
  rw [← e]
  intro v i
  rcases mem_insert.mp i with rfl|l
  · exact (q y (by simp)).symm
  rwa [mem_singleton.mp l]

def Good (W K : Finset V) (u : V) (f : V → Fin 5) (B₀ : Finset V → Finset V)
    (S : Finset (Fin 5)) (T : Finset V) :=
  Hit G W K u T ∧ window W K u f S ⊆ W \ T ∧
    (B₀ T \ window W K u f S).card ≤ 1

theorem pick (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (h : Hit G W K u T) :
    ∃ S ∈ powersetCard 3 (univ : Finset (Fin 5)), Good G W K u f B₀ S T := by
  have outside := offBase G h two
  have ht := h.1
  obtain ⟨x,xr,y,yy,a,ak,xy,xa,ya,rfl⟩ := h.2
  obtain ⟨xu,xc⟩ := mem_erase.mp xr
  have xj := mem_erase.mpr ⟨xu,((commonMem G).mp xc).1⟩
  have yj := farSub G ur yy
  have ne := hf _ xj _ yj xy
  obtain ⟨k,ki,kj,b⟩ := third (sys.count _ ht) f ne
  let S : Finset (Fin 5) := {f x,f y,k}
  refine ⟨S,mem_powersetCard.mpr ⟨subset_univ _,by simp [S,ne,ki.symm,kj.symm]⟩,
    ⟨ht,x,xr,y,yy,a,ak,xy,xa,ya,rfl⟩,?_,?_⟩
  · intro v m
    obtain ⟨vj,q⟩ := mem_filter.mp m
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp vj).1,?_⟩
    intro t
    rcases mem_insert.mp t with rfl|l
    · exact q.elim xu (fun n => n (by simp [S]))
    rcases mem_insert.mp l with rfl|p
    · exact q.elim (mem_erase.mp yj).1 (fun n => n (by simp [S]))
    exact (mem_sdiff.mp vj).2 ((mem_singleton.mp p).symm ▸ ak)
  apply le_trans _ b
  apply card_le_card
  intro v m
  obtain ⟨vb,no⟩ := mem_sdiff.mp m
  have vc := sys.inside _ ht vb
  have vj := outside vc
  have ve := mem_erase.mpr ⟨show v ≠ u from fun e => no (mem_filter.mpr ⟨vj,Or.inl e⟩),vj⟩
  have l : f v ∈ S := Classical.byContradiction fun n => no (mem_filter.mpr ⟨vj,Or.inr n⟩)
  have adj := ((commonMem G).mp vc).2
  refine mem_filter.mpr ⟨vb,?_⟩
  exact mem_singleton.mp ((mem_insert.mp ((mem_insert.mp l).resolve_left
    (hf _ ve _ xj (adj x (by simp))))).resolve_left (hf _ ve _ yj (adj y (by simp))))

#print axioms third
#print axioms offBase
#print axioms pick
end E628.Trio
