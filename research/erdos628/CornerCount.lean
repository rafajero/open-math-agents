import Fourteen
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   Count three edge neighbourhoods, with an extra unit for private points. -/
namespace E628.CornerCount
open Finset E628.Block E628.Partners E628.Escape E628.PinnedEdge
variable {V : Type} [DecidableEq V]

theorem weight {T L : Finset V} (B : V → Finset V) (three : L.card = 3)
    (sub : ∀ t ∈ T, B t ⊆ L) (small : ∀ t ∈ T, (B t).card ≤ 2)
    (many : ∀ y ∈ L, 14 ≤ (T.filter fun t => y ∈ B t).card)
    (priv : ∀ y ∈ L, 2 ≤ (T.filter fun t => y ∈ B t ∧ (B t).card = 1).card) :
    24 ≤ T.card := by
  let w := fun y t => (if y ∈ B t then 1 else 0 : ℕ) +
    (if y ∈ B t ∧ (B t).card = 1 then 1 else 0 : ℕ)
  have lo : ∀ y ∈ L, 16 ≤ ∑ t ∈ T, w y t := by
    intro y hy
    unfold w
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,
      smul_eq_mul,mul_one,mul_one]
    exact Nat.add_le_add (many y hy) (priv y hy)
  have hi : ∀ t ∈ T, ∑ y ∈ L, w y t ≤ 2 := by
    intro t ht
    have e : L.filter (fun y => y ∈ B t) = B t := by
      ext y
      simp only [mem_filter,and_iff_right_iff_imp]
      exact fun h => sub t ht h
    have d := small t ht
    by_cases q : (B t).card = 1
    · simp only [w,q,and_true,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,e,mul_one]
      omega
    simp only [w,q,and_false,if_false,add_zero,← sum_filter,sum_const,smul_eq_mul,e,mul_one]
    exact d
  have l := sum_le_sum lo
  have u := sum_le_sum hi
  rw [sum_const,smul_eq_mul,three,sum_comm] at l
  rw [sum_const,smul_eq_mul] at u
  omega

variable [Fintype V] (G : SimpleGraph V)
variable {W T Q : Finset V} {r : V}

theorem incident (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (sz : Q.card = 4)
    (rq : r ∈ Q)
    (bound : ∀ x ∈ W, G.Adj r x → (∃ y ∈ Q.erase r, G.Adj y x) → x ∈ T) :
    24 ≤ T.card := by
  classical
  let L := Q.erase r
  let B := fun t => L.filter fun y => G.Adj r t ∧ G.Adj y t ∧ t ∈ W
  have three : L.card = 3 := by rw [show L = Q.erase r from rfl,card_erase_of_mem rq,sz]
  have sub : ∀ t ∈ T, B t ⊆ L := fun _ _ => filter_subset _ _
  apply weight B three sub
  · intro t ht
    by_contra! bad
    have eq := eq_of_subset_of_card_le (sub t ht) (by omega)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨_,rt,_,tw⟩ := mem_filter.mp (show i ∈ B t from eq.symm ▸ hi)
    have see : ∀ y ∈ Q, G.Adj t y := by
      intro y yq
      by_cases k : y = r
      · exact k.symm ▸ rt.symm
      have b : y ∈ B t := eq.symm ▸ (show y ∈ L from mem_erase.mpr ⟨k,yq⟩)
      exact (mem_filter.mp b).2.2.1.symm
    have n : t ∉ Q := fun t' => (see t t').ne rfl
    have h := cap _ (insert_subset tw qw) (cliqueAdd G cq
      ((commonMem G).mpr ⟨mem_sdiff.mpr ⟨tw,n⟩,see⟩))
    rw [card_insert_of_notMem n,sz] at h
    omega
  · intro y yl
    obtain ⟨yr,yq⟩ := mem_erase.mp yl
    have ry := cq rq yq yr.symm
    have kw := insert_subset (qw rq) (singleton_subset_iff.mpr (qw yq))
    have ck := EdgeHull.pair G ry
    have two := card_pair ry.ne
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (L.erase y).card by
      rw [card_erase_of_mem yl,three];decide)
    obtain ⟨xy,xl⟩ := mem_erase.mp hx
    obtain ⟨xr,xq⟩ := mem_erase.mp xl
    have ne : (common G W {r,y}).Nonempty := by
      refine ⟨x,(commonMem G).mpr ⟨mem_sdiff.mpr ⟨qw xq,by simp [xr,xy]⟩,?_⟩⟩
      intro t ht
      rcases mem_insert.mp ht with rfl|k
      · exact cq xq rq xr
      · rw [mem_singleton.mp k]; exact cq xq yq xy
    have big := Fourteen.bound G rank cap kw ck two ne (by
      intro t ht
      obtain ⟨w,k⟩ := triple G kw ck two ht
      exact lowOutside G ns w k.ge)
    apply big.trans
    apply card_le_card
    intro t ht
    obtain ⟨m,h⟩ := (commonMem G).mp ht
    have rt := (h r (by simp)).symm
    have yt := (h y (by simp)).symm
    have tw := (mem_sdiff.mp m).1
    exact mem_filter.mpr ⟨bound t tw rt ⟨y,yl,yt⟩,mem_filter.mpr ⟨yl,rt,yt,tw⟩⟩
  · intro y yl
    obtain ⟨yr,yq⟩ := mem_erase.mp yl
    obtain ⟨w,k,n⟩ := faceErase G (b:=3) qw cq sz yq
    have yy : y ∈ common G W (Q.erase y) := by
      refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨qw yq,notMem_erase _ _⟩,?_⟩
      exact fun i hi => cq yq (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm
    have big := ExtraPoint.witnesses G rank ns cap w k n (mem_erase.mpr ⟨yr.symm,rq⟩) yy
    rw [insert_erase yq] at big
    apply big.trans
    apply card_le_card
    intro t ht
    obtain ⟨tw,eq⟩ := mem_filter.mp ht
    have touch : ∀ i ∈ Q, (i = r ∨ i = y) → G.Adj i t := by
      intro i iq e
      by_contra bad
      have m : i ∈ missing G Q t := (missMem G).mpr ⟨iq,fun a => bad a.symm⟩
      rw [eq,mem_erase,mem_erase] at m
      tauto
    have rt := touch r rq (Or.inl rfl)
    have yt := touch y yq (Or.inr rfl)
    have yb : y ∈ B t := mem_filter.mpr ⟨yl,rt,yt,tw⟩
    refine mem_filter.mpr ⟨bound t tw rt ⟨y,yl,yt⟩,yb,card_eq_one.mpr ⟨y,?_⟩⟩
    apply Subset.antisymm _ (singleton_subset_iff.mpr yb)
    intro i hi
    obtain ⟨il,_,it,_⟩ := mem_filter.mp hi
    apply mem_singleton.mpr
    by_contra neq
    obtain ⟨ir,iq⟩ := mem_erase.mp il
    have m : i ∈ missing G Q t := by
      rw [eq]
      exact mem_erase.mpr ⟨ir,mem_erase.mpr ⟨neq,iq⟩⟩
    exact ((missMem G).mp m).2 it.symm
#print axioms weight
#print axioms incident
end E628.CornerCount
