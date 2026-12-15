import AZMain

namespace BurrP1.Twin.Spine.Retry
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5500000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

variable {h : ℕ} {S : Finset (Fin c)} {g : Fin c → V}

/-- Refinamento de AZCount.stop. As lacunas que já surgiram antes do alvo
    são descontadas do limite de M e de todos os prefixos posteriores. -/
theorem stopExact (S : Finset (Fin c)) {h : ℕ} (many : c≤S.card+h)
    (K : ℕ) (tpos : 1≤t) (room : upto S K + t ≤ S.card) :
    ∃ M : ℕ, K<M ∧ M<c ∧ M+1≤upto S K+t+h ∧
      (∃ T : Finset (Fin c), T.card=t ∧ ∀ j∈T, j∈S ∧ K<j.val ∧ j.val≤M) ∧
      ∀ y, M≤y → upto S y + M ≤ upto S K+t+y := by
  let F (n : ℕ) := S.filter fun j => K<j.val ∧ j.val≤n
  let W := S.filter fun j => j.val≤K
  have big : t≤(F (c-1)).card := by
    have sub : S⊆W ∪ F (c-1) := by
      intro j hj
      by_cases e : j.val≤K
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,e⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hj,by omega,by omega⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    change W.card+t≤_ at room
    omega
  have cp : 0<c := by
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  let Z := (range c).filter fun n => t≤(F n).card
  obtain ⟨M,hm,small⟩ := Z.exists_min_image id
    ⟨c-1,mem_filter.mpr ⟨mem_range.mpr (by omega),big⟩⟩
  obtain ⟨u,mc⟩ := mem_filter.mp hm
  have last := mem_range.mp u
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(F M).card by omega)
  have a := (mem_filter.mp hj).2
  have km : K<M := by omega
  have prev : (F (M-1)).card<t := by
    by_contra! le
    have : M≤M-1 := small _ (mem_filter.mpr ⟨mem_range.mpr (by omega),le⟩)
    omega
  have cap : (F M).card≤t := by
    have sub : F M⊆insert (⟨M,last⟩ : Fin c) (F (M-1)) := by
      intro i hi
      obtain ⟨a,lo,up⟩ := mem_filter.mp hi
      by_cases eq : i.val=M
      · exact mem_insert.mpr (.inl (Fin.ext eq))
      exact mem_insert_of_mem (mem_filter.mpr ⟨a,lo,by omega⟩)
    have := (card_le_card sub).trans (card_insert_le _ _)
    omega
  have tail (y : ℕ) (l : M≤y) : upto S y + M ≤ upto S K+t+y := by
    let R := S.filter fun j => M<j.val ∧ j.val≤y
    have rc := Ascent.width R (M+1) (y+1) (by
      intro j h;have := (mem_filter.mp h).2;omega)
    have sub : (S.filter fun j => j.val≤y) ⊆ W ∪ F M ∪ R := by
      intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      simp only [W,F,R,mem_union,mem_filter]
      grind
    have := (card_le_card sub).trans (card_union_le _ _)
    have := card_union_le W (F M)
    change (S.filter fun j => j.val≤y).card + M ≤ W.card+t+y
    omega
  have e : upto S (c-1)=S.card := by
    unfold upto; rw [filter_true_of_mem (by intro j _; omega)]
  have := tail (c-1) (by omega)
  exact ⟨M,km,last,by omega,⟨F M,by omega,fun _ h => mem_filter.mp h⟩,tail⟩

#print axioms stopExact

/-- Um corte com número conhecido de emissores controla qualquer prefixo
    posterior, inclusive além do comprimento original. -/
theorem pastCut (S : Finset (Fin c)) {k b : ℕ}
    (cut : (S.filter fun j => j.val<k).card=b) (y : ℕ) (hy : k≤y) :
    upto S y + k ≤ b + y + 1 := by
  let T := S.filter fun j => k≤j.val ∧ j.val≤y
  have lim := Ascent.width T k (y+1) (fun j hj => by
    have := (mem_filter.mp hj).2
    omega)
  have sub : (S.filter fun j => j.val≤y) ⊆ (S.filter fun j => j.val<k) ∪ T := by
    intro j hj
    obtain ⟨a,l⟩ := mem_filter.mp hj
    rcases lt_or_ge j.val k with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨a,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨a,h,l⟩)
  have bnd := (card_le_card sub).trans (card_union_le _ _)
  unfold upto
  omega

#print axioms pastCut

end BurrP1.Twin.Spine.Retry
