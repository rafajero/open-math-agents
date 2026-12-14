import FillOne
/- L11. Rank bound for unions of closed in-neighborhoods.
   The ambient graph determines the lists. Only the weights use the critical set Z. -/
namespace BurrP1.Twin.Eleven
open Finset JointEdge BurrP1.Twin.One
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ v w, A v w → ¬ A w v)
variable {l r p : ℕ}

def box (z : V) := insert z (inc A univ z)
def bag (U : Finset V) := U.biUnion (box A)
def Free (d : ℕ) (P : Finset V) :=
  ∀ U ⊆ P, U.Nonempty → d + U.card ≤ (bag A U).card
def Tight (d : ℕ) (B : Finset V) :=
  B.Nonempty ∧ (bag A B).card = d + B.card
def weight (Z : Finset V) (l : ℕ) (z : V) := (inc A Z z).card - l
def Supported (d : ℕ) (P S : Finset V) :=
  ∀ z ∈ S, z ∉ P → ∃ B ⊆ P, Tight A d B ∧ box A z ⊆ bag A B

theorem inside {U : Finset V} {z : V} (h : z ∈ U) : box A z ⊆ bag A U :=
  fun _ hv => mem_biUnion.mpr ⟨z,h,hv⟩

theorem bigger {U W : Finset V} (h : U ⊆ W) : bag A U ⊆ bag A W := by
  intro v hv
  obtain ⟨z,hz,u⟩ := mem_biUnion.mp hv
  exact inside A (h hz) u

include ori in
theorem sizeBox (z : V) : (box A z).card = (inc A univ z).card+1 := by
  apply card_insert_of_notMem
  intro h
  have e := (mem_filter.mp h).2
  exact ori _ _ e e

theorem merge {d : ℕ} {P B C : Finset V} (f : Free A d P)
    (bp : B ⊆ P) (cp : C ⊆ P) (b : Tight A d B) (c : Tight A d C)
    (meet : (B ∩ C).Nonempty) : Tight A d (B ∪ C) := by
  have n := b.1.mono (subset_union_left (s₂ := C))
  refine ⟨n,?_⟩
  have i := f _ (Subset.trans inter_subset_left bp) meet
  have u := f _ (union_subset bp cp) n
  have q := card_le_card (show bag A (B ∩ C) ⊆ bag A B ∩ bag A C from
    subset_inter (bigger A inter_subset_left) (bigger A inter_subset_right))
  have e : bag A (B ∪ C) = bag A B ∪ bag A C := by
    ext v
    simp [bag,or_and_right,exists_or]
  have s := card_union_add_card_inter B C
  have t := card_union_add_card_inter (bag A B) (bag A C)
  rw [← e,b.2,c.2] at t
  omega

include ori in
theorem obstruction {P : Finset V} {z : V} (Z : Finset V) (f : Free A (l+1) P)
    (h : l < (inc A Z z).card) (bad : ¬Free A (l+1) (insert z P)) :
    ∃ B ⊆ P, Tight A (l+1) B ∧ box A z ⊆ bag A B := by
  unfold Free at bad
  push Not at bad
  obtain ⟨U,u,n,b⟩ := bad
  have zu : z ∈ U := by
    by_contra hh
    exact b.not_ge (f U (fun v hv => (mem_insert.mp (u hv)).resolve_left
      (by rintro rfl;exact hh hv)) n)
  have le := card_le_card (inside A zu)
  rw [sizeBox A ori] at le
  have hh := One.up A Z z
  have ec := card_erase_of_mem zu
  have bp : U.erase z ⊆ P := fun _ hv =>
    (mem_insert.mp (u (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
  have ne : (U.erase z).Nonempty := card_pos.mp (by omega)
  have lo := f _ bp ne
  have sub := bigger A (erase_subset z U)
  have up := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨_,bp,⟨ne,by omega⟩,by rw [eq];exact inside A zu⟩

private theorem squares {n k : ℕ} (h : k ≤ n) :
    n+2*(n*k) ≤ n*n+k*k+k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have : d ≤ d*d := by
    by_cases a : d=0
    · simp [a]
    exact (Nat.mul_one d).symm.le.trans (Nat.mul_le_mul_left d (by omega))
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm d k]
  omega

include ori in
theorem cluster (Z C H : Finset V) {k : ℕ} (hk : 0 < k) (kr : k ≤ r)
    (kn : k ≤ C.card) (sz : H.card = l+1+k)
    (cover : ∀ z ∈ C, box A z ⊆ H) (pos : ∀ z ∈ C, l < (inc A Z z).card) :
    ∑ z ∈ C, weight A Z l z ≤ k*r := by
  have ch : C ⊆ H := fun z hz => cover z hz (mem_insert_self _ _)
  have h (z : V) (hz : z ∈ C) : weight A Z l z + C.card ≤ 1+k+(inc A C z).card := by
    have sub : inc A Z z ⊆ (H \ C) ∪ inc A C z := by
      intro v hv
      have a := (mem_filter.mp hv).2
      by_cases vc : v ∈ C
      · exact mem_union_right _ (mem_filter.mpr ⟨vc,a⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨cover z hz
        (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,a⟩)),vc⟩)
    have le := (card_le_card sub).trans (card_union_le _ _)
    have := card_sdiff_add_card_eq_card ch
    have := pos z hz
    unfold weight
    omega
  have u := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    Nat.mul_add C.card 1 k,Nat.mul_one] at u
  have v := One.directedSum A ori C
  have eq : C.card*(C.card-1)+C.card=C.card*C.card := by
    rw [← Nat.mul_succ,show (C.card-1).succ = C.card by omega]
  have b := squares kn
  have t := Nat.mul_le_mul_left k kr
  have a := Nat.mul_le_mul_left k hk
  rw [Nat.mul_one] at a
  omega

include ori in
/-- Bound the total surplus by removing one maximal tight block at a time. -/ 
theorem compress (Z P S : Finset V) (ps : P ⊆ S) (pr : P.card ≤ r)
    (ok : ∀ z ∈ S, l < (inc A Z z).card ∧ weight A Z l z ≤ r)
    (f : Free A (l+1) P) (sup : Supported A (l+1) P S) :
    ∑ z ∈ S, weight A Z l z ≤ P.card*r := by
  induction P using Finset.strongInductionOn generalizing S with
  | _ P ih =>
    by_cases sp : S ⊆ P
    · rw [← smul_eq_mul]
      apply le_trans (sum_le_card_nsmul _ _ r (fun z hz => (ok z hz).2))
      rw [smul_eq_mul,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card sp)
    obtain ⟨z,hz,zp⟩ := not_subset.mp sp
    obtain ⟨D,dp,td,_⟩ := sup z hz zp
    let L := P.powerset.filter (Tight A (l+1))
    obtain ⟨B,hb,great⟩ := L.exists_max_image Finset.card
      ⟨D,mem_filter.mpr ⟨mem_powerset.mpr dp,td⟩⟩
    obtain ⟨bp0,tb⟩ := mem_filter.mp hb
    have bp := mem_powerset.mp bp0
    let C := S.filter (fun v => v ∈ B ∨ (v ∉ P ∧ box A v ⊆ bag A B))
    have cs : C ⊆ S := filter_subset _ _
    have bc : B ⊆ C := fun _ h => mem_filter.mpr ⟨ps (bp h),Or.inl h⟩
    have cost : ∑ z ∈ C, weight A Z l z ≤ B.card*r := by
      apply cluster A ori Z C (bag A B) (card_pos.mpr tb.1) ((card_le_card bp).trans pr)
        (card_le_card bc) tb.2 _ (fun v hv => (ok v (cs hv)).1)
      intro v hv
      exact (mem_filter.mp hv).2.elim (inside A) And.right
    have strict : P \ B ⊂ P := by
      obtain ⟨v,hv⟩ := tb.1
      exact (ssubset_iff_of_subset sdiff_subset).mpr ⟨v,bp hv,fun h => (mem_sdiff.mp h).2 hv⟩
    have rem : P \ B ⊆ S \ C := by
      intro v hv
      obtain ⟨a,b⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨ps a,fun h => ((mem_filter.mp h).2.resolve_left b).1 a⟩
    have rest : Supported A (l+1) (P \ B) (S \ C) := by
      intro v hv vn
      obtain ⟨vs,vc⟩ := mem_sdiff.mp hv
      have vb : v ∉ B := fun h => vc (bc h)
      have vp : v ∉ P := fun h => vn (mem_sdiff.mpr ⟨h,vb⟩)
      obtain ⟨E,ep,te,cov⟩ := sup v vs vp
      refine ⟨E,?_,te,cov⟩
      intro a ha
      refine mem_sdiff.mpr ⟨ep ha,?_⟩
      intro ab
      have u := merge A f bp ep tb te ⟨a,mem_inter.mpr ⟨ab,ha⟩⟩
      have le := great (B ∪ E) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset bp ep),u⟩)
      have eq : B = B ∪ E := eq_of_subset_of_card_le subset_union_left le
      have eb : E ⊆ B := by rw [eq];exact subset_union_right
      exact vc (mem_filter.mpr ⟨vs,.inr ⟨vp,Subset.trans cov (bigger A eb)⟩⟩)
    have sub : P \ B ⊆ P := sdiff_subset
    have recb := ih _ strict _ rem ((card_le_card sub).trans pr)
      (fun v hv => ok v (mem_sdiff.mp hv).1)
      (fun U hu => f U (Subset.trans hu sub)) rest
    rw [← sum_sdiff cs,← card_sdiff_add_card_eq_card bp,Nat.add_mul]
    exact Nat.add_le_add recb cost

include ori in
/-- A failure to select p parents forces a total weight of at most (p−1)r. -/
theorem extract (Z S : Finset V) (pp : 0 < p) (pr : p ≤ r)
    (ok : ∀ z ∈ S, l < (inc A Z z).card ∧ weight A Z l z ≤ r)
    (bad : ¬∃ W ⊆ S, W.card = p ∧ Free A (l+1) W) :
    ∑ z ∈ S, weight A Z l z ≤ (p-1)*r := by
  have nil : Free A (l+1) ∅ := by
    intro U h ne
    obtain ⟨z,hz⟩ := ne
    exact (notMem_empty _ (h hz)).elim
  let L := S.powerset.filter (Free A (l+1))
  obtain ⟨P,hp,best⟩ := L.exists_max_image Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),nil⟩⟩
  obtain ⟨ps0,f⟩ := mem_filter.mp hp
  have ps := mem_powerset.mp ps0
  have small : P.card < p := by
    by_contra! large
    obtain ⟨W,wp,sz⟩ := exists_subset_card_eq large
    exact bad ⟨W,Subset.trans wp ps,sz,fun U hu => f U (Subset.trans hu wp)⟩
  apply le_trans _ (Nat.mul_le_mul_right r (by omega : P.card ≤ p-1))
  apply compress A ori Z P S ps (by omega) ok f
  intro z hz zp
  apply obstruction A ori Z f (ok z hz).1
  intro g
  have size := best (insert z P) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz ps),g⟩)
  rw [card_insert_of_notMem zp] at size
  omega

#print axioms inside
#print axioms bigger
#print axioms sizeBox
#print axioms merge
#print axioms obstruction
#print axioms squares
#print axioms cluster
#print axioms compress
#print axioms extract
end BurrP1.Twin.Eleven
