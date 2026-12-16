import Profile

/- Erdős 628 P38. Rafael Jerônimo (@rafajero) with Codex.
   Count the four classes forced by P37. -/
namespace E628.Weight
open Finset E628.Palette
variable {V : Type} {S : Finset V} {f : V → Fin 5} {p q : Fin 5}

def count (S : Finset V) (f : V → Fin 5) (i : Fin 5) := (S.filter fun x => f x = i).card

theorem twoLargest (four : (S.image f).card = 4) (small : S.card ≤ 14)
    (all : ∀ p ∈ S.image f, ∀ q ∈ S.image f, p ≠ q → 5 ≤ (rest S f p q).card) :
    ∃ p ∈ S.image f, ∃ q ∈ S.image f, p ≠ q ∧ 5 ≤ (rest S f p q).card ∧
      (rest S f p q).card ≤ 6 ∧ (S.card = 11 → (rest S f p q).card = 5) := by
  obtain ⟨p,hp,q,hq,ne,used,lim⟩ := Palette.two (show 1 < (S.image f).card by omega)
  have big := all p hp q hq ne
  refine ⟨p,hp,q,hq,ne,big,?_,?_⟩
  · by_contra! bad
    have b := card_le_mul_card_image (f:=f) (rest S f p q) 3
      (fun i _ => by have z := lim i; omega)
    omega
  · intro d
    by_contra! bad
    have b := card_le_mul_card_image (f:=f) (rest S f p q) 2
      (fun i _ => by have z := lim i; omega)
    omega

theorem sizeRest (S : Finset V) (f : V → Fin 5) (ne : p ≠ q) :
    count S f p + count S f q + (rest S f p q).card = S.card := by
  let R := S.filter fun x => f x ≠ p
  have a : count S f p + R.card = S.card := card_filter_add_card_filter_not _
  have b : count R f q + (rest S f p q).card = R.card := card_filter_add_card_filter_not _
  have e : count R f q = count S f q := by
    unfold count
    congr 1
    ext x
    simp only [R,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun eq => ne (eq.symm.trans h.2)⟩,h.2⟩⟩
  omega

theorem ordered (four : (S.image f).card = 4)
    (all : ∀ p ∈ S.image f, ∀ q ∈ S.image f, p ≠ q → 5 ≤ (rest S f p q).card) :
    ∃ a b c d, S.image f = {a,b,c,d} ∧
      0 < count S f a ∧ count S f a ≤ count S f b ∧ count S f b ≤ count S f c ∧
      count S f c ≤ count S f d ∧ 5 ≤ count S f a + count S f b ∧
      S.card = count S f a + count S f b + count S f c + count S f d := by
  let U := S.image f
  obtain ⟨a,au,ma⟩ := exists_min_image U (count S f) (card_pos.mp (by unfold U; omega))
  have h3 : (U.erase a).card = 3 := by rw [card_erase_of_mem au]; unfold U; omega
  obtain ⟨b,bu,mb⟩ := exists_min_image (U.erase a) (count S f) (card_pos.mp (by omega))
  have h2 : ((U.erase a).erase b).card = 2 := by rw [card_erase_of_mem bu]; omega
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp h2
  obtain ⟨c,d,cd,eq',mc⟩ : ∃ c d, c ≠ d ∧ (U.erase a).erase b = {c,d} ∧
      count S f c ≤ count S f d := by
    rcases le_total (count S f x) (count S f y) with h|h
    · exact ⟨x,y,ne,eq,h⟩
    · exact ⟨y,x,ne.symm,eq.trans (pair_comm _ _),h⟩
  have cu : c ∈ (U.erase a).erase b := by rw [eq']; simp
  have du : d ∈ (U.erase a).erase b := by rw [eq']; simp
  obtain ⟨ba,bm⟩ := mem_erase.mp bu
  obtain ⟨cb,cr⟩ := mem_erase.mp cu
  obtain ⟨db,dr⟩ := mem_erase.mp du
  obtain ⟨ca,cm⟩ := mem_erase.mp cr
  obtain ⟨da,dm⟩ := mem_erase.mp dr
  have e : S.image f = {a,b,c,d} := by rw [← eq',insert_erase bu,insert_erase au]
  have sum : S.card = count S f a + count S f b + count S f c + count S f d := by
    calc
      S.card = ∑ i ∈ S.image f, count S f i := card_eq_sum_card_image _ _
      _ = _ := by
        rw [e,sum_insert (by simp [ba.symm,ca.symm,da.symm]),
          sum_insert (by simp [cb.symm,db.symm]),sum_pair cd]
        omega
  have big := all c cm d dm cd
  have sz := sizeRest S f cd
  obtain ⟨t,ts,h⟩ := mem_image.mp au
  exact ⟨a,b,c,d,e,card_pos.mpr ⟨t,mem_filter.mpr ⟨ts,h⟩⟩,
    ma b bm,mb c cr,mc,by omega,sum⟩

theorem eleven (four : (S.image f).card = 4) (size : S.card = 11)
    (all : ∀ p ∈ S.image f, ∀ q ∈ S.image f, p ≠ q → 5 ≤ (rest S f p q).card) :
    ∃ a b c d, S.image f = {a,b,c,d} ∧ count S f a = 2 ∧ count S f b = 3 ∧
      count S f c = 3 ∧ count S f d = 3 := by
  obtain ⟨a,b,c,d,e,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ordered four all
  exact ⟨a,b,c,d,e,by omega,by omega,by omega,by omega⟩

theorem light (four : (S.image f).card = 4) (size : S.card = 11)
    (all : ∀ p ∈ S.image f, ∀ q ∈ S.image f, p ≠ q → 5 ≤ (rest S f p q).card)
    (i : Fin 5) : (S.filter fun x => f x = i).card ≤ 3 := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd⟩ := eleven four size all
  by_cases hi : i ∈ S.image f
  · rw [e] at hi
    simp only [mem_insert,mem_singleton] at hi
    change count S f i ≤ 3
    rcases hi with rfl|rfl|rfl|rfl <;> omega
  have zero : (S.filter fun x => f x = i) = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun x hx => hi (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩))
  simp [zero]

/-- All numerical possibilities. Realisability as a graph is not claimed. -/
theorem casesBySize {a b c d : ℕ} (pos : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (cd : c ≤ d) (big : 5 ≤ a + b) :
    (a + b + c + d = 11 →
      (a = 2 ∧ b = 3 ∧ c = 3 ∧ d = 3)) ∧
    (a + b + c + d = 12 →
      (a = 2 ∧ b = 3 ∧ c = 3 ∧ d = 4) ∨
      (a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3)) ∧
    (a + b + c + d = 13 →
      (a = 1 ∧ b = 4 ∧ c = 4 ∧ d = 4) ∨
      (a = 2 ∧ b = 3 ∧ c = 3 ∧ d = 5) ∨
      (a = 2 ∧ b = 3 ∧ c = 4 ∧ d = 4) ∨
      (a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 4)) ∧
    (a + b + c + d = 14 →
      (a = 1 ∧ b = 4 ∧ c = 4 ∧ d = 5) ∨
      (a = 2 ∧ b = 3 ∧ c = 3 ∧ d = 6) ∨
      (a = 2 ∧ b = 3 ∧ c = 4 ∧ d = 5) ∨
      (a = 2 ∧ b = 4 ∧ c = 4 ∧ d = 4) ∨
      (a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 5) ∨
      (a = 3 ∧ b = 3 ∧ c = 4 ∧ d = 4)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro total
  · omega
  · omega
  · by_cases x : a = 2 <;> omega
  · by_cases x : a = 2
    · by_cases y : b = 3 <;> omega
    · by_cases y : a = 1 <;> omega
#print axioms casesBySize

#print axioms twoLargest
#print axioms sizeRest
#print axioms ordered
#print axioms eleven
#print axioms light
end E628.Weight
