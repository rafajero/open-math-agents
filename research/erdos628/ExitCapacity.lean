import ExitFour
/- Erdős 628 P58. How many relabellings can a single exit edge serve?
   Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.ExitCapacity
open Finset E628.ExitCompare
abbrev Color := Fin 5
abbrev Perm := Equiv.Perm Color

theorem twoImages {P : Finset Perm} {a b i j : Color} (n : a ≠ b)
    (fixed : ∀ p ∈ P, p a = i ∧ p b = j) : P.card ≤ 6 := by
  by_cases ht : P.Nonempty
  · obtain ⟨r,hr⟩ := ht
    have ij : i ≠ j := by
      rw [← (fixed r hr).1,← (fixed r hr).2]
      exact r.injective.ne n
    let T : Finset Color := univ \ {a,b}
    let U : Finset Color := univ \ {i,j}
    have tc : T.card = 3 := by
      unfold T
      rw [card_sdiff_of_subset (subset_univ _),card_univ,
        Fintype.card_fin,card_pair n]
    have uc : U.card = 3 := by
      unfold U
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair ij]
    have maps : ∀ p ∈ P, ∀ x ∈ T, p x ∈ U := by
      intro p hp x hx
      obtain ⟨l,d⟩ := fixed p hp
      simp only [T,mem_sdiff,mem_insert,mem_singleton,mem_univ,true_and] at hx
      simp only [U,mem_sdiff,mem_insert,mem_singleton,mem_univ,true_and,← l,← d,
        p.injective.eq_iff]
      exact hx
    obtain ⟨c,d,e,cd,ce,de,t⟩ := card_eq_three.mp tc
    have ct : c ∈ T := by rw [t];simp
    have dt : d ∈ T := by rw [t];simp
    have unique : ∀ p ∈ P, ∀ q ∈ P, p c = q c → p d = q d → p = q := by
      intro p hp q hq l h
      have off : ∀ x, x ≠ e → p x = q x := by
        intro x ne
        by_cases z : x ∈ ({a,b} : Finset Color)
        · simp only [mem_insert,mem_singleton] at z
          rcases z with rfl|rfl
          · exact (fixed p hp).1.trans (fixed q hq).1.symm
          · exact (fixed p hp).2.trans (fixed q hq).2.symm
        have w : x ∈ T := mem_sdiff.mpr ⟨mem_univ _,z⟩
        rw [t] at w
        simp only [mem_insert,mem_singleton] at w
        rcases w with rfl|rfl|rfl
        · exact l
        · exact h
        · exact (ne rfl).elim
      apply Equiv.ext
      intro x
      by_cases z : x = e
      · subst x
        obtain ⟨y,hy⟩ := q.surjective (p e)
        by_cases eq : y = e
        · exact (eq ▸ hy : q e = p e).symm
        exact (eq (p.injective ((off y eq).trans hy))).elim
      exact off x z
    have img : P.image (fun p => p c) ⊆ U := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact maps p hp c ct
    have bound := card_le_mul_card_image (f:=fun p : Perm => p c) P 2 (by
      intro x hx
      have s := img hx
      have u := card_le_card_of_injOn (s:=P.filter fun p => p c = x) (t:=U.erase x)
        (fun p => p d) (by
          intro p hp
          obtain ⟨m,l⟩ := mem_filter.mp hp
          exact mem_erase.mpr ⟨fun y => cd (p.injective (l.trans y.symm)),maps p m d dt⟩)
        (by
          intro p hp q hq eq
          obtain ⟨m,l⟩ := mem_filter.mp hp
          obtain ⟨j',k⟩ := mem_filter.mp hq
          exact unique p m q j' (l.trans k.symm) eq)
      rw [card_erase_of_mem s,uc] at u
      exact u)
    have cc := card_le_card img
    omega
  · simp [not_nonempty_iff_eq_empty.mp ht]

theorem assignments {P : Finset Perm} {i j : Color} (n : i ≠ j) :
    P.card ≤ 6 * (P.image (fun p => (p.symm i,p.symm j))).card := by
  apply card_le_mul_card_image
  intro w h
  obtain ⟨r,_,rfl⟩ := mem_image.mp h
  apply twoImages (i:=i) (j:=j) (r.symm.injective.ne n)
  intro p hp
  have z := Prod.mk.inj (mem_filter.mp hp).2
  exact ⟨by rw [← z.1];exact p.apply_symm_apply _,
    by rw [← z.2];exact p.apply_symm_apply _⟩

theorem thirteen {a b : Color} (diff : a ≠ b) {S : Finset (Color × Color)}
    (ok : ∀ t ∈ S, t.1 ≠ a ∧ t.2 ≠ b ∧ t.1 ≠ t.2) : S.card ≤ 13 := by
  let H := (univ \ ({a,b} : Finset Color)).image fun c => (c,c)
  have size : H.card = 3 := by
    unfold H
    rw [card_image_of_injective _ (fun x y e => (Prod.mk.inj e).1),
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair diff]
  have dis : Disjoint S H := by
    apply disjoint_left.mpr
    intro z i j
    obtain ⟨c,_,rfl⟩ := mem_image.mp j
    exact (ok _ i).2.2 rfl
  have sub : S ∪ H ⊆ (univ.erase a) ×ˢ (univ.erase b) := by
    intro t ht
    rcases mem_union.mp ht with l|l
    · exact mem_product.mpr ⟨mem_erase.mpr ⟨(ok t l).1,mem_univ _⟩,
        mem_erase.mpr ⟨(ok t l).2.1,mem_univ _⟩⟩
    obtain ⟨c,j,rfl⟩ := mem_image.mp l
    simp only [mem_sdiff,mem_insert,mem_singleton,mem_univ,true_and,not_or] at j
    exact mem_product.mpr ⟨mem_erase.mpr ⟨j.1,mem_univ _⟩,mem_erase.mpr ⟨j.2,mem_univ _⟩⟩
  have t := card_le_card sub
  rw [card_union_of_disjoint dis,size,card_product,card_erase_of_mem (mem_univ _),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
  omega

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {J R : Finset V} {u v y z : V} {f g : V → Color} {P : Finset Perm}

theorem capacity (ur : u ∈ R) (vr : v ∈ R)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (reuse : ∀ p ∈ P, Uses G J R u v f g p y z) : P.card ≤ 78 := by
  by_cases m : P.Nonempty
  · obtain ⟨r,t⟩ := m
    have h := support G ur vr hf hg (reuse r t)
    have a := assignments (P:=P) h.1
    have b := thirteen (S:=P.image fun p => (p.symm (f y),p.symm (f z))) h.2.1 (by
      intro x hx
      obtain ⟨p,l,rfl⟩ := mem_image.mp hx
      have j := (support G ur vr hf hg (reuse p l)).2.2.2
      exact ⟨j.1,j.2,p.symm.injective.ne h.1⟩)
    omega
  · simp [not_nonempty_iff_eq_empty.mp m]
#print axioms twoImages
#print axioms assignments
#print axioms thirteen
#print axioms capacity
end E628.ExitCapacity
