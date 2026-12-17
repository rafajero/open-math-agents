import DoubleCharge
namespace E628.Faces76
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Sieve E628.Saturate
open E628.Global E628.Shared E628.Spread E628.Coherent E628.Plateau E628.Mixed E628.Fibre
open E628.AllTurns
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W Q T B C A X U : Finset V} {h b u x y z : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {f : V → Fin 5} {S : Finset (Fin 5)} {J L I : Finset (Finset V)} {g : V → ℕ}
open E628.Window75 Derived
variable [Fintype V] {p : ℤ}
omit [Fintype V] in
theorem seats (O : Finset V → Finset V) (h : V)
    (hall : ∀ D ⊆ I, D.card ≤ 2*(D.biUnion O).card) :
    ∃ v : Finset V → V, (∀ Q ∈ I, v Q ∈ O Q) ∧
      ∀ x, (I.filter fun Q => v Q = x).card ≤ 2 := by
  let seats' := fun Q : ↥I => O Q.val ×ˢ (univ : Finset (Fin 2))
  have a (D : Finset (↥I)) : D.card ≤ (D.biUnion seats').card := by
    have k := hall (D.image Subtype.val) (by
      intro x l
      obtain ⟨y,_,rfl⟩ := mem_image.mp l
      exact y.property)
    rw [card_image_of_injective _ Subtype.val_injective] at k
    have e : D.biUnion seats' =
        ((D.image Subtype.val).biUnion O) ×ˢ (univ : Finset (Fin 2)) := by
      ext ⟨x,i⟩
      simp [seats',mem_biUnion]
    rw [e,card_product,card_univ,Fintype.card_fin,mul_comm]
    exact k
  obtain ⟨c,inj,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' seats').mp a
  let v := fun Q => if q : Q ∈ I then c ⟨Q,q⟩ else (h,0)
  refine ⟨fun Q => (v Q).1,?_,?_⟩
  · intro Q q
    simpa only [v,dif_pos q] using (mem_product.mp (m ⟨Q,q⟩)).1
  intro x
  let S := I.filter fun Q => (v Q).1 = x
  have z : Set.InjOn (fun Q => (v Q).2) (↑S : Set (Finset V)) := by
    intro Q q T t e
    obtain ⟨i,l⟩ := mem_filter.mp q
    obtain ⟨j,r⟩ := mem_filter.mp t
    have f := Prod.ext (l.trans r.symm) e
    simp only [v,dif_pos i,dif_pos j] at f
    exact congrArg Subtype.val (inj f)
  have u := card_le_univ (S.image fun Q => (v Q).2)
  rw [card_image_iff.mpr z,Fintype.card_fin] at u
  exact u

variable (d : Scene G W h b u f S L) (j : J ⊆ L) (ok : Ready G W h L)
include d j ok
theorem hallTwo (m : I ⊆ J)
    (hall : ∀ D ⊆ I, D.card ≤ 2*(D.biUnion (holes G W (domain G W h b u f S L J) h)).card) :
    p*(I.card : ℤ) ≤ slack G W h b u f S L J p := by
  obtain ⟨v,l,r⟩ := seats _ h hall
  exact paySeats G d j ok m v l r

theorem fourRows (m : I ⊆ multiple G W h J) (n : I.card ≤ 4) :
    p*(I.card : ℤ) ≤ slack G W h b u f S L J p := by
  apply hallTwo G d j ok (m.trans (filter_subset _ _))
  intro D dt
  rcases D.eq_empty_or_nonempty with rfl|⟨Q,q⟩
  · simp
  have l := (twoHoles G d j (m (dt q))).trans (card_le_card
    (subset_biUnion_of_mem (holes G W (domain G W h b u f S L J) h) q))
  have u := card_le_card dt
  omega

theorem twoMultiple (k : 2 ≤ (multiple G W h J).card) :
    2*p ≤ slack G W h b u f S L J p := by
  obtain ⟨I,m,n⟩ := exists_subset_card_eq k
  have a := fourRows G d j ok (p:=p) m (by omega)
  rw [n] at a
  simpa [mul_comm] using a

theorem minimalPaid (m : I ⊆ multiple G W h J)
    (small : ∀ D, D ⊂ I → D.card ≤ (D.biUnion (holes G W (domain G W h b u f S L J) h)).card) :
    p*(I.card : ℤ) ≤ slack G W h b u f S L J p := by
  apply hallTwo G d j ok (m.trans (filter_subset _ _))
  intro D dt
  let O := holes G W (domain G W h b u f S L J) h
  rcases D.eq_empty_or_nonempty with rfl|⟨Q,q⟩
  · simp
  have k : D.erase Q ⊂ I := ⟨(erase_subset _ _).trans dt,
    fun b => notMem_erase Q D (b (dt q))⟩
  have u := (small _ k).trans (card_le_card (show (D.erase Q).biUnion O ⊆ D.biUnion O by
    intro x t
    obtain ⟨T,l,w⟩ := mem_biUnion.mp t
    exact mem_biUnion.mpr ⟨T,(mem_erase.mp l).2,w⟩))
  rw [card_erase_of_mem q] at u
  have v := (twoHoles G d j (m (dt q))).trans (card_le_card
    (subset_biUnion_of_mem O q))
  change D.card ≤ 2*(D.biUnion O).card
  omega
#print axioms seats
#print axioms hallTwo
#print axioms fourRows
#print axioms twoMultiple
#print axioms minimalPaid
end E628.Faces76
