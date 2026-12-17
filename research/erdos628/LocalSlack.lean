import CreditCost
namespace E628.Window75
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Sieve E628.Saturate
open E628.Global E628.Shared E628.Spread E628.Coherent E628.Plateau E628.Mixed E628.Fibre
open E628.AllTurns
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W Q T B C A X U : Finset V} {h b u x y z : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {f : V → Fin 5} {S : Finset (Fin 5)} {J L I : Finset (Finset V)} {g : V → ℕ}
variable [Fintype V]

open Derived
variable {p : ℤ}

noncomputable def slack (W : Finset V) (h b u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (L J : Finset (Finset V)) (p : ℤ) :=
  top J (domain G W h b u f S L J) 4 p - need J

noncomputable def gaps (W : Finset V) (J : Finset (Finset V)) (U : Finset V)
    (F : Finset V → Finset V) := J.biUnion fun Q => (U ∩ common G W Q) \ F Q

theorem payGaps (s : Screen G W J U F 4) (pos : 1 ≤ p) :
    p * (gaps G W J U F).card ≤ top J U 4 p - need J := by
  let Y := common G W
  let H := U.filter fun x => loadAt J F x < loadAt J Y x
  have sub : gaps G W J U F ⊆ H := by
    intro x a
    obtain ⟨Q,q,w⟩ := mem_biUnion.mp a
    obtain ⟨i,n⟩ := mem_sdiff.mp w
    have strict : (J.filter fun T => x ∈ F T) ⊂ (J.filter fun T => x ∈ Y T) := by
      refine ⟨fun T l => mem_filter.mpr ⟨(mem_filter.mp l).1,
        s.inP _ (mem_filter.mp l).1 (mem_filter.mp l).2⟩,?_⟩
      intro l
      exact n (mem_filter.mp (l (mem_filter.mpr ⟨q,(mem_inter.mp i).2⟩))).2
    exact mem_filter.mpr ⟨(mem_inter.mp i).1,Int.ofNat_lt.mpr (card_lt_card strict)⟩
  have a := smallSlack G s p (Y₀:=Y) s.inP
  have b := below G s (Y₀:=Y) (fun _ _ => Subset.refl _)
  have c : p * (gaps G W J U F).card ≤ p * H.card :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (card_le_card sub)) (by omega)
  change p * (H.card : ℤ) + _ ≤ _ at a
  omega

theorem omitted (_d : Scene G W h b u f S L) (_j : J ⊆ L)
    (_pk : ∀ T ∈ L, F T ∈ pins G W T h) (q : Q ∈ J)
    (v : x ∈ common G W Q) (m : x ∈ domain G W h b u f S L J) (n : x ∉ F Q) :
    x ∈ gaps G W J (domain G W h b u f S L J) (omitCore F {h}) :=
  mem_biUnion.mpr ⟨Q,q,mem_sdiff.mpr ⟨mem_inter.mpr ⟨m,v⟩,fun z => n (mem_sdiff.mp z).1⟩⟩

theorem awayDomain (d : Scene G W h b u f S L) (j : J ⊆ L)
    (q : Q ∈ J) (w : Witness G W Q B g) (i : h ∈ B) :
    away G W Q h g ⊆ domain G W h b u f S L J := by
  intro x m
  have ne : x ≠ h := fun e => (mem_filter.mp m).2 (congrArg g e)
  have a : ∃ C, Witness G W Q C g ∧ h ∈ C ∧ x ∈ C := by
    by_cases v : x ∈ B
    · exact ⟨B,w,i,v⟩
    obtain ⟨C,c,k,l,_⟩ := changeOne G w i (mem_sdiff.mpr ⟨m,v⟩)
    exact ⟨C,c,k,l⟩
  obtain ⟨C,c,k,l⟩ := a
  exact domainSub G d j q (mem_filter.mpr ⟨fromWitness G d.cap (d.sd _ (j q)).1 c,k⟩)
    (mem_sdiff.mpr ⟨l,fun a => ne (mem_singleton.mp a)⟩)

noncomputable def missing (W : Finset V) (h : V) (J : Finset (Finset V))
    (P : Finset V → V → ℕ) (F : Finset V → Finset V) :=
  J.biUnion fun Q => away G W Q h (P Q) \ F Q

theorem jointOmissions (d : Scene G W h b u f S L) (j : J ⊆ L)
    (sys : System G W 5 3 P F) (a : ∀ T ∈ L, h ∈ F T) (pos : 1 ≤ p) :
    p * (missing G W h J P F).card ≤ slack G W h b u f S L J p := by
  have pk (T) (t : T ∈ L) : F T ∈ pins G W T h :=
    mem_filter.mpr ⟨truePass G sys d.cap (d.sd T t).1,a T t⟩
  have sub : missing G W h J P F ⊆ gaps G W J (domain G W h b u f S L J) (omitCore F {h}) := by
    intro x r
    obtain ⟨Q,q,y⟩ := mem_biUnion.mp r
    obtain ⟨v,n⟩ := mem_sdiff.mp y
    have m := awayDomain G d j q (localize G sys (d.sd Q (j q)).1) (a _ (j q)) v
    exact omitted G d j pk q (mem_filter.mp v).1 m n
  exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (card_le_card sub))
    (show 0 ≤ p by omega)).trans (payGaps G (asScreen G d j pk) pos)

theorem rowBound (d : Scene G W h b u f S L) (j : J ⊆ L)
    (sys : System G W 5 3 P F) (pos : 1 ≤ p) (q : Q ∈ J) :
    p * (bonus G W Q h (P Q) : ℤ) ≤ slack G W h b u f S L J p := by
  obtain ⟨H,s,i,_⟩ := pinned G d sys
  have b := jointOmissions G d j s i pos
  rw [← (outsideCount G (localize G s (d.sd Q (j q)).1) (i _ (j q))).1]
  exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (card_le_card
    (show away G W Q h (P Q) \ H Q ⊆ missing G W h J P H from
      fun _ m => mem_biUnion.mpr ⟨Q,q,m⟩))) (show 0 ≤ p by omega)).trans b
#print axioms payGaps
#print axioms omitted
#print axioms awayDomain
#print axioms jointOmissions
#print axioms rowBound
end E628.Window75
