import LocalSlack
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
variable {p : ℤ}

noncomputable def flexible (W Q : Finset V) (h : V) (g : V → ℕ) := by
  classical
  exact (away G W Q h g).filter fun x => ∃ y ∈ common G W Q, x ≠ y ∧ g x = g y

theorem twoNames (v : RepeatedAway G W Q h g) : 2 ≤ (flexible G W Q h g).card := by
  obtain ⟨x,i,y,j,n,e,k⟩ := v
  exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨i,k⟩,y,j,n,e⟩,
    y,mem_filter.mpr ⟨mem_filter.mpr ⟨j,by rwa [← e]⟩,x,i,n.symm,e.symm⟩,n⟩

theorem canOmit (w : Witness G W Q B g) (i : h ∈ B) (v : x ∈ flexible G W Q h g) :
    ∃ C, Witness G W Q C g ∧ h ∈ C ∧ x ∉ C := by
  by_cases j : x ∈ B
  · obtain ⟨a,y,b,n,e⟩ := mem_filter.mp v
    have c := (mem_filter.mp a).2
    have yn : y ∉ B := fun k => n (Plateau.injective G w j k e)
    have hx : h ≠ x := fun p => c (congrArg g p.symm)
    refine ⟨insert y (B.erase x),⟨insert_subset b ((erase_subset _ _).trans w.inside),
      ?_,w.proper,w.size,?_⟩,mem_insert_of_mem (mem_erase.mpr ⟨hx,i⟩),by simp [n]⟩
    · rw [card_insert_of_notMem (fun a => yn (mem_erase.mp a).2),card_erase_of_mem j,w.count]
    rw [image_insert,← e,← image_insert,insert_erase j,w.full]
  exact ⟨B,w,i,j⟩

theorem payImage (d : Scene G W h b u f S L) (j : J ⊆ L)
    (sys : System G W 5 3 P F) (pos : 1 ≤ p) (m : I ⊆ J) (c : Finset V → V)
    (fe : ∀ Q ∈ I, c Q ∈ flexible G W Q h (P Q)) :
    p * (I.image c).card ≤ slack G W h b u f S L J p := by
  classical
  obtain ⟨H,s,a,_⟩ := pinned G d sys
  have opt (Q) (q : Q ∈ I) := canOmit G (localize G s (d.sd Q (j (m q))).1) (a Q (j (m q))) (fe Q q)
  let R := fun Q => if q : Q ∈ I then (opt Q q).choose else H Q
  have t (Q) (q : Q ∈ L) : Witness G W Q (R Q) (P Q) ∧ h ∈ R Q := by
    by_cases k : Q ∈ I
    · simpa only [R,dif_pos k] using And.intro (opt Q k).choose_spec.1 (opt Q k).choose_spec.2.1
    simpa only [R,dif_neg k] using And.intro (localize G s (d.sd Q q).1) (a _ q)
  have pk (Q) (q : Q ∈ L) : R Q ∈ pins G W Q h :=
    mem_filter.mpr ⟨fromWitness G d.cap (d.sd Q q).1 (t _ q).1,(t _ q).2⟩
  have sub : I.image c ⊆ gaps G W J (domain G W h b u f S L J) (omitCore R {h}) := by
    intro x u₀
    obtain ⟨Q,q,rfl⟩ := mem_image.mp u₀
    have v := (mem_filter.mp (fe Q q)).1
    have k := t Q (j (m q))
    apply omitted G d j pk (m q) (mem_filter.mp v).1 (awayDomain G d j (m q) k.1 k.2 v)
    simpa only [R,dif_pos q] using (opt Q q).choose_spec.2.2
  exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (card_le_card sub))
    (show 0 ≤ p by omega)).trans (payGaps G (asScreen G d j pk) pos)

theorem matching (d : Scene G W h b u f S L) (j : J ⊆ L)
    (sys : System G W 5 3 P F) (pos : 1 ≤ p) (m : I ⊆ J) (c : Finset V → V)
    (fe : ∀ Q ∈ I, c Q ∈ flexible G W Q h (P Q)) (inj : Set.InjOn c (↑I : Set (Finset V))) :
    p * (I.card : ℤ) ≤ slack G W h b u f S L J p := by
  simpa only [card_image_iff.mpr inj] using payImage G d j sys pos m c fe

theorem twoRows (d : Scene G W h b u f S L) (j : J ⊆ L)
    (sys : System G W 5 3 P F) (pos : 1 ≤ p)
    (k : 2 ≤ (markedRows G W h J P).card) :
    2*p ≤ slack G W h b u f S L J p := by
  classical
  obtain ⟨Q,r,T,t,n⟩ := one_lt_card.mp (show 1 < (markedRows G W h J P).card from k)
  obtain ⟨i,v⟩ := mem_filter.mp r
  obtain ⟨l,w⟩ := mem_filter.mp t
  obtain ⟨x,a,_,_,_⟩ := one_lt_card.mp (twoNames G v)
  obtain ⟨y,b,z,e,f'⟩ := one_lt_card.mp (twoNames G w)
  have ex : ∃ r ∈ flexible G W T h (P T), x ≠ r := by
    rcases eq_or_ne x y with h₁|h₁
    · exact ⟨z,e,h₁ ▸ f'⟩
    exact ⟨y,b,h₁⟩
  obtain ⟨y',b',m⟩ := ex
  let c := fun R => if R = Q then x else y'
  have sub : ({Q,T} : Finset (Finset V)) ⊆ J := insert_subset i (singleton_subset_iff.mpr l)
  have fe : ∀ R ∈ ({Q,T} : Finset (Finset V)), c R ∈ flexible G W R h (P R) := by
    simp [c,n.symm,a,b']
  have z' := payImage G d j sys pos sub c fe
  have eq : ({Q,T} : Finset (Finset V)).image c = {x,y'} := by simp [c,n.symm]
  rw [eq,card_pair m] at z'
  omega
#print axioms twoNames
#print axioms canOmit
#print axioms payImage
#print axioms matching
#print axioms twoRows
end E628.Window75
