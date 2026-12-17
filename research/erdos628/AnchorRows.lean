import OptimalFaces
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

noncomputable def away (W Q : Finset V) (h : V) (g : V → ℕ) :=
  (common G W Q).filter fun v => g v ≠ g h

noncomputable def bonus (W Q : Finset V) (h : V) (g : V → ℕ) :=
  (away G W Q h g).card - 4

noncomputable def credits (W : Finset V) (h : V) (L : Finset (Finset V))
    (P : Finset V → V → ℕ) := ∑ Q ∈ L, bonus G W Q h (P Q)

noncomputable def markedRows (W : Finset V) (h : V) (L : Finset (Finset V))
    (P : Finset V → V → ℕ) := by
  classical
  exact L.filter fun Q => RepeatedAway G W Q h (P Q)

theorem wingSub (w : Witness G W Q B g) (i : h ∈ B) :
    B.erase h ⊆ away G W Q h g := by
  intro v l
  obtain ⟨ne,k⟩ := mem_erase.mp l
  exact mem_filter.mpr ⟨w.inside k,fun e => ne (Plateau.injective G w k i e)⟩

theorem outsideCount (w : Witness G W Q B g) (i : h ∈ B) :
    (away G W Q h g \ B).card = bonus G W Q h g ∧
    (away G W Q h g).card = 4 + bonus G W Q h g := by
  have m : away G W Q h g \ B = away G W Q h g \ B.erase h := by
    ext v
    simp only [mem_sdiff,mem_erase,away,mem_filter]
    grind
  have s := card_le_card (wingSub G w i)
  rw [m,card_sdiff_of_subset (wingSub G w i),card_erase_of_mem i,w.count]
  rw [card_erase_of_mem i,w.count] at s
  unfold bonus
  omega

theorem difference (w : Witness G W Q B g) (v : x ∈ common G W Q) :
    ∃ y ∈ B, g y = g x := by
  apply mem_image.mp
  rw [w.full]
  exact mem_image_of_mem _ ((commonMem G).mp v).1

theorem bonusPos (w : Witness G W Q B g) (i : h ∈ B) :
    0 < bonus G W Q h g ↔ RepeatedAway G W Q h g := by
  rw [← (outsideCount G w i).1,card_pos]
  constructor
  · rintro ⟨v,m⟩
    obtain ⟨l,n⟩ := mem_sdiff.mp m
    obtain ⟨j,a⟩ := mem_filter.mp l
    obtain ⟨r,k,e⟩ := difference G w j
    exact ⟨v,j,r,w.inside k,fun q => n (q.symm ▸ k),e.symm,a⟩
  rintro ⟨v,j,r,k,n,e,l⟩
  by_cases t : v ∈ B
  · exact ⟨r,mem_sdiff.mpr ⟨mem_filter.mpr ⟨k,by rwa [← e]⟩,
      fun z => n (Plateau.injective G w t z e)⟩⟩
  exact ⟨v,mem_sdiff.mpr ⟨mem_filter.mpr ⟨j,l⟩,t⟩⟩

theorem changeOne (w : Witness G W Q B g) (i : h ∈ B)
    (m : x ∈ away G W Q h g \ B) :
    ∃ C, Witness G W Q C g ∧ h ∈ C ∧ x ∈ C ∧ C ⊆ insert x B := by
  obtain ⟨j,n⟩ := mem_sdiff.mp m
  obtain ⟨c,l⟩ := mem_filter.mp j
  obtain ⟨y,k,e⟩ := difference G w c
  have hn : h ≠ y := fun a => l (e.symm.trans (congrArg g a.symm))
  refine ⟨insert x (B.erase y),⟨insert_subset c ((erase_subset _ _).trans w.inside),
    ?_,w.proper,w.size,?_⟩,mem_insert_of_mem (mem_erase.mpr ⟨hn,i⟩),mem_insert_self _ _,
    insert_subset_insert x (erase_subset y B)⟩
  · rw [card_insert_of_notMem (fun a => n (mem_erase.mp a).2),card_erase_of_mem k,w.count]
  rw [image_insert,← e,← image_insert,insert_erase k,w.full]

theorem exactWing (w : Witness G W Q B g) (i : h ∈ B)
    (m : ¬ RepeatedAway G W Q h g) : B.erase h = away G W Q h g := by
  apply eq_of_subset_of_card_le (wingSub G w i)
  rw [card_erase_of_mem i,w.count,(outsideCount G w i).2]
  have l := mt (bonusPos G w i).mp m
  omega

theorem pinned (d : Scene G W h b u f S L)
    (sys : System G W 5 3 P F) :
    ∃ H, System G W 5 3 P H ∧ (∀ Q ∈ L, h ∈ H Q) ∧
    ∀ T, Target G W 3 T → ∀ Q, Target G W 3 Q →
      (Q \ T).card ≤ (H T \ H Q).card := by
  classical
  have pick (Q) (q : Q ∈ L) : ∃ B, Witness G W Q B (P Q) ∧ h ∈ B :=
    replaceLabel G (localize G sys (d.sd Q q).1) (anchorMem G d q)
  let H := fun Q => if q : Q ∈ L then (pick Q q).choose else F Q
  have a (T) (t : Target G W 3 T) : Witness G W T (H T) (P T) := by
    by_cases j : T ∈ L
    · simpa only [H,dif_pos j] using (pick T j).choose_spec.1
    simpa only [H,dif_neg j] using localize G sys t
  have r : System G W 5 3 P H :=
    ⟨sys.proper,sys.size,fun T t => (a T t).inside,fun T t => (a T t).count,
      fun T t => (a T t).full⟩
  refine ⟨H,r,fun Q q => ?_,fun _ t _ q => (Sync.simultaneous G r t q).2⟩
  simpa only [H,dif_pos q] using (pick Q q).choose_spec.2
#print axioms wingSub
#print axioms outsideCount
#print axioms difference
#print axioms bonusPos
#print axioms changeOne
#print axioms exactWing
#print axioms pinned
end E628.Window75
