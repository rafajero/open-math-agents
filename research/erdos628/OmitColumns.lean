import FixedScene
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
noncomputable def holes (W U : Finset V) (h : V) (Q : Finset V) := by
  classical
  exact (U ∩ common G W Q).filter fun x => x ≠ h ∧ ∃ B ∈ pins G W Q h, x ∉ B

theorem moveHole (d : Scene G W h b u f S L) (j : J ⊆ L) (q : Q ∈ J)
    (a : A ∈ pins G W Q h) (r : B ∈ pins G W Q h) (v : x ∈ A \ B) :
    x ∈ holes G W (domain G W h b u f S L J) h Q := by
  classical
  obtain ⟨k,n⟩ := mem_sdiff.mp v
  have e : x ≠ h := fun z => n (z.symm ▸ (mem_filter.mp r).2)
  obtain ⟨g,w⟩ := witnessOf G (mem_filter.mp a).1
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨domainSub G d j q a
    (mem_sdiff.mpr ⟨k,fun l => e (mem_singleton.mp l)⟩),w.inside k⟩,e,B,r,n⟩

theorem twoHoles (d : Scene G W h b u f S L) (j : J ⊆ L)
    (q : Q ∈ multiple G W h J) :
    2 ≤ (holes G W (domain G W h b u f S L J) h Q).card := by
  obtain ⟨l,k⟩ := mem_filter.mp q
  obtain ⟨A,a,B,r,n⟩ := one_lt_card.mp k
  obtain ⟨_,w⟩ := witnessOf G (mem_filter.mp a).1
  obtain ⟨_,v⟩ := witnessOf G (mem_filter.mp r).1
  obtain ⟨x,m⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ B from
    fun i => n (eq_of_subset_of_card_le i (by rw [v.count,w.count])))
  obtain ⟨y,t⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ A from
    fun i => n (eq_of_subset_of_card_le i (by rw [v.count,w.count])).symm)
  exact one_lt_card.mpr ⟨x,moveHole G d j l a r m,y,moveHole G d j l r a t,
    fun e => (mem_sdiff.mp t).2 (e ▸ (mem_sdiff.mp m).1)⟩

theorem choosePins (ok : Ready G W h L) (sub : I ⊆ L)
    (v : Finset V → V) (l : ∀ Q ∈ I, v Q ∈ holes G W U h Q) :
    ∃ H : Finset V → Finset V, (∀ Q ∈ L, H Q ∈ pins G W Q h) ∧ ∀ Q ∈ I, v Q ∉ H Q := by
  classical
  have a (Q) (q : Q ∈ L) : ∃ B ∈ pins G W Q h, Q ∈ I → v Q ∉ B := by
    by_cases m : Q ∈ I
    · obtain ⟨B,k,n⟩ := (mem_filter.mp (l _ m)).2.2
      exact ⟨B,k,fun _ => n⟩
    obtain ⟨B,k⟩ := ok Q q
    exact ⟨B,k,fun t => (m t).elim⟩
  choose! H b c using a
  exact ⟨H,b,fun Q q => c Q (sub q) q⟩

theorem reassemble {g' : Finset V → Finset V} (sys : System G W 5 3 P F) (pk : ∀ Q ∈ L, g' Q ∈ pins G W Q h)
    :
    ∃ R H, System G W 5 3 R H ∧ (∀ Q ∈ L, H Q = g' Q) ∧
      (∀ Q, Q ∉ L → R Q = P Q ∧ H Q = F Q) ∧
      ∀ T, Target G W 3 T → ∀ Q, Target G W 3 Q → (Q \ T).card ≤ (H T \ H Q).card := by
  classical
  have a (Q) (q : Q ∈ L) := witnessOf G (mem_filter.mp (pk Q q)).1
  let H := fun Q => if Q ∈ L then g' Q else F Q
  let R := fun Q => if q : Q ∈ L then (a Q q).choose else P Q
  have w (Q) (q : Target G W 3 Q) : Witness G W Q (H Q) (R Q) := by
    by_cases m : Q ∈ L
    · simpa only [H,R,if_pos m,dif_pos m] using (a Q m).choose_spec
    simpa only [H,R,if_neg m,dif_neg m] using localize G sys q
  have r : System G W 5 3 R H :=
    ⟨fun _ q => (w _ q).proper,fun _ q => (w _ q).size,fun _ q => (w _ q).inside,
      fun _ q => (w _ q).count,fun _ q => (w _ q).full⟩
  exact ⟨R,H,r,fun _ q => if_pos q,fun _ q => ⟨dif_neg q,if_neg q⟩,
    fun _ t _ q => (Sync.simultaneous G r t q).2⟩
#print axioms moveHole
#print axioms twoHoles
#print axioms choosePins
#print axioms reassemble
end E628.Faces76
