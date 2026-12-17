import FiveBarrier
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
noncomputable def pool (W : Finset V) (F : Finset V → Finset V) :=
  (fours G W).sigma fun D => units G W D (marked F D)

noncomputable def retain (W : Finset V) (h b : V) (I : Finset (Finset V))
    (F : Finset V → Finset V) :=
  (pool G W F).filter fun r => r.2 = (h,b) ∧ r.1.erase h ∈ I

omit [Fintype V] in
theorem survive (W : Finset V) (h b : V) (I : Finset (Finset V))
    (F : Finset V → Finset V) : (retain G W h b I F).card ≤ I.card := by
  classical
  let f : Finset V → Σ _ : Finset V, V × V := fun Q => ⟨insert h Q,(h,b)⟩
  refine le_trans (card_le_card (t:=I.image f) ?_) card_image_le
  rintro ⟨D,a,c⟩ r
  obtain ⟨i,e,s⟩ := mem_filter.mp r
  change (a,c) = (h,b) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have l : a ∈ D := (mem_product.mp (mem_filter.mp (mem_sigma.mp i).2).1).1
  exact mem_image.mpr ⟨D.erase a,s,by simp [f,insert_erase l]⟩

theorem localizeReturns (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (d : Scene G W h b u f S L) (sys : System G W 5 3 P F) :
    ∃ H, System G W 5 3 P H ∧
      18*(spares G W P H).card ≤ (markedRows G W h L P).card +
        (pool G W H \ retain G W h b (markedRows G W h L P) H).card := by
  obtain ⟨H,s,t⟩ := optimum G rank ns d.cap sys
  refine ⟨H,s,t.trans ?_⟩
  rw [← card_sigma]
  have z := card_sdiff_add_card_eq_card (show retain G W h b (markedRows G W h L P) H ⊆
      pool G W H from filter_subset _ _)
  have y := survive G W h b (markedRows G W h L P) H
  change (pool G W H).card ≤ _
  omega

theorem fixed {K : Finset V} (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) (base : Base G W K) :
    ∃ J, Best G W J ∧ ∃ v ∈ common G W J,
      (∃ g : V → Fin 5, TihanySeparator.Proper G ((W \ J).erase v) g) ∧
      ∀ g : V → Fin 5, TihanySeparator.Proper G ((W \ J).erase v) g →
      504 ≤ subtotal G W J v g ∧ subtotal G W J v g ≤ score G W J v g ∧
      ∃ S : Finset (Fin 5), ∃ a b : V, J = {a,b} ∧ ∃ L : Finset (Finset V),
      25 ≤ L.card ∧ Scene G W a b v g S L ∧
      ∃ R H, System G W 5 3 R H ∧ (∀ Q ∈ L, a ∈ H Q) ∧
      (∀ Q ∈ L, ∀ c, Plateau.Paint G W Q c → bonus G W Q a c ≤ bonus G W Q a (R Q)) ∧
      (∀ T, Target G W 3 T → ∀ Q, Target G W 3 Q →
        (Q \ T).card ≤ (H T \ H Q).card) ∧
      (markedRows G W a L R).card ≤ credits G W a L R ∧
      markedRows G W a L R ⊆ multiple G W a L ∧
      credits G W a L R ≤ fullCredits G W a L R ∧
      fullCredits G W a L R < required G W a b v g S L := by
  obtain ⟨J,j,v,i,m,t⟩ := scene25 G rank ns cap base
  refine ⟨J,j,v,i,m,?_⟩
  intro g l
  obtain ⟨r,s,D,a,c,e,B,w,d⟩ := t g l
  obtain ⟨P,F,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨R,H,z,q,k,o⟩ := bestPaint G rank d sys
  have x := counts G d z
  exact ⟨r,s,D,a,c,e,B,w,d,R,H,z,q,k,o,x.1,x.2,precise G d z⟩
#print axioms survive
#print axioms localizeReturns
#print axioms fixed
end E628.Window75
