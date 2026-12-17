import Tariff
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

theorem hallSlack (d : Scene G W h b u f S L) (j : J ⊆ L)
    (sys : System G W 5 3 P F) (pos : 1 ≤ p) (m : I ⊆ J)
    (hall : ∀ D : Finset (↥I), D.card ≤
      (D.biUnion fun Q => flexible G W Q.val h (P Q.val)).card) :
    p * (I.card : ℤ) ≤ slack G W h b u f S L J p := by
  obtain ⟨c,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun Q : ↥I => flexible G W Q.val h (P Q.val))).mp hall
  let v := fun Q => if i : Q ∈ I then c ⟨Q,i⟩ else h
  apply matching G d j sys pos m v
  · intro Q q
    simpa only [v,dif_pos q] using mem ⟨Q,q⟩
  intro Q q T t e
  have k : c ⟨Q,q⟩ = c ⟨T,t⟩ := by
    simpa only [v, dif_pos (show Q ∈ I from q), dif_pos (show T ∈ I from t)] using e
  exact congrArg Subtype.val (inj k)

theorem bestPaint (rank : rk G W = 8) (d : Scene G W h b u f S L)
    (sys : System G W 5 3 P F) :
    ∃ R H, System G W 5 3 R H ∧ (∀ Q ∈ L, h ∈ H Q) ∧
      (∀ Q ∈ L, ∀ g, Plateau.Paint G W Q g → bonus G W Q h g ≤ bonus G W Q h (R Q)) ∧
      ∀ T, Target G W 3 T → ∀ Q, Target G W 3 Q →
        (Q \ T).card ≤ (H T \ H Q).card := by
  classical
  have opt (Q) (q : Q ∈ L) : ∃ g, Plateau.Paint G W Q g ∧
      ∀ v, Plateau.Paint G W Q v → bonus G W Q h v ≤ bonus G W Q h g := by
    let D := W.powerset.filter fun A => ∃ v, Plateau.Paint G W Q v ∧ away G W Q h v = A
    have mem (g) (v : Plateau.Paint G W Q g) : away G W Q h g ∈ D := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,g,v,rfl⟩
      intro x i
      exact (mem_sdiff.mp ((commonMem G).mp (mem_filter.mp i).1).1).1
    have k := (d.sd Q q).1
    obtain ⟨A,a,l⟩ := exists_max_image D Finset.card
      ⟨_,mem (P Q) ⟨sys.proper _ k,(sys.size _ k).le⟩⟩
    obtain ⟨g,v,e⟩ := (mem_filter.mp a).2
    exact ⟨g,v,fun r p => Nat.sub_le_sub_right ((l _ (mem r p)).trans_eq
      (congrArg Finset.card e.symm)) _⟩
  let R := fun Q => if q : Q ∈ L then (opt Q q).choose else P Q
  have valid (T) (t : Target G W 3 T) : ∃ B, Witness G W T B (R T) := by
    by_cases i : T ∈ L
    · have c := (opt T i).choose_spec.1
      obtain ⟨B,w,_,_⟩ := repin G rank d.cap t (anchorMem G d i) c.1 c.2
      exact ⟨B,by simpa only [R,dif_pos i] using w⟩
    exact ⟨F T,by simpa only [R,dif_neg i] using localize G sys t⟩
  choose! H z using valid
  have r : System G W 5 3 R H :=
    ⟨fun _ t => (z _ t).proper,fun _ t => (z _ t).size,fun _ t => (z _ t).inside,
     fun _ t => (z _ t).count,fun _ t => (z _ t).full⟩
  obtain ⟨B,s,k,f'⟩ := pinned G d r
  refine ⟨R,B,s,k,?_,f'⟩
  intro Q q g a
  simpa only [R,dif_pos q] using (opt Q q).choose_spec.2 g a

theorem noCredit (rank : rk G W = 8) (d : Scene G W h b u f S L) (q : Q ∈ L)
    (no : ∀ g, Plateau.Paint G W Q g → bonus G W Q h g = 0) :
    (2 ≤ (pins G W Q h).card ↔
      ∃ g v, Plateau.Paint G W Q g ∧ Plateau.Paint G W Q v ∧
        away G W Q h g ≠ away G W Q h v) := by
  have eq (g B) (w : Witness G W Q B g) (i : h ∈ B) : B.erase h = away G W Q h g := by
    apply exactWing G w i
    rw [← bonusPos G w i,no g ⟨w.proper,w.size.le⟩]
    simp
  constructor
  · intro k
    obtain ⟨B,i,C,j,n⟩ := one_lt_card.mp k
    obtain ⟨g,w⟩ := witnessOf G (mem_filter.mp i).1
    obtain ⟨v,z⟩ := witnessOf G (mem_filter.mp j).1
    refine ⟨g,v,⟨w.proper,w.size.le⟩,⟨z.proper,z.size.le⟩,?_⟩
    rw [← eq _ _ w (mem_filter.mp i).2,← eq _ _ z (mem_filter.mp j).2]
    intro a
    have c := congrArg (insert h) a
    rw [insert_erase (mem_filter.mp i).2,insert_erase (mem_filter.mp j).2] at c
    exact n c
  rintro ⟨g,v,m,l,n⟩
  obtain ⟨B,w,i,k⟩ := repin G rank d.cap (d.sd Q q).1 (anchorMem G d q) m.1 m.2
  obtain ⟨C,z,j,a⟩ := repin G rank d.cap (d.sd Q q).1 (anchorMem G d q) l.1 l.2
  rw [← eq _ _ w i,← eq _ _ z j] at n
  exact one_lt_card.mpr ⟨B,mem_filter.mpr ⟨k,i⟩,C,mem_filter.mpr ⟨a,j⟩,
    fun e => n (congrArg (fun B : Finset V => B.erase h) e)⟩
#print axioms hallSlack
#print axioms bestPaint
#print axioms noCredit
end E628.Window75
