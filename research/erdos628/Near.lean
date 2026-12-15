import OMAReductions.R_Erdos628_erdos_628_R2_H2_R1

/- @rafajero, Erdős 628, P1. This consequence of the mixed-level argument
   is independent of Gallai and does not assume a critical ambient graph.
   It weakens disjointness, and is not a proof of the target. -/
namespace E628
open Finset OMA.R_Erdos628_erdos_628_R2_H2_R1 OMA.R_Erdos628_erdos_628_R2

/-- Two critical induced sets with the requested ranks fit in the available
cardinality, with at most one common vertex. Any missing edge suffices. -/
theorem almostDisjoint (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V) :
    let r := fun S : Finset V => (G.induce (S : Set V)).chromaticNumber.toNat
    (∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬ G.Adj x y) →
    ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b = r W + 1 →
    ∃ C ⊆ W, ∃ D ⊆ W, r C = a ∧ r D = b ∧
      (∀ x ∈ C, r (C.erase x) < a) ∧ (∀ y ∈ D, r (D.erase y) < b) ∧
      C.card + D.card ≤ W.card ∧ (C ∩ D).card ≤ 1 := by
  classical
  intro r hnon a b ha hb bal
  have minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧
      (S.image c).card = n} (r S) := color_minimum G
  have small := rankSmall G r minimum
  obtain ⟨_,un,_⟩ := join_facts G r minimum
  suffices h : ∃ S ⊆ W, ∃ T ⊆ W, a ≤ r S ∧ b ≤ r T ∧
      S.card + T.card ≤ W.card ∧ (S ∩ T).card ≤ 1 by
    obtain ⟨S,sw,T,tw,s,t,sizes,inter⟩ := h
    obtain ⟨C,cs,cr,cc⟩ := rankCore small un s
    obtain ⟨D,dt,dr,dc⟩ := rankCore small un t
    refine ⟨C,cs.trans sw,D,dt.trans tw,cr,dr,cc,dc,
      (Nat.add_le_add (card_le_card cs) (card_le_card dt)).trans sizes,?_⟩
    exact (card_le_card (show C ∩ D ⊆ S ∩ T from fun _ h =>
      mem_inter.mpr ⟨cs (mem_inter.mp h).1, dt (mem_inter.mp h).2⟩)).trans inter
  by_cases hs : ∃ S ⊆ W, a ≤ r S ∧ b ≤ r (W \ S)
  · obtain ⟨S,sw,s,t⟩ := hs
    have q := card_sdiff_add_card_eq_card sw
    refine ⟨S,sw,W \ S,sdiff_subset,s,t,by omega,?_⟩
    have e : S ∩ (W \ S) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x h
      exact (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_inter.mp h).1
    simp [e]
  have ns : ∀ S ⊆ W, a ≤ r S → r (W \ S) < b :=
    fun S h e => lt_of_not_ge fun g => hs ⟨S,h,e,g⟩
  obtain ⟨x,hx,y,hy,ne,nxy⟩ := hnon
  have zero := small ∅
  rw [card_empty] at zero
  let F := W.powerset.filter fun S => r S < a
  obtain ⟨P,hP,mp⟩ := exists_max_image F Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by omega⟩⟩
  obtain ⟨sp,lp⟩ := mem_filter.mp hP
  have pw := mem_powerset.mp sp
  have lt : P.card < W.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨pw,fun eq => by rw [eq] at lp; omega⟩)
  have mx : ∀ T ⊆ W, r T < a → T.card ≤ P.card :=
    fun T h l => mp T (mem_filter.mpr ⟨mem_powerset.mpr h,l⟩)
  have bad := mixedLevel G r minimum bal ha hb ns x y hx hy ne nxy P.card lt mx
  obtain ⟨X,xw,cs,lo,z,hz,v,hv,_,raised⟩ := levelExchange (fun _ _ : V => True)
    (fun _ _ h => h) (fun _ _ d c => ⟨c.choose,c.choose_spec,d.choose,d.choose_spec,trivial⟩)
    (fun S => r S < a) P.card ⟨P,pw,rfl,lp⟩ bad
  have low := un X (W \ X)
  rw [union_sdiff_of_subset xw] at low
  obtain ⟨vw,vx⟩ := mem_sdiff.mp hv
  have sw := insert_subset vw ((erase_subset z X).trans xw)
  refine ⟨_,sw,W \ X,sdiff_subset,le_of_not_gt raised,by omega,?_,?_⟩
  · have h := card_sdiff_add_card_eq_card xw
    have xp := card_pos.mpr (show X.Nonempty from ⟨z,hz⟩)
    rw [card_insert_of_notMem (fun e => vx (mem_erase.mp e).2),card_erase_of_mem hz]
    omega
  · have sub : insert v (X.erase z) ∩ (W \ X) ⊆ {v} := by
      intro u hu
      obtain ⟨l,r'⟩ := mem_inter.mp hu
      exact mem_singleton.mpr ((mem_insert.mp l).resolve_right fun he =>
        (mem_sdiff.mp r').2 (mem_erase.mp he).2)
    simpa only [card_singleton] using card_le_card sub

#print axioms almostDisjoint
end E628
