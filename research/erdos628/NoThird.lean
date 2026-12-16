import CoreClass
/- Erdős 628 P43. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.NoThird
open Finset E628.Block E628.Partners E628.Second E628.CoreClass
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W L S H Q B : Finset V} {v x y z : V}

def Linear (L : Finset V) : Prop :=
  ∀ A ⊆ L, G.IsClique (A : Set V) → A.card = 4 →
  ∀ D ⊆ L, G.IsClique (D : Set V) → D.card = 4 → A ≠ D → (A ∩ D).card ≤ 1

theorem eleven (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (vw : v ∈ W) (eq : S = nb G W v) (n : S.card = 11) (he : H = W \ insert v S) :
    Linear G (layer G S H) := by
  have toW : layer G S H ⊆ (W \ {v}) \ S := by
    intro q h
    have a := ((Second.mem G).mp h).1
    rw [he] at a
    simp only [mem_sdiff,mem_singleton,mem_insert] at a ⊢
    tauto
  have touch : ∀ q ∈ layer G S H, ∃ s ∈ S, G.Adj q s := by
    intro q h
    obtain ⟨_,s,ss,e⟩ := (Second.mem G).mp h
    exact ⟨s,ss,e.symm⟩
  intro A al ca fa D dl cd fd ne
  exact CliqueFamily.linear G rank ns cap vw eq n (al.trans toW) ca fa
    (fun i h => touch _ (al h)) (dl.trans toW) cd fd (fun i h => touch _ (dl h)) ne

theorem one (lin : Linear G L) (ql : Q ⊆ L) (cl : G.IsClique (Q : Set V))
    (three : Q.card = 3) : (common G L Q).card ≤ 1 := by
  have add : ∀ u ∈ common G L Q, insert u Q ⊆ L ∧
      G.IsClique (↑(insert u Q) : Set V) ∧ (insert u Q).card = 4 := by
    intro u hu
    obtain ⟨ul,uq⟩ := mem_sdiff.mp ((commonMem G).mp hu).1
    have cs : G.IsClique (↑({u} : Finset V) : Set V) := fun _ h _ i e =>
      False.elim (e ((mem_singleton.mp h).trans (mem_singleton.mp i).symm))
    have a := enlargeClique G cl (singleton_subset_iff.mpr hu) cs
    rw [union_comm,singleton_union] at a
    exact ⟨insert_subset ul ql,a,by rw [card_insert_of_notMem uq,three]⟩
  apply card_le_one.mpr
  intro u hu t ht
  by_contra ne
  have dif : insert u Q ≠ insert t Q := by
    intro e
    have m := mem_insert_self u Q
    rw [e] at m
    exact (mem_sdiff.mp ((commonMem G).mp hu).1).2 ((mem_insert.mp m).resolve_left ne)
  obtain ⟨a,b,c⟩ := add _ hu
  obtain ⟨d,e,f⟩ := add _ ht
  have small := lin _ a b c _ d e f dif
  have big := card_le_card (show Q ⊆ insert u Q ∩ insert t Q from
    fun _ h => mem_inter.mpr ⟨mem_insert_of_mem h,mem_insert_of_mem h⟩)
  omega

theorem third (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (rh : rk G H = 7)
    (cl : G.IsClique (Q : Set V)) (two : Q.card = 2)
    (zq : z ∈ H \ Q)
    (low : rk G ((H \ Q) \ {z}) ≤ 4) :
    z ∈ common G (layer G S H) Q ∧ 4 ≤ (common G (layer G S H) (insert z Q)).card := by
  have cls : Class G (H \ Q) {z} 6 :=
    ⟨singleton_subset_iff.mpr zq,by simp [Stable],by omega⟩
  obtain ⟨u,h,hu⟩ := localClass G rank hs st he cl (by omega) cls
  have m : z ∈ common G (layer G S H) Q := (mem_singleton.mp h) ▸ hu
  have cs : G.IsClique (↑({z} : Finset V) : Set V) := fun _ a _ b e =>
    False.elim (e ((mem_singleton.mp a).trans (mem_singleton.mp b).symm))
  have c := enlargeClique G cl (singleton_subset_iff.mpr m) cs
  rw [union_comm,singleton_union] at c
  have e : (H \ Q) \ {z} = H \ insert z Q := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_singleton]
    tauto
  rw [e] at low
  have n := card_insert_of_notMem (mem_sdiff.mp zq).2
  have k := many G rank hs st he rh c (by omega)
  exact ⟨m,by omega⟩
#print axioms eleven
#print axioms one
#print axioms third

/-- Any loss as large as the number of removed vertices is entirely local. -/
theorem maximalLoss (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (rh : rk G H = 7)
    (qh : Q ⊆ H) (low : Q.card + rk G (H \ Q) ≤ 7) :
    G.IsClique (Q : Set V) ∧ Q ⊆ layer G S H ∧
      7 ≤ Q.card + (common G (layer G S H) Q).card := by
  have c := runion G Q (H \ Q)
  rw [union_sdiff_of_subset qh] at c
  have cl : G.IsClique (Q : Set V) := by
    by_contra no
    have low' : rk G Q < Q.card := TihanyCompression.strict_card G no
    omega
  refine ⟨cl,?_,many G rank hs st he rh cl low⟩
  intro u uq
  let D := Q.erase u
  have dc : G.IsClique (D : Set V) :=
    fun _ a _ b e => cl (mem_erase.mp a).2 (mem_erase.mp b).2 e
  have du : D.card + 1 = Q.card := card_erase_add_one uq
  have uc : Class G (H \ D) {u} (8 - D.card) := by
    refine ⟨singleton_subset_iff.mpr (mem_sdiff.mpr ⟨qh uq,notMem_erase _ _⟩),by simp [Stable],?_⟩
    have e : (H \ D) \ {u} = H \ Q := by
      ext w
      simp only [D,mem_sdiff,mem_singleton,mem_erase]
      grind
    rw [e]
    omega
  obtain ⟨z,hz,k⟩ := localClass G rank hs st he dc (by omega) uc
  rw [mem_singleton.mp hz] at k
  exact (mem_sdiff.mp ((commonMem G).mp k).1).1

theorem robust (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (rh : rk G H = 7) (lin : Linear G (layer G S H))
    (qh : Q ⊆ H) (three : Q.card = 3) : 5 ≤ rk G (H \ Q) := by
  by_contra! low
  obtain ⟨cl,ql,m⟩ := maximalLoss G rank hs st he rh qh (by omega)
  have up := one G lin ql cl three
  omega

theorem robustEleven (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Eight.Minimal W)
    (vw : v ∈ W) (hs : S = nb G W v) (n : S.card = 11) (he : H = W \ insert v S)
    (qh : Q ⊆ H) (three : Q.card = 3) : 5 ≤ rk G (H \ Q) := by
  have st := Degree.stableBelow G rank ns cap vw (by rw [← hs]; omega)
  rw [← hs] at st
  exact robust G rank hs st he (Second.outside G rank ns cap mn vw hs st he)
    (eleven G rank ns cap vw hs n he) qh three

#print axioms maximalLoss
#print axioms robust
#print axioms robustEleven
end E628.NoThird
