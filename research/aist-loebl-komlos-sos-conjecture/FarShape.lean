import Moving

/-!
# LKS-15. Both colors of a counterexample have internal vertices

@rafajero with Codex. Use the diameter-five result of Piguet and Stein
as formalized in R1.H2 by @PhantasticUniverse, together with Bridge
(LKS-04) and Spine (LKS-05).
-/

open SimpleGraph Finset LKS_H2
namespace LKS.Far
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- In a failure of the median-degree conjecture there are at least five
nonleaves, with at least two in each part of any bipartition. -/
theorem shape (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2*(univ.filter fun v => k ≤ G.degree v).card)
    (fail : ¬ Nonempty (T.Copy G)) {A C R D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x)
    (rdef : R = A.filter fun x => 2 ≤ T.degree x)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i) :
    8 ≤ k ∧ 5 ≤ D.card ∧ 2 ≤ R.card ∧ 2 ≤ C.card ∧ R.card + C.card = D.card := by
  by_cases zero : k = 0
  · subst k
    exact (fail (lks_of_min_deg hn G (fun _ => Nat.zero_le _) T ht)).elim
  have hk : 1 ≤ k := by omega
  have big := (Bridge.necessary hn hk G med T ht fail).1
  obtain ⟨m,p,pos,_,path,mx⟩ := tree_longest_path hk T ht
  have long : 6 ≤ m := by
    by_contra! sm
    obtain ⟨a,b,e,t⟩ := tree_central_edge_of_diam_le_five ht pos (by omega) path mx
    exact fail (lks_diam5_of_central_edge hn hk G med T ht a b e t)
  obtain ⟨d,q,u,_,lo,hi,qp,inside,_,ud,_,uq,_,ua,_⟩ := Spine.strip ht defd long path
  have rd : R = D ∩ A := by ext; simp [rdef,defd,and_comm]
  have cd : C = D \ A := by ext; simp [cdef,defd,and_comm]
  rw [rd,cd]
  -- The four distinct vertices u, q 0, q 1, q 2 alternate colors.
  let i : Fin (d+1) := ⟨1,by omega⟩
  let j : Fin (d+1) := ⟨2,by omega⟩
  have a : T.Adj (q 0) (q i) := qp.2 0 (by omega)
  have b : T.Adj (q i) (q j) := qp.2 1 (by omega)
  have ne : q 0 ≠ q j := fun h => by
    have h' : (0 : ℕ) = 2 := congrArg Fin.val (qp.1 h)
    contradiction
  suffices h : 2 ≤ (D ∩ A).card ∧ 2 ≤ (D \ A).card from
    ⟨big,by omega,h.1,h.2,card_inter_add_card_sdiff D A⟩
  by_cases h : u ∈ A
  · have t := (part _ _ ua).mp h
    have s := (part _ _ a.symm).mpr t
    have z := (part _ _ b).mp s
    exact ⟨one_lt_card.mpr ⟨u,mem_inter.mpr ⟨ud,h⟩,q i,mem_inter.mpr ⟨inside _,s⟩,(uq i).symm⟩,
      one_lt_card.mpr ⟨q 0,mem_sdiff.mpr ⟨inside _,t⟩,q j,mem_sdiff.mpr ⟨inside _,z⟩,ne⟩⟩
  have t := (part _ _ ua.symm).mpr h
  have s := (part _ _ a).mp t
  have z := (part _ _ b.symm).mpr s
  exact ⟨one_lt_card.mpr ⟨q 0,mem_inter.mpr ⟨inside _,t⟩,q j,mem_inter.mpr ⟨inside _,z⟩,ne⟩,
    one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨ud,h⟩,q i,mem_sdiff.mpr ⟨inside _,s⟩,(uq i).symm⟩⟩

end LKS.Far
