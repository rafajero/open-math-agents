/-
Erdős 628. A five-nonneighbour bound for roots at clique number four.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 18 December 2026.
Partial result, with the application to two independent rows of a join.
Uses the public DegreeThirty89 and Separation87 files. No claim for all cuts.
-/
import DegreeThirty89

namespace E628.P90
open Finset Block Matched Partners P83 P84 P85 P86 P87 P89 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w p q r s : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}


/-- A triangular edge of the bipartite remainder forces five *other*
non-neighbours of each of its roots, without criticality or any cut. -/
theorem rimFive (big : rk G W = 8) (n : ¬ Split G W 6 3)
    (four : ∀ K ⊆ W, G.IsClique (K : Set V) → K.card ≤ 4)
    (low : rk G (W \ H) ≤ 2) (tw : t ∈ W)
    (pm : p ∈ W \ H) (qm : q ∈ W \ H)
    (tp : G.Adj t p) (tq : G.Adj t q) (pq : G.Adj p q) :
    5 ≤ ((H.erase t) \ nb G H t).card := by
  have pw := (mem_sdiff.mp pm).1
  have qw := (mem_sdiff.mp qm).1
  have sw := insert_subset tw (insert_subset pw (singleton_subset_iff.mpr qw))
  have many := (manyCommon big n sw tp tq pq).1
  obtain ⟨u,um⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) many)
  obtain ⟨v,vm,vu⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u} : Finset V).card < (common G W {t,p,q}).card by rw [card_singleton]; omega)
  have un := ((commonMem G).mp um).2
  have face : ∀ z ∈ common G W {t,p,q}, 5 ≤ (common G W {z,p,q}).card ∧
      ∀ w ∈ W \ {z,p,q}, ∃ a ∈ common G W {z,p,q}, ¬ G.Adj w a := by
    intro z m
    obtain ⟨i,j⟩ := (commonMem G).mp m
    exact manyCommon big n (insert_subset (mem_sdiff.mp i).1 (insert_subset pw
      (singleton_subset_iff.mpr qw))) (j p (by simp)) (j q (by simp)) pq
  have inside : ∀ z ∈ common G W {t,p,q}, ∀ a ∈ common G W {z,p,q},
      a ≠ t → a ∈ (H.erase t) \ nb G H t := by
    intro z m a i at'
    obtain ⟨am,an⟩ := (commonMem G).mp i
    have aw := (mem_sdiff.mp am).1
    have ah : a ∈ H := by
      by_contra o
      exact (show 3 > 2 by decide).not_ge ((show 3 ≤ rk G {a,p,q} by
        obtain ⟨cl,c⟩ := tri (an p (by simp)) (an q (by simp)) pq
        rw [clRank G cl,c]).trans
        ((rmono G (insert_subset (mem_sdiff.mpr ⟨aw,o⟩) (insert_subset pm
          (singleton_subset_iff.mpr qm)))).trans low))
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨at',ah⟩,fun h => ?_⟩
    have az := an z (by simp)
    have b : a ∈ common G W {t,p,q} := by
      have e := ((nbMem G).mp h).2.symm
      have ap := an p (by simp)
      have aq := an q (by simp)
      exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨aw,by simp [at',ap.ne,aq.ne]⟩,by simp [e,ap,aq]⟩
    have sub := insert_subset b (singleton_subset_iff.mpr m)
    obtain ⟨cl,c⟩ := tri tp tq pq
    have ac : G.IsClique (({a,z} : Finset V) : Set V) := by
      rw [coe_insert,coe_singleton];exact isClique_pair.mpr fun _ => az
    have dis : Disjoint ({t,p,q} : Finset V) {a,z} :=
      Finset.disjoint_right.mpr fun _ j => (mem_sdiff.mp ((commonMem G).mp (sub j)).1).2
    have h' := four _ (union_subset sw (insert_subset aw
      (singleton_subset_iff.mpr (mem_sdiff.mp ((commonMem G).mp m).1).1))) (enlargeClique G cl sub ac)
    rw [card_union_of_disjoint dis,c,card_pair az.ne] at h'
    omega
  have uv : u ≠ v := fun h => vu (by simp [h])
  have up := un p (by simp)
  have uq := un q (by simp)
  obtain ⟨w,wm,uw⟩ := (face v vm).2 u (mem_sdiff.mpr
    ⟨(mem_sdiff.mp ((commonMem G).mp um).1).1,by simp [uv,up.ne,uq.ne]⟩)
  have wt : w ≠ t := fun h => uw (h.symm ▸ un t (by simp))
  have miss : w ∉ (common G W {u,p,q}).erase t :=
    fun h => uw ((((commonMem G).mp (mem_erase.mp h).2).2 u (by simp)).symm)
  have sub : insert w ((common G W {u,p,q}).erase t) ⊆ H.erase t \ nb G H t :=
    insert_subset (inside v vm w wm wt) (fun a m => inside u um a (mem_erase.mp m).2 (mem_erase.mp m).1)
  have k := card_le_card sub
  rw [card_insert_of_notMem miss] at k
  have c : (common G W {u,p,q}).card - 1 ≤ ((common G W {u,p,q}).erase t).card := pred_card_le_card_erase
  have i := (face u um).1
  omega

/-- If the root misses at most four vertices inside, domination in a
nonempty incident link must have a witness inside as well. -/
theorem rimInside (big : rk G W = 8) (n : ¬ Split G W 6 3)
    (four : ∀ K ⊆ W, G.IsClique (K : Set V) → K.card ≤ 4)
    (low : rk G (W \ H) ≤ 2) (tw : t ∈ W) (xw : x ∈ W) (bw : b ∈ W)
    (tx : G.Adj t x) (bt : b ≠ t) (no : ¬ G.Adj b t)
    (few' : ((H.erase t) \ nb G H t).card ≤ 4)
    (i : v ∈ common G W {t,x}) : ∃ w ∈ H, w ∈ common G W {t,x} ∧ ¬ G.Adj b w := by
  have step := dominatesLink big n tw ((nbMem G).mpr ⟨xw,tx⟩) bw bt
    (show b ≠ x from fun h => no (h.symm ▸ tx.symm))
    (fun j => no (((commonMem G).mp j).2 t (by simp)))
  obtain ⟨p,pm,np,_⟩ := step v i
  by_cases ph : p ∈ H
  · exact ⟨p,ph,pm,np⟩
  obtain ⟨q,qm,nq,e⟩ := step p pm
  by_cases qh : q ∈ H
  · exact ⟨q,qh,qm,nq⟩
  obtain ⟨pw,pt⟩ := (commonMem G).mp pm
  obtain ⟨qw,qt⟩ := (commonMem G).mp qm
  have h := rimFive big n four low tw (mem_sdiff.mpr ⟨(mem_sdiff.mp pw).1,ph⟩)
    (mem_sdiff.mpr ⟨(mem_sdiff.mp qw).1,qh⟩) (pt _ (by simp)).symm (qt _ (by simp)).symm e
  omega

structure Double (G : SimpleGraph V) (H A B : Finset V) (x y : V) : Prop where
  eq : H = insert x (insert y (A ∪ B))
  join : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v
  xout : x ∉ A ∪ B
  yout : y ∉ A ∪ B
  diff : x ≠ y

namespace Double
variable (d : Double G H A B x y)
include d
section
omit [Fintype V]
theorem sub : A ⊆ H := fun _ m => by
  rw [d.eq];exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ m))

theorem hx : x ∈ H := by rw [d.eq];simp

theorem mem (h : v ∈ H) : v = x ∨ v = y ∨ v ∈ A ∨ v ∈ B := by
  rw [d.eq] at h
  simpa only [mem_insert,mem_union] using h
end

end Double

/-- Two independent rows with opposite traces are impossible even for
adjacent labels. The four-colouring of the base is not needed. -/
theorem Double.twoRows (d : Double G H {a,b} B x y) (big : rk G W = 8)
    (n : ¬ Split G W 6 3) (four : ∀ K ⊆ W, G.IsClique (K : Set V) → K.card ≤ 4)
    (hw : H ⊆ W) (c : Critical G H 6) (ax : G.Adj a x)
    (ay : ¬ G.Adj a y) (ab : ¬ G.Adj a b) (ba : b ≠ a) : False := by
  have low : rk G (W \ H) ≤ 2 := by
    by_contra! h
    exact n ⟨H,hw,c.1.ge,h⟩
  have few' : ((H.erase a) \ nb G H a).card ≤ 4 := by
    have sub : (H.erase a) \ nb G H a ⊆ ({b,y} : Finset V) := by
      intro t m
      obtain ⟨k,l⟩ := mem_sdiff.mp m
      obtain ⟨ta,th⟩ := mem_erase.mp k
      have miss : ¬ G.Adj a t := fun e => l ((nbMem G).mpr ⟨th,e⟩)
      rcases d.mem th with rfl|rfl|j|j
      · exact (miss ax).elim
      · simp
      · exact mem_insert.mpr (Or.inl (by simpa [ta] using j))
      exact (miss (d.join _ (by simp) _ j)).elim
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have m := fiveNeighbours c d.hx
  have k : ({a,b,y} : Finset V).card < (nb G H x).card := by
    have h := card_insert_le a ({b,y} : Finset V)
    have h' := card_insert_le b ({y} : Finset V)
    rw [card_singleton] at h'
    omega
  obtain ⟨v,vm,vn⟩ := exists_mem_notMem_of_card_lt_card k
  obtain ⟨vh,xv⟩ := (nbMem G).mp vm
  have vb : v ∈ B := by
    rcases d.mem vh with rfl|rfl|i|i
    · exact (xv.ne rfl).elim
    · exact (vn (by simp)).elim
    · exact (vn (by simp at i ⊢;tauto)).elim
    exact i
  have av := d.join a (by simp) v vb
  have j : v ∈ common G W {a,x} :=
    (commonMem G).mpr ⟨mem_sdiff.mpr ⟨hw vh,by simp [av.ne.symm,xv.ne.symm]⟩,
      by simp [av.symm,xv.symm]⟩
  obtain ⟨w,wh,i,l⟩ := rimInside big n four low (hw (d.sub (by simp))) (hw d.hx)
    (hw (d.sub (by simp))) ax ba (fun e => ab e.symm) few' j
  have aw := (((commonMem G).mp i).2 a (by simp)).symm
  have xw := (((commonMem G).mp i).2 x (by simp)).symm
  rcases d.mem wh with rfl|rfl|k'|k'
  · exact xw.ne rfl
  · exact ay aw
  · simp only [mem_insert,mem_singleton] at k'
    rcases k' with rfl|rfl
    · exact aw.ne rfl
    exact ab aw
  exact l (d.join _ (by simp) _ k')

end E628.P90
