import Trim
namespace SumnerLowDegree.Pin
open Run Finset Triple Degrees Pivot
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
set_option maxHeartbeats 4400000 in
theorem stepEdge (T : Tour R) {S P : Finset V} {a b c m t : ℕ}
    {A B C : Finset V → V → Prop}
    (mass : S.card = 2*(a+b+c)) (orders : 2 ≤ a)
    (sa : SupplyAt S a A)
    (all : ∀ U ⊆ Common R S P, U.card=m → ∃ p ∈ U, Can R S P U B C b c p)
    (forward : ∀ X ⊆ S, ∀ r, A X r → ∀ p ∈ S, p ∉ X → R r p →
      t ≤ (out R S p \ X).card → Done R A B C)
    (low : ∀ p ∈ S, ForkIn R B C b c S p → (out R S p).card < t → Done R A B C)
    (bal : b=2*c+6) (tc : t+2=2*b) (a0 : a ≤ b+c) (c0 : 1 ≤ c)
    (cost : t+1 ≤ m) (bad : ¬Done R A B C) (ps : P ⊆ S)
    (count : P.card ≤ 3 ∨ (P.card ≤ 4 ∧ 3 ≤ c) ∨ (P.card ≤ 6 ∧ 9 ≤ c))
    (big : m ≤ (Common R S P).card) :
    ∃ Q ⊆ S, Q.card=P.card+1 ∧
      2*(b+c)+2 < (Common R S Q).card+Q.card ∧
      2*(Common R S Q).card+2 ≤ (Common R S P).card+m := by
  classical
  let L := Common R S P
  have ls : L ⊆ S := filter_subset _ _
  obtain ⟨p,hp,F,sh⟩ := nextPivot R T ls all big
  have np (z : V) (hz : z ∈ L) : z ∉ P := fun e => T.1 z ((mem_filter.mp hz).2 z e)
  let Q := insert p P
  have qc : Q.card=P.card+1 := card_insert_of_notMem (np p hp)
  have qs : Q ⊆ S := insert_subset (ls hp) ps
  have eq : Common R S Q = out R L p := by
    ext v
    simp only [Common,Q,L,out,mem_filter,forall_mem_insert]
    tauto
  refine ⟨Q,qs,qc,?_,by rw [eq]; exact sh⟩
  rw [eq]
  by_contra! small
  obtain ⟨F,fs,fc,each⟩ := F
  have many : t ≤ (out R S p).card := by
    by_contra! no
    have sub : Q ∪ out R L p ∪ F ⊆ S :=
      union_subset (union_subset qs ((filter_subset _ _).trans ls)) fs
    obtain ⟨Y,a,Z,b,g⟩ := each p (mem_insert_self _ _)
    exact bad (low p (ls hp) ⟨Y,a.trans sub,Z,b.trans sub,g⟩ no)
  by_cases tiny : (out R L p).card + Q.card ≤ b+c+4
  · let K := Q ∪ out R L p ∪ F
    have bound := (card_union_le (Q ∪ out R L p) F).trans
      (Nat.add_le_add (card_union_le Q (out R L p)) (le_refl _))
    obtain ⟨X,xs,_,r,hr,ar⟩ := sa (S \ K) sdiff_subset (by
      have := diff_room S K
      unfold K at *
      omega)
    have free (i : V) (m : i ∈ X) : i ∉ Q ∧ i ∉ out R L p ∧ i ∉ F := by
      have := (mem_sdiff.mp (xs m)).2
      simp only [K,mem_union,not_or] at this
      tauto
    obtain ⟨q,hq,rq⟩ := hit R T hp (mem_sdiff.mp (xs hr)).1 (free r hr).1 (free r hr).2.1
    obtain ⟨Y,ys,Z,zs,_,_,yz,py,pz,x,_,y,_,bx,cy,px,pp⟩ := each q hq
    exact bad ⟨X,Y,Z,disjoint_left.mpr fun _ i j => (mem_sdiff.mp (xs i)).2 (ys j),
      disjoint_left.mpr fun _ i j => (mem_sdiff.mp (xs i)).2 (zs j),yz,r,x,y,q,ar,bx,cy,
      fun h => (free q h).1 hq,py,pz,rq,px,pp⟩
  unfold L at small tiny
  obtain ⟨I,ip,cut,gap⟩ := trim R (p:=p) (S:=S) bal tc a0 c0 count (by omega) (by omega)
  have li : L ⊆ Common R S I := by
    intro z h
    exact mem_filter.mpr ⟨ls h,fun v hv => (mem_filter.mp h).2 v (ip hv)⟩
  have hi := li hp
  have hbig := big.trans (card_le_card li)
  have iS := ip.trans ps
  have pay : t + I.card ≤ 2*(b+c)+1 := by have := card_le_card ip; omega
  clear each tiny eq sh qc qs np count small ps hp big li ip ls
  let L' := Common R S I
  have ls : L' ⊆ S := filter_subset _ _
  have np (z : V) (hz : z ∈ L') : z ∉ I := fun e => T.1 z ((mem_filter.mp hz).2 z e)
  let Q' := insert p I
  have qc : Q'.card=I.card+1 := card_insert_of_notMem (np p hi)
  have qs : Q' ⊆ S := insert_subset (ls hi) iS
  change (out R L' p).card + I.card ≤ 2*(b+c)+1 at cut
  change 2*t+I.card ≤ (out R L' p).card+2*(b+c)+1 ∨ a+t ≤ (out R S p).card at gap
  apply bad
  have ot : (L'.erase p) ∩ out R S p = out R L' p := by
    ext z
    by_cases h : z=p
    · subst z; simp [out,T.1]
    simp only [out,mem_inter,mem_erase,mem_filter]
    exact ⟨fun u => ⟨u.1.2,u.2.2⟩,fun u => ⟨⟨h,u.1⟩,ls u.1,u.2⟩⟩
  have spare : t ≤ (L'.erase p).card := by
    change p ∈ L' at hi
    have := card_erase_add_one hi
    change m ≤ L'.card at hbig
    omega
  have res : ∃ J : Finset V, out R L' p ⊆ J ∧ t ≤ ((L'.erase p) ∩ J).card ∧
      (t ≤ (out R S p ∩ J).card ∨ a+t ≤ (out R S p).card) ∧ J.card+I.card ≤ 2*(b+c)+1 := by
    rcases gap with gap|gap
    · obtain ⟨J,sj,jl,jo,jc⟩ := twoPools spare many
      rw [ot] at sj jc
      exact ⟨J,sj,jl,Or.inl jo,by omega⟩
    have ol : out R L' p ⊆ L'.erase p := by rw [← ot]; exact inter_subset_left
    obtain ⟨J,hi,lo,sz⟩ := exists_subsuperset_card_eq ol (le_max_left _ t)
      (max_le (card_le_card ol) spare)
    exact ⟨J,hi,by rw [inter_eq_right.mpr lo];omega,Or.inr gap,by omega⟩
  obtain ⟨J,sj,jl,jo,jc⟩ := res
  have bc := card_union_le Q' J
  obtain ⟨X,xs,xc,r,hr,ar⟩ := sa (S \ (Q' ∪ J)) sdiff_subset (by
    have := diff_room S (Q' ∪ J)
    omega)
  have free (z : V) (m : z ∈ X) : z ∉ Q' ∧ z ∉ J :=
    not_or.mp (mt mem_union.mpr (mem_sdiff.mp (xs m)).2)
  obtain ⟨q,hq,rq⟩ := hit R T hi (mem_sdiff.mp (xs hr)).1 (free _ hr).1
    (fun e => (free _ hr).2 (sj e))
  apply forward X (xs.trans sdiff_subset) r ar q (qs hq) (fun e => (free _ e).1 hq) rq
  rcases mem_insert.mp hq with rfl|old
  · rcases jo with jo|jo
    · exact jo.trans (card_le_card fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).1,
        fun e => (free _ e).2 (mem_inter.mp hz).2⟩)
    have := diff_room (out R S q) X
    omega
  apply jl.trans
  apply card_le_card
  intro z hz
  obtain ⟨w,j⟩ := mem_inter.mp hz
  have l := (mem_erase.mp w).2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ls l,(mem_filter.mp l).2 q old⟩,fun e => (free _ e).2 j⟩

#print axioms stepEdge
end SumnerLowDegree.Pin
