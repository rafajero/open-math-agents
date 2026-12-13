import Flex
namespace SumnerLowDegree.Pivot
open Run Finset Triple Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]


def Can (S P U : Finset V) (B C : Finset V → V → Prop) (b c : ℕ) (p : V) : Prop :=
  ∃ F ⊆ S, F.card+2 ≤ b+c ∧ ∀ q ∈ insert p P,
    ForkIn R B C b c (insert p P ∪ out R U p ∪ F) q

theorem mono {S P U L : Finset V} {B C : Finset V → V → Prop} {b c : ℕ} {p : V}
    (sub : U ⊆ L) (ok : Can R S P U B C b c p) : Can R S P L B C b c p := by
  obtain ⟨F,fs,fc,f⟩ := ok
  refine ⟨F,fs,fc,fun q h => ?_⟩
  obtain ⟨Y,a,Z,b,g⟩ := f q h
  have le : insert p P ∪ out R U p ∪ F ⊆ insert p P ∪ out R L p ∪ F :=
    union_subset_union (union_subset_union Subset.rfl (filter_subset_filter _ sub)) Subset.rfl
  exact ⟨Y,a.trans le,Z,b.trans le,g⟩

theorem nextPivot (T : Tour R) {S P L : Finset V} {m b c : ℕ} (_ls : L ⊆ S)
    {B C : Finset V → V → Prop}
    (all : ∀ U ⊆ L, U.card=m → ∃ p ∈ U, Can R S P U B C b c p) (big : m ≤ L.card) :
    ∃ p ∈ L, Can R S P L B C b c p ∧ 2*(out R L p).card+2 ≤ L.card+m := by
  classical
  let Q := L.filter (Can R S P L B C b c)
  have ql : Q ⊆ L := filter_subset _ _
  have few : (L \ Q).card < m := by
    by_contra! many
    obtain ⟨U,_,u,h⟩ := exists_subsuperset_card_eq (empty_subset (L \ Q)) (by simp) many
    have ul := u.trans (show L \ Q ⊆ L from sdiff_subset)
    obtain ⟨p,hp,ok⟩ := all U ul h
    exact (mem_sdiff.mp (u hp)).2 (mem_filter.mpr ⟨ul hp,mono R ul ok⟩)
  have sub := card_sdiff_add_card_eq_card ql
  have pos : 0<Q.card := by omega
  obtain ⟨p,hp,min⟩ := exists_min_image Q (fun p => (out R Q p).card) (card_pos.mp pos)
  have t := sum_le_sum min
  rw [sum_const,smul_eq_mul] at t
  have small : 2*(out R Q p).card + 1 ≤ Q.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have z := Weighted.total R T Q
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm Q.card 2]
    omega
  have split : out R L p ⊆ out R Q p ∪ (L \ Q) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    by_cases a : x ∈ Q
    · exact mem_union_left _ (mem_filter.mpr ⟨a,v⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨u,a⟩)
  have := (card_le_card split).trans (card_union_le _ _)
  exact ⟨p,ql hp,(mem_filter.mp hp).2,by omega⟩

set_option maxHeartbeats 2600000 in
theorem step (T : Tour R) {S P : Finset V} {a b c m t : ℕ}
    {A B C : Finset V → V → Prop}
    (mass : S.card = 2*(a+b+c)) (orders : 2 ≤ a)
    (sa : SupplyAt S a A)
    (all : ∀ U ⊆ Common R S P, U.card=m → ∃ p ∈ U, Can R S P U B C b c p)
    (forward : ∀ X ⊆ S, ∀ r, A X r → ∀ p ∈ S, p ∉ X → R r p →
      t ≤ (out R S p \ X).card → Done R A B C)
    (low : ∀ p ∈ S, ForkIn R B C b c S p → (out R S p).card < t → Done R A B C)
    (budget : 2*t+4 ≤ 3*(b+c)) (cost : t+1 ≤ m)
    (bad : ¬Done R A B C) (ps : P ⊆ S) (count : P.card ≤ 4 ∨ (P.card ≤ 5 ∧ a ≤ b+c ∧ 32 ≤ b+c))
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
  have choose : ∃ I ⊆ P, (out R (Common R S I) p).card + I.card ≤ 2*(b+c)+1 ∧
        b+c + I.card ≤ (out R (Common R S I) p).card + 5 := by
    rcases count with ct|⟨ct,half,large⟩
    · exact ⟨P,Subset.rfl,by omega,by omega⟩
    obtain ⟨I,ip,cut,gap⟩ := prune R (S:=S) (P:=P) (p:=p) (d:=b+c)
      (by omega) large (by omega) (by omega)
    refine ⟨I,ip,cut,?_⟩
    by_cases e : I=P
    · subst I; omega
    have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ip,e⟩)
    have u : (out R (Common R S P) p).card ≤ (out R (Common R S I) p).card := by
      apply card_le_card
      apply filter_subset_filter
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, fun v hv => (mem_filter.mp hz).2 v (ip hv)⟩
    omega
  obtain ⟨I,ip,cut,gap⟩ := choose
  have li : L ⊆ Common R S I := by
    intro z h
    exact mem_filter.mpr ⟨ls h,fun v hv => (mem_filter.mp h).2 v (ip hv)⟩
  have hi := li hp
  have hbig := big.trans (card_le_card li)
  have iS := ip.trans ps
  clear each tiny eq sh qc qs np count small ps hp big li ip ls
  let L' := Common R S I
  have ls : L' ⊆ S := filter_subset _ _
  have np (z : V) (hz : z ∈ L') : z ∉ I := fun e => T.1 z ((mem_filter.mp hz).2 z e)
  let Q' := insert p I
  have qc : Q'.card=I.card+1 := card_insert_of_notMem (np p hi)
  have qs : Q' ⊆ S := insert_subset (ls hi) iS
  change (out R L' p).card + I.card ≤ 2*(b+c)+1 at cut
  change b+c+I.card ≤ (out R L' p).card+5 at gap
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
  obtain ⟨J,sj,jl,jo,jc⟩ := twoPools spare many
  rw [ot] at sj jc
  have bc := card_union_le Q' J
  obtain ⟨X,xs,_,r,hr,ar⟩ := sa (S \ (Q' ∪ J)) sdiff_subset (by
    have := diff_room S (Q' ∪ J)
    omega)
  have free (z : V) (m : z ∈ X) : z ∉ Q' ∧ z ∉ J :=
    not_or.mp (mt mem_union.mpr (mem_sdiff.mp (xs m)).2)
  obtain ⟨q,hq,rq⟩ := hit R T hi (mem_sdiff.mp (xs hr)).1 (free _ hr).1
    (fun e => (free _ hr).2 (sj e))
  apply forward X (xs.trans sdiff_subset) r ar q (qs hq) (fun e => (free _ e).1 hq) rq
  rcases mem_insert.mp hq with rfl|old
  · exact jo.trans (card_le_card fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).1,
      fun e => (free _ e).2 (mem_inter.mp hz).2⟩)
  apply jl.trans
  apply card_le_card
  intro z hz
  obtain ⟨w,j⟩ := mem_inter.mp hz
  have l := (mem_erase.mp w).2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ls l,(mem_filter.mp l).2 q old⟩,fun e => (free _ e).2 j⟩

#print axioms mono
#print axioms nextPivot
#print axioms step
end SumnerLowDegree.Pivot
