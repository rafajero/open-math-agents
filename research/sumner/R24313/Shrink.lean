import Prune
namespace SumnerLowDegree.Run
open Finset Triple Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

def Done (A B C : Finset V → V → Prop) :=
  ∃ X Y Z : Finset V, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
    ∃ r x y p : V, A X r ∧ B Y x ∧ C Z y ∧ p ∉ X ∧ p ∉ Y ∧ p ∉ Z ∧
      R r p ∧ R p x ∧ R p y

set_option maxHeartbeats 1500000 in
theorem shrink (T : Tour R) {S P : Finset V} {a b c m t : ℕ}
    {A B C : Finset V → V → Prop}
    (mass : S.card = 2*(a+b+c)) (orders : 2 ≤ a)
    (sa : SupplyAt S a A)
    (all : ∀ U ⊆ S, U.card=m → ∃ p ∈ U, ForkIn R B C b c U p)
    (forward : ∀ X ⊆ S, ∀ r, A X r → ∀ p ∈ S, p ∉ X → R r p →
      t ≤ (out R S p \ X).card → Done R A B C)
    (low : ∀ p ∈ S, ForkIn R B C b c S p → (out R S p).card < t → Done R A B C)
    (budget : 2*t+4 ≤ 3*(b+c)) (cost : t+1 ≤ m)
    (bad : ¬Done R A B C) (ps : P ⊆ S) (count : P.card ≤ 3 ∨ (P.card ≤ 6 ∧ a ≤ b+c ∧ 32 ≤ b+c))
    (big : m ≤ (Common R S P).card) :
    ∃ Q ⊆ S, Q.card=P.card+1 ∧
      2*(b+c)+2 < (Common R S Q).card+Q.card ∧
      2*(Common R S Q).card+2 ≤ (Common R S P).card+m := by
  classical
  let L := Common R S P
  have ls : L ⊆ S := filter_subset _ _
  obtain ⟨p,hp,F,sh⟩ := nextRoot R T ls all big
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
  unfold L at small
  have choose : ∃ I ⊆ P, (out R (Common R S I) p).card + I.card ≤ 2*(b+c)+1 ∧
      ((out R (Common R S I) p).card + I.card ≤ b+c+1 ∨
       b+c + I.card ≤ (out R (Common R S I) p).card + 5) := by
    rcases count with ct|⟨ct,half,large⟩
    · exact ⟨P,Subset.rfl,by omega,by omega⟩
    exact prune R (by omega) large ct (by omega)
  obtain ⟨I,ip,cut,gap⟩ := choose
  have li : L ⊆ Common R S I := by
    intro z h
    exact mem_filter.mpr ⟨ls h,fun v hv => (mem_filter.mp h).2 v (ip hv)⟩
  have F' : ForkIn R B C b c (Common R S I) p := by
    obtain ⟨Y,a,Z,b,g⟩ := F
    exact ⟨Y,a.trans li,Z,b.trans li,g⟩
  have hi := li hp
  have hbig := big.trans (card_le_card li)
  have iS := ip.trans ps
  clear eq sh qc qs np count small ps hp F big li ip ls
  let L' := Common R S I
  have ls : L' ⊆ S := filter_subset _ _
  have np (z : V) (hz : z ∈ L') : z ∉ I := fun e => T.1 z ((mem_filter.mp hz).2 z e)
  let Q' := insert p I
  have qc : Q'.card=I.card+1 := card_insert_of_notMem (np p hi)
  have qs : Q' ⊆ S := insert_subset (ls hi) iS
  change (out R L' p).card + I.card ≤ 2*(b+c)+1 at cut
  change (out R L' p).card + I.card ≤ b+c+1 ∨ b+c+I.card ≤ (out R L' p).card+5 at gap
  apply bad

  obtain ⟨Y,ys,Z,zs,yc,zc,yz,py,pz,x,hx,y,hy,bx,cy,px,pp⟩ := F'
  by_cases tiny : (out R L' p).card + Q'.card ≤ b+c+2
  · let K := Q' ∪ out R L' p ∪ (Y ∪ Z)
    have bound := (card_union_le (Q' ∪ out R L' p) (Y ∪ Z)).trans
      (Nat.add_le_add (card_union_le Q' (out R L' p)) (card_union_le Y Z))
    obtain ⟨X,xs,_,r,hr,ar⟩ := sa (S \ K) sdiff_subset (by
      have := diff_room S K
      unfold K at *
      omega)
    have free (i : V) (m : i ∈ X) : i ∉ Q' ∧ i ∉ out R L' p ∧ i ∉ Y ∧ i ∉ Z := by
      have := (mem_sdiff.mp (xs m)).2
      simp only [K,mem_union,not_or] at this
      tauto
    obtain ⟨q,hq,rq⟩ := hit R T hi (mem_sdiff.mp (xs hr)).1 (free r hr).1 (free r hr).2.1
    refine ⟨X,Y,Z,disjoint_left.mpr fun _ i => (free _ i).2.2.1,
      disjoint_left.mpr fun _ i => (free _ i).2.2.2,yz,r,x,y,q,ar,bx,cy,
      fun h => (free q h).1 hq,?_⟩
    rcases mem_insert.mp hq with rfl|old
    · exact ⟨py,pz,rq,px,pp⟩
    exact ⟨fun h => np _ (ys h) old,fun h => np _ (zs h) old,rq,
      (mem_filter.mp (ys hx)).2 _ old,(mem_filter.mp (zs hy)).2 _ old⟩
  have many : t ≤ (out R S p).card := le_of_not_gt fun e =>
    bad (low p (ls hi) ⟨Y,ys.trans ls,Z,zs.trans ls,yc,zc,yz,py,pz,x,hx,y,hy,bx,cy,px,pp⟩ e)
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

#print axioms shrink
end SumnerLowDegree.Run
