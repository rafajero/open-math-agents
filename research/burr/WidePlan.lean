import DoublePeel
namespace BurrP1.Twin.Eight
open Finset SimpleGraph JointEdge
open BurrP1.Twin.One
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ v w, A v w → ¬ A w v) {m r s i j a b : ℕ}

include ori in
theorem enough {P : Finset V} (y : V) (pos : 0 < b) (hb : P.card ≤ 2*b+4)
    (h : ∀ z ∈ P, m+tax P.card < (inc A univ z).card+P.card) : OK A m b y P := by
  by_cases big : 5 ≤ P.card
  · have e : tax P.card = 2 := if_pos big
    simp only [e] at h
    exact mixed A ori y (W:=∅) pos hb (by simp) (fun z hz => by have := h z hz;split <;> omega)
      (fun z hz _ => by have := h z hz;split <;> omega)
  exact strict A ori y (by omega) (fun z hz => by have := h z hz;unfold tax at this;split at this <;> omega)

include ori in
theorem sidePlan {Z : Finset V} (hr : 0 < r) (pb : 0 < b) (hb : r ≤ 2*b+4)
    (room : r+s+j ≤ m) (sde : Side A Z m r s j) : Plan A m r s j b := by
  obtain ⟨x,_,hx,alt⟩ := sde
  obtain ⟨y,P,xy,ps,lp,ok,ny,qty⟩ : ∃ y : V, ∃ P : Finset V, A x y ∧ P.card=r ∧
      (∀ z ∈ P, z ≠ y ∧ A x z) ∧ OK A m b y P ∧ r+s+j < (inc A univ y).card ∧
      r+s < (listAt (fun u v => A v u) Z m y).card := by
    have iy (y) : (listAt (fun u v => A v u) Z m y).card ≤ (inc A univ y).card :=
      le_trans (card_le_card (filter_subset _ _)) (up A Z y)
    let T := border A Z m r s j x
    let F := listAt A Z (m-r+tax r) x
    rcases alt with alt | ⟨big,d,fc,dp,sel⟩ | ⟨y,_,xy,pl,l⟩
    · obtain ⟨y,hy,P,sub,ps,loss⟩ : ∃ y ∈ T, ∃ P ⊆ T.erase y, P.card=r ∧ ∀ U ⊆ P, U.Nonempty →
          ∃ z ∈ U, (inc A U z).card + (if A y z then 1 else 0) ≤ b := by
        unfold cap at alt
        by_cases wide : 6 ≤ r
        · rw [if_pos wide] at alt
          exact twice A ori T wide hb alt
        rw [if_neg wide] at alt
        by_cases big : 5 ≤ r
        · rw [if_pos big] at alt
          exact Seven.peel A ori T big (by omega) alt
        rw [if_neg big] at alt
        obtain ⟨y,hy,P,sub,ps,few⟩ := pivot A ori T hr alt
        refine ⟨y,hy,P,sub,ps,?_⟩
        intro U pu ne
        have lim : (out A U y).card ≤ (out A P y).card := card_le_card (filter_subset_filter _ pu)
        exact roomAt A ori U ne y (r:=r) (by simpa [ps] using card_le_card pu) (by omega) (by omega)
      obtain ⟨ey,_,_,ly⟩ := mem_filter.mp hy
      refine ⟨y,P,(mem_filter.mp ey).2,ps,?_,?_,ly.trans_le (iy y),by omega⟩
      · intro z hz
        obtain ⟨n,e⟩ := mem_erase.mp (sub hz)
        exact ⟨n,(mem_filter.mp (mem_filter.mp e).1).2⟩
      intro U pu ne
      obtain ⟨z,hz,low⟩ := loss U pu ne
      have := (mem_filter.mp (mem_erase.mp (sub (pu hz))).2).2.1
      have := up A Z z
      exact ⟨z,hz,by omega⟩
    · change F.card+d=r at fc
      obtain ⟨y,hy,W,ws,wc,E,ec,lo,good⟩ : ∃ y ∈ T, ∃ W ⊆ T.erase y, W.card=d ∧
          ∃ E : Finset V, E.card ≤ 2 ∧
          (∀ z ∈ W, m+1+(if A y z then 1 else 0) ≤ (inc A univ z).card+r) ∧
          (∀ z ∈ W, z ∉ E → m+2+(if A y z then 1 else 0) ≤ (inc A univ z).card+r) := by
        rcases sel with ⟨small,ct⟩|⟨small,ct⟩
        · obtain ⟨y,hy,W,ws,wc,few⟩ := pivot A ori T dp ct
          refine ⟨y,hy,W,ws,wc,W,by omega,?_,fun z hz n => (n hz).elim⟩
          intro z hz
          have := (mem_filter.mp (mem_erase.mp (ws hz)).2).2.1
          have := up A Z z
          have notHit : ¬A y z := by
            intro e
            have := card_pos.mpr (show (out A W y).Nonempty from ⟨z,mem_filter.mpr ⟨hz,e⟩⟩)
            omega
          rw [if_neg notHit];omega
        obtain ⟨y,hy,W,ws,wc,few⟩ := pivot A ori _ dp ct
        have st : upper A Z m r s j x ⊆ T := filter_subset _ _
        refine ⟨y,st hy,W,ws.trans (erase_subset_erase _ st),wc,out A W y,by omega,?_,?_⟩
        · intro z hz
          have := (mem_filter.mp (mem_erase.mp (ws hz)).2).2
          have := up A Z z
          split <;> omega
        intro z hz n
        have := (mem_filter.mp (mem_erase.mp (ws hz)).2).2
        have := up A Z z
        rw [if_neg (show ¬A y z from fun e => n (mem_filter.mpr ⟨hz,e⟩))];omega
      obtain ⟨ey,_,_,ly⟩ := mem_filter.mp hy
      have dis : Disjoint F T := Finset.disjoint_left.mpr fun z f t =>
        (not_lt.mpr (mem_filter.mp t).2.2.1) (mem_filter.mp f).2
      have dw := dis.mono_right (ws.trans (erase_subset _ _))
      have pc : (F ∪ W).card=r := by rw [card_union_of_disjoint dw];omega
      have top (z) (hz : z ∈ F) : m+2+(if A y z then 1 else 0) ≤ (inc A univ z).card+r := by
        have := (mem_filter.mp hz).2
        have := up A Z z
        have : tax r = 2 := if_pos big
        split <;> omega
      refine ⟨y,F ∪ W,(mem_filter.mp ey).2,pc,?_,mixed A ori y (W:=E) pb (by omega)
        ec ?_ ?_,ly.trans_le (iy y),by omega⟩
      · intro z hz
        rcases mem_union.mp hz with f|w
        · exact ⟨fun e => Finset.disjoint_left.mp dis f (e.symm ▸ hy),
            (mem_filter.mp (mem_filter.mp f).1).2⟩
        obtain ⟨n,t⟩ := mem_erase.mp (ws w)
        exact ⟨n,(mem_filter.mp (mem_filter.mp t).1).2⟩
      · intro z hz
        rw [pc]
        rcases mem_union.mp hz with f|w
        · have := top z f;omega
        exact lo z w
      intro z hz zw
      rw [pc]
      rcases mem_union.mp hz with f|w
      · exact top z f
      exact good z w zw
    obtain ⟨P,sub,ps⟩ := exists_subset_card_eq pl
    refine ⟨y,P,xy,ps,?_,enough A ori y pb (by omega) ?_,?_,by omega⟩
    · intro z hz
      obtain ⟨n,e⟩ := mem_erase.mp (sub hz)
      exact ⟨n,(mem_filter.mp (mem_filter.mp e).1).2⟩
    · intro z hz
      have := (mem_filter.mp (mem_erase.mp (sub hz)).2).2
      have := up A Z z
      rw [ps];omega
    have := iy y
    have := up A Z y
    split at l <;> omega
  have := card_insert_le x P
  obtain ⟨Q,sub,qs,dis⟩ := takeAway (r:=s) (listAt (fun u v => A v u) Z m y) (insert x P) (by omega)
  refine ⟨x,y,P,Q,xy,ps,qs,dis.symm.mono_left (subset_insert _ _),lp,?_,ok,?_,
    lt_of_lt_of_le hx (up (fun u v => A v u) Z x),ny⟩
  · intro z hz
    exact ⟨fun e => disjoint_left.mp dis hz (mem_insert.mpr (.inl e)),
      (mem_filter.mp (mem_filter.mp (sub hz)).1).2⟩
  intro z hz
  exact lt_of_lt_of_le (mem_filter.mp (sub hz)).2 (up (fun u v => A v u) Z z)

include ori in
theorem plans {Z : Finset V} (hr : 0 < r) (hs : 0 < s)
    (pb : 0 < b) (hb : r ≤ 2*b+4) (pa : 0 < a) (ha : s ≤ 2*a+4) (room : r+s+i+j ≤ m)
    (g : Goal A Z m r s i j) : Plan A m r s j b ∨ Plan (fun u v => A v u) m s r i a := by
  rcases g with ⟨x,_,y,_,xy,hx,hy,l,d⟩|e|e
  · left
    have := cut (solo A Z m x) y
    have := cut (solo (fun u v => A v u) Z m y) x
    obtain ⟨P,p,ps⟩ := exists_subset_card_eq (show r ≤ ((solo A Z m x).erase y).card by omega)
    obtain ⟨Q,q,qs⟩ := exists_subset_card_eq (show s ≤ ((solo (fun u v => A v u) Z m y).erase x).card by omega)
    refine ⟨x,y,P,Q,xy,ps,qs,?_,?_,?_,enough A ori y pb (by omega) ?_,?_,
      lt_of_lt_of_le hx (up (fun u v => A v u) Z x),lt_of_le_of_lt (by omega : r+s+j ≤ m) (hy.trans_le (up A Z y))⟩
    · apply Finset.disjoint_left.mpr;intro z hz gz
      exact (not_lt_of_ge (mem_filter.mp (mem_erase.mp (p hz)).2).2)
        (mem_filter.mp (mem_filter.mp (mem_erase.mp (q gz)).2).1).2
    · intro z hz
      obtain ⟨n,e⟩ := mem_erase.mp (p hz)
      exact ⟨n,(mem_filter.mp (mem_filter.mp (mem_filter.mp e).1).1).2⟩
    · intro z hz
      obtain ⟨n,e⟩ := mem_erase.mp (q hz)
      exact ⟨n,(mem_filter.mp (mem_filter.mp (mem_filter.mp e).1).1).2⟩
    · intro z hz
      have := (mem_filter.mp (mem_filter.mp (mem_erase.mp (p hz)).2).1).2
      have := up A Z z
      rw [ps];unfold tax;split <;> omega
    intro z hz
    exact lt_of_lt_of_le (mem_filter.mp (mem_filter.mp (mem_erase.mp (q hz)).2).1).2
      (up (fun u v => A v u) Z z)
  · exact .inl (sidePlan A ori hr pb hb (by omega) e)
  exact .inr (sidePlan (fun u v => A v u) (fun u v => ori v u) hs pa ha (by omega) e)

include ori in
theorem reserve (hs : 0 < s) (pa : 0 < a) (ha : s ≤ 2*a+4) (room : r+s+i+j ≤ m)
    (p : Plan A m r s j b) : Ready A m r s i j a b := by
  obtain ⟨x,y,P,Q,xy,ps,qs,d,l,rq,o,h,xn,yn⟩ := p
  have := card_union_le P Q
  have := card_insert_le x (P ∪ Q)
  obtain ⟨J,sj,cj,dj⟩ := takeAway (r:=j) (inc A univ y) (insert x (P ∪ Q)) (by omega)
  have := card_union_le (P ∪ Q) J
  have := card_insert_le y ((P ∪ Q) ∪ J)
  obtain ⟨I,si,ci,di⟩ := takeAway (r:=i) (out A univ x) (insert y ((P ∪ Q) ∪ J)) (by omega)
  refine ⟨x,y,P,Q,I,J,xy,ps,qs,d,l,rq,o,
    enough (fun u v => A v u) (fun u v => ori v u) x pa (by omega) ?_,.inr h,ci,cj,
    di.mono_right (subset_union_right.trans (subset_insert _ _)),?_,
    fun z hz => (mem_filter.mp (si hz)).2,fun z hz => (mem_filter.mp (sj hz)).2⟩
  · intro z hz;have := h z hz;unfold tax;split <;> omega
  apply Finset.disjoint_left.mpr;intro z hz ex
  simp only [coreSet,mem_insert] at ex
  rcases mem_union.mp hz with e|e
  · have v := (mem_filter.mp (si e)).2
    apply Finset.disjoint_left.mp di e
    rcases ex with rfl|f|f
    · exact (ori _ _ v v).elim
    · exact mem_insert.mpr (.inl f)
    exact mem_insert.mpr (.inr (mem_union.mpr (.inl f)))
  have v := (mem_filter.mp (sj e)).2
  apply Finset.disjoint_left.mp dj e
  rcases ex with f|rfl|f
  · exact mem_insert.mpr (.inl f)
  · exact (ori _ _ v v).elim
  exact mem_insert.mpr (.inr f)

#print axioms enough
#print axioms sidePlan
#print axioms plans
#print axioms reserve
end BurrP1.Twin.Eight
