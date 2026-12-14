import UnionFees
namespace BurrP1.Twin.Eleven
open Finset SimpleGraph JointEdge
open BurrP1.Twin.One
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ v w, A v w → ¬ A w v) {m r s i j : ℕ}

def Strategy (m r s j : ℕ) :=
  ∃ x y : V, ∃ P Q : Finset V, A x y ∧ P.card=r ∧ Q.card=s ∧ Disjoint P Q ∧
    (∀ z ∈ P, z ≠ y ∧ A x z) ∧ (∀ z ∈ Q, z ≠ x ∧ A z y) ∧
    Free A (m-r+1) P ∧ High (fun u v => A v u) m Q ∧
    m < (out A univ x).card ∧ r+s+j < (inc A univ y).card

def JointReady (m r s i j : ℕ) :=
  ∃ x y : V, ∃ P Q I J : Finset V, A x y ∧ P.card=r ∧ Q.card=s ∧ Disjoint P Q ∧
    (∀ z ∈ P, z ≠ y ∧ A x z) ∧ (∀ z ∈ Q, z ≠ x ∧ A z y) ∧
    Free A (m-r+1) P ∧ Free (fun u v => A v u) (m-s+1) Q ∧
    (High A m P ∨ High (fun u v => A v u) m Q) ∧ I.card=i ∧ J.card=j ∧
    Disjoint I J ∧ Disjoint (I ∪ J) (coreSet x y P Q) ∧
    (∀ z ∈ I, A x z) ∧ (∀ z ∈ J, A z y)


include ori in
theorem extend {P W : Finset V} (ps : P.card = r) (rm : r ≤ m)
    (extra : ∀ z ∈ P, z ∉ W → m < (inc A univ z).card)
    (ok : Free A (m-r+1) W) : Free A (m-r+1) P := by
  intro U sub ne
  by_cases uw : U ⊆ W
  · exact ok U uw ne
  obtain ⟨z,hz,zw⟩ := not_subset.mp uw
  have a := extra z (sub hz) zw
  have b := card_le_card (inside A hz)
  rw [sizeBox A ori] at b
  have := card_le_card sub
  omega

include ori in
theorem highFree {P : Finset V} (ps : P.card = r) (rm : r ≤ m)
    (h : High A m P) : Free A (m-r+1) P := by
  apply extend A ori (W:=∅) ps rm (fun z hz _ => h z hz)
  intro U u ne
  obtain ⟨z,hz⟩ := ne
  exact (notMem_empty _ (u hz)).elim

include ori in
theorem sidePlan {Z : Finset V}
    (room : r+s+j ≤ m) (sde : Side A Z m r s j) : Strategy A m r s j := by
  obtain ⟨x,_,hx,alt⟩ := sde
  obtain ⟨y,P,xy,ps,lp,ok,ny,qty⟩ : ∃ y : V, ∃ P : Finset V, A x y ∧ P.card=r ∧
      (∀ z ∈ P, z ≠ y ∧ A x z) ∧ Free A (m-r+1) P ∧ r+s+j < (inc A univ y).card ∧
      r+s < (listAt (fun u v => A v u) Z m y).card := by
    have iy (y) : (listAt (fun u v => A v u) Z m y).card ≤ (inc A univ y).card :=
      le_trans (card_le_card (filter_subset _ _)) (up A Z y)
    let T := border A Z m r s j x
    let F := listAt A Z m x
    rcases alt with ⟨y,hy,W,ws,wc,wf⟩ | ⟨y,_,xy,pl,l⟩
    · change y ∈ T at hy
      change W.card + F.card = r at wc
      obtain ⟨ey,_,_,ly⟩ := mem_filter.mp hy
      have dis : Disjoint F T := Finset.disjoint_left.mpr fun z f t =>
        (not_lt.mpr (mem_filter.mp t).2.2.1) (mem_filter.mp f).2
      have dw := dis.mono_right (ws.trans (erase_subset _ _))
      have pc : (F ∪ W).card=r := by rw [card_union_of_disjoint dw];omega
      refine ⟨y,F ∪ W,(mem_filter.mp ey).2,pc,?_,extend A ori pc (by omega) ?_ wf,ly.trans_le (iy y),by omega⟩
      · intro z hz
        rcases mem_union.mp hz with f|w
        · exact ⟨fun e => Finset.disjoint_left.mp dis f (e.symm ▸ hy),
            (mem_filter.mp (mem_filter.mp f).1).2⟩
        obtain ⟨n,t⟩ := mem_erase.mp (ws w)
        exact ⟨n,(mem_filter.mp (mem_filter.mp t).1).2⟩
      intro z hz zw
      exact lt_of_lt_of_le (mem_filter.mp ((mem_union.mp hz).resolve_right zw)).2 (up A Z z)
    obtain ⟨P,sub,ps⟩ := exists_subset_card_eq pl
    refine ⟨y,P,xy,ps,?_,highFree A ori ps (by omega) ?_,?_,by omega⟩
    · intro z hz
      obtain ⟨n,e⟩ := mem_erase.mp (sub hz)
      exact ⟨n,(mem_filter.mp (mem_filter.mp e).1).2⟩
    · intro z hz
      have := (mem_filter.mp (mem_erase.mp (sub hz)).2).2
      have := up A Z z
      omega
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
theorem plans {Z : Finset V}
    (room : r+s+i+j ≤ m)
    (g : Goal A Z m r s i j) : Strategy A m r s j ∨ Strategy (fun u v => A v u) m s r i := by
  rcases g with ⟨x,_,y,_,xy,hx,hy,l,d⟩|e|e
  · left
    have := cut (solo A Z m x) y
    have := cut (solo (fun u v => A v u) Z m y) x
    obtain ⟨P,p,ps⟩ := exists_subset_card_eq (show r ≤ ((solo A Z m x).erase y).card by omega)
    obtain ⟨Q,q,qs⟩ := exists_subset_card_eq (show s ≤ ((solo (fun u v => A v u) Z m y).erase x).card by omega)
    refine ⟨x,y,P,Q,xy,ps,qs,?_,?_,?_,highFree A ori ps (by omega) ?_,?_,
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
      omega
    intro z hz
    exact lt_of_lt_of_le (mem_filter.mp (mem_filter.mp (mem_erase.mp (q hz)).2).1).2
      (up (fun u v => A v u) Z z)
  · exact .inl (sidePlan A ori (by omega) e)
  exact .inr (sidePlan (fun u v => A v u) (fun u v => ori v u) (by omega) e)

include ori in
theorem reserve (room : r+s+i+j ≤ m)
    (p : Strategy A m r s j) : JointReady A m r s i j := by
  obtain ⟨x,y,P,Q,xy,ps,qs,d,l,rq,o,h,xn,yn⟩ := p
  have := card_union_le P Q
  have := card_insert_le x (P ∪ Q)
  obtain ⟨J,sj,cj,dj⟩ := takeAway (r:=j) (inc A univ y) (insert x (P ∪ Q)) (by omega)
  have := card_union_le (P ∪ Q) J
  have := card_insert_le y ((P ∪ Q) ∪ J)
  obtain ⟨I,si,ci,di⟩ := takeAway (r:=i) (out A univ x) (insert y ((P ∪ Q) ∪ J)) (by omega)
  refine ⟨x,y,P,Q,I,J,xy,ps,qs,d,l,rq,o,
    highFree (fun u v => A v u) (fun u v => ori v u) qs (by omega) h,.inr h,ci,cj,
    di.mono_right (subset_union_right.trans (subset_insert _ _)),?_,
    fun z hz => (mem_filter.mp (si hz)).2,fun z hz => (mem_filter.mp (sj hz)).2⟩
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

theorem swapReady (p : JointReady (fun u v => A v u) m s r j i) : JointReady A m r s i j := by
  obtain ⟨y,x,Q,P,J,I,e,q,p,d,l,h,o,w,a,cj,ci,u,v,f,g⟩ := p
  refine ⟨x,y,P,Q,I,J,e,p,q,d.symm,h,l,w,o,a.symm,ci,cj,u.symm,?_,g,f⟩
  rw [union_comm,flipCore]
  exact v

#print axioms extend
#print axioms highFree
#print axioms sidePlan
#print axioms plans
#print axioms reserve
#print axioms swapReady
end BurrP1.Twin.Eleven
