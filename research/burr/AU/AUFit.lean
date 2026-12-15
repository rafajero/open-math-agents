import AUTip
namespace BurrP1.Twin.Spine.Secure
open Finset SimpleGraph Wide Tier
open scoped Classical
variable {V : Type} [Fintype V] {c d a : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {r : Fin c} {u : Fin d → Wide.Base c}
set_option maxHeartbeats 3400000

/-- Sufficient per-request loss bounds on a single choice of the base. -/
def Due (r : Fin c) (a : ℕ) (v : Wide.Base c) (n : ℕ) : Prop :=
  Sum.elim (fun i => if i.val<r.val then i.val-1+3 ≤ r.val+2*n
    else r.val+2*a+2*(if i.val=r.val then 0 else 1) ≤ 2*i.val+2+2*n)
    (fun _ => 1≤n) v

def Pay (r : Fin c) (a : ℕ) (u : Fin d → Wide.Base c) : Prop :=
  ∃ L : Fin d → ℕ, (∀ z, Due r a (u z) (L z)) ∧
    ∀ z, L z ≤ (univ.filter fun j => L j<L z).card

theorem fitLists (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (size : r.val+a+1=c) (hr : 4≤r.val) (arm : 2≤a) (book : Pay r a u) :
    Trio.FitsHere A r u := by
  let m := c+d-1
  have budget : c+d=m+1 := by unfold m;omega
  have ch : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*m+2=2*(c+d) by omega]
  obtain ⟨f,ok,ex⟩ := branch A ori (a:=a) hr arm (by omega) ch
  obtain ⟨p,w,tr,safe⟩ := choose A ori r ok size hr arm ex
  obtain ⟨L,due,cheaper⟩ := book
  let F (z : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  have av (z) : d≤(F z).card+L z := by
    have h := due z
    cases eq : u z with
    | inl i =>
      simp only [Due,eq,Sum.elim_inl] at h
      simp only [F,eq,Sum.elim_inl]
      split at h
      next l => exact DownCut.lowerCost A ori ok size tr budget i l h
      next l => exact DownCut.indexCost A ori ok size tr budget i (by omega) h
    | inr v =>
      simp only [Due,eq,Sum.elim_inr] at h
      simp only [F,eq,Sum.elim_inr]
      exact (tip A ori ok size tr budget hr safe).trans (Nat.add_le_add_left h _)
  obtain ⟨l,li,le⟩ := Ascent.matchLists F L av cheaper
  exact ⟨p,w,l,tr.inj,tr.sep,tr.path,tr.br,li,le⟩
#print axioms fitLists

def Allow (r : Fin c) (a : ℕ) (u : Fin d → Wide.Base c) :=
  ∀ z i, u z=Sum.inl i → r.val≤ i.val →
    r.val+2*a+2*(if i.val=r.val then 0 else 1) ≤ 2*i.val+2+2*(Descent.price r i+(tips u).card)

theorem paid (size : r.val+a+1=c) (hr : 4≤r.val) (arm : 2≤a)
    (first : First r u) (allow : Allow r a u) : Pay r a u := by
  obtain ⟨x,i,hx,hi⟩ := first.1
  let t := (tips u).card
  let b := 1
  let L : Fin d → ℕ := fun z => Sum.elim
    (fun j => if Descent.price r j≤1 then Descent.price r j else Descent.price r j+t)
    (fun _ => b) (u z)
  have zero : L x=0 := by
    simp only [L,hx,Sum.elim_inl,Descent.price];split_ifs <;> omega
  refine ⟨L,?_,?_⟩
  · intro z
    cases e : u z with
    | inl j =>
      simp only [L,e,Sum.elim_inl]
      by_cases low : j.val<r.val
      · simp only [Due,Sum.elim_inl,Descent.price,if_pos low];split_ifs <;> omega
      have h := allow z j e (by omega)
      simp only [Due,Sum.elim_inl,if_neg low]
      by_cases small : Descent.price r j ≤ 1
      · rw [if_pos small]
        unfold Descent.price at small ⊢
        split_ifs at * <;> omega
      · rw [if_neg small];exact h
    | inr w => simp [L,e,Due,b]
  intro z
  let S := univ.filter fun j => L j<L z
  change L z≤S.card
  by_cases small : L z≤1
  · by_cases nil : L z=0
    · omega
    exact small.trans (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
  cases e : u z with
  | inr w =>
    have lb : L z=b := by simp only [L,e,Sum.elim_inr]
    unfold b at lb;omega
  | inl j =>
    have high : L z=Descent.price r j+t := by
      simp only [L,e,Sum.elim_inl] at small ⊢
      split_ifs at * <;> omega
    have gt : 1<Descent.price r j := by
      simp only [L,e,Sum.elim_inl] at small
      split at small <;> omega
    let T := PathBelow r u (Descent.price r j)
    have dis : Disjoint T (tips u) := by
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      obtain ⟨l,ql,_⟩ := (mem_filter.mp hq).2
      have := (mem_filter.mp hq').2
      rw [ql] at this;contradiction
    have sub : T ∪ tips u ⊆ S := by
      intro q hq
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hq with path|w
      · obtain ⟨l,ql,lt⟩ := (mem_filter.mp path).2
        rw [high];simp only [L,ql,Sum.elim_inl];split_ifs <;> omega
      have wl : L q=b := by simp [L,(mem_filter.mp w).2]
      have bb : b=1 := rfl
      omega
    have bd := card_le_card sub
    rw [card_union_of_disjoint dis] at bd
    exact high.le.trans ((Nat.add_le_add_right (first.2.2 z j e) t).trans bd)

#print axioms paid

/-- Only the maximum of the requested path prices matters here. -/
theorem byPrice (size : r.val+a+1=c)
    (h : ∀ z i, u z=Sum.inl i → r.val≤ i.val →
      a≤r.val+2*(tips u).card ∨ 2*(Descent.price r i+1)≤r.val+2*(tips u).card) :
    Allow r a u := by
  intro z i e ge
  have := h z i e ge
  unfold Descent.price at *
  split_ifs at * <;> omega
#print axioms byPrice

/-- A sufficient alternative to checking the individual positions, valid
    for an unbounded number of leaves, with repetitions. -/
theorem uniform (size : r.val+a+1=c) (first : First r u)
    (room : min a (2*(d-(tips u).card)) ≤ r.val+2*(tips u).card) : Allow r a u := by
  apply byPrice size
  intro z i e _
  let S := univ \ tips u
  have total : S.card+(tips u).card=d := by
    simpa [S] using card_sdiff_add_card_eq_card (subset_univ (tips u))
  have path (z i) (e : u z=Sum.inl i) : z∈S := by simp [S,tips,e]
  have sub : PathBelow r u (Descent.price r i) ⊆ S.erase z := by
    intro j hj
    obtain ⟨k,jk,lt⟩ := (mem_filter.mp hj).2
    refine mem_erase.mpr ⟨?_,path j k jk⟩
    rintro rfl
    rw [e] at jk
    exact lt.ne (congrArg (Descent.price r) (Sum.inl.inj jk).symm)
  have bound := (first.2.2 z i e).trans (card_le_card sub)
  have := card_erase_add_one (path z i e)
  omega
#print axioms uniform
end BurrP1.Twin.Spine.Secure
