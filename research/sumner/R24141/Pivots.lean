import Repair
namespace Sumner.Seven.Repair
variable {V : Type}
private theorem bump (S : List V) (f : V → Nat) (p : V → Bool) :
    (S.map (fun x => f x + if p x then 1 else 0)).sum = (S.map f).sum + S.countP p := by
  induction S with
  | nil => simp
  | cons x S ih => simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]; omega

private theorem scores (R : V → V → Bool) (loop : ∀ x, R x x=false)
    (opp : ∀ x y, x≠y → R x y = !(R y x)) (S : List V) (nd : S.Nodup) :
    2*(S.map (fun x => S.countP (R x))).sum = S.length*(S.length-1) := by
  induction S with
  | nil => simp
  | cons x S ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have part := List.length_eq_countP_add_countP (R x) (l:=S)
    have rev : S.countP (fun y => decide (¬R x y=true)) = S.countP (fun y => R y x) := by
      apply List.countP_congr
      intro y hy
      have ne : y≠x := fun e => fresh (e ▸ hy)
      rw [opp y x ne]
      simp
    rw [rev] at part
    have ih' := ih tail
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.countP_cons,loop,
      Bool.false_eq_true,↓reduceIte,Nat.add_zero]
    rw [bump]
    cases eq : S.length with
    | zero => have e : S=[] := List.length_eq_zero_iff.mp eq; subst S; simp
    | succ n =>
      rw [eq] at ih' part
      simp only [Nat.succ_sub_one] at ih'
      simp only [Nat.add_sub_cancel] at *
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
      omega

private theorem sumCap (S : List V) (f : V → Nat) (k : Nat) (cap : ∀ x ∈ S, f x≤k) :
    (S.map f).sum ≤ S.length*k := by
  induction S with
  | nil => simp
  | cons x S ih =>
    have a := cap x (by simp)
    have b := ih (fun y hy => cap y (by simp [hy]))
    simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

/-- In a tournament at most 2k+1 vertices have outdegree at most k. -/
theorem lowScores (R : V → V → Bool) (loop : ∀ x, R x x=false)
    (opp : ∀ x y, x≠y → R x y = !(R y x)) (S : List V) (nd : S.Nodup) (k : Nat) :
    (S.filter (fun x => decide (S.countP (R x) ≤ k))).length ≤ 2*k+1 := by
  let A := S.filter (fun x => decide (S.countP (R x) ≤ k))
  have sub : A.Sublist S := List.filter_sublist
  have cap (x) (hx : x ∈ A) : A.countP (R x) ≤ k :=
    Nat.le_trans (sub.countP_le (p:=R x)) (of_decide_eq_true (List.mem_filter.mp hx).2)
  have cnt := scores R loop opp A (sub.nodup nd)
  have upper := sumCap A (fun x => A.countP (R x)) k cap
  change A.length ≤ _
  apply Classical.byContradiction
  intro no
  have strict := Nat.mul_lt_mul_of_pos_left (show 2*k<A.length-1 by omega) (show 0<A.length by omega)
  rw [Nat.mul_left_comm A.length 2 k] at strict
  omega

def direction {V : Type} (R : V → V → Bool) (dir : Bool) (x y : V) : Bool :=
  if dir then R x y else R y x

private theorem pivotCounts (R : V → V → Bool) (loop : ∀ x, R x x=false)
    (opp : ∀ x y, x≠y → R x y = !(R y x)) (S : List V) (nd : S.Nodup)
    (dir₁ dir₂ : Bool) (l r : Nat) (pl : 0<l) (pr : 0<r)
    (enough : 2*(l+r) ≤ S.length) :
    ∃ c ∈ S, (if dir₁=dir₂ then l+r else l) ≤ S.countP (direction R dir₁ c) ∧
      r ≤ S.countP (direction R dir₂ c) := by
  let small (d : Bool) (k : Nat) := S.filter fun x => decide (S.countP (direction R d x) ≤ k)
  have low (d : Bool) (k : Nat) : (small d k).length ≤ 2*k+1 :=
    lowScores (direction R d) (fun x => by cases d <;> exact loop x)
      (fun x y ne => by cases d; exact opp y x ne.symm; exact opp x y ne) S nd k
  apply Classical.byContradiction
  intro no
  by_cases same : dir₁=dir₂
  · subst dir₂
    have sub : S ⊆ small dir₁ (l+r-1) := by
      intro x hx
      apply List.mem_filter.mpr
      refine ⟨hx,decide_eq_true ?_⟩
      by_cases h : l+r ≤ S.countP (direction R dir₁ x)
      · exact False.elim (no ⟨x,hx,by simpa using h,by omega⟩)
      · omega
    have := nd.length_le_of_subset sub
    have := low dir₁ (l+r-1)
    -- A uniform request of l+r needs one more vertex than twice (l+r-1)+1.
    omega
  · have sub : S ⊆ small dir₁ (l-1) ++ small dir₂ (r-1) := by
      intro x hx
      apply List.mem_append.mpr
      by_cases h : l ≤ S.countP (direction R dir₁ x)
      · right; refine List.mem_filter.mpr ⟨hx,decide_eq_true ?_⟩
        by_cases h' : r ≤ S.countP (direction R dir₂ x)
        · exact False.elim (no ⟨x,hx,by simpa [same] using h,h'⟩)
        · omega
      · left; exact List.mem_filter.mpr ⟨hx,decide_eq_true (by omega)⟩
    have upper := nd.length_le_of_subset sub
    rw [List.length_append] at upper
    have := low dir₁ (l-1)
    have := low dir₂ (r-1)
    omega
private theorem pickTwo (L : List V) (nd : L.Nodup) (sz : 2≤L.length) :
    ∃ x y, x≠y ∧ x∈L ∧ y∈L := by
  match L with
  | x::y::_ => exact ⟨x,y,fun h => (List.nodup_cons.mp nd).1 (by simp [h]),by simp,by simp⟩
  | [] | [_] => simp_all
private theorem pickThree (L : List V) (nd : L.Nodup) (sz : 3≤L.length) :
    ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ x∈L ∧ y∈L ∧ z∈L := by
  match L with
  | x::y::z::_ =>
    have nx := (List.nodup_cons.mp nd).1
    have ny := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    exact ⟨x,y,z,fun h => nx (by simp [h]),fun h => nx (by simp [h]),
      fun h => ny (by simp [h]),by simp,by simp,by simp⟩
  | [] | [_] | [_,_] => simp_all

theorem pools (R : V → V → Bool) (loop : ∀ x, R x x=false)
    (opp : ∀ x y, x≠y → R x y = !(R y x)) (S : List V) (nd : S.Nodup)
    (b d : Bool) (l r : Nat) (pl : 0<l) (pr : 0<r) (size : 2*(l+r)≤S.length) :
    ∃ c ∈ S, ∃ L K : List V, L.Nodup ∧ K.Nodup ∧ l≤L.length ∧ r≤K.length ∧
      (∀ x ∈ L, x ∈ S ∧ direction R b c x=true) ∧
      (∀ x ∈ K, x ∈ S ∧ direction R d c x=true) ∧ (∀ x ∈ L, x ∉ K) := by
  obtain ⟨c,hc,lb,rb⟩ := pivotCounts R loop opp S nd b d l r pl pr size
  let A := S.filter (direction R b c)
  let B := S.filter (direction R d c)
  have na : A.Nodup := List.filter_sublist.nodup nd
  have nb : B.Nodup := List.filter_sublist.nodup nd
  rw [List.countP_eq_length_filter] at lb rb
  by_cases eq : b=d
  · subst d
    have len : l+r≤A.length := by simpa using lb
    have parts : (A.take l ++ A.drop l).Nodup := by rwa [List.take_append_drop]
    obtain ⟨nl,nr,dis⟩ := List.nodup_append.mp parts
    exact ⟨c,hc,A.take l,A.drop l,nl,nr,by simp; omega,by simp; omega,
      fun _ hx => List.mem_filter.mp (List.mem_of_mem_take hx),
      fun _ hx => List.mem_filter.mp (List.mem_of_mem_drop hx),
      fun x hx h => dis x hx x h rfl⟩
  · refine ⟨c,hc,A,B,na,nb,by simpa [eq] using lb,rb,
      fun _ hx => List.mem_filter.mp hx,fun _ hx => List.mem_filter.mp hx,?_⟩
    intro x hx hy
    have e := (List.mem_filter.mp hx).2
    have f := (List.mem_filter.mp hy).2
    by_cases xc : x=c
    · subst x; cases b <;> simp [direction,loop] at e
    · have rev := opp x c xc
      cases b <;> cases d <;> simp_all [direction]
/-- Ten high-degree vertices suffice for the five-vertex seed with a safe middle triple. -/
theorem safeFiveOfTen (R : V → V → Bool) (loop : ∀ x, R x x=false)
    (opp : ∀ x y, x≠y → R x y = !(R y x)) (S : List V) (nd : S.Nodup)
    (sz : 10≤S.length) (b₀ b₁ b₂ b₃ : Bool) :
    ∃ a b c d e, [a,b,c,d,e].Nodup ∧ (∀ x ∈ [a,b,c,d,e], x ∈ S) ∧
      Step (fun x y => R x y=true) b₀ a b ∧ Step (fun x y => R x y=true) b₁ b c ∧
      Step (fun x y => R x y=true) b₂ c d ∧ Step (fun x y => R x y=true) b₃ d e ∧
      ¬ Bad (fun x y => R x y=true) b c d := by
  obtain ⟨c,hc,L,K,nl,nk,lc,kc,hl,hk,dis⟩ :=
    pools R loop opp S nd (!b₁) b₂ 2 3 (by decide) (by decide) sz
  have asym (x y) (h : R x y=true) : ¬R y x=true := by
    by_cases e : x=y
    · subst y; simp [loop] at h
    · rw [opp y x (Ne.symm e),h]; decide
  have tour (x y) (e : x≠y) : R x y=true ∨ R y x=true := by
    rw [opp x y e]; cases R y x <;> decide
  have left (x) (hx : x∈L) := (hl x hx).2
  have right (x) (hx : x∈K) := (hk x hx).2
  obtain ⟨a,b,d,e,nd',ha,hb,hd,he,ab,bc,cd,de,safe⟩ :=
    safePath (fun x y => R x y=true) asym tour (fun x => x∈L) (fun x => x∈K) dis c
      (fun h => by have := left c h; cases b₁ <;> simp [direction,loop] at this)
      (fun h => by have := right c h; cases b₂ <;> simp [direction,loop] at this)
      b₀ b₁ b₂ b₃ (fun x hx => by have h := left x hx; cases b₁ <;> exact h)
      (fun x hx => by have h := right x hx; cases b₂ <;> exact h)
      (pickTwo L nl lc) (pickThree K nk kc)
  refine ⟨a,b,c,d,e,nd',?_,ab,bc,cd,de,safe⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (hl _ ha).1
  · exact (hl _ hb).1
  · exact hc
  · exact (hk _ hd).1
  · exact (hk _ he).1

#print axioms lowScores
#print axioms safeFiveOfTen
end Sumner.Seven.Repair
