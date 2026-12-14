import JumpSource
namespace BurrP1.Twin.Spine.Arm
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

-- Retain an arm of length L above the pivot. The spare successor may be above the pivot.
def Candidate (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (v : V) : Prop :=
  f v ≤ 2*r.val ∧ ∃ (p : Fin c → V) (w : V), p r=v ∧ 0 < f w ∧ f w ≤ r.val+c-1 ∧ (∀ i, f (p i) ≤ r.val+i.val) ∧
    (∀ j, 0 < f (p j)) ∧ (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
    (∀ j, p j ≠ w) ∧ (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A v w

set_option maxHeartbeats 1600000 in
theorem switch (A : V → V → Prop) {f : V → ℕ} (ok : Wide.Good A f)
    (r : Fin c) (len : c=r.val+1+L) (p : Fin c → V)
    (mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j))
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i)) (lim : f (p r) ≤ 2*r.val)
    (ceil : ∀ i, f (p i) ≤ r.val+i.val)
    (z' j : Fin c) (early : j.val < r.val) (far : j.val+L<z'.val) (enough : r.val < f (p j)) (e : A (p j) (p z')) :
    Candidate A f r (p j) := by
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro z a
    refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨v,g,k⟩ := (ok z b).1
    exact ⟨v,g,by omega⟩
  obtain ⟨q,qx,qr,qe⟩ := traceRank _ _ _ _ valid (f (p j)-1) (p j) (by omega)
  let u (i : Fin c) : Fin c := ⟨j.val+(i.val-r.val),by omega⟩
  let z := fun i : Fin c =>
    if i.val ≤ r.val then q (f (p j)-1-r.val+i.val) else p (u i)
  have low (i : Fin c) (a : i.val ≤ r.val) :
      f (z i)=f (p j)-1-r.val+i.val+1 := by
    unfold z;rw [if_pos a,qr _ (by omega)]
  have high (i : Fin c) (a : r.val ≤ i.val) : z i=p (u i) := by
    unfold z
    split
    · rw [show f (p j)-1-r.val+i.val=f (p j)-1 by omega,qx,
        show u i=j by apply Fin.ext;dsimp [u];omega]
    rfl
  have up := mono j r (by omega)
  have mid (i : Fin c) (a : r.val < i.val) : f (p j) < f (z i) := by
    rw [high i a.le]
    exact mono _ _ (by dsimp [u];omega)
  have lt' := mono j z' (by omega)
  refine ⟨by omega,z,p z',?_,by omega,by have := ceil z';omega,?_,?_,?_,?_,?_,e⟩
  · rw [high r le_rfl,show u r=j by apply Fin.ext;dsimp [u];omega]
  · intro i
    by_cases h : i.val ≤ r.val
    · rw [low i h];have := ceil j;omega
    rw [high i (by omega)];exact (ceil (u i)).trans (by dsimp [u];omega)
  · intro i
    by_cases b : i.val ≤ r.val
    · rw [low i b];omega
    have := mid i (by omega);omega
  · intro i k lt
    by_cases b : k.val ≤ r.val
    · rw [low k b,low i (by omega)];omega
    by_cases a : i.val ≤ r.val
    · rw [low i a];have := mid k (by omega);omega
    rw [high i (by omega),high k (by omega)]
    exact mono _ _ (by dsimp [u];omega)
  · intro i eq
    have lt : f (z i) < f (p z') := by
      by_cases b : i.val ≤ r.val
      · rw [low i b];omega
      rw [high i (by omega)]
      exact mono _ _ (by dsimp [u];omega)
    exact lt.ne (congrArg f eq)
  intro i k eq
  by_cases b : k.val ≤ r.val
  · unfold z
    rw [if_pos b,if_pos (by omega),← eq,← Nat.add_assoc]
    exact qe _ (by omega)
  rw [high k (by omega),high i (by omega)]
  exact path _ _ (by dsimp [u];omega)

noncomputable def core (r : Fin c) (p : Fin c → V) (w : V) :=
  insert w ((univ.filter fun i : Fin c => i.val ≤ r.val).image p)


theorem ranked (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (len : c=r.val+1+L) (pos : 0 < r.val) (_arm : 0 < L)
    (f : V → ℕ) (ok : Wide.Stage A m s f) (reach : ∃ v, c+r.val-1 ≤ f v) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ j, p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      0 < f w ∧ f w ≤ r.val+c-1 ∧
      (∀ i, f (p i) ≤ r.val+i.val) ∧ (∀ i, 0 < f (p i)) ∧
      (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
      Function.Injective (f ∘ p) ∧
      ∀ j K, j.val+L<K.val → A (p j) (p K) → f (p j) ≤ r.val := by
  let S := univ.filter (Candidate A f r)
  have ex : S.Nonempty := by
    obtain ⟨p,w,_,sep,path,br,bd,wp,wh,mono,_⟩ := Jump.forkTrace A ok.path r pos reach
    exact ⟨p r,mem_filter.mpr ⟨mem_univ _,(bd r).2.1.trans (by omega),p,w,rfl,wp,by omega,
      fun i => (bd i).2.1.trans (by omega),fun j => (bd j).1,mono,sep,path,br⟩⟩
  obtain ⟨x,hx,mn⟩ := S.exists_min_image f ex
  obtain ⟨top,p,w,eq,wp,wh,ceil,positive,mono,sep,path,branch⟩ := (mem_filter.mp hx).2
  subst x
  have pi : Function.Injective (f ∘ p) := by
    intro i j h
    change f (p i)=f (p j) at h
    rcases lt_trichotomy i.val j.val with b|b|b
    · exact False.elim ((mono i j b).ne h)
    · exact Fin.ext b
    exact False.elim ((mono j i b).ne h.symm)
  refine ⟨p,w,Function.Injective.of_comp pi,sep,path,branch,wp,wh,ceil,positive,mono,pi,?_⟩
  intro j K far e
  by_contra! no
  have hit : p j ∈ S := mem_filter.mpr ⟨mem_univ _,switch A ok.path r len p mono path top ceil K j
    (by omega) far no e⟩
  exact (mono j r (by omega)).not_ge (mn _ hit)
#print axioms ranked

-- Count before the vertices preceding K and the spare tip are charged.
noncomputable def prefixSet (K : Fin c) (p : Fin c → V) :=
  (univ.filter fun i : Fin c => i.val ≤ K.val).image p

set_option maxHeartbeats 2300000 in
theorem interior (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r K : Fin c) (pos : 0 < K.val) (arm : 0 < L)
    (f : V → ℕ) (ok : Wide.Stage A m s f) (p : Fin c → V)
    (ceil : ∀ i, f (p i) ≤ r.val+i.val) (positive : ∀ i, 0 < f (p i))
    (mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j))
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i)) (pi : Function.Injective (f ∘ p))
    (back : ∀ j K, j.val+L<K.val → A (p j) (p K) → f (p j) ≤ r.val) :
    2*m+3 ≤ 2*(inc A univ (p K) \ prefixSet K p).card+r.val+K.val+L := by
  obtain ⟨t,_,lt,cnt⟩ := ok.safe (p K) (positive K)
  let B := (univ.filter fun i : Fin c => i.val ≤ K.val).image p
  let I := inc A (pool f t) (p K)
  let U := inc A univ (p K) \ B
  let J := I ∩ B
  let b : Fin c := ⟨K.val-1,by omega⟩
  have bv : b.val+1=K.val := by dsimp [b];omega
  have which (v) (h : v ∈ J) : ∃ j, p j=v ∧ j.val < b.val ∧ t < f (p j) ∧
      (f (p j) ≤ r.val ∨ K.val ≤ j.val+L) := by
    obtain ⟨g,k⟩ := mem_inter.mp h
    obtain ⟨l,e⟩ := mem_filter.mp g
    obtain ⟨j,hj,rfl⟩ := mem_image.mp k
    have jr : j ≠ K := by rintro rfl;exact ori _ _ e e
    have jb : j ≠ b := by rintro rfl;exact ori _ _ (path _ _ bv) e
    have := (mem_filter.mp hj).2
    have early : j.val < b.val := by
      have a : j.val ≠ K.val := fun eq => jr (Fin.ext eq)
      have z : j.val ≠ b.val := fun eq => jb (Fin.ext eq)
      omega
    refine ⟨j,rfl,early,(mem_filter.mp l).2.resolve_left (positive j).ne',?_⟩
    by_contra! no
    exact no.1.not_ge (back j K (by omega) e)
  have fi : Set.InjOn f J := by
    intro v hv u hu eq
    obtain ⟨j,rfl,_⟩ := which _ hv
    obtain ⟨k,rfl,_⟩ := which _ hu
    exact congrArg p (pi eq)
  have strict : J.card ≤ K.val-1 := by
    let D := univ.filter fun j : Fin c => j.val < b.val
    have sub : J ⊆ D.image p := by
      intro v hv
      obtain ⟨j,rfl,h,_⟩ := which _ hv
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    have bound : D.image Fin.val ⊆ range b.val := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (mem_filter.mp hj).2
    have u := (card_le_card sub).trans card_image_le
    have v := card_le_card bound
    rw [card_image_of_injective _ Fin.val_injective,card_range] at v
    omega
  have cap : J.card ≤ r.val-t+(L-1) := by
    let D := univ.filter fun j : Fin c => K.val ≤ j.val+L ∧ j.val < b.val
    have sub : J.image f ⊆ Ioc t r.val ∪ D.image (f ∘ p) := by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      obtain ⟨j,rfl,u,lo,hi⟩ := which _ hz
      rcases hi with h|h
      · exact mem_union_left _ (mem_Ioc.mpr ⟨lo,h⟩)
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h,u⟩,rfl⟩)
    have bound : D.image Fin.val ⊆ Ico (K.val-L) b.val := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      have := (mem_filter.mp hj).2
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have u := (card_le_card sub).trans (card_union_le _ _)
    rw [card_image_of_injOn fi,Nat.card_Ioc] at u
    have v := card_le_card bound
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at v
    have w' : (D.image (f ∘ p)).card ≤ D.card := card_image_le
    omega
  have ub := ceil K
  have upper : J.card ≤ r.val+K.val-1-t := by
    have sub : J.image f ⊆ Ioc t (r.val+K.val-1) := by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      obtain ⟨j,rfl,u,lo,_⟩ := which _ hz
      have := mono j K (by omega)
      exact mem_Ioc.mpr ⟨lo,by omega⟩
    have := card_le_card sub
    rwa [card_image_of_injOn fi,Nat.card_Ioc] at this
  have bill : 2*J.card+t+2 ≤ r.val+K.val+L := by omega
  have sub : I \ B ⊆ U := sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
  have := card_le_card sub
  have size : (I \ B).card + J.card = I.card := card_sdiff_add_card_inter I B
  change 2*m+1 ≤ 2*I.card+t at cnt
  change 2*m+3 ≤ 2*U.card+r.val+K.val+L
  omega
#print axioms interior

theorem stock (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (len : c=r.val+1+L) (pos : 0 < r.val) (arm : 0 < L)
    (f : V → ℕ) (ok : Wide.Stage A m s f) (reach : ∃ v, c+r.val-1 ≤ f v) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ j, p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      2*m+3 ≤ 2*(inc A univ (p r) \ core r p w).card+2*r.val+L ∧
      ∀ K : Fin c, K.val+1=c →
      2*m+1 ≤ 2*(inc A univ (p K) \ insert w (univ.image p)).card+2*r.val+2*L := by
  obtain ⟨p,w,gi,sep,path,br,wp,wh,ceil,positive,mono,pi,back⟩ := ranked A r len pos arm f ok reach
  refine ⟨p,w,gi,sep,path,br,?_,?_⟩
  · have h := interior A ori r r pos arm f ok p ceil positive mono path pi back
    have sub : inc A univ (p r) \ prefixSet r p ⊆ inc A univ (p r) \ core r p w := by
      intro v hv
      obtain ⟨a,b⟩ := mem_sdiff.mp hv
      refine mem_sdiff.mpr ⟨a,fun bad => ?_⟩
      rcases mem_insert.mp bad with e|e
      · subst v;exact ori _ _ br (mem_filter.mp a).2
      exact b e
    have := card_le_card sub
    omega
  intro K last
  have h := interior A ori r K (by omega) arm f ok p ceil positive mono path pi back
  have sub : inc A univ (p K) \ prefixSet K p ⊆ insert w (inc A univ (p K) \ insert w (univ.image p)) := by
    intro v hv
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    by_cases eq : v=w
    · exact mem_insert.mpr (.inl eq)
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨a,fun bad => ?_⟩)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ((mem_insert.mp bad).resolve_left eq)
    exact b (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,by omega⟩,rfl⟩)
  have := (card_le_card sub).trans (card_insert_le _ _)
  omega
#print axioms switch
#print axioms stock
end BurrP1.Twin.Spine.Arm
