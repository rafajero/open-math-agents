import PeakSeries

/- CrookBack -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c l m n s : ℕ}

-- At rank r+b the loss is governed by b, not by the length r of the lower arm.
-- Reserve one leaf z for the new tip before selecting the upper interval.
set_option maxHeartbeats 2200000 in
theorem offTip (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (arm : 0<a)
    (budget : c+(l+1)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (b : ℕ) (fit : l+fee b ≤ a) (room : r.val+1+a+(l+fee b-1) ≤ n)
    (p : Fin n → V) (R : Fin n) (same : R.val=r.val)
    (rank : ∀ i, f (p i)=b+i.val)
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i))
    (bp : 0<b) (w z : V) (edge : A (p R) w) (leaf : A z w)
    (noW : ∀ i, p i ≠ w) (noZ : ∀ i, p i ≠ z) :
    ContainsSubdigraph D (Relay.target r l 1) := by
  have pi : Function.Injective (f ∘ p) := by
    intro i j e
    change f (p i)=f (p j) at e
    rw [rank,rank] at e
    exact Fin.ext (by omega)
  let u (i : Fin (R.val+1)) := (⟨i.val,by omega⟩ : Fin n)
  let P := p ∘ u
  have inj : Function.Injective (f ∘ P) :=
    pi.comp (show Function.Injective u from fun _ _ e => Fin.ext (congrArg (@Fin.val n) e))
  have ub (i) : 0 < f (P i) ∧ f (P i) ≤ R.val+1+b-1 := by
    change 0 < f (p (u i)) ∧ f (p (u i)) ≤ R.val+1+b-1
    rw [rank]; dsimp [u]; omega
  have incl (i : Fin n) (h : i.val ≤ R.val) : p i ∈ univ.image P :=
    mem_image.mpr ⟨⟨i.val,by omega⟩,mem_univ _,rfl⟩
  let y : Fin n := ⟨R.val-1,by omega⟩
  let v : Fin n := ⟨R.val-2,by omega⟩
  have ry : y.val+1=R.val := by dsimp [y]; omega
  have yv : v.val+1=y.val := by dsimp [v]; omega
  have cnt := (Jump.inside A ori f ok.safe P inj ub (p R) (p y) (p v) w
    (incl R le_rfl) (incl y (by omega)) (incl v (by omega)) (path _ _ ry)
    (by rw [rank,rank]; omega) (by rw [rank,rank]; omega)
    (a:=a+l+1) (d:=0) (by omega)).2 edge
  let U : Finset V := {z}
  let L := inc (clearOf A U) univ (p R) \ Arm.prefixSet R p
  have split : inc A univ (p R) \ insert w (univ.image P) ⊆ L ∪ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact mem_union_right _ h
    obtain ⟨hx,out⟩ := mem_sdiff.mp hx
    refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,h⟩,?_⟩)
    intro old
    obtain ⟨i,hi,rfl⟩ := mem_image.mp old
    exact out (mem_insert_of_mem (incl i (mem_filter.mp hi).2))
  have stock : a+l ≤ L.card+fee b := by
    have u1 : U.card=1 := card_singleton z
    have := (card_le_card split).trans (card_union_le _ _)
    unfold fee; omega
  have pe (i j) (e : i.val+1=j.val) : clearOf A U (p j) (p i) :=
    ⟨path _ _ e,fun h => noZ j (mem_singleton.mp h)⟩
  have ip : Function.Injective p := Function.Injective.of_comp pi
  obtain ⟨h,hi,hr,_,_,arcs,slots⟩ := sectionOf (clearOf A U) r R len arm
    (j:=0) (by omega) fit (by omega) p ip pe stock
  refine finish D A ori sub r (p ∘ h) w (ip.comp hi) (fun _ => noW _)
    (fun i j e => (arcs i j e).1) (by rw [Function.comp_apply,hr]; exact edge) U ?_ ?_ ?_
  · intro x hx
    obtain rfl : x=z := mem_singleton.mp hx
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,leaf⟩,?_⟩
    intro mem
    obtain ⟨i,_,eq⟩ := mem_image.mp mem
    exact noZ (h i) eq
  · exact (card_singleton z).ge
  rw [Function.comp_apply,hr]
  apply slots.trans
  apply card_le_card
  intro x hx
  obtain ⟨hx,free⟩ := mem_sdiff.mp hx
  obtain ⟨arc,no⟩ := (mem_filter.mp hx).2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arc⟩,fun u =>
    (mem_union.mp u).elim no (fun h' => free (mem_union_right _ h'))⟩
#print axioms offTip

-- Pivot at g h, use g K as the new tip and its immediate predecessor as its leaf.
-- The descending tail is retraced, so only the ranks from g h upwards matter.
set_option maxHeartbeats 2200000 in
theorem back (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (pl : 1 ≤ l)
    (budget : c+(l+1)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (g : Fin n → V) (rank : ∀ i, f (g i)=r.val+i.val)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i))
    (h K : Fin n) (ph : 1 ≤ h.val) (fit : l+fee h.val ≤ a)
    (room : h.val+a+(l+fee h.val-1)<K.val) (more : K.val+1<n) (e : A (g h) (g K)) :
    ContainsSubdigraph D (Relay.target r l 1) := by
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro x _; refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨y,xy,z⟩ := (ok.path x b).1
    exact ⟨y,xy,by omega⟩
  obtain ⟨q,qh,qr,qe⟩ := traceRank _ _ _ _ valid (h.val-1+r.val) (g h) (by rw [rank]; omega)
  let N := r.val+(K.val-h.val)
  have nr : r.val+1+a+(l+fee h.val-1) ≤ N := by unfold N; omega
  let R : Fin N := ⟨r.val,by omega⟩
  let u (i : Fin N) : Fin n := ⟨h.val+(i.val-r.val),by unfold N at i; omega⟩
  let p (i : Fin N) := if i.val ≤ r.val then q (h.val-1+i.val) else g (u i)
  have low (i : Fin N) (sm : i.val ≤ r.val) : p i=q (h.val-1+i.val) := if_pos sm
  have pivot : p R=g h := (low R le_rfl).trans qh
  have high (i : Fin N) (big : r.val ≤ i.val) : p i=g (u i) := by
    rcases big.eq_or_lt with eq|lt
    · rw [show i=R by exact Fin.ext eq.symm,pivot]
      rw [show u R=h by apply Fin.ext;dsimp [u,R];omega]
    exact if_neg (not_le.mpr lt)
  have rp (i : Fin N) : f (p i)=h.val+i.val := by
    by_cases sm : i.val ≤ r.val
    · rw [low i sm,qr _ (by omega)]; omega
    rw [high i (by omega),rank]; dsimp [u]; omega
  have pe (i j : Fin N) (eq : i.val+1=j.val) : A (p j) (p i) := by
    by_cases lo : j.val ≤ r.val
    · rw [low j lo,low i (by omega),← eq,← Nat.add_assoc]
      exact qe _ (by omega)
    rw [high i (by omega),high j (by omega)]
    exact path _ _ (by dsimp [u]; omega)
  let Z : Fin n := ⟨K.val+1,more⟩
  have before (i : Fin N) : f (p i)<f (g K) := by
    rw [rp,rank];unfold N at i;omega
  refine offTip D A ori sub r pos len (by omega) budget f ok h.val fit nr p R rfl rp pe ph
    (g K) (g Z) (by rw [pivot];exact e) (path _ _ rfl) ?_ ?_
  · intro i eq
    exact (before i).ne (congrArg f eq)
  intro i eq
  have lt := before i
  rw [eq,rank,rank] at lt
  dsimp [Z] at lt;omega
#print axioms back

end BurrP1.Twin.Spine.Crook

/- CrookStock -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c l m n s : ℕ}

-- Earlier backward arcs would furnish a complete copy by switching the fork.
-- Charge index 0 only if the cutoff is below r. The cost is absorbed when lo ≥ 2.
set_option maxHeartbeats 2800000 in
theorem stockZero (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (pl : 1 ≤ l)
    (budget : c+(l+1)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (g : Fin n → V) (rank : ∀ i, f (g i)=r.val+i.val)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i))
    (K : Fin n) (lo : ℕ) (start : 1 ≤ lo) (left : lo+2 ≤ K.val)
    (fit : l+Drift.fee (lo-1) ≤ a)
    (reach : lo=1 ∨ lo-1+a+(l+Drift.fee (lo-1)-1)<K.val)
    (more : K.val+1<n) (miss : ¬ ContainsSubdigraph D (Relay.target r l 1)) :
    2*m+1 ≤ 2*(inc A univ (g K) \ Arm.prefixSet K g).card +
      (K.val-1-lo) + (r.val+K.val-2) + (2-lo) := by
  obtain ⟨q,_,below,cnt⟩ := ok.safe (g K) (by rw [rank]; omega)
  rw [rank] at below
  let I := inc A (pool f q) (g K)
  let J := I ∩ Arm.prefixSet K g
  let ix := univ.filter fun i : Fin n => i.val ≤ K.val ∧ g i ∈ I
  have size : J.card ≤ ix.card := by
    have incl : J ⊆ ix.image g := by
      intro v hv
      obtain ⟨a,b⟩ := mem_inter.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp b
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,a⟩,rfl⟩
    exact (card_le_card incl).trans card_image_le
  have spec (i : Fin n) (hi : i ∈ ix) :
      i.val+2 ≤ K.val ∧ q<r.val+i.val ∧ (i.val=0 ∨ lo ≤ i.val) := by
    obtain ⟨p,mem⟩ := (mem_filter.mp hi).2
    obtain ⟨poolmem,e⟩ := mem_filter.mp mem
    have ne : i.val ≠ K.val := by
      intro eq
      rw [Fin.ext eq] at e
      exact ori _ _ e e
    have far : i.val+1 ≠ K.val := fun eq => ori _ _ e (path _ _ eq)
    refine ⟨by omega,?_,?_⟩
    · have h := (mem_filter.mp poolmem).2
      rw [rank] at h; omega
    by_contra! bad
    have le : Drift.fee i.val ≤ Drift.fee (lo-1) := by unfold Drift.fee;omega
    exact miss (back D A ori sub r pos len pl budget f ok g rank path i K
      (by omega) (by omega) (by omega) more e)
  have icard : (ix.image Fin.val).card=ix.card := card_image_of_injective _ Fin.val_injective
  have bill : 2*J.card+q ≤ (K.val-1-lo)+(r.val+K.val-2)+(2-lo) := by
    by_cases low : q<r.val
    · have sublo : ix.image Fin.val ⊆ insert 0 (Ico lo (K.val-1)) := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        have h := spec i hi
        exact mem_insert.mpr (h.2.2.imp_right (fun p => mem_Ico.mpr ⟨p,by omega⟩))
      have sz := (card_le_card sublo).trans (card_insert_le _ _)
      rw [icard,Nat.card_Ico] at sz
      omega
    have sublo : ix.image Fin.val ⊆ Ico lo (K.val-1) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have h := spec i hi
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have subq : ix.image Fin.val ⊆ Ico (q+1-r.val) (K.val-1) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have h := spec i hi
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have sz := card_le_card sublo
    have sq := card_le_card subq
    rw [icard,Nat.card_Ico] at sz sq
    omega
  have diff := card_sdiff_add_card_inter I (Arm.prefixSet K g)
  have free := card_le_card (show I \ Arm.prefixSet K g ⊆ inc A univ (g K) \ Arm.prefixSet K g from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change 2*m+1 ≤ 2*I.card+q at cnt
  change _ + J.card = _ at diff
  omega
#print axioms stockZero

end BurrP1.Twin.Spine.Crook

/- CrookShift -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c l m n s : ℕ}

-- If w had no predecessor outside the initial c positions, the last hit in
-- the search range would leave at least one predecessor below the shifted tail.
-- The backward switch bound supplies the other leaves at the new fork.
set_option maxHeartbeats 2400000 in
theorem shifted (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (pl : 1 ≤ l)
    (budget : c+(l+1)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (g : Fin n → V) (rank : ∀ i, f (g i)=r.val+i.val)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i))
    (long : n=r.val+1+2*a+2*(l+1))
    (w : V) (sep : ∀ i, g i ≠ w) (R : Fin n) (idx : R.val=r.val)
    (br : A (g R) w) (L : ℕ) (lim : L ≤ a) (deg : c+1 ≤ (inc A univ w).card+L)
    (conds : ∀ j : ℕ, j≤L → ∃ lo p : ℕ, 1≤lo ∧ lo+2≤r.val+j ∧
      l+fee (lo-1) ≤ a ∧ (lo=1 ∨ lo-1+a+(l+fee (lo-1)-1)<r.val+j) ∧
      l+p≤a ∧ j+(l+p-1)≤a+2*(l+1) ∧
      2*(a+l)+(r.val+j-1-lo)+(r.val+(r.val+j)-2)+(2-lo) ≤ 2*m+2+2*p)
    (miss : ¬ ContainsSubdigraph D (Relay.target r l 1)) :
    ∃ z, A z w ∧ ∀ i : Fin n, i.val<c → g i ≠ z := by
  by_contra none
  let u (i : Fin c) : Fin n := ⟨i.val,by omega⟩
  let P := g ∘ u
  have edge : A (P r) w := by
    rw [show P r=g R by change g (u r)=g R; rw [show u r=R by apply Fin.ext; exact idx.symm]]
    exact br
  have full : inc A univ w ⊆ univ.image P := by
    intro z hz
    by_contra out
    apply none
    refine ⟨z,(mem_filter.mp hz).2,?_⟩
    intro i hi eq
    exact out (mem_image.mpr ⟨⟨i.val,hi⟩,mem_univ _,eq⟩)
  obtain ⟨i,low,high,hit,cnt⟩ := lastHit A r P w edge L (by omega)
  let j := i.val-r.val
  let K := u i
  have val : K.val=r.val+j := by unfold j K;dsimp [u];omega
  have jl : j ≤ L := by unfold j;omega
  obtain ⟨lo,p,one,left,fit,reach,good,room,bill⟩ := conds j jl
  have raw := stockZero D A ori sub r pos len pl budget f ok g rank path K lo one
    (by omega) fit (by omega) (by omega) miss
  have stock : a+l ≤ (inc A univ (g K) \ Arm.prefixSet K g).card+p := by omega
  let U := inc A univ w ∩ (univ.filter fun z : Fin c => z.val+r.val < i.val).image P
  have big : 1 ≤ U.card := by
    change (inc A univ w).card + L ≤ c+(inc A univ w \ univ.image P).card+U.card at cnt
    rw [sdiff_eq_empty_iff_subset.mpr full,card_empty] at cnt
    omega
  have gi : Function.Injective g := by
    intro i j eq
    have v := congrArg f eq
    rw [rank,rank] at v
    exact Fin.ext (by omega)
  apply miss
  refine changeFork D A ori sub r K len (by omega) val good (by omega)
    g gi path stock w sep hit U big inter_subset_left ?_
  intro x hx
  obtain ⟨z,hz,eq⟩ := mem_image.mp (mem_inter.mp hx).2
  have small := (mem_filter.mp hz).2
  exact ⟨u z,by dsimp [u,j];omega,eq⟩
#print axioms shifted

end BurrP1.Twin.Spine.Crook

/- CrookWindow -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c l n : ℕ}

-- Use exactly the upper interval [b,b+a), reserving z for the tip.
set_option maxHeartbeats 1700000 in
theorem interval (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (len : c=r.val+1+a) (_arm : 0<a)
    (g : Fin n → V) (gi : Function.Injective g)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i))
    (w : V) (sep : ∀ i, g i ≠ w) (R : Fin n) (idx : R.val=r.val)
    (br : A (g R) w) (q : ℕ → V) (b : ℕ) (fit : r.val+1+a+b≤n)
    (eq : ∀ (i : ℕ) (j : Fin n), j.val=r.val+1+i → q i=g j)
    (hit : A (q b) (g R)) (z : V) (az : A z w)
    (off : z ∉ Arm.prefixSet R g) (away : z ∉ (Ico b (b+a)).image q)
    (stock : l ≤ (inc A univ (g R) \ (Arm.prefixSet R g ∪ (Ico b (b+a)).image q ∪ {z})).card) :
    ContainsSubdigraph D (Relay.target r l 1) := by
  let h (j : Fin c) : Fin n := ⟨if j.val ≤ r.val then j.val else j.val+b,by split <;> omega⟩
  have hr : h r=R := Fin.ext (by dsimp [h];split <;> omega)
  have hi : Function.Injective h := by
    intro i j he
    have e := congrArg Fin.val he
    apply Fin.ext
    dsimp [h] at e
    split_ifs at e <;> omega
  have pe (i j : Fin c) (step : i.val+1=j.val) : A ((g ∘ h) j) ((g ∘ h) i) := by
    by_cases edge : i=r
    · subst i
      rw [Function.comp_apply,Function.comp_apply,hr,← eq b (h j) (by dsimp [h];split <;> omega)]
      exact hit
    have ne : i.val ≠ r.val := fun v => edge (Fin.ext v)
    exact path _ _ (by dsimp [h];split_ifs <;> omega)
  have usePath : univ.image (g ∘ h) ⊆ Arm.prefixSet R g ∪ (Ico b (b+a)).image q := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    by_cases lo : j.val ≤ r.val
    · exact mem_union_left _ (mem_image.mpr ⟨h j,mem_filter.mpr ⟨mem_univ _,
        by dsimp [h];rw [if_pos lo];omega⟩,rfl⟩)
    let i := b+(j.val-(r.val+1))
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_Ico.mpr (by unfold i;omega),
      eq i (h j) (by dsimp [i,h];rw [if_neg lo];omega)⟩)
  refine Drift.finish D A ori sub r (g ∘ h) w (gi.comp hi) (fun _ => sep _) pe
    (by rw [Function.comp_apply,hr];exact br) {z} ?_ (card_singleton z).ge ?_
  · intro x hx
    obtain rfl := mem_singleton.mp hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,az⟩,
      fun h' => (mem_union.mp (usePath h')).elim off away⟩
  rw [Function.comp_apply,hr,union_comm]
  exact stock.trans (card_le_card (sdiff_subset_sdiff Subset.rfl (union_subset_union usePath Subset.rfl)))
#print axioms interval
end BurrP1.Twin.Spine.Crook

/- CrookSpread -/
namespace BurrP1.Twin.Spine.Crook
open Finset
open scoped Classical
variable {V : Type} {a l N P : ℕ}

theorem ordered (S : Finset ℕ) (big : l<S.card) :
    ∃ b ∈ S, (S ∩ range b).card=l := by
  let C := S.filter fun b => l ≤ (S ∩ range b).card
  obtain ⟨z,hz,top⟩ := S.exists_max_image id (card_pos.mp (by omega))
  have hi : S.erase z ⊆ S ∩ range z := by
    intro i h
    obtain ⟨n,k⟩ := mem_erase.mp h
    exact mem_inter.mpr ⟨k,mem_range.mpr (lt_of_le_of_ne (top _ k) n)⟩
  have := card_erase_add_one hz
  have := card_le_card hi
  obtain ⟨b,hb,low⟩ := C.exists_min_image id ⟨z,mem_filter.mpr ⟨hz,by omega⟩⟩
  obtain ⟨hh,q⟩ := mem_filter.mp hb
  refine ⟨b,hh,le_antisymm ?_ q⟩
  by_contra! h
  obtain ⟨i,u,mx⟩ := (S ∩ range b).exists_max_image id (card_pos.mp (by omega))
  have sub : (S ∩ range b).erase i ⊆ S ∩ range i := by
    intro j k
    obtain ⟨ne,m⟩ := mem_erase.mp k
    exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_range.mpr (lt_of_le_of_ne (mx _ m) ne)⟩
  have := card_le_card sub
  have := card_erase_add_one u
  exact (mem_range.mp (mem_inter.mp u).2).not_ge
    (low _ (mem_filter.mpr ⟨(mem_inter.mp u).1,by omega⟩))
#print axioms ordered

theorem spread (S : Finset ℕ) (b : ℕ) (hb : b ∈ S)
    (num : (S ∩ range b).card=l) :
    ∃ B ∈ S, b ≤ B ∧ S.card+b ≤ l+B+1 := by
  obtain ⟨B,u,m⟩ := S.exists_max_image id ⟨b,hb⟩
  have le : b ≤ B := m _ hb
  refine ⟨B,u,le,?_⟩
  have sub : S ⊆ S ∩ range b ∪ Ico b (B+1) := by
    intro i h
    by_cases e : i<b
    · exact mem_union_left _ (mem_inter.mpr ⟨h,mem_range.mpr e⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨le_of_not_gt e,Nat.lt_succ_of_le (m _ h)⟩)
  have sz := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at sz
  omega
#print axioms spread

def Block (q : ℕ → V) (X Y : Finset V) (a l N : ℕ) :=
  ∀ b ≤ N, q b ∈ X → ∀ y ∈ Y, y ∉ (Ico b (b+a)).image q →
    (X \ ((Ico b (b+a)).image q ∪ {y})).card < l

theorem trap (q : ℕ → V) (X Y : Finset V) (no : Block q X Y a l N)
    (qi : ∀ i j, i<N+a → j<N+a → q i=q j → i=j) (ha : 0<a)
    (b : ℕ) (lim : b≤N) (hit : q b ∈ X)
    (T : Finset ℕ) (pre : ∀ i ∈ T, i<b ∧ q i ∈ X)
    (y : V) (hy : y ∈ Y) (off : y ∉ (Ico b (b+a)).image q) :
    T.card ≤ l ∧ (l ≤ T.card → y ∈ T.image q) := by
  let U := X \ ((Ico b (b+a)).image q ∪ {y})
  have size : U.card < l := no b lim hit y hy off
  have sub : T.image q ⊆ insert y U := by
    intro v hv
    obtain ⟨i,h,rfl⟩ := mem_image.mp hv
    by_cases eq : q i=y
    · exact mem_insert.mpr (.inl eq)
    have sm : q i ∉ (Ico b (b+a)).image q := by
      intro m
      obtain ⟨j,hj,e⟩ := mem_image.mp m
      have := (pre _ h).1
      have := mem_Ico.mp hj
      have := qi j i (by omega) (by omega) e
      omega
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨(pre _ h).2, fun u =>
      (mem_union.mp u).elim sm (fun k => eq (mem_singleton.mp k))⟩)
  have card : (T.image q).card = T.card := by
    apply card_image_of_injOn
    intro i hi j hj
    have := (pre i hi).1
    have := (pre j hj).1
    exact qi i j (by omega) (by omega)
  have := (card_le_card sub).trans (card_insert_le _ _)
  refine ⟨by omega,fun big => ?_⟩
  by_contra e
  have := card_le_card (show T.image q ⊆ U from fun v h =>
    (mem_insert.mp (sub h)).resolve_left (fun eq => e (eq ▸ h)))
  omega
#print axioms trap
end BurrP1.Twin.Spine.Crook

/- CrookClash -/
namespace BurrP1.Twin.Spine.Crook
open Finset
open scoped Classical
variable {V : Type} {a l N P : ℕ}

-- Each earlier hit is available at the later start. Hence a tip sender
-- must belong to both windows, with no exception for the first l hits.
set_option maxHeartbeats 2100000 in
theorem squeeze (q : ℕ → V) (X Y : Finset V) (no : Block q X Y a l N)
    (qi : ∀ i j, i<N+a → j<N+a → q i=q j → i=j) (ha : 0<a)
    (S : Finset ℕ) (good : ∀ i ∈ S, i≤N ∧ q i∈X)
    (big : l+2≤S.card) (hy : 0<Y.card) :
    Y.card+S.card ≤ a+l+1 := by
  obtain ⟨b,hb,num⟩ := ordered S (l:=l) (by omega)
  obtain ⟨B,hB,le,sz⟩ := spread S b hb num
  have lt : b < B := by omega
  let T := S ∩ range b
  have pre : ∀ i ∈ T, i<b ∧ q i ∈ X := fun i hi =>
    ⟨mem_range.mp (mem_inter.mp hi).2,(good _ (mem_inter.mp hi).1).2⟩
  have pre' : ∀ i ∈ insert b T, i<B ∧ q i ∈ X := by
    intro i h
    rcases mem_insert.mp h with e|e
    · subst i;exact ⟨lt,(good _ hb).2⟩
    exact ⟨lt_trans (pre i e).1 lt,(pre i e).2⟩
  have sub : Y ⊆ (Ico B (b+a)).image q := by
    intro y h
    have mem : y ∈ (Ico B (B+a)).image q := by
      by_contra off
      have := (trap q X Y no qi ha B (good _ hB).1 (good _ hB).2 _ pre' y h off).1
      rw [card_insert_of_notMem (show b ∉ T from fun u => lt_irrefl _ (pre _ u).1)] at this
      change T.card=l at num
      omega
    obtain ⟨i,hii,eq⟩ := mem_image.mp mem
    have hi := mem_Ico.mp hii
    have finish : ∃ j, j<b+a ∧ q j=y := by
      by_cases u : y ∈ (Ico b (b+a)).image q
      · obtain ⟨j,v,e⟩ := mem_image.mp u
        exact ⟨j,(mem_Ico.mp v).2,e⟩
      obtain ⟨j,v,e⟩ := mem_image.mp ((trap q X Y no qi ha b (good _ hb).1
        (good _ hb).2 _ pre y h u).2 num.ge)
      exact ⟨j,by have := (pre _ v).1;omega,e⟩
    obtain ⟨j,v,e⟩ := finish
    have := (good _ hB).1
    have := qi i j (by omega) (by omega) (eq.trans e.symm)
    exact mem_image.mpr ⟨i,mem_Ico.mpr ⟨hi.1,by omega⟩,eq⟩
  have cr := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico] at cr
  omega
#print axioms squeeze

set_option maxHeartbeats 2700000 in
theorem clash (q : ℕ → V) (X Y : Finset V) (no : Block q X Y a l N)
    (qi : ∀ i j, i<N+a → j<N+a → q i=q j → i=j)
    (ha : 0<a) (end' : N=a+2*(l+1)) (zero : q 0∈X)
    (z : V) (hz : z ∈ Y) (ext : z ∉ (Ico 0 (0+a)).image q)
    (sx : P ≤ X.card) (big : 2*l+2≤P) (total : a+2*l+1≤P+Y.card)
    (room : a≤P+2 ∨ a+2*l+2≤P+Y.card) : False := by
  let S := (range (N+1)).filter fun i => q i∈X
  let E := (range a).filter fun i => q i∈X
  let F := (Ico 0 (0+a)).image q
  let U := X \ (F ∪ {z})
  have size : U.card < l := no 0 (Nat.zero_le _) zero z hz ext
  have sub : X ⊆ E.image q ∪ insert z U := by
    intro x hx
    by_cases h : x ∈ F
    · obtain ⟨i,e,eq⟩ := mem_image.mp h
      subst x
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr
        (by have := mem_Ico.mp e;omega),hx⟩,rfl⟩)
    by_cases ez : x=z
    · exact mem_union_right _ (mem_insert.mpr (.inl ez))
    exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hx,fun m =>
      (mem_union.mp m).elim h (fun k => ez (mem_singleton.mp k))⟩))
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have := card_image_le (s:=E) (f:=q)
  have := card_insert_le z U
  have es : E ⊆ S := by
    apply filter_subset_filter
    exact range_mono (by omega)
  have sm := card_le_card es
  have good (i) (h : i∈S) : i≤N ∧ q i∈X :=
    ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1),(mem_filter.mp h).2⟩
  have := squeeze q X Y no qi ha S good (by omega) (card_pos.mpr ⟨z,hz⟩)
  have tight : S.card=E.card := by omega
  have same : S=E := (eq_of_subset_of_card_le es tight.le).symm
  have near : a≤P+2 := by omega
  have zx : z ∈ X := by
    by_contra absent
    have s : X ⊆ E.image q ∪ U := by
      intro x hx
      rcases mem_union.mp (sub hx) with h|h
      · exact mem_union_left _ h
      exact mem_union_right _ ((mem_insert.mp h).resolve_left (fun eq => absent (eq ▸ hx)))
    have := (card_le_card s).trans (card_union_le _ _)
    omega
  obtain ⟨b,hb,num⟩ := ordered E (l:=l) (by omega)
  have ub := mem_range.mp (mem_filter.mp hb).1
  obtain ⟨B,hB,_,sz⟩ := spread E b hb num
  have := mem_range.mp (mem_filter.mp hB).1
  have small : b+a ≤ N+1 := by omega
  have free : z ∉ (Ico b (b+a)).image q := by
    intro h
    obtain ⟨j,v,e⟩ := mem_image.mp h
    have hj : j∈S := mem_filter.mpr ⟨mem_range.mpr (by have := mem_Ico.mp v;omega),by rw [e];exact zx⟩
    rw [same] at hj
    exact ext (mem_image.mpr ⟨j,mem_Ico.mpr ⟨Nat.zero_le _,by
      have := mem_range.mp (mem_filter.mp hj).1;omega⟩,e⟩)
  have pre : ∀ i ∈ E ∩ range b, i<b ∧ q i∈X := fun _ h =>
    ⟨mem_range.mp (mem_inter.mp h).2,(mem_filter.mp (mem_inter.mp h).1).2⟩
  obtain ⟨i,h,e⟩ := mem_image.mp ((trap q X Y no qi ha b (by omega) (mem_filter.mp hb).2
    _ pre z hz free).2 num.ge)
  exact ext (mem_image.mpr ⟨i,mem_Ico.mpr ⟨Nat.zero_le _,by have := (pre i h).1;omega⟩,e⟩)
#print axioms clash
end BurrP1.Twin.Spine.Crook

/- CrookBlock -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c l m n s : ℕ}

set_option maxHeartbeats 2100000 in
theorem blocked (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (len : c=r.val+1+a) (arm : 0<a)
    (g : Fin n → V) (gi : Function.Injective g)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i))
    (w : V) (sep : ∀ i, g i ≠ w) (R : Fin n) (idx : R.val=r.val)
    (br : A (g R) w) (long : n=r.val+1+2*a+2*(l+1))
    (z : V) (az : A z w) (out : ∀ i : Fin n, i.val<c → g i ≠ z)
    (P : ℕ) (sx : P ≤ (inc A univ (g R) \ Arm.prefixSet R g).card)
    (big : 2*l+2 ≤ P) (total : c+2*l+1≤P+(inc A univ w).card)
    (room : a≤P+2 ∨ c+2*l+2≤P+(inc A univ w).card)
    (miss : ¬ ContainsSubdigraph D (Relay.target r l 1)) : False := by
  let B := Arm.prefixSet R g
  let X := inc A univ (g R) \ B
  let Y := inc A univ w \ B
  let N := a+2*(l+1)
  let h (i : ℕ) : Fin n := if e : r.val+1+i<n then ⟨r.val+1+i,e⟩ else R
  let q := g ∘ h
  have hv (i) (v : i<N+a) : (h i).val=r.val+1+i := by
    unfold N at v
    simp [h, show r.val+1+i<n by omega]
  have eq (i) (j : Fin n) (e : j.val=r.val+1+i) : q i=g j := by
    change g (h i)=_
    rw [show h i=j by apply Fin.ext;rw [hv i (by unfold N;omega),e]]
  have qi (i j : ℕ) (x : i<N+a) (y : j<N+a) (e : q i=q j) : i=j := by
    have := congrArg Fin.val (gi (show g (h i)=g (h j) from e))
    rw [hv _ x,hv _ y] at this;omega
  have no : Block q X Y a l N := by
    intro b le hit u hu away
    by_contra! good
    refine miss (interval D A ori sub r len arm g gi path w sep R idx br q b
      (by unfold N at le;omega) eq (mem_filter.mp (mem_sdiff.mp hit).1).2 u
      (mem_filter.mp (mem_sdiff.mp hu).1).2 (mem_sdiff.mp hu).2 away
      (good.trans (card_le_card ?_)))
    intro x hx
    simp only [X,B,mem_sdiff,mem_union,mem_singleton] at hx ⊢
    tauto
  have zero : q 0 ∈ X := by
    have := hv 0 (by unfold N;omega)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,path _ (h 0) (by omega)⟩,?_⟩
    intro m
    obtain ⟨i,u,e⟩ := mem_image.mp m
    have := (mem_filter.mp u).2
    have := congrArg Fin.val (gi (show g i=g (h 0) from e))
    omega
  have hz : z∈Y := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,az⟩,?_⟩
    intro k
    obtain ⟨i,t,e⟩ := mem_image.mp k
    exact out i (by have := (mem_filter.mp t).2;omega) e
  have ext : z ∉ (Ico 0 (0+a)).image q := by
    intro m
    obtain ⟨i,t,e⟩ := mem_image.mp m
    have := mem_Ico.mp t
    exact out (h i) (by rw [hv _ (by unfold N;omega)];omega) e
  have sb : B.card ≤ r.val+1 := by
    let S := univ.filter fun i : Fin n => i.val ≤ R.val
    have s : S.image Fin.val ⊆ range (r.val+1) := by
      intro v e
      obtain ⟨i,u,rfl⟩ := mem_image.mp e
      exact mem_range.mpr (by have := (mem_filter.mp u).2;omega)
    have := card_le_card s
    rw [card_image_of_injective _ Fin.val_injective,card_range] at this
    exact card_image_le.trans this
  have sy : (inc A univ w).card ≤ Y.card+r.val+1 := by
    have := card_le_card (show inc A univ w ∩ B ⊆ B from inter_subset_right)
    have := card_sdiff_add_card_inter (inc A univ w) B
    unfold Y;omega
  exact clash q X Y no qi arm rfl zero z hz ext sx big (by omega) (by omega)
#print axioms blocked
end BurrP1.Twin.Spine.Crook

/- CrookPair -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c l m n s : ℕ}

set_option maxHeartbeats 2400000 in
theorem atStage (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (pl : 1≤l)
    (fit : Bounds r.val a l) (long : n=r.val+1+2*a+2*(l+1))
    (budget : c+(l+1)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, n+r.val-1 ≤ f v) : ContainsSubdigraph D (Relay.target r l 1) := by
  by_contra miss
  obtain ⟨high,lim,conds,lo,P,start,left,size,room,low,tight,big,hp⟩ := fit
  obtain ⟨g,w,R,idx,rank,sep,path,br,wp,wh⟩ :=
    Crook.split D A ori sub r pos len pl high long budget f ok reach miss
  have gi : Function.Injective g := by
    intro i j e
    have := congrArg f e
    rw [rank,rank] at this
    exact Fin.ext (by omega)
  have deg : c+l+1 ≤ (inc A univ w).card+(r.val+1)/2 := by
    obtain ⟨u,_,lt,sz⟩ := ok.safe w wp
    have := card_le_card (show inc A (pool f u) w ⊆ inc A univ w from
      filter_subset_filter _ (subset_univ _))
    omega
  have mb : m=r.val+a+l := by omega
  obtain ⟨z,az,off⟩ := shifted D A ori sub r pos len pl budget f ok g rank path long
    w sep R idx br _ lim (by omega) (by rw [mb];exact conds) miss
  have stock := stockZero D A ori sub r pos len pl budget f ok g rank path R lo start
    (by omega) size (by rw [idx];exact room) (by omega) miss
  rw [idx] at stock
  exact blocked D A ori sub r len (by omega) g gi path w sep R idx br long z az off P
    (by omega) big (by omega) (by omega) miss
#print axioms atStage

theorem pair (D : Digraph V) (r : Fin c) (pos : 2≤r.val) (len : c=r.val+1+a)
    (pl : 1≤l) (fit : Bounds r.val a l)
    (chi : ((2*(c+1+(l+1))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l 1) := by
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+(l+1)-2
  let n := r.val+1+2*a+2*(l+1)
  have budget : c+(l+1)=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2=2*(c+1+(l+1))-2 by omega];exact chi
  obtain ⟨s,f,ok,reach⟩ := Wide.longFork E.Adj ori (c:=n+r.val-1)
    (by unfold n;omega) (by unfold n;omega) ch
  exact atStage D E.Adj ori sub r pos len pl fit (n:=n) rfl budget f ok reach
#print axioms pair

theorem small (D : Digraph V) (r : Fin c) (pos : 3≤r.val) (cap : r.val≤14)
    (len : c=r.val+1+a) (wide : 10≤a)
    (chi : ((2*(c+1+(1+1))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r 1 1) :=
  pair D r (by omega) len le_rfl (smallBounds pos cap wide) chi
#print axioms small

theorem witness (D : Digraph V) (chi : (54 : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target (⟨14,by decide⟩ : Fin 25) 1 1) :=
  pair D _ (by decide) rfl le_rfl witnessBounds chi
#print axioms witness

theorem family (D : Digraph V) (r : Fin c) (pos : 3≤r.val) (len : c=r.val+1+a)
    (pl : 1≤l) (wide : l+(r.val+1)/2 ≤ a) (first : 2*((r.val+1)/2) ≤ a+1)
    (last : 8*((r.val+1)/2) ≤ 2*a+7*l+r.val+19)
    (chi : ((2*(c+1+(l+1))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l 1) :=
  pair D r (by omega) len pl (expandedBounds pos pl wide first last) chi
#print axioms family
end BurrP1.Twin.Spine.Crook
