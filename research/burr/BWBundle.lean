import BVBundle
/- Burr • P02.1.4 L13.5 • BW • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- BWOrbit
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Function
open scoped Classical
variable {V : Type}
set_option maxHeartbeats 2200000

/-- Among the targets choose one with the fewest reachable targets.
It either reaches none at positive distance or returns to itself. -/
theorem lastTarget (g : V → V) (T : Finset V) (ne : T.Nonempty) :
    ∃ t∈T, (∀ i : ℕ, 0 < i → g^[i] t ∉ T) ∨
      ∃ N : ℕ, 0<N ∧ IsPeriodicPt g N t := by
  let reached (v : V) := T.filter (fun z => ∃ i : ℕ, g^[i] v=z)
  obtain ⟨t,ht,best⟩ := T.exists_min_image (fun v => (reached v).card) ne
  refine ⟨t,ht,?_⟩
  by_cases further : ∃ i : ℕ, 0 < i ∧ g^[i] t ∈ T
  · obtain ⟨i,pos,hit⟩ := further
    have sub : reached (g^[i] t) ⊆ reached t := by
      intro v h
      obtain ⟨mem,j,eq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem,j+i,by rw [iterate_add_apply,eq]⟩
    have eq := eq_of_subset_of_card_le sub (best _ hit)
    have back : t ∈ reached (g^[i] t) := by rw [eq];exact mem_filter.mpr ⟨ht,0,rfl⟩
    obtain ⟨j,hj⟩ := (mem_filter.mp back).2
    exact .inr ⟨j+i,by omega,show g^[j+i] t=t by rw [iterate_add_apply,hj]⟩
  exact .inl fun i pos hit => further ⟨i,pos,hit⟩
#print axioms lastTarget

theorem returnTime (g : V → V) {N : ℕ} (pos : 0<N) (z : V) (per : IsPeriodicPt g N z)
    (i : ℕ) : ∃ r, g^[r] (g^[i] z) = z := by
  have le : i ≤ i*N := Nat.le_mul_of_pos_right _ pos
  refine ⟨i*N-i,?_⟩
  rw [← iterate_add_apply,Nat.sub_add_cancel le]
  exact per.const_mul i
#print axioms returnTime

/- The first route h ... t on a cycle must pass through h again before
it can revisit any earlier vertex. A common period need not be minimal. -/
theorem returnBefore (g : V → V) {N : ℕ} (pos : 0<N) (h t : V) (per : IsPeriodicPt g N h)
    (d : ℕ) (reach : g^[d] h=t) (first : ∀ i : ℕ,g^[i] h=t → d ≤ i)
    (a s : ℕ) (early : a≤d) (late : 0<s) (hit : g^[s] t=g^[a] h) :
    ∃ r≤s, g^[r] t=h := by
  let n := s+d-a
  have size : n+a=s+d := by unfold n; omega
  have loop : IsPeriodicPt g n (g^[a] h) := by
    change g^[n] (g^[a] h) = g^[a] h
    rw [← iterate_add_apply,size,iterate_add_apply,reach,hit]
  obtain ⟨u,back⟩ := returnTime g pos h per a
  have fixed : g^[n] h = h := by
    have p := loop.apply_iterate u
    rw [back] at p
    exact p
  have lt : d<n := by
    by_contra! le
    have eq : g^[d-n] h=t := by
      calc g^[d-n] h = g^[d-n] (g^[n] h) := by rw [fixed]
           _ = t := by rw [← iterate_add_apply,Nat.sub_add_cancel le,reach]
    have := first _ eq
    omega
  refine ⟨n-d,by omega,?_⟩
  rw [← reach,← iterate_add_apply,Nat.sub_add_cancel lt.le,fixed]
#print axioms returnBefore
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BWPrefix
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Function
open scoped Classical
variable {V : Type} [DecidableEq V] {m b l K : ℕ}
set_option maxHeartbeats 2200000

/-- If the target suffix cannot meet a specified subset B again,
at most K+1 elements of B lie on the segment, counting the target. -/
theorem prefixLimit (g : V → V) (O B : Finset V) (sub : B ⊆ O) (x t : V)
    (hit : ∃ k≤K, g^[k] x=t) (few : (O \ Segment g l x).card < b)
    (avoid : ∀ s : ℕ, 0<s → Segment g (s+1) t ⊆ Segment g l x → g^[s] t ∉ B) :
    B.card ≤ b+K := by
  obtain ⟨k,le,eq⟩ := hit
  have early : B ∩ Segment g l x ⊆ Segment g (K+1) x := by
    intro u hu
    obtain ⟨ub,uq⟩ := mem_inter.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp uq
    have lt := mem_range.mp hj
    by_cases small : j ≤ k
    · exact mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
    have part : Segment g (j-k+1) t ⊆ Segment g l x := by
      intro v h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := mem_range.mp hi
      exact mem_image.mpr ⟨i+k,mem_range.mpr (by omega),by rw [iterate_add_apply,eq]⟩
    apply False.elim (avoid (j-k) (by omega) part ?_)
    rw [← eq,← iterate_add_apply,Nat.sub_add_cancel (by omega)]
    exact ub
  have len : (B ∩ Segment g l x).card ≤ K+1 :=
    (card_le_card early).trans (card_image_le.trans (by rw [card_range]))
  have outer := card_le_card (sdiff_subset_sdiff sub (Subset.rfl : Segment g l x ⊆ Segment g l x))
  have := card_sdiff_add_card_inter B (Segment g l x)
  omega
#print axioms prefixLimit

/-- Reach the farthest of the designated targets from h for the first
time. Its forward segment has to encounter h before it can visit any
of the designated targets again. -/
theorem farthest (g : V → V) {N : ℕ} (pos : 0<N) (h : V) (per : IsPeriodicPt g N h)
    (R : Finset V) (ne : R.Nonempty) (reach : ∀ t∈R, ∃ i : ℕ, g^[i] h=t) :
    ∃ t∈R, ∀ s : ℕ, 0<s → g^[s] t ∈ R → h ∈ Segment g (s+1) t := by
  let dist (t) := if ht : t∈R then Nat.find (reach t ht) else 0
  have hit (t) (ht : t∈R) : g^[dist t] h=t := by
    rw [show dist t=Nat.find (reach t ht) from dif_pos ht]
    exact Nat.find_spec (reach t ht)
  obtain ⟨t,ht,far⟩ := R.exists_max_image dist ne
  have first (i : ℕ) (eq : g^[i] h=t) : dist t ≤ i := by
    rw [show dist t=Nat.find (reach t ht) from dif_pos ht]
    exact Nat.find_min' (reach t ht) eq
  refine ⟨t,ht,?_⟩
  intro s late mem
  obtain ⟨r,le,eq⟩ :=
    returnBefore g pos h t per (dist t) (hit t ht) first _ _ (far _ mem) late (hit _ mem).symm
  exact mem_image.mpr ⟨r,mem_range.mpr (by omega),eq⟩
#print axioms farthest
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BWColumns
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Function
open scoped Classical
variable {V : Type} [DecidableEq V] {m b l K : ℕ}
set_option maxHeartbeats 2200000

/-- Either there are few targets, or a forward cycle of size at least m
bounds every column of omitted points. Successors outside the cycle
are charged against the same bound as the targets on the cycle. -/
theorem columns (S : Finset V) (g : V → V) (stay : ∀ x∈S, g x∈S)
    (simple : ∀ x∈S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
    (O T : Finset V) (sub : T ⊆ O) (x : V → V)
    (witness : ∀ t∈T, x t ∈ S ∧ (∃ k≤K, g^[k] (x t)=t) ∧
      (O \ Segment g l (x t)).card < b) :
    T.card ≤ b+K ∨ ∃ C : Finset V, m ≤ C.card ∧ (C ∩ T).Nonempty ∧
      ∀ h∈C \ O, ((C ∩ T).filter fun t => h ∉ Segment g l (x t)).card +
        (O \ C).card ≤ b+K := by
  by_cases ne : T.Nonempty
  swap
  · exact .inl (by rw [not_nonempty_iff_eq_empty.mp ne,card_empty];omega)
  obtain ⟨z,hz,last⟩ := lastTarget g T ne
  obtain ⟨xs,hit,few⟩ := witness z hz
  rcases last with stop|⟨N,pos,per⟩
  · exact .inl (prefixLimit g O T sub (x z) z hit few (fun s hs _ => stop s hs))
  let C := S.filter fun v => ∃ i : ℕ, g^[i] z=v
  have zs : z ∈ S := by
    obtain ⟨k,_,eq⟩ := hit
    rw [← eq]
    exact iterateIn S g stay (x z) xs k
  have onCycle (j : ℕ) : g^[j] z ∈ C :=
    mem_filter.mpr ⟨iterateIn S g stay z zs j,j,rfl⟩
  have shift (u) (hu : u∈C) (j : ℕ) : g^[j] u ∈ C := by
    obtain ⟨i,rfl⟩ := (mem_filter.mp hu).2
    rw [← iterate_add_apply]
    exact onCycle _
  have large : m ≤ C.card := by
    rw [← card_range m]
    apply card_le_card_of_injOn (fun i => g^[i] z)
    · exact fun i _ => onCycle i
    exact fun i hi j hj => simple z zs i j (mem_range.mp hi) (mem_range.mp hj)
  refine .inr ⟨C,large,⟨z,mem_inter.mpr ⟨onCycle 0,hz⟩⟩,?_⟩
  intro h hh
  obtain ⟨i,eq⟩ := (mem_filter.mp (mem_sdiff.mp hh).1).2
  have hp : IsPeriodicPt g N h := eq ▸ per.apply_iterate i
  have reach (u) (hu : u∈C) : ∃ j : ℕ, g^[j] h=u := by
    obtain ⟨r,back⟩ := returnTime g pos z per i
    obtain ⟨k,iter⟩ := (mem_filter.mp hu).2
    exact ⟨k+r,by rw [← eq,iterate_add_apply,back,iter]⟩
  let R := (C ∩ T).filter fun t => h ∉ Segment g l (x t)
  have rc (u) (hu : u∈R) := (mem_inter.mp (mem_filter.mp hu).1).1
  have rt (u) (hu : u∈R) := (mem_inter.mp (mem_filter.mp hu).1).2
  have choose : ∃ t∈C ∩ T, ∀ s : ℕ, 0<s →
      Segment g (s+1) t ⊆ Segment g l (x t) → g^[s] t ∉ R := by
    by_cases nonempty : R.Nonempty
    · obtain ⟨t,ht,far⟩ := farthest g pos h hp R nonempty (fun u hu => reach u (rc u hu))
      exact ⟨t,(mem_filter.mp ht).1,fun s hs part mem =>
        (mem_filter.mp ht).2 (part (far s hs mem))⟩
    exact ⟨z,mem_inter.mpr ⟨onCycle 0,hz⟩,fun _ _ _ mem => nonempty ⟨_,mem⟩⟩
  obtain ⟨t,ht,avoid⟩ := choose
  obtain ⟨tc,tt⟩ := mem_inter.mp ht
  have dis : Disjoint R (O \ C) :=
    Finset.disjoint_left.mpr fun u a e => (mem_sdiff.mp e).2 (rc u a)
  change R.card+(O \ C).card ≤ b+K
  rw [← card_union_of_disjoint dis]
  have contained : R ∪ (O \ C) ⊆ O :=
    union_subset (fun u hu => sub (rt u hu)) sdiff_subset
  obtain ⟨_,step,quota⟩ := witness t tt
  apply prefixLimit g O _ contained (x t) t step quota
  intro s hs part mem
  rcases mem_union.mp mem with a|e
  · exact avoid s hs part a
  exact (mem_sdiff.mp e).2 (shift t tc s)
#print axioms columns
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BWCount
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {m l b K : ℕ}
set_option maxHeartbeats 1600000
theorem extraHoles (C O Q : Finset V) (size : Q.card ≤ l)
    (few : (O \ Q).card < b) :
    C.card+(O \ C).card+1 ≤
      ((C \ O).filter fun h => h ∉ Q).card + l + b := by
  have lim : (O ∪ Q).card < l+b := by
    have eq : O ∪ Q = (O \ Q) ∪ Q := by ext; simp
    rw [eq];have := card_union_le (O \ Q) Q;omega
  have eq : ((C \ O).filter fun h => h ∉ Q) = C \ (O ∪ Q) := by
    ext;simp;tauto
  rw [eq]
  have a := card_sdiff_add_card_inter C (O ∪ Q)
  have b0 := card_sdiff_add_card_inter (O ∪ Q) C
  rw [inter_comm C] at a
  have sub : O \ C ⊆ (O ∪ Q) \ C := fun _ h =>
    mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have := card_le_card sub
  omega
#print axioms extraHoles

theorem removeExtra {u G D R B : ℕ} (paid : G ≤ D)
    (h : u*(G+R) ≤ B*(D+R)) : u*G ≤ B*D := by
  by_cases small : u≤B
  · exact Nat.mul_le_mul small paid
  have := Nat.mul_le_mul_right R (le_of_not_ge small)
  rw [Nat.mul_add,Nat.mul_add] at h
  omega
#print axioms removeExtra
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BWCycle
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {m l b K : ℕ}
set_option maxHeartbeats 1600000
theorem cycleBill (C O T : Finset V) (Q : V → Finset V) (sub : T ⊆ O)
    (big : m≤C.card) (room : l+b≤m) (gt : (C ∩ T).Nonempty)
    (size : ∀ t∈T,(Q t).card≤l) (few : ∀ t∈T,(O \ Q t).card < b)
    (cap : ∀ h∈C \ O, ((C ∩ T).filter fun t => h ∉ Q t).card + (O \ C).card ≤ b+K) :
    T.card*(m+1-(l+b)) ≤ (m-O.card)*(b+K) := by
  let G := m+1-(l+b)
  let D := m-O.card
  let R := C.card-m+(O \ C).card
  obtain ⟨v,hv⟩ := gt
  have vt := (mem_inter.mp hv).2
  have less : O.card < l+b := by
    have := card_sdiff_add_card_inter O (Q v)
    have := card_le_card (inter_subset_right (s₁:=O) (s₂:=Q v))
    have := few v vt;have := size v vt;omega
  have paid : G≤D := by unfold G D;omega
  have row (t) (ht : t ∈ C ∩ T) : G+R ≤ ((C \ O).filter fun h => h ∉ Q t).card := by
    have tm := (mem_inter.mp ht).2
    have := extraHoles C O (Q t) (size _ tm) (few _ tm)
    unfold G R;omega
  have n := sum_le_sum row
  rw [sum_const,smul_eq_mul] at n
  have swap : (∑ t ∈ C ∩ T, ((C \ O).filter fun h => h ∉ Q t).card) =
      ∑ h ∈ C \ O, ((C ∩ T).filter fun t => h ∉ Q t).card := by
    simp only [card_filter];exact sum_comm
  rw [swap] at n
  have col := sum_le_sum cap
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at col
  have hcard : (C \ O).card = D+R := by
    have := card_sdiff_add_card_inter C O
    have eq := card_sdiff_add_card_inter O C
    rw [inter_comm O] at eq
    unfold D R;omega
  have sub' : T \ C ⊆ O \ C := fun _ h =>
    mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have bound : T.card ≤ (C ∩ T).card+(O \ C).card := by
    have eq := card_sdiff_add_card_inter T C
    rw [inter_comm T] at eq
    have := card_le_card sub';omega
  rw [hcard] at col
  rw [Nat.mul_comm (D+R) (O \ C).card,Nat.mul_comm (D+R) (b+K)] at col
  rw [Nat.mul_comm (m-O.card)]
  apply removeExtra (R:=R) paid
  refine le_trans (Nat.mul_le_mul_right (G+R) bound) ?_
  rw [Nat.add_mul]
  exact (Nat.add_le_add n (Nat.mul_le_mul_left _ (Nat.add_le_add_right paid R))).trans col
#print axioms cycleBill
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BWBill
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {m l b K : ℕ}
set_option maxHeartbeats 1600000
theorem orbitBill (S : Finset V) (g : V → V) (stay : ∀ x∈S,g x∈S)
    (simple : ∀ x∈S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
    (O T : Finset V) (sub : T ⊆ O) (room : l+b≤m)
    (wit : ∀ t∈T, ∃ x∈S, (∃ k≤K, g^[k] x=t) ∧ (O \ Segment g l x).card < b) :
    T.card*(m+1-(l+b)) ≤ (m-O.card)*(b+K) := by
  by_cases ne : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨v,hv⟩ := ne
  let : Nonempty V := ⟨v⟩
  choose! x hx wk small using wit
  have size (t) : (Segment g l (x t)).card ≤ l := card_image_le.trans (by simp)
  rcases columns S g stay simple O T sub x (fun t h => ⟨hx t h,wk t h,small t h⟩) with short|⟨C,big,gt,cap⟩
  · have := card_sdiff_add_card_inter O (Segment g l (x v))
    have := card_le_card (inter_subset_right (s₁:=O) (s₂:=Segment g l (x v)))
    have := size v; have := small v hv
    rw [Nat.mul_comm (m-O.card)]
    exact Nat.mul_le_mul short (by omega)
  exact cycleBill C O T (fun t => Segment g l (x t)) sub big room gt (fun t _ => size t) small cap
#print axioms orbitBill

theorem twoSteps (S : Finset V) (g : V → V) (stay : ∀ x∈S,g x∈S)
    (simple : ∀ x∈S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
    (O T : Finset V) (sub : T ⊆ O) (room : l+b+2≤m)
    (wit : ∀ t∈T, ∃ x∈S, (∃ k≤2, g^[k] x=t) ∧ (O \ Segment g l x).card < b) :
    T.card*3 ≤ (m-O.card)*(b+2) :=
  (Nat.mul_le_mul_left _ (show 3≤m+1-(l+b) by omega)).trans
    (orbitBill S g stay simple O T sub (by omega) wit)
#print axioms twoSteps
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
