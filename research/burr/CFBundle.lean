import CEBundle
/- Burr • P02.1.4 L13.5 • CF • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- CFCost
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {b c s i n : ℕ}
set_option maxHeartbeats 2600000

/- The positive ranks are encoded injectively by colours. In the
obstruction, account for all outgoing arcs at their actual cost and
for incoming arcs from H by a single collective credit. -/
include ori in
theorem rankCost (Z F H : Finset V) (d : V → ℕ) (p : V → Fin n)
    (proper : Proper A (Mark d ∪ (F ∪ H)) p)
    (eq : ∀ x∈Mark d, (p x).val+1=d x)
    (flat : ∀ x∈H, ∀ y∈H, p x=p y) (bad : ¬ Density.colours A Z n) :
    ∃ U⊆Z \ (Mark d ∪ (F ∪ H)), U.Nonempty ∧ ∀ x∈U,
      n ≤ (inc A U x).card + (out A univ x).card + credit A F H x +
        ((inc A (Mark d) x).image d).card := by
  let G := Mark d ∪ (F ∪ H)
  obtain ⟨U,su,ne,lim⟩ := obstruction A ori Z G p proper bad
  refine ⟨U,su,ne,?_⟩
  intro x hx
  let B := inc A (Mark d) x
  let code (j : Fin n) := j.val+1
  have inj : Function.Injective code := fun _ _ h => Fin.ext (Nat.succ.inj h)
  have ranks : (B.image p).card = (B.image d).card := by
    rw [← card_image_of_injective (B.image p) inj,image_image]
    exact congrArg Finset.card (image_congr fun y hy => eq y (mem_filter.mp hy).1)
  have split : Near A G x ⊆ (out A G x ∪ inc A (F ∪ H) x) ∪ B := by
    intro y hy
    rcases mem_union.mp hy with e|e
    · obtain ⟨mem,a⟩ := mem_filter.mp e
      rcases mem_union.mp mem with mf|ff
      · exact mem_union_right _ (mem_filter.mpr ⟨mf,a⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ff,a⟩))
    exact mem_union_left _ (mem_union_left _ e)
  have fee : ((Near A G x).image p).card ≤
      (out A G x).card + credit A F H x + (B.image d).card := by
    have sub := card_le_card (image_mono (f:=p) split)
    rw [image_union,image_union] at sub
    exact sub.trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le (creditBound A F H p flat x)))
      ranks.le))
  have dis : Disjoint (out A U x) (out A G x) :=
    Finset.disjoint_left.mpr fun _ h v => (mem_sdiff.mp (su (mem_filter.mp h).1)).2
      (mem_filter.mp v).1
  have sub : out A U x ∪ out A G x ⊆ out A univ x :=
    union_subset (filter_subset_filter _ (subset_univ _)) (filter_subset_filter _ (subset_univ _))
  have all := card_le_card sub
  rw [card_union_of_disjoint dis] at all
  have := lim x hx
  change n ≤ (inc A U x).card + (out A univ x).card + credit A F H x + (B.image d).card
  omega
#print axioms rankCost

include ori in
theorem costNine (Z F H : Finset V) (f : V → ℕ) (P6 P7 P8 : Finset V)
    (p : V → Fin (2*(b+c-1)+5+s)) (paint : Painted A Z F H f P6 P7 P8 b c s i p)
    (bad : ¬ Density.colours A Z (2*(b+c-1)+5+s)) :
    let d := paintRank f P6 P7 P8 s
    ∃ U⊆Z \ (Mark d ∪ (F ∪ H)), U.Nonempty ∧ ∀ x∈U, f x=0 ∧ credit A F H x≤1 ∧
      (∀ y, A y x → d y≤s+8) ∧
      2*(b+c-1)+5+s ≤ (inc A U x).card + (out A univ x).card + credit A F H x +
        ((inc A (Mark d) x).image d).card := by
  intro d
  obtain ⟨U,su,ne,lim⟩ := rankCost A ori Z F H d p paint.proper paint.eq paint.flat bad
  refine ⟨U,su,ne,?_⟩
  intro x hx
  obtain ⟨inside,off⟩ := mem_sdiff.mp (su hx)
  have u : x ∈ Z \ (F ∪ H) :=
    mem_sdiff.mpr ⟨inside,fun e => off (mem_union_right _ e)⟩
  have zero : f x=0 := by
    have nz : ¬ 0 < d x := fun h => off (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    unfold d paintRank at nz
    split_ifs at nz <;> omega
  have fee : credit A F H x≤1 := by
    have h := start A _ _ _ paint.opt u zero
    unfold coins at h
    split at h <;> omega
  refine ⟨zero,fee,?_,lim x hx⟩
  intro y edge
  have bound : f y ≤ s+8 := by
    by_cases pos : 0<f y
    · have ny : y≠x := by rintro rfl; exact ori _ _ edge edge
      have := promote A _ _ _ paint.opt edge ny pos u (.inl zero)
      omega
    omega
  unfold d paintRank
  split_ifs <;> omega
#print axioms costNine
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CFReal
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
omit [DecidableEq V] in
theorem rankRange (d : V → ℕ) (x : V) (top : ∀ y,A y x → d y≤r) :
    (inc A (Mark d) x).image d ⊆ Icc 1 r := by
  intro j hj
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨q,e⟩ := mem_filter.mp hy
  exact mem_Icc.mpr ⟨(mem_filter.mp q).2,top _ e⟩
#print axioms rankRange

omit [DecidableEq V] in
theorem fullRanks (d : V → ℕ) (x : V) (top : ∀ y,A y x → d y≤r)
    (fee : r≤((inc A (Mark d) x).image d).card) (j : ℕ) (lo : 1≤j) (hi : j≤r) :
    ∃ y,A y x ∧ d y=j := by
  have eq := eq_of_subset_of_card_le (rankRange A d x top)
    (le_trans (by rw [Nat.card_Icc];omega : (Icc 1 r).card≤r) fee)
  have hj : j∈(inc A (Mark d) x).image d := by rw [eq];exact mem_Icc.mpr ⟨lo,hi⟩
  obtain ⟨y,hy,e⟩ := mem_image.mp hj
  exact ⟨y,(mem_filter.mp hy).2,e⟩
#print axioms fullRanks

omit [Fintype V] in
theorem richTrack (Z F H : Finset V) (f : V→ℕ)
    (val : Valid A (Z \ (F ∪ H)) (coins A F H s) (s+9) f)
    (x y : V) (e : A y x) (rk : f y=n) (lo : 1≤n) (hi : n≤s+8) :
    ∃ p : Fin n → V, Function.Injective p ∧
      (∀ j, p j∈Rich A Z F H) ∧
      (∀ i j, i.val+1=j.val → A (p i) (p j)) ∧
      ∀ j, j.val+1=n → A (p j) x := by
  obtain ⟨q,last,ranks,walk⟩ := traceRank A _ _ _ val (n-1) y (by omega)
  let p (i : Fin n) := q i.val
  have rr (i : Fin n) : f (p i)=i.val+1 := ranks _ (by omega)
  refine ⟨p,?_,?_,?_,?_⟩
  · intro i j eq
    have := congrArg f eq;rw [rr,rr] at this;omega
  · intro i
    have := rr i
    obtain ⟨mem,rich,_⟩ := val (p i) (by omega)
    obtain ⟨z,h⟩ := mem_sdiff.mp mem
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨z,fun k => h (mem_union_left _ k)⟩,?_⟩
    unfold coins at rich;split at rich <;> omega
  · intro i j eq;unfold p;rw [← eq];exact walk _ (by omega)
  intro j eq;unfold p;rw [show j.val=n-1 by omega,last];exact e
#print axioms richTrack
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CFSelect
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
theorem forceHigh (Z F H U : Finset V) (f : V→ℕ) (P6 P7 P8 : Finset V)
    (p : V→Fin (2*(b+c-1)+5+s)) (paint : Painted A Z F H f P6 P7 P8 b c s j p)
    (x : V) (mem : x∈Z \ (F ∪ H)) (zero : f x=0)
    (off : ∀ z∈U,paintRank f P6 P7 P8 s z=0 ∧ z∉F∪H)
    (hx : x∈U) (thin : (out A univ x).card≤b+c-1)
    (cheap : credit A F H x≤1) (more : 0<excess A U x)
    (cost : 2*(b+c-1)+5+s ≤ (inc A U x).card + (out A univ x).card +
      credit A F H x + ((inc A (Mark (paintRank f P6 P7 P8 s)) x).image
        (paintRank f P6 P7 P8 s)).card) :
    ∃ y, A y x ∧ s+7≤paintRank f P6 P7 P8 s y := by
  let d := paintRank f P6 P7 P8 s
  let T := (inc A (Mark d) x).image d
  change _ ≤ _ + T.card at cost
  have orig (y) (pos : 0<f y) : d y=f y := by
    have a : y∉P6 := fun h => (Nat.ne_of_gt pos) (paint.lay.mem6 _ h).2.1
    have b0 : y∉P7 := fun h => (Nat.ne_of_gt pos) (paint.lay.mem7 _ h).2.1
    have c0 : y∉P8 := fun h => (Nat.ne_of_gt pos) (paint.lay.mem8 _ h).2.1
    simp [d,paintRank,a,b0,c0]
  have fresh := (off x hx).1
  have x6 : x∉P6 := by intro h; simp [paintRank,h] at fresh
  have x7 : x∉P7 := by intro h; simp [paintRank,x6,h] at fresh
  have x8 : x∉P8 := by intro h; simp [paintRank,x6,x7,h] at fresh
  have eq6 (y) (h : y∈P6 ∨ f y=s+6) : d y=s+6 := by
    rcases h with h|h
    · simp [d,paintRank,h]
    rw [orig _ (by omega),h]
  have eq7 (y) (h : y∈P7 ∨ f y=s+7) : d y=s+7 := by
    rcases h with h|h
    · simp [d,paintRank,(paint.lay.mem7 _ h).2.2.1,h]
    rw [orig _ (by omega),h]
  have eq8 (y) (h : y∈P8 ∨ f y=s+8) : d y=s+8 := by
    rcases h with h|h
    · simp [d,paintRank,(paint.lay.mem8 _ h).2.2.1,(paint.lay.mem8 _ h).2.2.2.1,h]
    rw [orig _ (by omega),h]
  by_contra! no
  have cap (y) (e : A y x) : d y≤s+6 := Nat.le_of_lt_succ (no _ e)
  have count : T.card≤s+6 := (card_le_card (rankRange A d x cap)).trans (by rw [Nat.card_Icc];omega)
  have lift := liftOut A x U
  unfold excess at more
  have inside (h : (out A univ x).card ≤ (out A U x).card) (y) (e : A x y) : y∈U := by
    have eq := eq_of_subset_of_card_le
      (show out A U x ⊆ out A univ x from filter_subset_filter _ (subset_univ _)) h
    have hy : y∈out A U x := by rw [eq];exact mem_filter.mpr ⟨mem_univ _,e⟩
    exact (mem_filter.mp hy).1
  have reach5 (r) (hr : s+5≤r) (hit : ∀ y,A y x → d y≤r) (pay : r≤T.card) :
      ∃ y,A y x ∧ f y=s+5 := by
    obtain ⟨y,e,rk⟩ := fullRanks A d x hit pay (s+5) (by omega) hr
    refine ⟨y,e,?_⟩
    unfold d paintRank at rk
    split_ifs at rk <;> omega
  have six : ∃ y, A y x ∧ (y∈P6 ∨ f y=s+6) := by
    by_contra! none
    have cap5 (y) (e : A y x) : d y≤s+5 := by
      have := cap _ e
      obtain ⟨a,h⟩ := none _ e
      by_contra! low
      have rk : d y=s+6 := by omega
      unfold d paintRank at rk
      split_ifs at rk <;> first | contradiction | omega
    have ct : T.card≤s+5 := (card_le_card (rankRange A d x cap5)).trans (by rw [Nat.card_Icc];omega)
    have force := inside (by omega)
    have can : Can6 A Z F H f (b+c-1) s x := by
      refine ⟨mem,zero,by omega,reach5 _ le_rfl cap5 (by omega),by omega,?_⟩
      intro y hy e
      obtain ⟨a,b0⟩ := off _ (force _ e)
      rcases mem_union.mp hy with h|h
      · exact (Nat.ne_of_gt (richMarked A Z F H paint.group f paint.opt y h))
          ((orig _ (richMarked A Z F H paint.group f paint.opt y h)).symm.trans a)
      exact b0 (mem_union_right _ h)
    obtain ⟨y,hy,adj⟩ := paint.lay.max6 _ can x6
    have r := eq6 y hy
    rcases adj with e|e
    · have q : d y=0 := (off _ (force _ e)).1;omega
    have := cap5 y e;omega
  have rules : j=s+6 → 1≤credit A F H x := by
    intro crit
    by_contra! bad
    have force := inside (by omega)
    obtain ⟨y,e,rk⟩ := reach5 _ (by omega) cap (by omega)
    have hp : RichPath A Z F H s x :=
      richTrack A Z F H f paint.opt.1 x y e rk (by omega) (by omega)
    have ze := mem_sdiff.mp mem
    obtain ⟨z,hz,adj⟩ := paint.group.maximal crit x
      (mem_sdiff.mpr ⟨ze.1,fun h => ze.2 (mem_union_left _ h)⟩)
      (fun h => ze.2 (mem_union_right _ h)) (by omega) hp
    rcases adj with a|a
    · exact (off z (force z a)).2 hz
    unfold credit at bad
    rcases mem_union.mp hz with h|h
    · have q : 0<(inc A F x).card := card_pos.mpr ⟨z,mem_filter.mpr ⟨h,a⟩⟩
      omega
    rw [if_pos (show (inc A H x).Nonempty from ⟨z,mem_filter.mpr ⟨h,a⟩⟩)] at bad
    omega
  obtain ⟨y,hy,ey⟩ := paint.lay.max7 x ⟨mem,zero,x6,rules,six⟩ x7
  obtain ⟨z,hz,ez⟩ := paint.lay.max8 x ⟨mem,zero,x6,x7,rules,six⟩ x8
  have ry := eq7 _ hy;have rz := eq8 _ hz
  have outy := ey.resolve_right (fun a => by have := cap _ a;omega)
  have outz := ez.resolve_right (fun a => by have := cap _ a;omega)
  have dy : y∉U := fun h => by have r : d y=0 := (off _ h).1;omega
  have dz : z∉U := fun h => by have r : d z=0 := (off _ h).1;omega
  have diff : y≠z := by rintro rfl;omega
  have sub : insert y (insert z (out A U x)) ⊆ out A univ x :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,outy⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,outz⟩) (filter_subset_filter _ (subset_univ _)))
  have sz := card_le_card sub
  rw [card_insert_of_notMem (by simp [diff,out,dy]),card_insert_of_notMem (by simp [out,dz])] at sz
  omega
#print axioms forceHigh
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CFPackage
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
include ori in
theorem extractNine (Z F H : Finset V) (f : V→ℕ) (P6 P7 P8 : Finset V)
    (p : V→Fin (2*(b+c-1)+5+s)) (paint : Painted A Z F H f P6 P7 P8 b c s j p)
    (bad : ¬ Density.colours A Z (2*(b+c-1)+5+s))
    (thin : ∀ x∉F,(out A univ x).card≤b+c-1) :
    let d := paintRank f P6 P7 P8 s
    ∃ U⊆Z \ (F ∪ H), U.Nonempty ∧ (∀ x∈U,d x=0) ∧
      ∀ x∈U, b+c-5≤(inc A U x).card ∧
        ((inc A U x).card<b+c-1 →
          (4≤excess A U x → 1≤credit A F H x) ∧
          ∃ y,A y x ∧ s+5≤d y ∧ d y≤s+8 ∧ (0<excess A U x → s+7≤d y)) := by
  intro d
  obtain ⟨U,su,ne,bill⟩ := costNine A ori Z F H f P6 P7 P8 p paint bad
  have sub (x) (h : x∈U) : x∈Z \ (F ∪ H) := by
    obtain ⟨z,m⟩ := mem_sdiff.mp (su h)
    exact mem_sdiff.mpr ⟨z,fun k => m (mem_union_right _ k)⟩
  have off (x) (h : x∈U) : d x=0 := by
    by_contra! pos
    exact (mem_sdiff.mp (su h)).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by change 0<d x;omega⟩))
  refine ⟨U,fun _ h => sub _ h,ne,off,?_⟩
  intro x hx
  obtain ⟨z,cheap,high,cost⟩ := bill _ hx
  have cap := thin x (fun h => (mem_sdiff.mp (sub x hx)).2 (mem_union_left _ h))
  have fee : ((inc A (Mark d) x).image d).card≤s+8 :=
    (card_le_card (rankRange A d x high)).trans (by rw [Nat.card_Icc];omega)
  change _ ≤ _ + ((inc A (Mark d) x).image d).card at cost
  have := liftOut A x U
  refine ⟨by omega,fun low => ⟨?_,?_⟩⟩
  · unfold excess;omega
  by_cases more : 0<excess A U x
  · obtain ⟨y,e,num⟩ := forceHigh A Z F H U f P6 P7 P8 p paint x (sub x hx) z
      (fun w h => ⟨off w h,(mem_sdiff.mp (sub w h)).2⟩) hx cap cheap more cost
    change s+7≤d y at num
    exact ⟨y,e,by omega,high _ e,fun _ => num⟩
  have short : ∃ y,A y x ∧ s+5≤d y := by
    by_contra! no
    have pay : ((inc A (Mark d) x).image d).card≤s+4 :=
      (card_le_card (rankRange A d x (r:=s+4) (fun y h => Nat.le_of_lt_succ (no y h)))).trans
        (by rw [Nat.card_Icc];omega)
    omega
  obtain ⟨y,e,num⟩ := short
  exact ⟨y,e,num,high _ e,fun h => (more h).elim⟩
#print axioms extractNine
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
