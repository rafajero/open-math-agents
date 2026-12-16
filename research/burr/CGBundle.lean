import CFBundle
/- Burr • P02.1.4 L13.5 • CG • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- CGSix
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) {n b c s i : ℕ}
set_option maxHeartbeats 2200000

/-- Append the old endpoint, leaving every earlier index unchanged. -/
theorem appendPrefix (Z F U : Finset V) (x y : V) (q : Fin n→V)
    (pre : Prefix A Z F U y q) (mem : y∈Z \ F) (yu : y∉U)
    (fresh : y∉univ.image q) (e : A y x) :
    ∃ r : Fin (n+1)→V, Prefix A Z F U x r ∧
      (∀ k : Fin (n+1),∀ h : k.val<n,r k=q ⟨k.val,h⟩) ∧ ∀ k,k.val=n → r k=y := by
  obtain ⟨qi,qs,walk,link⟩ := pre
  let r : Fin (n+1) → V := Fin.snoc q y
  have ri : Function.Injective r := by
    apply Fin.snoc_injective_iff.mpr
    refine ⟨qi,?_⟩
    rintro ⟨j,eq⟩
    exact fresh (mem_image.mpr ⟨j,mem_univ _,eq⟩)
  have old (k : Fin (n+1)) (h : k.val<n) : r k=q ⟨k.val,h⟩ :=
    Fin.snoc_castSucc (α:=fun _ => V) y q ⟨k.val,h⟩
  have last (k : Fin (n+1)) (h : k.val=n) : r k=y := by
    rw [show k=Fin.last n from Fin.ext h]
    exact Fin.snoc_last (α:=fun _ => V) y q
  refine ⟨r,⟨ri,?_,?_,?_⟩,old,last⟩
  · intro j
    by_cases h : j.val<n
    · rw [old _ h];exact qs _
    rw [last _ (by omega)]
    exact ⟨mem,yu⟩
  · intro j k eq
    rw [old j (by omega)]
    by_cases h : k.val<n
    · rw [old k h];exact walk _ _ eq
    rw [last k (by omega)]
    exact link _ (by dsimp;omega)
  intro j eq
  rw [last j (by omega)]
  exact e
#print axioms appendPrefix

variable [Fintype V] [DecidableRel A]

/-- The last vertex is prescribed, both for a genuine rank and for
the independent extension of the sixth class. -/
theorem sixthTrack (Z F H U : Finset V) (f : V→ℕ) (P6 P7 P8 : Finset V)
    (p : V→Fin (2*(b+c-1)+5+s)) (paint : Painted A Z F H f P6 P7 P8 b c s i p)
    (off : ∀ z∈U,paintRank f P6 P7 P8 s z=0) (x y : V) (e : A y x)
    (rk : y∈P6 ∨ f y=s+6) :
    ∃ q : Fin (s+6)→V, Prefix A Z F U x q ∧
      (∀ k,q k∈Rich A Z F H ∨ q k∈P6) ∧ (∀ k,k.val+1=s+6 → q k=y) := by
  have safe (z) (hz : z∈Rich A Z F H) : z ∈ Z \ F ∧ z ∉ U := by
    refine ⟨(mem_filter.mp hz).1,?_⟩
    intro zu
    have := richMarked A Z F H paint.group f paint.opt z hz
    have zero := off z zu
    unfold paintRank at zero
    split_ifs at zero;omega
  rcases rk with added|orig
  · obtain ⟨mem,zero,_,⟨z,zy,num⟩,_,_⟩ := paint.lay.mem6 y added
    obtain ⟨r,ri,rich,walk,link⟩ := richTrack A Z F H f paint.opt.1 y z zy num
      (by omega) (by omega)
    have pre : Prefix A Z F U y r := ⟨ri,fun k => safe _ (rich k),walk,link⟩
    have yu : y∉U := by
      intro a
      have h := off y a
      rw [paintRank,if_pos added] at h
      omega
    have fresh : y ∉ univ.image r := by
      intro a
      obtain ⟨k,_,eq⟩ := mem_image.mp a
      have h := richMarked A Z F H paint.group f paint.opt _ (rich k)
      rw [eq,zero] at h
      omega
    have yf : y ∈ Z \ F := mem_sdiff.mpr
      ⟨(mem_sdiff.mp mem).1,fun a => (mem_sdiff.mp mem).2 (mem_union_left _ a)⟩
    obtain ⟨q,prefixQ,old,last⟩ := appendPrefix A Z F U x y r pre yf yu fresh e
    refine ⟨q,prefixQ,?_,fun k h => last k (by omega)⟩
    intro k
    by_cases h : k.val<s+5
    · rw [old k h];exact .inl (rich _)
    rw [last k (by omega)]
    exact .inr added
  -- The terminal equality follows directly from traceRank.
  obtain ⟨r,last,num,walk⟩ := traceRank A _ _ _ paint.opt.1 (s+5) y orig
  let q (k : Fin (s+6)) := r k.val
  have age (k : Fin (s+6)) : f (q k)=k.val+1 := num _ (by omega)
  have rich (k : Fin (s+6)) : q k ∈ Rich A Z F H := by
    have := age k
    obtain ⟨mem,cap,_⟩ := paint.opt.1 (q k) (by omega)
    obtain ⟨z,h⟩ := mem_sdiff.mp mem
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨z,fun h' => h (mem_union_left _ h')⟩,?_⟩
    unfold coins at cap
    split at cap <;> omega
  have endAt (k : Fin (s+6)) (h : k.val+1=s+6) : q k=y := by
    unfold q
    rw [show k.val=s+5 by omega,last]
  refine ⟨q,⟨?_,fun k => safe _ (rich k),?_,?_⟩,fun k => .inl (rich k),endAt⟩
  · intro j k eq
    have h := congrArg f eq
    rw [age,age] at h
    exact Fin.ext (by omega)
  · intro j k eq
    unfold q
    rw [← eq]
    exact walk _ (by omega)
  intro j h
  rw [endAt j h]
  exact e
#print axioms sixthTrack
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CGOffer
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
def Plain (Z F U : Finset V) (x : V) (i n : ℕ) :=
  ∃ q : Fin n → V, Prefix A Z F U x q ∧
    ∀ k : Fin n,k.val=i → (inc A F (q k)).Nonempty

def Special (H P7 P8 : Finset V) (x : V) :=
  ∃ y, (y∈P7 ∨ y∈P8) ∧ A y x ∧ (inc A H y).Nonempty

theorem offerF (Z F U : Finset V) (su : U⊆Z \ F)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (x : V) (q : Fin n→V) (pre : Prefix A Z F U x q)
    (len : n≤c) (le : j≤n)
    (source : (inc A F (if h : j<n then q ⟨j,h⟩ else x)).Nonempty) :
    Offer A U x q j b c := by
  obtain ⟨y,hy⟩ := source
  obtain ⟨fy,e⟩ := mem_filter.mp hy
  refine ⟨le,y,fun h => (mem_sdiff.mp (su h)).2 fy,?_,e,?_⟩
  · intro h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp (pre.2.1 k).1).2 fy
  have := inReserve A F exp y fy
  have cap : (univ.image q).card≤n := card_image_le.trans (by simp)
  have := card_sdiff_add_card_inter (out A univ y) (univ.image q)
  have := card_le_card (inter_subset_right (s₁:=out A univ y) (s₂:=univ.image q))
  omega
#print axioms offerF

omit [Fintype V] [DecidableEq V] in
theorem onlyF (F H : Finset V) (x : V) (pos : 1≤credit A F H x)
    (no : ¬ (inc A H x).Nonempty) : (inc A F x).Nonempty := by
  unfold credit at pos
  rw [if_neg no] at pos
  exact card_pos.mp (by omega)
#print axioms onlyF

theorem oldMark (Z F H : Finset V) (f : V→ℕ) (P6 P7 P8 : Finset V)
    (lay : Layers A Z F H f P6 P7 P8 m s j)
    (y : V) (h : 0<f y) : paintRank f P6 P7 P8 s y=f y := by
  have a : y∉P6 := fun k => (Nat.ne_of_gt h) (lay.mem6 _ k).2.1
  have d : y∉P7 := fun k => (Nat.ne_of_gt h) (lay.mem7 _ k).2.1
  have e : y∉P8 := fun k => (Nat.ne_of_gt h) (lay.mem8 _ k).2.1
  simp [paintRank,a,d,e]
#print axioms oldMark

theorem hasParent (Z F H : Finset V) (f : V→ℕ) (P6 P7 P8 : Finset V)
    (p : V→Fin (2*(b+c-1)+5+s)) (paint : Painted A Z F H f P6 P7 P8 b c s j p)
    (x : V) (mem : x∈Rich A Z F H ∨ x∈P6) (early : j<s+6) :
    (inc A F x).Nonempty := by
  rcases mem with h|h
  · exact (richPoint A Z F H paint.group x h).2
  apply onlyF A F H _ (paint.lay.mem6 _ h).2.2.1
  rw [paint.group.inactive (by omega)]
  simp [inc]
#print axioms hasParent
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CGRead
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
theorem topFacts (Z F H U : Finset V) (f : V→ℕ) (P6 P7 P8 : Finset V)
    (p : V→Fin (2*(b+c-1)+5+s)) (paint : Painted A Z F H f P6 P7 P8 b c s j p)
    (off : ∀ z∈U,paintRank f P6 P7 P8 s z=0)
    (y : V) (hy : y∈P7 ∨ y∈P8) :
    y∈Z \ (F ∪ H) ∧ y∉U ∧ y∉P6 ∧ f y=0 ∧
    (j=s+6 → 1≤credit A F H y) ∧ ∃ z,A z y ∧ (z∈P6 ∨ f z=s+6) := by
  have yu : y∉U := by
    intro h
    have := off _ h
    unfold paintRank at this
    rcases hy with e|e <;> split_ifs at this
  rcases hy with h|h
  · obtain ⟨a,e,n6,cr,q⟩ := paint.lay.mem7 y h
    exact ⟨a,yu,n6,e,cr,q⟩
  obtain ⟨a,e,n6,_,cr,q⟩ := paint.lay.mem8 y h
  exact ⟨a,yu,n6,e,cr,q⟩
#print axioms topFacts
theorem readClass (Z F H U : Finset V) (f : V→ℕ) (P6 P7 P8 : Finset V)
    (p : V→Fin (2*(b+c-1)+5+s)) (paint : Painted A Z F H f P6 P7 P8 b c s j p)
    (off : ∀ z∈U,paintRank f P6 P7 P8 s z=0)
    (x y : V) (e : A y x) (lo : s+5≤paintRank f P6 P7 P8 s y)
    (hi : paintRank f P6 P7 P8 s y≤s+8)
    (long : 0<excess A U x → s+7≤paintRank f P6 P7 P8 s y) :
    (∃ n,s+5≤n ∧ n≤s+8 ∧ (0<excess A U x → s+7≤n) ∧ Plain A Z F U x j n)
      ∨ (j=s+6 ∧ Special A H P7 P8 x) := by
  by_cases top : y∈P7 ∨ y∈P8
  · obtain ⟨mem,yu,n6,zero,cr,z,zy,hz⟩ := topFacts A Z F H U f P6 P7 P8 p paint off y top
    by_cases special : j=s+6 ∧ (inc A H y).Nonempty
    · exact .inr ⟨special.1,y,top,e,special.2⟩
    obtain ⟨q,pre,all,_⟩ := sixthTrack A Z F H U f P6 P7 P8 p paint off y z zy hz
    have fresh : y∉univ.image q := by
      intro h
      obtain ⟨k,_,rfl⟩ := mem_image.mp h
      have rich := (all k).resolve_right n6
      exact Nat.ne_of_gt (richMarked A Z F H paint.group f paint.opt _ rich) zero
    have yz := mem_sdiff.mp mem
    obtain ⟨r,path,old,last⟩ := appendPrefix A Z F U x y q pre
      (mem_sdiff.mpr ⟨yz.1,fun h => yz.2 (mem_union_left _ h)⟩) yu fresh e
    refine .inl ⟨s+7,by omega,by omega,fun _ => le_rfl,r,path,?_⟩
    intro k hk
    by_cases early : k.val<s+6
    · rw [old k early]
      exact hasParent A Z F H f P6 P7 P8 p paint _ (all _) (by omega)
    rw [last k (by omega)]
    exact onlyF A F H y (cr (by omega)) (fun h => special ⟨by omega,h⟩)
  by_cases six : y∈P6
  · have eq : paintRank f P6 P7 P8 s y=s+6 := if_pos six
    rw [eq] at long
    obtain ⟨q,pre,all,_⟩ := sixthTrack A Z F H U f P6 P7 P8 p paint off x y e (.inl six)
    exact .inl ⟨s+6,by omega,by omega,long,q,pre,fun k hk => hasParent A Z F H f P6 P7 P8 p paint _ (all k) (by omega)⟩
  rw [not_or] at top
  simp only [paintRank, if_neg six, if_neg top.1, if_neg top.2] at lo hi long
  obtain ⟨q,qi,rich,steps,edge⟩ := richTrack A Z F H f paint.opt.1 x y e (rfl:f y=f y) (by omega) hi
  refine .inl ⟨f y,lo,hi,long,q,⟨qi,?_,steps,edge⟩,fun k _ => (richPoint A Z F H paint.group _ (rich k)).2⟩
  intro k
  refine ⟨(mem_filter.mp (rich k)).1,?_⟩
  intro u
  have pos := richMarked A Z F H paint.group f paint.opt _ (rich k)
  have := off _ u
  rw [oldMark A Z F H f P6 P7 P8 paint.lay _ pos] at this
  omega
#print axioms readClass
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
