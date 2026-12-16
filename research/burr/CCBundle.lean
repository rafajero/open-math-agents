import CBBundle
/- Burr • P02.1.4 L13.5 • CC • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- CCSurplus
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {b c s : ℕ}
set_option maxHeartbeats 2600000

/- With a positive surplus, choose the prefix length separately at
each source. At the join the first pivot may use an external offer
when the actual surplus is too large for the pair estimate. -/
include ori in
theorem highPair (Z F U S : Finset V) (us : S ⊆ Z \ F) (su : S⊆U)
    (g : V → V) (move : ∀ v∈S,g v∈S ∧ A v (g v))
    (simple : ∀ v∈S, ∀ i j : ℕ,i<b+c-5 → j<b+c-5 → g^[i] v=g^[j] v → i=j)
    (low : ∀ x∈S,b+c-5 ≤ (inc A S x).card)
    (high : ∀ v∈Z \ F,c+b+2 ≤ (inc A univ v).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (u v : Fin 2) (ne : u≠v) (lt : (a u).val < (a v).val) (last : (a v).val=s+8)
    (some : (Surplus A S).Nonempty)
    (cert : ∀ x∈Surplus A S, ∃ n : ℕ, s+7≤n ∧ n≤s+8 ∧ excess A S x≤4 ∧
      ∃ p : Fin n→V, Prefix A Z F U x p ∧
        ((a u).val<n ∨ ((a u).val=n ∧ n-4<excess A S x) →
          Offer A U x p (a u).val b c)) : Placed A a w := by
  choose! n spec using cert
  let L (x) := c-n x
  let R (x) := ¬ ((a u).val<n x ∨ ((a u).val=n x ∧ n x-4<excess A S x))
  let target (x) := g^[(a v).val-n x] x
  have double (x) (hx : x∈Surplus A S) (r : R x) :
      2≤L x ∧ excess A S x+L x+b≤b+c-5+1 := by
    obtain ⟨lo,hi,_,_⟩ := spec x hx
    unfold R at r
    unfold L
    omega
  have single (x) (hx : x∈Surplus A S) (_ : ¬R x) :
      ((target x=x ∧ 0<L x) ∨ (target x=g x ∧ 2≤L x)) ∧
      excess A S x+L x+b≤b+c-5+2 := by
    obtain ⟨lo,hi,cap,_⟩ := spec x hx
    unfold L target
    refine ⟨?_,by omega⟩
    by_cases atEnd : (a v).val=n x
    · exact .inl ⟨by rw [atEnd,Nat.sub_self];rfl,by omega⟩
    exact .inr ⟨by rw [show (a v).val-n x=1 by omega];rfl,by omega⟩
  have room (x) (hx : x∈Surplus A S) : L x+b+2≤b+c-5 := by
    have := (spec x hx).1
    unfold L
    omega
  obtain ⟨x,hx,ok⟩ := fundedShift A ori S low g move simple L R target double single room some
  obtain ⟨lo,hi,_,p,entry,offer⟩ := spec x hx
  apply bridge A ori Z F U S us su x (mem_filter.mp hx).1 p entry (by omega)
    (by omega : c-n x≤b+c-5) g move simple high a w onto u v ne (by omega)
  rcases ok with ⟨r,parents⟩|⟨r,ready⟩
  · unfold R at r
    left
    refine ⟨by omega,?_⟩
    rw [show (a u).val-n x=0 by omega,show (a v).val-n x=1 by omega]
    exact parents
  exact .inr ⟨offer (Classical.byContradiction r),ready⟩
#print axioms highPair
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CCEven
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
def Entry (Z F U : Finset V) (x : V) (i b c s : ℕ) :=
  ∃ n : ℕ, s+5≤n ∧ n≤s+8 ∧ (0<excess A U x → s+7≤n) ∧
    ∃ p : Fin n → V, Prefix A Z F U x p ∧
      (i<n ∨ (i=n ∧ n-4<excess A U x) → Offer A U x p i b c)

def FrontNine (Z F U : Finset V) (i b c s : ℕ) :=
  U ⊆ Z \ F ∧ U.Nonempty ∧ ∀ x∈U, (out A univ x).card ≤ b+c-1 ∧
    b+c-5 ≤ (inc A U x).card ∧
    ((inc A U x).card < b+c-1 → Entry A Z F U x i b c s)

include ori in
theorem evenPair (Z F U S : Finset V) (us : S⊆Z \ F) (su : S⊆U)
    (g : V → V) (move : ∀ x∈S,g x∈S ∧ A x (g x))
    (simple : ∀ x∈S, ∀ i j : ℕ, i<b+c-5 → j<b+c-5 → g^[i] x=g^[j] x → i=j)
    (low : ∀ x∈S,b+c-5 ≤ (inc A S x).card)
    (high : ∀ v∈Z \ F,c+b+2 ≤ (inc A univ v).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (u v : Fin 2) (ne : u≠v) (lt : (a u).val < (a v).val) (last : (a v).val=s+8)
    (none : ¬(Surplus A S).Nonempty) (x : V) (xs : x∈S)
    (entry : Entry A Z F U x (a u).val b c s) : Placed A a w := by
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  have big (z) (hz : z∈S) : b+c-5 ≤ (out A S z).card := by
    by_contra! bad
    have le : ∑ v∈S,(out A S v).card < ∑ v∈S,(inc A S v).card := by
      apply sum_lt_sum
      · exact fun v hv => le_of_not_gt (fun a => none ⟨v,mem_filter.mpr ⟨hv,a⟩⟩)
      exact ⟨z,hz,bad.trans_le (low z hz)⟩
    exact le.ne (crossing A S S)
  obtain ⟨n,lo,hi,_,p,entry,gift⟩ := entry
  have cap : (Segment g (c-n) x).card ≤ c-n := card_image_le.trans (by rw [card_range])
  have covers := ample A S g (fun z h => (move _ h).1) x xs _
    (fun z hz => (by omega : (Segment g (c-n) x).card+2≤b+c-5).trans (low z hz))
    (fun z hz => (by omega : (Segment g (c-n) x).card+b≤b+c-5).trans (big z hz)) c
  apply bridge A ori Z F U S us su x xs p entry (by omega) (by omega : c-n ≤ b+c-5)
    g move simple high a w onto u v ne (by omega)
  by_cases small : (a u).val<n
  · exact .inr ⟨gift (.inl small),.inl (covers.1 _ (by omega))⟩
  exact .inl ⟨by omega,covers.2 _ _ (by omega) (by omega)⟩
#print axioms evenPair
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CCResolve
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
include ori in
theorem resolveNine (Z F U : Finset V)
    (high : ∀ v∈Z \ F,c+b+2 ≤ (inc A univ v).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (ai : Function.Injective a)
    (onto : Function.Surjective w) (u v : Fin 2) (ne : u≠v)
    (lt : (a u).val < (a v).val) (last : (a v).val=s+8)
    (front : FrontNine A Z F U (a u).val b c s) : Placed A a w := by
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  have lowU (x) (h : x∈U) := (front.2.2 x h).2.1
  obtain ⟨S,su,sn,cl,g,move,simple⟩ := closedOrbit A U front.2.1 (b+c-5) (by omega) lowU
  have us := su.trans front.1
  have same (x) (hx : x∈S) : inc A S x=inc A U x := by
    apply Subset.antisymm (filter_subset_filter _ su)
    intro y hy
    exact mem_filter.mpr ⟨cl x hx hy,(mem_filter.mp hy).2⟩
  have low (x) (h : x∈S) : b+c-5≤(inc A S x).card := by rw [same x h];exact lowU x (su h)
  have top (x) (h : x∈S) := (front.2.2 x (su h)).1
  have up (x) (h : x∈S) := (liftOut A x S).trans (top x h)
  by_cases some : (Surplus A S).Nonempty
  · apply highPair A ori Z F U S us su g move simple low high a w onto u v ne lt last some
    intro x hx
    obtain ⟨xs,more⟩ := mem_filter.mp hx
    rw [same x xs] at more
    obtain ⟨n,_,hi,long,p,path,off⟩ :=
      (front.2.2 x (su xs)).2.2 (more.trans_le (up x xs))
    have step : (out A S x).card ≤ (out A U x).card := card_le_card (filter_subset_filter _ su)
    have dom : excess A S x ≤ excess A U x := by
      unfold excess;rw [same x xs];omega
    have cap : excess A S x ≤ 4 := by
      have := low x xs;have := up x xs;unfold excess;omega
    refine ⟨n,long (Nat.sub_pos_of_lt (more.trans_le step)),hi,cap,p,path,fun h => off ?_⟩
    omega
  by_cases reg : ∀ x∈S,b+c-1 ≤ (inc A S x).card
  · have deg := balance A S (b+c-1) (fun x hx => ⟨reg x hx,up x hx⟩)
    exact firstRegular A ori S sn deg (m:=c+2+b-1)
      (fun y hy => by have := high y (us hy);omega) (by omega)
      a w Fin.elim0 ai (by omega) onto top
  push Not at reg
  obtain ⟨x,xs,bad⟩ := reg
  rw [same x xs] at bad
  exact evenPair A ori Z F U S us su g move simple low high a w onto u v ne lt last some x xs
    ((front.2.2 x (su xs)).2.2 bad)
#print axioms resolveNine
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
