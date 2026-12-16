import BSFinal
/- Burr L13.5, seventh position. Single-file distribution of the nine BT modules.
   Rafael Jerônimo de Lima e Silva and Codex, 15 December 2026.
   Theorem BurrP1.Twin.Spine.Multi.Seven.seventh is at the end.
   Detailed proof at https://github.com/rafajero/open-math-agents/blob/8094699c9a64a0e31707c6457066278630603a74/research/burr/BT/Prova.md
   Original files and audit at https://github.com/rafajero/open-math-agents/tree/4e3ae483309df227f1eb734867c23775e43e1fd5/research/burr/BT
   Partial R1.H2. This file is an alternative to importing the split BT files. -/

/- BTOrbit -/
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [DecidableEq V]

def Segment (g : V → V) (l : ℕ) (x : V) : Finset V := (range l).image (fun i => g^[i] x)

omit [DecidableEq V] in
theorem iterateIn (S : Finset V) (g : V → V)
    (stay : ∀ x ∈ S,g x ∈ S) (x : V) (xs : x ∈ S) (i : ℕ) : g^[i] x ∈ S := by
  induction i with
  | zero => exact xs
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact stay _ ih
#print axioms iterateIn

theorem segmentStep (g : V → V) (l : ℕ) (x t : V) (h : t=x ∨ t=g x) :
    Segment g l x ⊆ insert x (Segment g l t) := by
  intro y hy
  rcases h with rfl|rfl
  · exact mem_insert_of_mem hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  cases i with
  | zero => exact mem_insert_self _ _
  | succ i =>
    exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_range.mpr (by have := mem_range.mp hi;omega),
      (Function.iterate_succ_apply g i x).symm⟩)
#print axioms segmentStep
end BurrP1.Twin.Spine.Multi.Seven

/- BTClosed -/
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
set_option maxHeartbeats 2600000

/-- A single successor map realizes every rotation of the starting cycle. -/
theorem cycleOrbit (U : Finset V) (ne : U.Nonempty) (m : ℕ) (hm : 0<m)
    (deg : ∀ x ∈ U, m ≤ (inc A U x).card) :
    ∃ S ⊆ U, S.Nonempty ∧ ∃ g : V → V, (∀ x ∈ S, g x ∈ S ∧ A x (g x)) ∧
      ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j := by
  obtain ⟨n,big,p,pi,ps,edge,last⟩ := longLoop A U ne hm deg
  let next (k : Fin n) : Fin n := ⟨if k.val+1<n then k.val+1 else 0,by split <;> omega⟩
  have chosen (v : V) : ∃ w, ∀ k,p k=v → w=p (next k) := by
    by_cases h : ∃ k,p k=v
    · obtain ⟨i,rfl⟩ := h
      exact ⟨p (next i),fun k e => by rw [pi e]⟩
    exact ⟨v,fun k e => False.elim (h ⟨k,e⟩)⟩
  choose g determined using chosen
  have rule (k) : g (p k) = p (next k) := determined _ k rfl
  let shift (k : Fin n) (i : ℕ) (h : i<n) : Fin n :=
    ⟨if k.val+i<n then k.val+i else k.val+i-n,by split <;> omega⟩
  have turn (k : Fin n) (i : ℕ) (h : i<n) : g^[i] (p k) = p (shift k i h) := by
    induction i with
    | zero =>
      rw [show shift k 0 h = k from Fin.ext (by simp [shift,k.isLt])]
      rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega),rule]
      apply congrArg p
      apply Fin.ext
      dsimp only [next,shift]
      split_ifs <;> omega
  have mem (k) : p k ∈ univ.image p := mem_image_of_mem _ (mem_univ k)
  refine ⟨univ.image p,image_subset_iff.mpr (fun i _ => ps i),⟨_,mem ⟨0,by omega⟩⟩,g,?_,?_⟩
  · intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    rw [rule]
    refine ⟨mem _,?_⟩
    by_cases live : k.val+1<n
    · exact edge _ _ (by simp [next,live])
    exact last _ _ (by omega) (by simp [next,live])
  intro x hx i j hi hj eq
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  rw [turn k i (by omega),turn k j (by omega)] at eq
  have e := congrArg Fin.val (pi eq)
  dsimp only [shift] at e
  split_ifs at e <;> omega
#print axioms cycleOrbit

omit [DecidableRel A] in
theorem extendOrbit (S : Finset V) (m : ℕ) (g : V → V)
    (move : ∀ x ∈ S, g x ∈ S ∧ A x (g x))
    (simple : ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j)
    (x z : V) (fresh : x ∉ S) (zs : z ∈ S) (link : A x z) :
    ∃ f : V → V, (∀ y ∈ insert x S, f y ∈ insert x S ∧ A y (f y)) ∧
      ∀ y ∈ insert x S, ∀ i j : ℕ, i < m → j < m → f^[i] y = f^[j] y → i=j := by
  let f v := if v=x then z else g v
  have old (v) (hv : v∈S) : f v = g v := if_neg (by rintro rfl;exact fresh hv)
  have stay (v) (hv : v∈S) : g v ∈ S := (move _ hv).1
  have same (y) (hy : y ∈ S) (i : ℕ) : f^[i] y = g^[i] y := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
        old _ (iterateIn S g stay y hy i)]
  have step (i : ℕ) : f^[i+1] x = g^[i] z := by
    rw [Function.iterate_succ_apply,show f x=z from if_pos rfl,same _ zs]
  refine ⟨f,?_,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|h
    · rw [show f y=z from if_pos rfl];exact ⟨mem_insert_of_mem zs,link⟩
    rw [old _ h]
    exact ⟨mem_insert_of_mem (stay _ h),(move _ h).2⟩
  intro y hy i j hi hj eq
  rcases mem_insert.mp hy with rfl|h
  · cases i <;> cases j
    · rfl
    · rw [Function.iterate_zero_apply,step] at eq
      exact (fresh (eq.symm ▸ iterateIn S g stay _ zs _)).elim
    · rw [step,Function.iterate_zero_apply] at eq
      exact (fresh (eq ▸ iterateIn S g stay _ zs _)).elim
    · rw [step,step] at eq
      exact congrArg Nat.succ (simple _ zs _ _ (by omega) (by omega) eq)
  rw [same _ h,same _ h] at eq
  exact simple _ h i j hi hj eq
#print axioms extendOrbit

/-- A maximal set carrying a coherent family of simple orbit segments is
    closed under all predecessors in U. -/
theorem closedOrbit (U : Finset V) (ne : U.Nonempty) (m : ℕ) (hm : 0<m)
    (deg : ∀ x ∈ U, m ≤ (inc A U x).card) :
    ∃ S ⊆ U, S.Nonempty ∧ (∀ v ∈ S, inc A U v ⊆ S) ∧
      ∃ g : V → V, (∀ x ∈ S, g x ∈ S ∧ A x (g x)) ∧
      ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j := by
  let ok (S : Finset V) := S.Nonempty ∧
      ∃ g : V → V, (∀ x ∈ S, g x ∈ S ∧ A x (g x)) ∧
      ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j
  let C := U.powerset.filter ok
  obtain ⟨T,tu,seed⟩ := cycleOrbit A U ne m hm deg
  obtain ⟨S,hs,best⟩ := C.exists_max_image Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr tu,seed⟩⟩
  obtain ⟨mem,ns,g,move,simple⟩ := mem_filter.mp hs
  have su := mem_powerset.mp mem
  refine ⟨S,su,ns,?_,g,move,simple⟩
  intro z zs x hx
  obtain ⟨xu,link⟩ := mem_filter.mp hx
  by_contra fresh
  have larger : insert x S ∈ C := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset xu su),insert_nonempty _ _,
      extendOrbit A S m g move simple x z fresh zs link⟩
  exact (card_lt_card (ssubset_insert fresh)).not_ge (best _ larger)
#print axioms closedOrbit
end BurrP1.Twin.Spine.Multi.Seven

/- BTJoin -/
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 2200000
/- Variation of BSJoin.joinPair. Only the actual number of free successors
of the parent is needed. Its total outdegree can be smaller. -/
include ori in
theorem joinFree (Z F U : Finset V) (us : U ⊆ Z \ F)
    (hc : 7 ≤ c) (hn : n=5 ∨ n=6)
    (a : Fin 2 → Fin c) (ai : Function.Injective a) (pos : ∀ j, (a j).val < 7)
    (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (x : V) (one : n=5 → 1 ≤ (inc A F x).card)
    (p : Fin n → V) (pi : Function.Injective p)
    (ps : ∀ i, p i ∈ Z \ F ∧ p i ∉ U ∧ 2 ≤ (inc A F (p i)).card)
    (pe : ∀ i j,i.val+1=j.val → A (p i) (p j))
    (link : ∀ i, i.val+1=n → A (p i) x)
    (q : Fin (c-n) → V) (qi : Function.Injective q)
    (qs : ∀ i, q i ∈ U) (qe : ∀ i j,i.val+1=j.val → A (q i) (q j))
    (beg : q ⟨0,by omega⟩ = x)
    (z : V) (zu : z ∈ U) (fresh : z ∉ univ.image q)
    (yz : A z (q ⟨6-n,by omega⟩)) (outz : b ≤ (out A U z \ univ.image q).card) :
    Placed A a w := by
  let f (i : Fin c) := if h : i.val < n then p ⟨i.val,h⟩ else q ⟨i.val-n,by omega⟩
  have left (i : Fin c) (h : i.val < n) : f i = p ⟨i.val,h⟩ := dif_pos h
  have right (i : Fin c) (h : ¬i.val < n) : f i = q ⟨i.val-n,by omega⟩ := dif_neg h
  have part (i : Fin c) : f i ∈ U ↔ n ≤ i.val := by
    by_cases h : i.val < n
    · rw [left i h];exact iff_of_false (ps _).2.1 (by omega)
    rw [right i h];exact iff_of_true (qs _) (by omega)
  have mem (i) : f i ∈ Z \ F := by
    by_cases h : i.val < n
    · rw [left i h];exact (ps _).1
    exact us ((part i).mpr (by omega))
  have fi : Function.Injective f := by
    intro i j e
    have same : n ≤ i.val ↔ n ≤ j.val := by rw [← part,← part,e]
    by_cases h : i.val < n
    · rw [left i h,left j (by omega)] at e
      exact Fin.ext (congrArg (@Fin.val n) (pi e))
    rw [right i h,right j (by omega)] at e
    have eq : i.val-n=j.val-n := congrArg Fin.val (qi e)
    exact Fin.ext (by omega)
  have atx (i : Fin c) (h : i.val=n) : f i=x := by
    rw [right _ (by omega),← beg];congr 1;exact Fin.ext (by dsimp;omega)
  have path (i j : Fin c) (e : i.val+1=j.val) : A (f i) (f j) := by
    by_cases h : j.val<n
    · rw [left i (by omega),left j h];exact pe _ _ e
    by_cases eq : j.val=n
    · rw [left i (by omega),atx j eq];apply link;dsimp;omega
    rw [right i (by omega),right j h];apply qe;dsimp;omega
  apply mixedPair A ori f fi path (fun i => high _ (mem i)) a ai pos w onto F exp
    (fun i => (mem_sdiff.mp (mem i)).2) _ z (mem_sdiff.mp (us zu)).2
  · intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    have := (part i).mp (e.symm ▸ zu)
    rw [right i (by omega)] at e
    exact fresh (mem_image.mpr ⟨_,mem_univ _,e⟩)
  · intro i h
    rw [right i (by omega)]
    have eq : (⟨i.val-n,by omega⟩ : Fin (c-n)) = ⟨6-n,by omega⟩ := Fin.ext (by dsimp;omega)
    rwa [eq]
  · apply outz.trans
    apply card_le_card
    intro v hv
    obtain ⟨w,off⟩ := mem_sdiff.mp hv
    obtain ⟨vu,edge⟩ := mem_filter.mp w
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,?_⟩
    intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have := (part i).mp vu
    exact off (mem_image.mpr ⟨_,mem_univ _,(right i (by omega)).symm⟩)
  intro i hi
  by_cases lt : i.val<n
  · rw [left i lt]
    have := (ps ⟨i.val,lt⟩).2.2
    exact ⟨by omega,fun _ => this⟩
  rw [atx i (by omega)]
  exact ⟨one (by omega),by intro h;omega⟩
#print axioms joinFree
end BurrP1.Twin.Spine.Multi.Seven

/- BTAim -/
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b m n : ℕ}
set_option maxHeartbeats 2400000

/-- A collision would give a full-output parent outside the other segment.
    A successor map is needed only on the subset supporting the orbits. -/
theorem distinctAims (S X : Finset V) (sub : X ⊆ S) (g t : V → V)
    (step : ∀ x ∈ X,t x=x ∨ t x=g x)
    (full : ∀ x ∈ X, n+b ≤ (out A S x).card)
    (lt : n < m)
    (move : ∀ x ∈ S, A x (g x))
    (simple : ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j)
    (blocked : ∀ x ∈ X, ∀ y ∈ S, A y (t x) → y ∉ Segment g n x →
      (out A S y \ Segment g n x).card < b) :
    Set.InjOn t (↑X : Set V) := by
  have collide (x y) (hx : x∈X) (hy : y∈X) (hit : t x=g y) : x=y := by
    by_contra ne
    have fresh : y ∉ Segment g n x := by
      intro mem
      have mem' := segmentStep g n x (t x) (step x hx) mem
      have into := (mem_insert.mp mem').resolve_left (Ne.symm ne)
      rw [hit] at into
      obtain ⟨i,hi,eq⟩ := mem_image.mp into
      have low := mem_range.mp hi
      have cycle : g^[i+1] y = g^[0] y := by rw [Function.iterate_succ_apply];exact eq
      have := simple y (sub hy) (i+1) 0 (by omega) (by omega) cycle
      omega
    have few := blocked _ hx y (sub hy) (by rw [hit];exact move _ (sub hy)) fresh
    have cap : (Segment g n x).card ≤ n := card_image_le.trans (by rw [card_range])
    have h := card_sdiff_add_card_inter (out A S y) (Segment g n x)
    have := card_le_card (inter_subset_right (s₁:=out A S y) (s₂:=Segment g n x))
    have := full _ hy
    omega
  intro x hx y hy eq
  rcases step x hx with fx|fx
  · rcases step y hy with fy|fy
    · exact fx.symm.trans (eq.trans fy)
    exact collide x y hx hy (eq.trans fy)
  exact (collide y x hy hx (eq.symm.trans fx)).symm

#print axioms distinctAims

variable [Fintype V]

include ori in
theorem blockedAt (Z F U S : Finset V) (su : S ⊆ U)
    (g : V → V) (move : ∀ x ∈ S, g x ∈ S ∧ A x (g x))
    (simple : ∀ x ∈ S, ∀ i j : ℕ, i < b+c-1-1 → j < b+c-1-1 → g^[i] x = g^[j] x → i=j)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 7 ≤ c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < 7)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (us : U ⊆ Z \ F) (fail : ¬ Placed A a w)
    (x : V) (xs : x ∈ S) (entry : Entry A Z F U x) :
    ∃ v : V, (v=x ∨ v=g x) ∧ ∀ y ∈ S, A y v → y ∉ Segment g (c-5) x →
      (out A S y \ Segment g (c-5) x).card < b := by
  obtain ⟨n,hn,one,p,pi,ps,pe,link⟩ := entry
  let q (i : Fin (c-n)) := g^[i.val] x
  have qi : Function.Injective q := by
    intro i j eq
    exact Fin.ext (simple x xs i.val j.val (by omega) (by omega) eq)
  have qs (i) : q i ∈ S := iterateIn S g (fun v hv => (move v hv).1) x xs i.val
  have qe (i j : Fin (c-n)) (e : i.val+1=j.val) : A (q i) (q j) := by
    unfold q
    rw [← e,Function.iterate_succ_apply']
    exact (move _ (qs i)).2
  have small : univ.image q ⊆ Segment g (c-5) x := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨i.val,mem_range.mpr (by omega),rfl⟩
  refine ⟨q ⟨6-n,by omega⟩,?_,?_⟩
  · change g^[6-n] x=x ∨ g^[6-n] x=g x
    rcases hn with rfl|rfl
    · exact .inr rfl
    exact .inl rfl
  intro y ys hit off
  by_contra! large
  apply fail
  refine joinFree A ori Z F U us hc hn a ai pos w onto exp high x one p pi ps pe link
    q qi (fun i => su (qs i)) qe rfl y (su ys) (fun h => off (small h)) hit ?_
  exact large.trans (card_le_card (sdiff_subset_sdiff (filter_subset_filter _ su) small))
#print axioms blockedAt

include ori in
theorem aims (Z F U S : Finset V) (su : S ⊆ U) (close : ∀ v ∈ S, inc A U v ⊆ S)
    (X : Finset V) (sub : X ⊆ S)
    (src : ∀ x ∈ X, (inc A S x).card+1=b+c-1 ∧ (out A S x).card=b+c-1)
    (g : V → V) (move : ∀ x ∈ S, g x ∈ S ∧ A x (g x))
    (simple : ∀ x ∈ S, ∀ i j : ℕ, i < b+c-1-1 → j < b+c-1-1 → g^[i] x = g^[j] x → i=j)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 7 ≤ c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < 7)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (reach : Reached A Z F U (b+c-1)) (fail : ¬ Placed A a w) :
    ∃ t : V → V, Set.InjOn t (↑X : Set V) ∧ (∀ x ∈ X,t x=x ∨ t x=g x) ∧
      ∀ x ∈ X, ∀ y ∈ S, A y (t x) → y ∉ Segment g (c-5) x →
        (out A S y \ Segment g (c-5) x).card < b := by
  have make (x : V) : ∃ v : V, x ∈ X → (v=x ∨ v=g x) ∧
      ∀ y ∈ S, A y v → y ∉ Segment g (c-5) x → (out A S y \ Segment g (c-5) x).card < b := by
    by_cases hx : x∈X
    · have same : inc A U x = inc A S x := by
        apply Subset.antisymm _ (filter_subset_filter _ su)
        intro y hy
        exact mem_filter.mpr ⟨close _ (sub hx) hy,(mem_filter.mp hy).2⟩
      have entry := reach.2.2 x (su (sub hx)) (by rw [same];exact (src x hx).1)
      obtain ⟨v,ok⟩ := blockedAt A ori Z F U S su g move simple a w hc ai onto pos exp high
        reach.1 fail x (sub hx) entry
      exact ⟨v,fun _ => ok⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose t ht using make
  have step (x) (hx : x∈X) := (ht x hx).1
  have blocked (x) (hx : x∈X) := (ht x hx).2
  refine ⟨t,?_,step,blocked⟩
  exact distinctAims A S X sub g t step
    (fun x hx => by have := (src x hx).2;omega) (by omega)
    (fun x hx => (move x hx).2) simple blocked
#print axioms aims
end BurrP1.Twin.Spine.Multi.Seven

/- BTHole -/
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] (S : Finset V) (g : V → V)
  (stay : ∀ x ∈ S, g x ∈ S)
  {m b l : ℕ} (simple : ∀ x ∈ S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
set_option maxHeartbeats 2000000

include stay simple in
theorem preceding (p : V) (ps : p∈S) (x : V)
    (space : b+1+l ≤ m)
    (i j : ℕ) (lt : i<j) (near : j ≤ i+b+1)
    (target : g^[j] p = x ∨ g^[j] p = g x)
    (inside : g^[i] p ∈ Segment g l x) : g^[i] p=x := by
  obtain ⟨r,rh,eq⟩ := mem_image.mp inside
  have rl := mem_range.mp rh
  by_cases rz : r=0
  · subst r;exact eq.symm
  have orbit : ∃ u < l, g^[u] (g^[j] p) = g^[i] p := by
    rcases target with t|t
    · exact ⟨r,rl,by rw [t];exact eq⟩
    refine ⟨r-1,by omega,?_⟩
    rw [t,← Function.iterate_succ_apply,show (r-1).succ=r by omega]
    exact eq
  obtain ⟨u,ul,e⟩ := orbit
  have turn : g^[u+(j-i)] (g^[i] p) = g^[0] (g^[i] p) := by
    rw [Function.iterate_add_apply,← Function.iterate_add_apply g (j-i) i,show j-i+i=j by omega]
    exact e
  have := simple _ (iterateIn S g stay p ps i) _ _ (by omega) (by omega) turn
  omega
#print axioms preceding

include stay simple in
theorem oneHole (O : Finset V) (p : V) (ps : p∈S) (x : V)
    (space : b+1+l ≤ m) (few : (O \ Segment g l x).card < b)
    (j : ℕ) (lo : b+1 ≤ j) (hi : j<l)
    (target : g^[j] p = x ∨ g^[j] p = g x) :
    ∃ i<j, j ≤ i+b+1 ∧ g^[i] p ∉ O := by
  let I := Ico (j-(b+1)) j
  have size : I.card=b+1 := by unfold I;rw [Nat.card_Ico];omega
  by_contra! no
  have sub : I.image (fun i => g^[i] p) ⊆ insert x (O \ Segment g l x) := by
    intro y hy
    obtain ⟨i,ih,rfl⟩ := mem_image.mp hy
    obtain ⟨a,d⟩ := mem_Ico.mp ih
    have near : j ≤ i+b+1 := by omega
    by_cases h : g^[i] p ∈ Segment g l x
    · exact mem_insert.mpr (.inl (preceding S g stay simple p ps x space i j d near target h))
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨no i d near,h⟩)
  have inj : Set.InjOn (fun i => g^[i] p) ↑I := by
    intro i a j' d eq
    have := (mem_Ico.mp a).2
    have := (mem_Ico.mp d).2
    exact simple _ ps _ _ (by omega) (by omega) eq
  have bound := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_image_iff.mpr inj,size] at bound
  omega
#print axioms oneHole
end BurrP1.Twin.Spine.Multi.Seven

/- BTBill -/
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] (S : Finset V) (g : V → V)
  (stay : ∀ x ∈ S, g x ∈ S)
  {m b l : ℕ} (simple : ∀ x ∈ S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
set_option maxHeartbeats 2000000

/- For a fixed sender let O be its successors and T those successors that
are charged as targets. The witness tail may differ for each member of T. -/
include stay simple in
theorem segmentBill (O T : Finset V) (sub : T ⊆ O)
    (space : b+1+l ≤ m) (p : V) (ps : p∈S) (first : (O \ Segment g l p).card < b)
    (witness : ∀ v∈T, ∃ x, (v=x ∨ v=g x) ∧ (O \ Segment g l x).card < b) :
    T.card < (m-O.card)*(b+4) := by
  let f (i : ℕ) := g^[i] p
  let Q := Segment g l p
  let H := (range l).filter fun i => f i ∉ O
  have account : O.card + H.card < b+l := by
    let K := (range l).filter fun i => f i ∈ O
    have cover : O ⊆ (O \ Q) ∪ K.image f := by
      intro v hv
      by_cases vq : v∈Q
      · obtain ⟨i,ir,rfl⟩ := mem_image.mp vq
        exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨ir,hv⟩,rfl⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv,vq⟩)
    have bound := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le (s:=K) (f:=f)) _))
    have pay : K.card+H.card=l := by
      unfold K H;rw [card_filter_add_card_filter_not,card_range]
    unfold Q at bound
    omega
  let B := (range (b+1)) ∪ H.biUnion (fun i => Ico (i+1) (i+b+2))
  have len : B.card ≤ (H.card+1)*(b+1) := by
    have step : (H.biUnion (fun i => Ico (i+1) (i+b+2))).card ≤ H.card*(b+1) :=
      card_biUnion_le_card_mul _ _ _ (fun i _ => by rw [Nat.card_Ico];omega)
    unfold B
    rw [Nat.add_mul,one_mul]
    apply (card_union_le _ _).trans
    rw [card_range,add_comm]
    exact Nat.add_le_add_right step _
  have cost : T ⊆ (O \ Q) ∪ B.image f := by
    intro v vt
    by_cases vq : v∈Q
    swap
    · exact mem_union_left _ (mem_sdiff.mpr ⟨sub vt,vq⟩)
    obtain ⟨x,target,few⟩ := witness v vt
    obtain ⟨j,jm,rfl⟩ := mem_image.mp vq
    have jl := mem_range.mp jm
    refine mem_union_right _ (mem_image.mpr ⟨j,?_,rfl⟩)
    by_cases early : j<b+1
    · exact mem_union_left _ (mem_range.mpr early)
    obtain ⟨i,ij,near,hole⟩ := oneHole S g stay simple O p ps x space few j
      (by omega) jl target
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,
      mem_filter.mpr ⟨mem_range.mpr (by omega),hole⟩,mem_Ico.mpr ⟨by omega,by omega⟩⟩)
  have bound := (card_le_card cost).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans len) _))
  have mult := Nat.mul_le_mul (show H.card+2 ≤ m-O.card by omega)
    (show b+1 ≤ b+4 by omega)
  rw [Nat.succ_mul (H.card+1) (b+1)] at mult
  unfold Q at bound
  omega
#print axioms segmentBill
end BurrP1.Twin.Spine.Multi.Seven

/- BTCount -/
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b m l : ℕ}
set_option maxHeartbeats 2600000

def Sources (S : Finset V) (m : ℕ) :=
  S.filter fun x => (inc A S x).card=m ∧ (out A S x).card=m+1

omit [DecidableEq V] in
theorem sourceBudget (S : Finset V) (low : ∀ x∈S,m ≤ (inc A S x).card)
    (up : ∀ x∈S,(out A S x).card ≤ m+1) :
    (∑ y ∈ S, (m-(out A S y).card)) ≤ (Sources A S m).card := by
  let test (x : V) := (inc A S x).card=m ∧ (out A S x).card=m+1
  have h : ∀ y∈S, m-(out A S y).card+(out A S y).card ≤
      (if test y then 1 else 0) + (inc A S y).card := by
    intro y hy
    have := low y hy
    have := up y hy
    unfold test
    split <;> omega
  have total := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,
    crossing A S S] at total
  exact Nat.le_of_add_le_add_right total
#print axioms sourceBudget

def Counted (X : Finset V) (g t : V → V) (l : ℕ) (y : V) :=
  X.filter fun x => A y (t x) ∧ y ∉ Segment g l x

theorem senderBound (S X : Finset V) (xs : X ⊆ S)
    (g : V → V) (stay : ∀ x∈S,g x∈S)
    (simple : ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j)
    (space : b+1+l≤m) (t : V → V) (inj : Set.InjOn t X)
    (aim : ∀ x∈X,t x=x ∨ t x=g x)
    (y : V) (busy : (Counted A X g t l y).Nonempty)
    (few : ∀ x∈X,A y (t x) → y ∉ Segment g l x → (out A S y \ Segment g l x).card < b) :
    (Counted A X g t l y).card < (m-(out A S y).card)*(b+4) := by
  let J := Counted A X g t l y
  have sub : J ⊆ X := filter_subset _ _
  have img : J.image t ⊆ out A S y := by
    intro u hu
    obtain ⟨x,xj,rfl⟩ := mem_image.mp hu
    have hx := sub xj
    refine mem_filter.mpr ⟨?_,(mem_filter.mp xj).2.1⟩
    rcases aim x hx with a|a
    · exact a.symm ▸ xs hx
    rw [a];exact stay x (xs hx)
  obtain ⟨p,hp⟩ := busy
  obtain ⟨px,edge,off⟩ := mem_filter.mp hp
  have ne : Set.InjOn t J := fun _ a _ d h => inj (sub a) (sub d) h
  rw [show Counted A X g t l y=J from rfl,← card_image_iff.mpr ne]
  apply segmentBill S g stay simple _ _ img space p (xs px) (few _ px edge off)
  intro v hv
  obtain ⟨x,xj,rfl⟩ := mem_image.mp hv
  obtain ⟨hx,e,z⟩ := mem_filter.mp xj
  exact ⟨x,aim x hx,few x hx e z⟩
#print axioms senderBound

include ori in
theorem demand (S X : Finset V) (g t : V → V) (l b : ℕ)
    (hit : ∀ x∈X, t x ∈ Segment g l x)
    (pay : ∀ x∈X, b+3+l ≤ (inc A S (t x)).card) :
    X.card*(b+4) ≤ ∑ y ∈ S, (Counted A X g t l y).card := by
  have swap : ∑ y ∈ S,(Counted A X g t l y).card =
      ∑ x ∈ X,(inc A S (t x) \ Segment g l x).card := by
    have e (x) : inc A S (t x) \ Segment g l x =
        S.filter (fun y => A y (t x) ∧ y ∉ Segment g l x) := by
      ext; simp [inc,and_assoc]
    simp only [Counted,e,card_filter]
    exact sum_comm
  rw [swap,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  have := pay x hx
  have size : (Segment g l x).card ≤ l := card_image_le.trans (by simp)
  have := card_sdiff_add_card_inter (inc A S (t x)) (Segment g l x)
  have strict : (inc A S (t x) ∩ Segment g l x).card < (Segment g l x).card := by
    apply card_lt_card
    refine ⟨inter_subset_right,fun h => ?_⟩
    have e := (mem_filter.mp (mem_inter.mp (h (hit _ hx))).1).2
    exact ori _ _ e e
  omega
#print axioms demand
end BurrP1.Twin.Spine.Multi.Seven

/- BTClash -/
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b m l : ℕ}
set_option maxHeartbeats 2600000

include ori in
theorem noCharges (S : Finset V) (low : ∀ x∈S,m ≤ (inc A S x).card)
    (up : ∀ x∈S,(out A S x).card ≤ m+1)
    (g : V → V) (stay : ∀ x∈S,g x∈S)
    (simple : ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j)
    (len : 2 ≤ l) (room : b+3+l ≤ m)
    (t : V → V) (inj : Set.InjOn t (Sources A S m))
    (aim : ∀ x∈Sources A S m,t x=x ∨ t x=g x)
    (few : ∀ x∈Sources A S m, ∀ y∈S,A y (t x) → y ∉ Segment g l x →
      (out A S y \ Segment g l x).card < b) :
    ¬ (Sources A S m).Nonempty := by
  intro ne
  let X := Sources A S m
  have xs : X ⊆ S := filter_subset _ _
  have pos : 0<X.card := card_pos.mpr ne
  have hit (x) (hx : x∈X) : t x ∈ Segment g l x := by
    rcases aim _ hx with e|e
    · exact mem_image.mpr ⟨0,mem_range.mpr (by omega),e.symm⟩
    exact mem_image.mpr ⟨1,mem_range.mpr (by omega),e.symm⟩
  have pay (x) (hx : x∈X) : b+3+l ≤ (inc A S (t x)).card := by
    apply room.trans
    apply low
    rcases aim _ hx with e|e
    · rw [e];exact xs hx
    rw [e];exact stay _ (xs hx)
  have req := demand A ori S X g t l b hit pay
  let C := Counted A X g t l
  let cost (y) := (m-(out A S y).card)*(b+4)
  have busy (y) (hy : y∈S) (h : (C y).Nonempty) : (C y).card < cost y :=
    senderBound A S X xs g stay simple (by omega) t inj aim y h
      (fun x hx => few x hx y hy)
  have any : ∃ y∈S,(C y).Nonempty := by
    by_contra! no
    have zero : ∑ y∈S,(C y).card = 0 := sum_eq_zero (fun y hy => by
      have e : C y = ∅ := no y hy
      rw [e,card_empty])
    have lower : 0 < X.card*(b+4) := Nat.mul_pos pos (by omega)
    exact (lower.trans_le req).ne zero.symm
  have strict : ∑ y∈S,(C y).card < ∑ y∈S,cost y := by
    apply sum_lt_sum
    · intro y hy
      by_cases live : (C y).Nonempty
      · exact (busy y hy live).le
      rw [not_nonempty_iff_eq_empty.mp live,card_empty];omega
    obtain ⟨y,hy,live⟩ := any
    exact ⟨y,hy,busy y hy live⟩
  have contradiction := req.trans_lt strict
  unfold cost at contradiction
  rw [← sum_mul] at contradiction
  exact contradiction.not_ge (Nat.mul_le_mul_right _ (sourceBudget A S low up))
#print axioms noCharges
end BurrP1.Twin.Spine.Multi.Seven

/- BTFinish -/
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m : ℕ}
set_option maxHeartbeats 2600000

/-- Passing to a predecessor-closed subset does not spend a prefix. -/
theorem restrictReached (Z F U S : Finset V) (reach : Reached A Z F U m)
    (su : S ⊆ U) (ne : S.Nonempty) (close : ∀ v ∈ S, inc A U v ⊆ S) :
    Reached A Z F S m := by
  have eq (v) (vs : v∈S) : inc A S v=inc A U v := by
    refine Subset.antisymm (filter_subset_filter _ su) ?_
    exact fun x hx => mem_filter.mpr ⟨close v vs hx,(mem_filter.mp hx).2⟩
  refine ⟨su.trans reach.1,⟨ne,?_⟩,?_⟩
  · intro x hx
    rw [eq _ hx]
    exact reach.2.1.2 x (su hx)
  intro x hx a
  rw [eq _ hx] at a
  obtain ⟨n,hn,one,p,pi,ps,pe,link⟩ := reach.2.2 x (su hx) a
  exact ⟨n,hn,one,p,pi,fun i => ⟨(ps i).1,fun h => (ps i).2.1 (su h),(ps i).2.2⟩,pe,link⟩
#print axioms restrictReached

include ori in
theorem resolve (Z F U : Finset V) (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 7≤c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < 7)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (reach : Reached A Z F U (b+c-1)) : Placed A a w := by
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  let M := b+c-1-1
  have exactD : M+1=b+c-1 := by unfold M;omega
  have lowU (x) (hx : x∈U) : M ≤ (inc A U x).card := by
    have := (reach.2.1.2 x hx).1
    have := (reach.2.1.2 x hx).2.1
    omega
  obtain ⟨S,su,ne,cl,g,move,simple⟩ := closedOrbit A U reach.2.1.1 M (by omega) lowU
  have sub := restrictReached A Z F U S reach su ne cl
  have gap := sub.2.1
  have low (x) (hx : x∈S) : M ≤ (inc A S x).card :=
    (lowU x (su hx)).trans (card_le_card (fun y hy =>
      mem_filter.mpr ⟨cl x hx hy,(mem_filter.mp hy).2⟩))
  have up (x) (hx : x∈S) : (out A S x).card ≤ M+1 :=
    (liftOut A x S).trans ((gap.2 x hx).1.trans_eq exactD.symm)
  rcases splitDegree A S gap with reg|⟨x,xs,ind,outd⟩|⟨x,xs,ind,good⟩
  · exact firstRegular A ori S ne reg (m:=c+2+b-1)
      (fun y hy => by have := high y (sub.1 hy);omega) (by omega)
      a w Fin.elim0 ai (by omega) onto (fun y hy => (gap.2 y hy).1)
  · by_contra fail
    let X := Sources A S M
    have xp : X ⊆ S := filter_subset _ _
    have data (y) (hy : y∈X) : (inc A S y).card+1=b+c-1 ∧ (out A S y).card=b+c-1 := by
      obtain ⟨_,i,o⟩ := mem_filter.mp hy
      exact ⟨i ▸ exactD,o.trans exactD⟩
    obtain ⟨t,inj,aim,few⟩ := aims A ori Z F U S su cl X xp data g move simple
      a w hc ai onto pos exp high reach fail
    have ban := noCharges A ori S low up g (fun y hy => (move _ hy).1) simple
      (b:=b) (l:=c-5) (by omega) (by omega) t inj aim few
    exact ban ⟨x,mem_filter.mpr ⟨xs,by omega,by omega⟩⟩
  exact withTail A ori Z F S a w hc ai onto pos exp high sub x xs ind
    (fun _ hn => easyTail A S x xs hb hc hn (fun y hy => ⟨by have := low y hy;omega,good y hy⟩))
#print axioms resolve

include ori in
theorem sharpPair (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 0<c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < 7)
    (chi : ((2*(c+2+b+1)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a w := by
  by_cases short : c≤6
  · exact widened A ori a w hc ai onto (s:=0) (fun z => by have := (a z).isLt;omega) chi
  rcases route A ori a w hc ai onto pos chi with ok|⟨Z,F,U,exp,high,reach⟩
  · exact ok
  exact resolve A ori Z F U a w (by omega) ai onto pos exp high reach
#print axioms sharpPair

/-- All pairs up to 7 at the Burr threshold. No restriction on the host
except the chromatic bound. The shape includes the two positive tip loads. -/
theorem seventh (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b 7 T) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨e,a,w,ai,onto,pos,arcs⟩ := shape
  have hc : 0<c := by have := (a 0).isLt;omega
  have sz : k = c+1+(2+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  rw [← mirror D,← eq,show k=c+2+b+1 by omega] at chi
  obtain ⟨f,fi,fe⟩ := sharpPair E.Adj asym a w hc ai onto pos chi
  exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩
#print axioms seventh
end BurrP1.Twin.Spine.Multi.Seven
namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
include ori in
theorem insideTwo (F : Finset V) (a : Fin 2 → Fin c) (hc : 0<c)
    (hb : 2≤b) (ai : Function.Injective a) (pos : ∀ z,(a z).val ≤ 7+s)
    (bad : ¬ Density.colours A F (c+2*(2+b)+s)) :
    Ready A F b a hc := by
  let R := fun x y : ↥F => A x.val y.val
  have chi := restrictedChi A ori F (by omega) bad
  obtain ⟨p,pi,path,slots⟩ := anyPath R (fun x y => ori x.val y.val) hc (by omega) chi
  let L (i : Fin c) := inc R univ (p i) \ univ.image p
  have cap (i : Fin c) : c+2*(2+b)+s+1 ≤ 2*(L i).card+c+i.val := slots i
  have hall (J : Finset (Fin 2)) : J.card ≤ (J.biUnion (L ∘ a)).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,first⟩ := J.exists_min_image (fun w => (a w).val) ne
      have sub : J.image (Fin.val ∘ a) ⊆ Ico (a z).val (s+8) := by
        intro i hi
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
        exact mem_Ico.mpr ⟨first w hw,by have := pos w;dsimp;omega⟩
      have := card_le_card sub
      rw [card_image_of_injective _ (Fin.val_injective.comp ai),Nat.card_Ico] at this
      have ct : J.card ≤ 2 := by simpa using card_le_univ J
      have sz : J.card ≤ (L (a z)).card := by
        have := cap (a z); have := pos z;omega
      exact sz.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' (L ∘ a)).mp hall
  let P := fun i => (p i).val
  refine ⟨P,fun z => (g z).val, ?_, ?_, ?_, path, ?_, fun z => (g z).property,?_⟩
  · intro i j eq;exact pi (Subtype.ext eq)
  · intro z w eq;exact gi (Subtype.ext eq)
  · intro i z eq;exact (mem_sdiff.mp (gl z)).2 (mem_image.mpr ⟨_,mem_univ i,Subtype.ext eq⟩)
  · intro z;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  let o : Fin c := ⟨0,hc⟩
  have big : 2+b+1 ≤ (L o).card := by
    have := cap o; have : o.val=0 := rfl; omega
  apply big.trans
  rw [← card_image_of_injective (L o) (Subtype.val_injective (p:=fun x => x∈F))]
  apply card_le_card
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨mem,off⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2⟩,?_⟩
  intro inj
  obtain ⟨i,_,e⟩ := mem_image.mp inj
  exact off (mem_image.mpr ⟨i,mem_univ _,Subtype.ext e⟩)
#print axioms insideTwo


/-- A single available parent suffices only in the final slot of a funded path. -/
def token (F : Finset V) (s : ℕ) (x : V) :=
  if 2 ≤ (inc A F x).card then s+8 else (inc A F x).card

include ori in
theorem fundedTwo (Z F : Finset V) (a : Fin 2 → Fin c)
    (hc : 0<c) (ai : Function.Injective a) (pos : ∀ z,(a z).val < s+8)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (path : SpinePath A (Z \ F) (token A F s) (s+8) c) : Ready A F b a hc := by
  obtain ⟨p,pi,safe,e⟩ := path
  let L := fun z => inc A F (p (a z))
  have hall (J : Finset (Fin 2)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,first⟩ := J.exists_min_image (fun w => (a w).val) ne
      have sub : J.image (Fin.val ∘ a) ⊆ Ico (a z).val (s+8) := by
        intro i hi
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
        exact mem_Ico.mpr ⟨first w hw,pos w⟩
      have := card_le_card sub
      rw [card_image_of_injective _ (Fin.val_injective.comp ai),Nat.card_Ico] at this
      have sz : J.card ≤ 2 := by simpa using card_le_univ J
      have h : s+8 ≤ (if 2 ≤ (L z).card then s+8 else (L z).card) + (a z).val := (safe _).2
      exact (le_trans (show J.card ≤ (L z).card by split at h <;> omega) (card_le_card
        (fun _ k => mem_biUnion.mpr ⟨z,hz,k⟩)))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have mem (z) : g z ∈ F := (mem_filter.mp (gl z)).1
  refine ⟨p,g,pi,gi,?_,e,fun z => (mem_filter.mp (gl z)).2,mem,?_⟩
  · intro i z eq
    exact (mem_sdiff.mp (safe i).1).2 (eq.symm ▸ mem z)
  have := outside A ori univ p ⟨0,hc⟩
  have := high _ (safe ⟨0,hc⟩).1
  omega

#print axioms fundedTwo


end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000

/-- A prefix of n vertices. Its last position alone may have just one parent. -/
def Gate (Z F U : Finset V) (x : V) (n : ℕ) : Prop :=
  ∃ p : Fin n → V, Function.Injective p ∧
    (∀ i,p i ∈ Z \ F ∧ p i ∉ U ∧ 1 ≤ (inc A F (p i)).card ∧
        (i.val+1<n → 2 ≤ (inc A F (p i)).card)) ∧
    (∀ i j,i.val+1=j.val → A (p i) (p j)) ∧ ∀ i,i.val+1=n → A (p i) x

def Extra (Z F : Finset V) (s : ℕ) (f : V → ℕ) (x : V) :=
  x ∈ Z \ F ∧ f x=0 ∧ 1 ≤ (inc A F x).card ∧ ∃ y, A y x ∧ f y=s+5

/- Reuse the colour of rank s+6. A maximal extension is needed only at this rank. -/
include ori in
theorem enlarge (Z F : Finset V) (f : V → ℕ) (s : ℕ)
    :
    ∃ P : Finset V, (∀ x∈P, Extra A Z F s f x) ∧
      (∀ x∈P, ∀ y, y∈P ∨ f y=s+6 → ¬ A x y ∧ ¬ A y x) ∧
      ∀ x, Extra A Z F s f x → x∉P → ∃ y, (y∈P ∨ f y=s+6) ∧ (A x y ∨ A y x) := by
  let ok (P : Finset V) := (∀ x∈P, Extra A Z F s f x) ∧
      (∀ x∈P, ∀ y, y∈P ∨ f y=s+6 → ¬ A x y ∧ ¬ A y x)
  let C := univ.filter ok
  obtain ⟨P,hp,top⟩ := C.exists_max_image Finset.card ⟨∅,by simp [C,ok]⟩
  obtain ⟨a,b⟩ := (mem_filter.mp hp).2
  refine ⟨P,a,b,?_⟩
  intro x hx off
  by_contra! none
  have bigger : insert x P ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · exact hx
      exact a y h
    intro y hy z hz
    by_cases e : y=x
    · subst y
      by_cases h : z=x
      · subst z;exact ⟨fun p => ori _ _ p p,fun p => ori _ _ p p⟩
      exact none z (hz.imp_left fun m => (mem_insert.mp m).resolve_left h)
    have yp := (mem_insert.mp hy).resolve_left e
    by_cases h : z=x
    · subst z;exact (none y (.inl yp)).symm
    exact b y yp z (hz.imp_left fun m => (mem_insert.mp m).resolve_left h)
  exact (card_lt_card (ssubset_insert off)).not_ge (top _ bigger)

#print axioms enlarge

def tag (f : V → ℕ) (P : Finset V) (s : ℕ) (x : V) :=
  if x ∈ P then s+6 else f x

theorem paint (Z F P : Finset V) (f : V → ℕ)
    (hc : s+8≤c) (room : c-1+n ≤ r)
    (pal : Density.colours A F n)
    (opt : Maximal A (Z \ F) (token A F s) (s+8) f)
    (bd : ∀ x,f x<c)
    (sep : ∀ x∈P, ∀ y, y∈P ∨ f y=s+6 → ¬ A x y ∧ ¬ A y x) :
    ∃ p : V → Fin r, Proper A (Mark (tag f P s) ∪ F) p ∧
      ∀ x ∈ Mark (tag f P s), (p x).val+1=tag f P s x := by
  obtain ⟨g,good⟩ := pal
  let h := tag f P s
  have bound (x) : h x < c := by unfold h tag; have := bd x;split <;> omega
  have diff (x y) (xp : 0<h x) (yp : 0<h y) (e : (fromRel A).Adj x y) : h x ≠ h y := by
    have forward (v w) (hv : v∈P) (adj : (fromRel A).Adj v w) (eq : h v=h w) : False := by
      have hw : w∈P ∨ f w=s+6 := by
        by_cases ww : w∈P
        · exact .inl ww
        simp only [h,tag,if_pos hv,if_neg ww] at eq
        exact .inr eq.symm
      exact ((fromRel_adj _ _ _).mp adj).2.elim (sep v hv w hw).1 (sep v hv w hw).2
    intro eq
    by_cases hx : x∈P
    · exact forward x y hx e eq
    by_cases hy : y∈P
    · exact forward y x hy e.symm eq.symm
    simp only [h,tag,if_neg hx,if_neg hy] at xp yp eq
    exact apart A opt xp yp e eq
  let p (x : V) : Fin (r) :=
    ⟨if 0 < h x then h x-1 else c-1+(g x).val,by
       have := bound x;have := (g x).isLt;split <;> omega⟩
  have ini (x) (a : x ∈ Mark h ∪ F) (zero : ¬0<h x) : x ∈ F :=
    (mem_union.mp a).resolve_left (fun u => zero (mem_filter.mp u).2)
  refine ⟨p,?_,?_⟩
  · intro x hx y hy e eq
    have z := congrArg Fin.val eq
    have := bound x;have := bound y
    dsimp only [p] at z
    split_ifs at z with xp yp yp
    · exact diff x y xp yp e (by omega)
    · omega
    · omega
    have xf := ini _ hx xp
    have yf := ini _ hy yp
    rcases ((fromRel_adj _ _ _).mp e).2 with a|a
    · exact good x xf y yf a (Fin.ext (by omega))
    exact good y yf x xf a (Fin.ext (by omega))
  intro x u
  have v := (mem_filter.mp u).2
  change (p x).val+1=h x; change 0<h x at v;dsimp only [p];rw [if_pos v];omega

#print axioms paint

end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000

omit [Fintype V] in
theorem harvest (Z F U P : Finset V) (f : V → ℕ)
    (val : Valid A (Z \ F) (token A F s) (s+8) f)
    (off : ∀ z ∈ U, tag f P s z=0)
    (fresh : ∀ z∈P, Extra A Z F s f z)
    (x y : V) (link : A y x) (lo : s+5 ≤ tag f P s y) (hi : tag f P s y ≤ s+7) :
    Gate A Z F U x (tag f P s y) := by
  let n := tag f P s y
  have base : y ∈ Z \ F ∧ 1 ≤ (inc A F y).card ∧
      (f y=0 ∨ f y=n) ∧ ∃ z,A z y ∧ f z+1=n := by
    by_cases h : y∈P
    · obtain ⟨ys,o,u,z,zy,r⟩ := fresh _ h
      exact ⟨ys,u,.inl o,z,zy,by simp [n,tag,h,r]⟩
    have e : f y=n := (if_neg h).symm
    obtain ⟨u,v,w⟩ := val y (by omega)
    exact ⟨u,by unfold token at v;split at v <;> omega,.inr e,by rw [← e];exact w (by omega)⟩
  obtain ⟨ys,room,fy,z,zy,r⟩ := base
  obtain ⟨p,last,rk,walk⟩ := traceRank A _ _ _ val (n-2) z (by omega)
  let q (i : Fin n) := if i.val+1=n then y else p i.val
  have rank (i : Fin n) (h : i.val+1<n) : f (q i)=i.val+1 := by
    rw [show q i=p i.val from if_neg (by omega)];exact rk _ (by omega)
  have top (i : Fin n) (h : i.val+1=n) : q i=y := if_pos h
  refine ⟨q,?_,?_,?_,?_⟩
  · intro i j e
    have r' : f (q i)=f (q j) := congrArg f e
    by_cases a : i.val+1=n
    · rw [top i a] at r'
      by_cases h : j.val+1=n
      · exact Fin.ext (by omega)
      rw [rank j (by omega)] at r';omega
    rw [rank i (by omega)] at r'
    by_cases h : j.val+1=n
    · rw [top j h] at r';omega
    rw [rank j (by omega)] at r';exact Fin.ext (by omega)
  · intro i
    by_cases a : i.val+1=n
    · rw [top i a]
      exact ⟨ys,fun e => by have := off _ e;omega,room,fun _ => by omega⟩
    have v := rank i (by omega)
    obtain ⟨u,big,_⟩ := val _ (show 0<f (q i) by omega)
    have rich : 2≤(inc A F (q i)).card := by unfold token at big;split at big <;> omega
    exact ⟨u,fun h => by have := off _ h;unfold tag at this;split at this <;> omega,
      by omega,fun _ => rich⟩
  · intro i j e
    rw [show q i=p i.val from if_neg (by omega)]
    by_cases a : j.val+1=n
    · rw [top j a,show i.val=n-2 by omega,last];exact zy
    rw [show q j=p j.val from if_neg a,← e]
    exact walk _ (by omega)
  intro i e
  rwa [top i e]
#print axioms harvest
end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000

def Front (Z F U : Finset V) (s D : ℕ) : Prop :=
  U ⊆ Z \ F ∧ U.Nonempty ∧ ∀ x∈U, (out A univ x).card ≤ D ∧
      D ≤ (inc A U x).card+2 ∧ ((inc A U x).card<D →
        ∃ n,s+5≤n ∧ n≤s+7 ∧ ((inc A U x).card < (out A U x).card → s+6≤n) ∧
          Gate A Z F U x n)

include ori in
theorem accessTwo (Z F : Finset V) (a : Fin 2 → Fin c)
    (hc : s+8≤c) (ai : Function.Injective a) (pos : ∀ z,(a z).val < s+8)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (thin : ∀ x ∉ F, (out A univ x).card ≤ b+c-1)
    (bad : ¬ Density.colours A Z (2*(b+c-1)+5+s)) (pal : Density.colours A F (c+2*(2+b)+s)) :
    Ready A F b a (by omega) ∨ ∃ U, Front A Z F U s (b+c-1) := by
  by_cases path : SpinePath A (Z \ F) (token A F s) (s+8) c
  · exact .inl (fundedTwo A ori Z F a (by omega) ai pos high path)
  right
  obtain ⟨f,hf⟩ := best A _ _ _ (by omega : 0<c) path
  obtain ⟨P,extraP,sep,maxi⟩ := enlarge A ori Z F f s
  obtain ⟨p,pp,eq⟩ := paint A Z F P f hc (r:=2*(b+c-1)+5+s) (by omega) pal hf
    (bounded A _ _ _ (by omega) path hf.1) sep
  let d := tag f P s
  let G := Mark d ∪ F
  obtain ⟨U,su,ne,lim⟩ := obstruction A ori Z G p pp bad
  have rest {x} (h : x ∈ U) : x ∈ Z \ F ∧ d x=0 := by
    obtain ⟨u,v⟩ := mem_sdiff.mp (su h)
    have nz : ¬0 < d x := fun a => v (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩))
    exact ⟨mem_sdiff.mpr ⟨u,fun a => v (mem_union_right _ a)⟩,by omega⟩
  refine ⟨U,fun _ h => (rest h).1,ne,?_⟩
  intro x hx
  obtain ⟨u,zero⟩ := rest hx
  have total := thin x (mem_sdiff.mp u).2
  let extra := (Mark d).filter fun y => A y x
  have outP : x∉P := by intro e;simp [d,tag,e] at zero
  have zero' : f x=0 := by simpa [d,tag,outP] using zero
  have low := start A _ _ _ hf u zero'
  have h : (inc A F x).card ≤ 1 := by unfold token at low;split at low <;> omega
  have fit (y) (hy : y ∈ extra) : d y + (inc A F x).card ≤ s+7 := by
    obtain ⟨v,a⟩ := mem_filter.mp hy
    have high' : 0<d y := (mem_filter.mp v).2
    have ny : y ≠ x := by intro e;subst x;omega
    by_cases yp : y∈P
    · rw [show d y=s+6 from if_pos yp];omega
    rw [show d y=f y from if_neg yp] at high' ⊢
    have pay := promote A _ _ _ hf a ny high' u (.inl zero')
    unfold token at pay
    split at pay <;> omega
  have fee : (extra.image p).card ≤ s+7-(inc A F x).card := by
    apply little
    intro y hy
    have a : (p y).val+1=d y := eq y (mem_filter.mp hy).1
    have := fit y hy
    omega
  have split : Near A G x ⊆ (out A G x ∪ inc A F x) ∪ extra := by
    intro y hy
    rcases mem_union.mp hy with e|e
    · obtain ⟨mem,a⟩ := mem_filter.mp e
      rcases mem_union.mp mem with mf|ff
      · exact mem_union_right _ (mem_filter.mpr ⟨mf,a⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ff,a⟩))
    exact mem_union_left _ (mem_union_left _ e)
  have colors : ((Near A G x).image p).card ≤ (out A G x).card+(inc A F x).card+
      (extra.image p).card := by
    have h := card_le_card (image_mono (f:=p) split)
    rw [image_union] at h
    exact h.trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (card_union_le _ _)) _))
  have dis : Disjoint (out A U x) (out A G x) :=
    Finset.disjoint_left.mpr fun _ h v => (mem_sdiff.mp (su (mem_filter.mp h).1)).2
        (mem_filter.mp v).1
  have sub : out A U x ∪ out A G x ⊆ out A univ x :=
    union_subset (filter_subset_filter _ (subset_univ _)) (filter_subset_filter _ (subset_univ _))
  have all := card_le_card sub
  rw [card_union_of_disjoint dis] at all
  have := lim x hx

  refine ⟨total,by omega,?_⟩
  intro tight
  have highRank : ∃ y ∈ extra, s+6 ≤ d y + (inc A F x).card := by
    by_contra! no
    have less : (extra.image p).card ≤ s+5-(inc A F x).card := by
      apply little
      intro y hy
      have a : (p y).val+1=d y := eq y (mem_filter.mp hy).1
      have := no y hy
      omega
    omega
  have gate (y) (hy : y∈extra) (lo : s+5 ≤ d y) : Gate A Z F U x (d y) :=
    harvest A Z F U P f hf.1 (fun _ m => (rest m).2) extraP x y (mem_filter.mp hy).2
      lo (by change d y ≤ _;have := fit _ hy;omega)
  obtain ⟨y,hy,lev⟩ := highRank
  have := fit y hy
  by_cases long : s+6≤d y
  · exact ⟨d y,by omega,by omega,fun _ => long,gate y hy (by omega)⟩
  have base : Extra A Z F s f x := by
    have yp : y∉P := by intro yp;rw [show d y=s+6 from if_pos yp] at long;omega
    exact ⟨u,zero',by omega,y,(mem_filter.mp hy).2,by rw [← show d y=f y from if_neg yp];omega⟩
  obtain ⟨z,hz,adj⟩ := maxi _ base outP
  have dz : d z=s+6 := by unfold d tag;split; rfl;exact hz.resolve_left (by assumption)
  have zm : z∈Mark d := mem_filter.mpr ⟨mem_univ _,by omega⟩
  rcases adj with e|e
  ·
    by_cases rich : ∃ v ∈ extra,s+6≤d v
    · obtain ⟨v,hv,lv⟩ := rich
      exact ⟨d v,by omega,by have := fit v hv;omega,fun _ => lv,gate _ hv (by omega)⟩
    push Not at rich
    have less : (extra.image p).card ≤ s+5 := by
      apply little
      intro v hv
      have a : (p v).val+1=d v := eq v (mem_filter.mp hv).1
      have := rich v hv
      omega
    have incZ : 1 ≤ (out A G x).card :=
      card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_union_left _ zm,e⟩⟩
    exact ⟨d y,by omega,by omega,by intro;omega,gate _ hy (by omega)⟩
  exact ⟨d z,by omega,by omega,fun _ => by omega,
    gate z (mem_filter.mpr ⟨zm,e⟩) (by omega)⟩
#print axioms accessTwo

end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
include ori in
theorem routeTwo (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : s+8≤c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < s+8)
    (chi : ((2*(c+2+b+1)-2+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a w ∨ ∃ Z F U,
      Expand (Thirteen.flip A) (b+c-1) 2 F ∧
      (∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card) ∧ Front A Z F U s (b+c-1) := by
  have ht : 0<2 := by decide
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  have sz : (c+2+b-1)+2=c+2+b+1 := by omega
  obtain ⟨F,exp,thin⟩ := reserve A ori (D:=b+c-1) ht
  by_cases pal : Density.colours A F (c+2*(2+b)+s)
  · rw [show 2*(c+2+b+1)-2+s=2*(b+c-1)+5+s+1 by omega] at chi
    obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=2*(b+c-1)+5+s) (by omega) chi
    have allDeg (x) (hx : x∈Z) :
        2*(b+c-1)+5 ≤ (inc A univ x).card+(out A univ x).card :=
      le_trans (by omega : 2*(b+c-1)+5≤2*(b+c-1)+5+s) ((deg _ hx).trans (Nat.add_le_add (liftOut (Thirteen.flip A) x Z) (liftOut A x Z)))
    have hi : ∀ x∉F,(out A univ x).card ≤ b+c-1 := fun x hx => (thin x hx).2
    have high : ∀ x ∈ Z \ F,c+b+2 ≤ (inc A univ x).card := by
      intro x hx
      obtain ⟨xZ,xF⟩ := mem_sdiff.mp hx
      have := allDeg x xZ
      have := hi x xF
      omega
    rcases accessTwo A ori Z F a hc ai pos high hi bad pal with ok|⟨U,hU⟩
    · exact .inl (restoreLate A F a w Fin.elim0 (by omega) onto exp ok)
    exact .inr ⟨Z,F,U,exp,high,hU⟩
  exact .inl (restoreLate A F a w Fin.elim0 (by omega) onto exp
    (insideTwo A ori F a (by omega) hb ai (s:=s) (fun z => by have := pos z;omega) pal))
#print axioms routeTwo
end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000

def Free (S Q : Finset V) (b : ℕ) (v : V) :=
  (inc A S v \ Q).filter fun y => b ≤ (out A S y \ Q).card

def Covers (L : ℕ → Finset V) (r : ℕ) : Prop :=
  (∀ i, i<r → (L i).Nonempty) ∧
  ∀ i j : ℕ, i<j → j<r → ∃ y∈L i, ∃ z∈L j, y≠z

omit [Fintype V] [DecidableEq V] in
theorem assignTwo (a : Fin 2 → Fin c) (ai : Function.Injective a)
    (pos : ∀ z, (a z).val < r)
    (L : Fin c → Finset V)
    (ok : ∀ i j : Fin c,i.val < j.val → j.val < r → ∃ y∈L i, ∃ z∈L j, y≠z) :
    ∃ g : Fin 2 → V, Function.Injective g ∧ ∀ z, g z ∈ L (a z) := by
  have pair : ∃ y∈L (a 0), ∃ z∈L (a 1), y≠z := by
    rcases lt_or_gt_of_ne (show (a 0).val ≠ (a 1).val from fun h =>
      absurd (ai (Fin.ext h)) (by decide)) with e|e
    · exact ok _ _ e (pos 1)
    obtain ⟨z,hz,y,hy,d⟩ := ok _ _ e (pos 0)
    exact ⟨y,hy,z,hz,d.symm⟩
  obtain ⟨y,hy,z,hz,d⟩ := pair
  refine ⟨fun i => if i=0 then y else z,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [d,Ne.symm d]
  intro i
  fin_cases i <;> simp [hy,hz]

#print axioms assignTwo

omit [Fintype V] [DecidableEq V] in
theorem separate (F : Finset V) (p : Fin c → V) (a : Fin 2 → Fin c)
    (ai : Function.Injective a) (pos : ∀ z, (a z).val < r)
    (n : ℕ) (L : ℕ → Finset V)
    (rich : ∀ i : Fin c, i.val<n → 1 ≤ (inc A F (p i)).card ∧
      (i.val+1<n → 2 ≤ (inc A F (p i)).card))
    (outsideF : ∀ i, ∀ z ∈ L i, z∉F)
    (enough : Covers L (r-n)) :
    ∃ g : Fin 2 → V, Function.Injective g ∧ ∀ z,
      g z ∈ if (a z).val < n then inc A F (p (a z)) else L ((a z).val-n) := by
  apply assignTwo a ai pos (fun i => if i.val < n then inc A F (p i) else L (i.val-n))
  intro i j ij jr
  by_cases a : j.val<n
  · rw [if_pos a,if_pos (by omega)]
    obtain ⟨z,hz⟩ := card_pos.mp (rich j a).1
    obtain ⟨y,hy,d⟩ := exists_mem_notMem_of_card_lt_card
      (show ({z} : Finset V).card < (inc A F (p i)).card by
        rw [card_singleton];exact (rich i (by omega)).2 (by omega))
    exact ⟨y,hy,z,hz,fun e => d (mem_singleton.mpr e)⟩
  rw [if_neg a]
  by_cases x : i.val<n
  · rw [if_pos x]
    obtain ⟨y,hy⟩ := card_pos.mp (rich i x).1
    obtain ⟨z,hz⟩ := enough.1 (j.val-n) (by omega)
    exact ⟨y,hy,z,hz,fun h => outsideF _ _ hz (h ▸ (mem_filter.mp hy).1)⟩
  rw [if_neg x]
  exact enough.2 _ _ (by omega) (by omega)
#print axioms separate
end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000

include ori in
theorem joinOrbit (Z F S : Finset V) (us : S ⊆ Z \ F)
    (x : V) (xs : x∈S) (entry : Gate A Z F S x n)
    (hc : n<c) (size : c-n≤l) (space : l≤m)
    (g : V → V) (move : ∀ v∈S,g v∈S ∧ A v (g v))
    (simple : ∀ v∈S, ∀ i j : ℕ,i<m → j<m → g^[i] v=g^[j] v → i=j)
    (a : Fin 2 → Fin c) (ai : Function.Injective a) (pos : ∀ j, (a j).val < r)
    (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (enough : Covers (fun i => Free A S (Segment g l x) b (g^[i] x)) (r-n)) :
    Placed A a w := by
  obtain ⟨p,pi,ps,pe,link⟩ := entry
  let q (i : Fin (c-n)) := g^[i.val] x
  have qi : Function.Injective q := fun i j h =>
    Fin.ext (simple x xs i.val j.val (by omega) (by omega) h)
  have qs (i) : q i∈S := iterateIn S g (fun u hu => (move u hu).1) x xs _
  have qe (i j : Fin (c-n)) (e : i.val+1=j.val) : A (q i) (q j) := by
    unfold q
    rw [← e,Function.iterate_succ_apply']
    exact (move _ (qs i)).2
  have beg : q ⟨0,by omega⟩ = x := rfl
  let f (i : Fin c) := if h : i.val < n then p ⟨i.val,h⟩ else q ⟨i.val-n,by omega⟩
  have left (i : Fin c) (h : i.val < n) : f i = p ⟨i.val,h⟩ := dif_pos h
  have right (i : Fin c) (h : ¬i.val < n) : f i = q ⟨i.val-n,by omega⟩ := dif_neg h
  have part (i : Fin c) : f i ∈ S ↔ n ≤ i.val := by
    by_cases h : i.val < n
    · rw [left i h];exact iff_of_false (ps _).2.1 (by omega)
    rw [right i h];exact iff_of_true (qs _) (by omega)
  have mem (i) : f i ∈ Z \ F := by
    by_cases h : i.val < n
    · rw [left i h];exact (ps _).1
    exact us ((part i).mpr (by omega))
  have fi : Function.Injective f := by
    intro i j e
    have same : n ≤ i.val ↔ n ≤ j.val := by rw [← part,← part,e]
    by_cases h : i.val < n
    · rw [left i h,left j (by omega)] at e
      exact Fin.ext (congrArg (@Fin.val n) (pi e))
    rw [right i h,right j (by omega)] at e
    have eq : i.val-n=j.val-n := congrArg Fin.val (qi e)
    exact Fin.ext (by omega)
  have atx (i : Fin c) (h : i.val=n) : f i=x := by
    rw [right _ (by omega),← beg];congr 1;exact Fin.ext (by dsimp;omega)
  have path (i j : Fin c) (e : i.val+1=j.val) : A (f i) (f j) := by
    by_cases h : j.val<n
    · rw [left i (by omega),left j h];exact pe _ _ e
    by_cases eq : j.val=n
    · rw [left i (by omega),atx j eq];apply link;dsimp;omega
    rw [right i (by omega),right j h];apply qe;dsimp;omega

  let Q := Segment g l x
  let L (i : ℕ) := Free A S Q b (g^[i] x)
  have offS (v : V) (vs : v∈S) (fresh : v∉Q) : v∉univ.image f := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    have := (part i).mp (e.symm ▸ vs)
    rw [right i (by omega)] at e
    exact fresh (mem_image.mpr ⟨i.val-n,mem_range.mpr (by omega),e⟩)
  have rich (i : Fin c) (h : i.val<n) : 1 ≤ (inc A F (f i)).card ∧
      (i.val+1<n → 2 ≤ (inc A F (f i)).card) := by
    rw [left i h];exact (ps _).2.2
  have outF (i) (z) (hz : z∈L i) : z∉F :=
    (mem_sdiff.mp (us (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hz).1).1).1)).2
  obtain ⟨d,di,dh⟩ := separate A F f a ai pos n L rich outF enough
  have ok (j) : A (d j) (f (a j)) ∧ d j ∉ univ.image f ∧
      b ≤ (out A univ (d j) \ univ.image f).card := by
    have h := dh j
    by_cases lt : (a j).val<n
    swap
    · rw [if_neg lt] at h
      obtain ⟨inQ,num⟩ := mem_filter.mp h
      obtain ⟨iv,miss⟩ := mem_sdiff.mp inQ
      obtain ⟨ds,edge⟩ := mem_filter.mp iv
      rw [right _ lt]
      refine ⟨edge,offS _ ds miss,num.trans (card_le_card ?_)⟩
      intro v hv
      obtain ⟨att,free⟩ := mem_sdiff.mp hv
      obtain ⟨vs,vy⟩ := mem_filter.mp att
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vy⟩,offS _ vs free⟩
    rw [if_pos lt] at h
    obtain ⟨inside,e⟩ := mem_filter.mp h
    refine ⟨e,?_,?_⟩
    · intro got
      obtain ⟨i,_,eq⟩ := mem_image.mp got
      exact (mem_sdiff.mp (mem i)).2 (eq.symm ▸ inside)
    obtain ⟨u,hu,num⟩ := exp {d j} (singleton_subset_iff.mpr inside)
      (singleton_nonempty _) (by simp)
    rw [mem_singleton.mp hu] at num
    have ub : (univ.image f).card ≤ c := card_image_le.trans (by simp)
    have full : b+c-1 < (out A univ (d j)).card := num.trans_le (card_le_card sdiff_subset)
    have := card_sdiff_add_card_inter (out A univ (d j)) (univ.image f)
    have := card_le_card (inter_subset_right (s₁:=out A univ (d j)) (s₂:=univ.image f))
    omega
  exact buildMixed A ori f fi path (fun i => high _ (mem i)) a w onto d di
    (fun z => ⟨(ok z).1,(ok z).2.1⟩) (fun z => (ok z).2.2)
#print axioms joinOrbit
end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] (S : Finset V) (g : V → V)
  (stay : ∀ x ∈ S, g x ∈ S)
  {m b l d : ℕ} (simple : ∀ x ∈ S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
set_option maxHeartbeats 2000000


include stay simple in
theorem holes (O : Finset V) (p : V) (ps : p∈S) (x : V)
    (space : b+d+l ≤ m) (few : (O \ Segment g l x).card < b)
    (j : ℕ) (lo : b+d ≤ j) (hi : j<l)
    (target : g^[j] p = x ∨ g^[j] p = g x) :
    d ≤ (((range l).filter fun i => g^[i] p ∉ O).filter fun i => i<j ∧ j≤ i+(b+d)).card := by
  let I := Ico (j-(b+d)) j
  have size : I.card=b+d := by unfold I;rw [Nat.card_Ico];omega
  let K := I.filter fun i => g^[i] p ∈ O
  have sub : K.image (fun i => g^[i] p) ⊆ insert x (O \ Segment g l x) := by
    intro y hy
    obtain ⟨i,ih,rfl⟩ := mem_image.mp hy
    obtain ⟨mem,hit⟩ := mem_filter.mp ih
    obtain ⟨a,c⟩ := mem_Ico.mp mem
    by_cases h : g^[i] p ∈ Segment g l x
    · exact mem_insert.mpr (.inl (preceding S g stay simple p ps x
        (b:=b+d-1) (l:=l) (by omega) i j c (by omega) target h))
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hit,h⟩)
  have inj : Set.InjOn (fun i => g^[i] p) ↑K := by
    intro i a j' u eq
    have := (mem_Ico.mp (mem_filter.mp a).1).2
    have := (mem_Ico.mp (mem_filter.mp u).1).2
    exact simple _ ps _ _ (by omega) (by omega) eq
  have bound := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_image_iff.mpr inj] at bound
  have cut : K.card+(I.filter fun i => g^[i] p ∉ O).card=I.card :=
    card_filter_add_card_filter_not _
  apply le_trans (show d≤(I.filter fun i => g^[i] p ∉ O).card by omega)
  apply card_le_card
  intro i hi'
  obtain ⟨mem,miss⟩ := mem_filter.mp hi'
  obtain ⟨a,c⟩ := mem_Ico.mp mem
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),miss⟩,c,by omega⟩
#print axioms holes

theorem countBands (H J : Finset ℕ) (w d : ℕ)
    (hit : ∀ j ∈ J,d ≤ (H.filter fun i => i<j ∧ j≤ i+w).card) :
    J.card*d ≤ H.card*w := by
  have pay := sum_le_sum hit
  rw [sum_const,smul_eq_mul] at pay
  apply pay.trans
  have swap : (∑ j ∈ J,(H.filter fun i => i<j ∧ j≤ i+w).card) =
      ∑ i ∈ H,(J.filter fun j => i<j ∧ j≤ i+w).card := by
    simp only [card_filter]
    exact sum_comm
  rw [swap,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  have sub : (J.filter fun j => i<j ∧ j≤ i+w) ⊆ Ico (i+1) (i+w+1) := by
    intro j hj
    obtain ⟨_,a,c⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨a,by omega⟩
  exact (card_le_card sub).trans (by rw [Nat.card_Ico];omega)
#print axioms countBands
end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] (S : Finset V) (g : V → V)
  (stay : ∀ x ∈ S, g x ∈ S)
  {m b l d : ℕ} (simple : ∀ x ∈ S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
set_option maxHeartbeats 2000000

/- For a fixed sender let O be its successors and T those successors that
are charged as targets. The witness tail may differ for each member of T. -/
include stay simple in
theorem intervalBill (O T : Finset V) (sub : T ⊆ O)
    (hd : 0<d) (space : b+2*d+l ≤ m+1) (p : V) (ps : p∈S) (first : (O \ Segment g l p).card < b)
    (witness : ∀ v∈T, ∃ x, (v=x ∨ v=g x) ∧ (O \ Segment g l x).card < b) :
    T.card*d ≤ (m-O.card)*(b+d) := by
  let f (i : ℕ) := g^[i] p
  let Q := Segment g l p
  let H := (range l).filter fun i => f i ∉ O
  have account : O.card + H.card < b+l := by
    let K := (range l).filter fun i => f i ∈ O
    have cover : O ⊆ (O \ Q) ∪ K.image f := by
      intro v hv
      by_cases vq : v∈Q
      · obtain ⟨i,ir,rfl⟩ := mem_image.mp vq
        exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨ir,hv⟩,rfl⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv,vq⟩)
    have bound := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le (s:=K) (f:=f)) _))
    have pay : K.card+H.card=l := by
      unfold K H;rw [card_filter_add_card_filter_not,card_range]
    unfold Q at bound
    omega

  let J := (range l).filter fun j => b+d≤j ∧ f j∈T
  have charge : J.card*d ≤ H.card*(b+d) := by
    apply countBands
    intro j hj
    obtain ⟨mem,lo,ft⟩ := mem_filter.mp hj
    obtain ⟨x,step,few⟩ := witness _ ft
    exact holes S g stay simple _ _ ps x (by omega) few j lo (mem_range.mp mem) step
  have cover : T ⊆ (O \ Q) ∪ ((range (b+d) ∪ J).image f) := by
    intro v vt
    by_cases vq : v∈Q
    swap
    · exact mem_union_left _ (mem_sdiff.mpr ⟨sub vt,vq⟩)
    obtain ⟨j,jm,rfl⟩ := mem_image.mp vq
    refine mem_union_right _ (mem_image.mpr ⟨j,?_,rfl⟩)
    by_cases early : j<b+d
    · exact mem_union_left _ (mem_range.mpr early)
    exact mem_union_right _ (mem_filter.mpr ⟨jm,by omega,vt⟩)
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (card_union_le _ _)) _))
  rw [card_range] at bound
  unfold Q at bound
  have upper : T.card ≤ J.card+(b+d)+(b+d) := by omega
  have paid : H.card+d+d ≤ m-O.card := by omega
  refine (Nat.mul_le_mul_right d upper).trans (le_trans ?_ (Nat.mul_le_mul_right (b+d) paid))
  simp only [Nat.add_mul, Nat.mul_comm (b+d) d]
  omega
#print axioms intervalBill
end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b m l d : ℕ}
set_option maxHeartbeats 2600000

def Surplus (S : Finset V) :=
  S.filter fun x => (inc A S x).card < (out A S x).card

omit [DecidableEq V] in
theorem chargeBudget (S : Finset V) (low : ∀ x∈S,m ≤ (inc A S x).card)
    (up : ∀ x∈S,(out A S x).card ≤ m+d) :
    (∑ y ∈ S, (m-(out A S y).card)) ≤ (Surplus A S).card*d := by
  let test (x : V) := (inc A S x).card < (out A S x).card
  have h : ∀ y∈S, m-(out A S y).card+(out A S y).card ≤
      (if test y then d else 0) + (inc A S y).card := by
    intro y hy
    have := low y hy
    have := up y hy
    unfold test
    split <;> omega
  have total := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    crossing A S S] at total
  exact Nat.le_of_add_le_add_right total
#print axioms chargeBudget

def Owed (S X : Finset V) (g t : V → V) (l b : ℕ) (y : V) :=
  X.filter fun x => A y (t x) ∧ y ∉ Segment g l x ∧ (out A S y \ Segment g l x).card < b

theorem localBound (S X : Finset V) (xs : X ⊆ S)
    (g : V → V) (stay : ∀ x∈S,g x∈S)
    (simple : ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j)
    (hd : 0<d) (space : b+2*d+l≤m+1) (t : V → V) (inj : Set.InjOn t X)
    (aim : ∀ x∈X,t x=x ∨ t x=g x)
    (y : V) (busy : (Owed A S X g t l b y).Nonempty)
    :
    (Owed A S X g t l b y).card*d ≤ (m-(out A S y).card)*(b+d) := by
  let J := Owed A S X g t l b y
  have sub : J ⊆ X := filter_subset _ _
  have img : J.image t ⊆ out A S y := by
    intro u hu
    obtain ⟨x,xj,rfl⟩ := mem_image.mp hu
    have hx := sub xj
    refine mem_filter.mpr ⟨?_,(mem_filter.mp xj).2.1⟩
    rcases aim x hx with a|a
    · exact a.symm ▸ xs hx
    rw [a];exact stay x (xs hx)
  obtain ⟨p,hp⟩ := busy
  obtain ⟨px,_,_,bound⟩ := mem_filter.mp hp
  have ne : Set.InjOn t J := fun _ a _ d h => inj (sub a) (sub d) h
  rw [show Owed A S X g t l b y=J from rfl,← card_image_iff.mpr ne]
  apply intervalBill S g stay simple _ _ img hd space p (xs px) bound
  intro v hv
  obtain ⟨x,xj,rfl⟩ := mem_image.mp hv
  obtain ⟨hx,_,_,few⟩ := mem_filter.mp xj
  exact ⟨x,aim x hx,few⟩
#print axioms localBound

include ori in
theorem required (S X : Finset V) (g t : V → V) (l b d : ℕ)
    (hit : ∀ x∈X, t x ∈ Segment g l x)
    (pay : ∀ x∈X, b+d+1+l ≤ (inc A S (t x)).card)
    (single : ∀ x∈X,(Free A S (Segment g l x) b (t x)).card≤1) :
    X.card*(b+d+1) ≤ ∑ y ∈ S, (Owed A S X g t l b y).card := by
  have swap : ∑ y ∈ S,(Owed A S X g t l b y).card =
      ∑ x ∈ X,((inc A S (t x) \ Segment g l x).filter (fun y => (out A S y \ Segment g l x).card < b)).card := by
    have e (x) : (inc A S (t x) \ Segment g l x).filter (fun y => (out A S y \ Segment g l x).card < b) =
        S.filter (fun y => A y (t x) ∧ y ∉ Segment g l x ∧ (out A S y \ Segment g l x).card < b) := by
      ext; simp [inc,and_assoc]
    simp only [Owed,e,card_filter]
    exact sum_comm
  rw [swap,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  have := pay x hx
  have size : (Segment g l x).card ≤ l := card_image_le.trans (by simp)
  have cap := single x hx
  unfold Free at cap
  have both := card_filter_add_card_filter_not (s:=inc A S (t x) \ Segment g l x)
    (fun y => b ≤ (out A S y \ Segment g l x).card)
  simp only [not_le] at both
  have := card_sdiff_add_card_inter (inc A S (t x)) (Segment g l x)
  have strict : (inc A S (t x) ∩ Segment g l x).card < (Segment g l x).card := by
    apply card_lt_card
    refine ⟨inter_subset_right,fun h => ?_⟩
    have e := (mem_filter.mp (mem_inter.mp (h (hit _ hx))).1).2
    exact ori _ _ e e
  omega
#print axioms required
end BurrP1.Twin.Spine.Multi.Seven.Eight


namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b m l d : ℕ}
set_option maxHeartbeats 2600000

include ori in
theorem noDefect (S : Finset V) (low : ∀ x∈S,m ≤ (inc A S x).card)
    (hd : 2≤d) (up : ∀ x∈S,(out A S x).card ≤ m+d)
    (g : V → V) (stay : ∀ x∈S,g x∈S)
    (simple : ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j)
    (len : 2 ≤ l) (room : b+2*d+l ≤ m+1)
    (t : V → V) (inj : Set.InjOn t (Surplus A S))
    (aim : ∀ x∈Surplus A S,t x=x ∨ t x=g x)
    (single : ∀ x∈Surplus A S,(Free A S (Segment g l x) b (t x)).card ≤ 1) :
    ¬ (Surplus A S).Nonempty := by
  intro ne
  let X := Surplus A S
  have xs : X ⊆ S := filter_subset _ _
  have pos : 0<X.card := card_pos.mpr ne
  have hit (x) (hx : x∈X) : t x ∈ Segment g l x := by
    rcases aim _ hx with e|e
    · exact mem_image.mpr ⟨0,mem_range.mpr (by omega),e.symm⟩
    exact mem_image.mpr ⟨1,mem_range.mpr (by omega),e.symm⟩
  have pay (x) (hx : x∈X) : b+d+1+l ≤ (inc A S (t x)).card := by
    apply le_trans (by omega : b+d+1+l ≤ m)
    apply low
    rcases aim _ hx with e|e
    · rw [e];exact xs hx
    rw [e];exact stay _ (xs hx)
  have req := required A ori S X g t l b d hit pay single
  let C := Owed A S X g t l b
  have upper (y) (hy : y∈S) : (C y).card*d ≤ (m-(out A S y).card)*(b+d) := by
    by_cases live : (C y).Nonempty
    · exact localBound A S X xs g stay simple (by omega) room t inj aim y live
    rw [not_nonempty_iff_eq_empty.mp live,card_empty,zero_mul]
    exact Nat.zero_le _
  have total := sum_le_sum upper
  rw [← sum_mul,← sum_mul] at total
  have bound := total.trans (Nat.mul_le_mul_right (b+d) (chargeBudget A S low up))
  have comp : X.card*(b+d+1)*d ≤ X.card*d*(b+d) :=
    (Nat.mul_le_mul_right d req).trans bound
  rw [Nat.mul_right_comm] at comp
  exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.mul_pos pos (by omega))).not_ge comp
#print axioms noDefect
end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b m n : ℕ}
set_option maxHeartbeats 2400000



/-- If the two positions cannot be served, choose the empty first list
or the second list contained in the singleton first choice. -/
theorem chooseTarget (S Q : Finset V) (b : ℕ) (x : V) (g : V → V)
    (no : ¬ ∃ y∈Free A S Q b x, ∃ z∈Free A S Q b (g x), y≠z) :
    ∃ v, (v=x ∨ v=g x) ∧ (Free A S Q b v).card ≤ 1 ∧
      ∀ y∈Free A S Q b v, v=g x ∧ A y x := by
  by_cases ne : (Free A S Q b x).Nonempty
  · obtain ⟨y,hy⟩ := ne
    have same (z) (hz : z ∈ Free A S Q b (g x)) : y=z :=
      Classical.byContradiction fun e => no ⟨y,hy,z,hz,e⟩
    refine ⟨g x,.inr rfl,card_le_one.mpr (fun u hu v hv => (same u hu).symm.trans (same v hv)),?_⟩
    intro z hz
    rw [← same z hz]
    exact ⟨rfl,(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).2⟩
  exact ⟨x,.inl rfl,by rw [not_nonempty_iff_eq_empty.mp ne,card_empty];omega,
    fun y h => (ne ⟨y,h⟩).elim⟩
#print axioms chooseTarget

include ori in
theorem distinctTwo (S X : Finset V) (sub : X ⊆ S) (g t : V → V)
    (step : ∀ x ∈ X,t x=x ∨ t x=g x)
    (full : ∀ x ∈ X, n+b ≤ (out A S x).card)
    (lt : n < m)
    (move : ∀ x ∈ S, A x (g x))
    (simple : ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j)
    (rule : ∀ x ∈ X, ∀ y∈Free A S (Segment g n x) b (t x), t x=g x ∧ A y x) :
    Set.InjOn t (↑X : Set V) := by
  have offer (x y) (hx : x∈X) (hy : y∈X) (hit : t x=g y) (ne : x≠y) :
      t x=g x ∧ A y x := by
    have fresh : y ∉ Segment g n x := by
      intro mem
      have mem' := segmentStep g n x (t x) (step x hx) mem
      have into := (mem_insert.mp mem').resolve_left (Ne.symm ne)
      rw [hit] at into
      obtain ⟨i,hi,eq⟩ := mem_image.mp into
      have low := mem_range.mp hi
      have cycle : g^[i+1] y = g^[0] y := by rw [Function.iterate_succ_apply];exact eq
      have := simple y (sub hy) (i+1) 0 (by omega) (by omega) cycle
      omega
    apply rule x hx
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub hy,by rw [hit];exact move _ (sub hy)⟩,
      fresh⟩,?_⟩
    have cap : (Segment g n x).card ≤ n := card_image_le.trans (by rw [card_range])
    have h := card_sdiff_add_card_inter (out A S y) (Segment g n x)
    have := card_le_card (inter_subset_right (s₁:=out A S y) (s₂:=Segment g n x))
    have := full _ hy
    omega
  have collide (x y) (hx : x∈X) (hy : y∈X) (hit : t x=g y) (eq : t x=t y) : x=y := by
    by_contra ne
    obtain ⟨e,p⟩ := offer x y hx hy hit ne
    exact ori _ _ p (offer y x hy hx (eq.symm.trans e) (Ne.symm ne)).2
  intro x hx y hy eq
  rcases step x hx with fx|fx
  · rcases step y hy with fy|fy
    · exact fx.symm.trans (eq.trans fy)
    exact collide x y hx hy (eq.trans fy) eq
  exact (collide y x hy hx (eq.symm.trans fx) eq.symm).symm
#print axioms distinctTwo

/- An excess in the outdegree forces two distinct usable parents on
two consecutive targets of some source, with no order bound on S. -/
include ori in
theorem consecutive {d : ℕ} (S : Finset V)
    (low : ∀ x∈S,m ≤ (inc A S x).card)
    (hd : 2≤d) (up : ∀ x∈S,(out A S x).card ≤ m+d)
    (g : V → V) (move : ∀ x∈S,g x∈S ∧ A x (g x))
    (simple : ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j)
    (len : 2 ≤ n) (room : b+2*d+n ≤ m+1) (ne : (Surplus A S).Nonempty) :
    ∃ x∈Surplus A S, ∃ y∈Free A S (Segment g n x) b x,
      ∃ z∈Free A S (Segment g n x) b (g x), y≠z := by
  by_contra no
  let X := Surplus A S
  have sub : X ⊆ S := filter_subset _ _
  have get (x : V) : ∃ v, x∈X → (v=x ∨ v=g x) ∧ (Free A S (Segment g n x) b v).card ≤ 1 ∧
      ∀ y∈Free A S (Segment g n x) b v, v=g x ∧ A y x := by
    by_cases hx : x∈X
    · obtain ⟨v,hv⟩ := chooseTarget A S (Segment g n x) b x g (fun a => no ⟨x,hx,a⟩)
      exact ⟨v,fun _ => hv⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose t props using get
  have full (x) (hx : x∈X) : n+b ≤ (out A S x).card := by
    have := low x (sub hx)
    have big : (inc A S x).card < (out A S x).card := (mem_filter.mp hx).2
    omega
  have step (x) (hx : x∈X) := (props x hx).1
  have inj := distinctTwo A ori S X sub g t step full (by omega : n<m) (fun x hx => (move x hx).2)
    simple (fun x hx => (props x hx).2.2)
  exact noDefect A ori S low hd up g (fun x hx => (move x hx).1) simple len room t inj
    step (fun x hx => (props x hx).2.1) ne
#print axioms consecutive
end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000

omit [Fintype V] in
theorem ample (S : Finset V) (g : V → V) (stay : ∀ x∈S,g x∈S)
    (x : V) (xs : x∈S) (Q : Finset V)
    (low : ∀ v∈S,Q.card+2 ≤ (inc A S v).card)
    (big : ∀ v∈S,Q.card+b ≤ (out A S v).card) (r : ℕ) :
    Covers (fun i => Free A S Q b (g^[i] x)) r := by
  have room (i : ℕ) : 2 ≤ (Free A S Q b (g^[i] x)).card := by
    let v := g^[i] x
    have vs : v∈S := iterateIn S g stay x xs i
    have := low v vs
    have := card_sdiff_add_card_inter (inc A S v) Q
    have := card_le_card (inter_subset_right (s₁:=inc A S v) (s₂:=Q))
    apply le_trans (show 2≤(inc A S v \ Q).card by omega)
    apply card_le_card
    intro u hu
    apply mem_filter.mpr
    refine ⟨hu,?_⟩
    have := big u (mem_filter.mp (mem_sdiff.mp hu).1).1
    have := card_sdiff_add_card_inter (out A S u) Q
    have := card_le_card (inter_subset_right (s₁:=out A S u) (s₂:=Q))
    omega
  have ne (i) : (Free A S Q b (g^[i] x)).Nonempty := card_pos.mp (by have := room i; omega)
  refine ⟨fun i _ => ne i,?_⟩
  intro i j _ _
  obtain ⟨z,hz⟩ := ne j
  obtain ⟨y,hy,d⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z} : Finset V).card < (Free A S Q b (g^[i] x)).card by
      rw [card_singleton];exact room i)
  exact ⟨y,hy,z,hz,fun h => d (mem_singleton.mpr h)⟩
#print axioms ample

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem firstTwo (L : ℕ → Finset V) (hr : r≤2)
    (hy : ∃ y ∈ L 0, ∃ z∈ L 1,y≠z) : Covers L r := by
  obtain ⟨y,hy,z,hz,d⟩ := hy
  constructor
  · intro i hi
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl
    · exact ⟨_,hy⟩
    exact ⟨_,hz⟩
  intro i j h t
  rw [show i=0 by omega,show j=1 by omega]
  exact ⟨y,hy,z,hz,d⟩
#print axioms firstTwo

theorem trim (Z F U S : Finset V) (h : Front A Z F U s m) (su : S ⊆ U)
    (ne : S.Nonempty) (cl : ∀ x∈S,inc A U x ⊆ S) : Front A Z F S s m := by
  refine ⟨su.trans h.1,ne,?_⟩
  intro x hx
  have same : inc A S x=inc A U x := by
    apply Subset.antisymm (filter_subset_filter _ su)
    intro y hy
    exact mem_filter.mpr ⟨cl x hx hy,(mem_filter.mp hy).2⟩
  obtain ⟨top,low,access⟩ := h.2.2 x (su hx)
  rw [same]
  refine ⟨top,low,?_⟩
  intro hd
  obtain ⟨n,lo,hi,grow,p,pi,ps,pe,link⟩ := access hd
  exact ⟨n,lo,hi,fun e => grow (e.trans_le (card_le_card (filter_subset_filter _ su))),
    p,pi,fun i => ⟨(ps i).1,fun h' => (ps i).2.1 (su h'),(ps i).2.2⟩,pe,link⟩
#print axioms trim
end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
include ori in
theorem solve (Z F U : Finset V) (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : s+8≤c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < s+8)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (front : Front A Z F U s (b+c-1)) : Placed A a w := by
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  let M := b+c-3
  have size : M+2 = b+c-1 := by unfold M;omega
  have lowU (x) (hx : x∈U) : M ≤ (inc A U x).card := by
    have := (front.2.2 x hx).2.1;omega
  obtain ⟨S,su,ne,cl,g,move,simple⟩ := closedOrbit A U front.2.1 M (by omega) lowU
  have h := trim A Z F U S front su ne cl
  have low (x) (hx : x∈S) : M ≤ (inc A S x).card := by
    have := (h.2.2 x hx).2.1;omega
  have up (x) (hx : x∈S) : (out A S x).card ≤ M+2 :=
    (liftOut A x S).trans ((h.2.2 x hx).1.trans_eq size.symm)
  by_cases some : (Surplus A S).Nonempty
  · let L := c-(s+6)
    have len : L+(s+6)=c := by unfold L;omega
    obtain ⟨x,hx,pair⟩ := consecutive A ori S low (by decide : 2≤2) up g move simple
      (b:=b) (n:=L) (by omega) (by omega) some
    obtain ⟨xs,gt⟩ := mem_filter.mp hx
    obtain ⟨n,_,hi,long,entry⟩ := (h.2.2 x xs).2.2 ((gt.trans_le (up x xs)).trans_eq size)
    have := long gt
    apply joinOrbit A ori Z F S h.1 x xs entry (by omega) (l:=L) (by omega)
      (by omega : L≤M) g move simple a ai pos w onto exp high
    exact firstTwo _ (by omega) pair
  have big (x) (hx : x∈S) : M ≤ (out A S x).card := by
    by_contra! bad
    have lt : ∑ v∈S,(out A S v).card < ∑ v∈S,(inc A S v).card := by
      apply sum_lt_sum
      · exact fun v hv => le_of_not_gt (fun a => some ⟨v,mem_filter.mpr ⟨hv,a⟩⟩)
      exact ⟨x,hx,bad.trans_le (low x hx)⟩
    exact lt.ne (crossing A S S)
  by_cases reg : ∀ x∈S,b+c-1 ≤ (inc A S x).card
  · have deg := balance A S (b+c-1)
      (fun x hx => ⟨reg x hx,(up x hx).trans_eq size⟩)
    exact firstRegular A ori S ne deg (m:=c+2+b-1)
      (fun y hy => by have := high y (h.1 hy);omega) (by omega)
      a w Fin.elim0 ai (by omega) onto (fun y hy => (h.2.2 y hy).1)
  push Not at reg
  obtain ⟨x,xs,bad⟩ := reg
  obtain ⟨n,lo,hi,_,entry⟩ := (h.2.2 x xs).2.2 bad
  have cap : (Segment g (c-n) x).card ≤ c-n := card_image_le.trans (by rw [card_range])
  apply joinOrbit A ori Z F S h.1 x xs entry (by omega) (le_refl _) (by omega : c-n≤M)
    g move simple a ai pos w onto exp high
  exact ample A S g (fun u hu => (move _ hu).1) x xs _
    (fun v hv => (by omega : (Segment g (c-n) x).card+2≤M).trans (low v hv))
    (fun v hv => (by omega : (Segment g (c-n) x).card+b≤M).trans (big v hv)) _
#print axioms solve
end BurrP1.Twin.Spine.Multi.Seven.Eight

namespace BurrP1.Twin.Spine.Multi.Seven.Eight
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000

include ori in
theorem strongPair (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 0<c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < s+8)
    (chi : ((2*(c+2+b+1)-2+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a w := by
  by_cases small : c≤7
  · apply sharpPair A ori a w hc ai onto (fun z => by have := (a z).isLt;omega)
    exact le_trans (by exact_mod_cast (show 2*(c+2+b+1)-2 ≤ 2*(c+2+b+1)-2+s by omega)) chi
  let d := min s (c-8)
  have limit : d+8≤c := by unfold d;omega
  have range' (z) : (a z).val < d+8 := by unfold d;have := pos z;have := (a z).isLt;omega
  have weak : ((2*(c+2+b+1)-2+d : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber :=
    le_trans (by exact_mod_cast (show 2*(c+2+b+1)-2+d ≤ 2*(c+2+b+1)-2+s by unfold d;omega)) chi
  rcases routeTwo A ori a w limit ai onto range' weak with ok|⟨Z,F,U,exp,high,front⟩
  · exact ok
  exact solve A ori Z F U a w limit ai onto range' exp high front
#print axioms strongPair

/-- Two private tips in an arbitrary window. Extra colours are charged
only after the eighth position, counted from the sink of the spine. -/
theorem windowBound (D : Digraph V)
    (chi : ((2*k-2+(r-8) : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b r T) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨e,a,w,ai,onto,pos,arcs⟩ := shape
  have hc : 0<c := by have := (a 0).isLt;omega
  have sz : k = c+1+(2+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  rw [← mirror D,← eq,show k=c+2+b+1 by omega] at chi
  obtain ⟨f,fi,fe⟩ := strongPair E.Adj asym a w hc ai onto
    (s:=r-8) (fun z => by have := pos z;omega) chi
  exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩
#print axioms windowBound

/-- The original Burr threshold for all 28 pairs up to eight. -/
theorem eighth (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b 8 T) :
    ContainsSubdigraph D T := by
  exact windowBound D chi T shape
#print axioms eighth
end BurrP1.Twin.Spine.Multi.Seven.Eight

