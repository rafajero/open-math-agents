import BXBundle
/- Burr • P02.1.4 L13.5 • BY • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- BYSelect
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {b m : ℕ}
set_option maxHeartbeats 2400000

/-- A failed single request selects the first target and its empty list.
A failed pair allows the usual second choice only if it was requested. -/
theorem chooseRequest (S Q : Finset V) (b : ℕ) (x : V) (g : V → V) (R : Prop)
    (no : ¬ ∃ y∈Free A S Q b x, R → ∃ z∈Free A S Q b (g x), y≠z) :
    ∃ v, (v=x ∨ (R ∧ v=g x)) ∧ (Free A S Q b v).card ≤ 1 ∧
      (∀ y∈Free A S Q b v, v=g x ∧ A y x) ∧
      (¬R → v=x ∧ Free A S Q b v = ∅) := by
  by_cases pair : R
  · obtain ⟨v,step,sz,rule⟩ := chooseTarget A S Q b x g (by
      rintro ⟨y,hy,z,hz,d⟩
      exact no ⟨y,hy,fun _ => ⟨z,hz,d⟩⟩)
    exact ⟨v,step.imp_right (fun e => ⟨pair,e⟩),sz,rule,fun h => (h pair).elim⟩
  have empty : Free A S Q b x = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨y,hy⟩
    exact no ⟨y,hy,fun h => (pair h).elim⟩
  exact ⟨x,.inl rfl,by simp [empty],by simp [empty],fun _ => ⟨rfl,empty⟩⟩
#print axioms chooseRequest

/- The degree of y is compared with the length of the OTHER segment,
the one starting at x. The lengths need not be equal. -/
include ori in
theorem distinctVar (S X : Finset V) (sub : X ⊆ S) (g t : V → V) (L : V → ℕ)
    (step : ∀ x ∈ X,t x=x ∨ t x=g x)
    (full : ∀ x∈X, ∀ y∈X, L x+b ≤ (out A S y).card)
    (lt : ∀ x∈X, L x < m)
    (move : ∀ x ∈ S, A x (g x))
    (simple : ∀ x ∈ S, ∀ i j : ℕ, i < m → j < m → g^[i] x = g^[j] x → i=j)
    (rule : ∀ x ∈ X, ∀ y∈Free A S (Segment g (L x) x) b (t x), t x=g x ∧ A y x) :
    Set.InjOn t (↑X : Set V) := by
  have offer (x y) (hx : x∈X) (hy : y∈X) (hit : t x=g y) (ne : x≠y) :
      t x=g x ∧ A y x := by
    have fresh : y ∉ Segment g (L x) x := by
      intro mem
      have mem' := segmentStep g (L x) x (t x) (step x hx) mem
      have into := (mem_insert.mp mem').resolve_left (Ne.symm ne)
      rw [hit] at into
      obtain ⟨i,hi,eq⟩ := mem_image.mp into
      have low := mem_range.mp hi
      have := lt x hx
      have cycle : g^[i+1] y = g^[0] y := by rw [Function.iterate_succ_apply];exact eq
      have := simple y (sub hy) (i+1) 0 (by omega) (by omega) cycle
      omega
    apply rule x hx
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub hy,by rw [hit];exact move _ (sub hy)⟩,
      fresh⟩,?_⟩
    have cap : (Segment g (L x) x).card ≤ L x := card_image_le.trans (by rw [card_range])
    have h := card_sdiff_add_card_inter (out A S y) (Segment g (L x) x)
    have := card_le_card (inter_subset_right (s₁:=out A S y) (s₂:=Segment g (L x) x))
    have := full x hx y hy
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
#print axioms distinctVar

/- A source may require one parent or two. Failure everywhere gives
distinct targets on the individual segments, each with at most one
free parent. No weight is needed until the global count. -/
include ori in
theorem selectVar (S X : Finset V) (sub : X ⊆ S) (g : V → V)
    (move : ∀ x∈S, A x (g x))
    (simple : ∀ x∈S, ∀ i j : ℕ, i<m → j<m → g^[i] x=g^[j] x → i=j)
    (full : ∀ x∈X, m ≤ (out A S x).card) (L : V → ℕ) (R : V → Prop)
    (len : ∀ x∈X, 0<L x ∧ (R x → 2≤L x))
    (room : ∀ x∈X, L x+b+2≤m)
    (no : ¬ ∃ x∈X, ∃ y∈Free A S (Segment g (L x) x) b x,
      R x → ∃ z∈Free A S (Segment g (L x) x) b (g x), y≠z) :
    ∃ t : V → V, Set.InjOn t X ∧ (∀ x∈X, t x=x ∨ t x=g x) ∧
      (∀ x∈X, t x ∈ Segment g (L x) x) ∧
      (∀ x∈X, (Free A S (Segment g (L x) x) b (t x)).card ≤ 1) := by
  have get (x : V) : ∃ v, x∈X → (v=x ∨ (R x ∧ v=g x)) ∧
      (Free A S (Segment g (L x) x) b v).card ≤ 1 ∧
      (∀ y∈Free A S (Segment g (L x) x) b v, v=g x ∧ A y x) := by
    by_cases hx : x∈X
    · obtain ⟨v,step,sz,rule,_⟩ := chooseRequest A S (Segment g (L x) x) b x g (R x)
        (fun a => no ⟨x,hx,a⟩)
      exact ⟨v,fun _ => ⟨step,sz,rule⟩⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose t props using get
  have step (x) (hx : x∈X) : t x=x ∨ t x=g x :=
    (props x hx).1.imp_right And.right
  have inj := distinctVar A ori S X sub g t L step
    (fun x hx y hy => le_trans (by have := room x hx;omega) (full y hy))
    (fun x hx => by have := room x hx;omega) move simple (fun x hx => (props x hx).2.2)
  refine ⟨t,inj,step,?_,fun x hx => (props x hx).2.1⟩
  intro x hx
  rcases (props x hx).1 with first|⟨pair,second⟩
  · exact mem_image.mpr ⟨0,mem_range.mpr (len x hx).1,first.symm⟩
  exact mem_image.mpr ⟨1,mem_range.mpr ((len x hx).2 pair),second.symm⟩
#print axioms selectVar
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BYDemand
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b m l d : ℕ}
set_option maxHeartbeats 2600000
def excess (S : Finset V) (x : V) := (out A S x).card - (inc A S x).card

omit [DecidableEq V] in
theorem netCost (S : Finset V) (low : ∀ x∈S,m ≤ (inc A S x).card) :
    (∑ y∈S,(m-(out A S y).card)) ≤ ∑ x∈Surplus A S,excess A S x := by
  have h (y) (hy : y∈S) : m-(out A S y).card+(out A S y).card ≤
      (if (inc A S y).card < (out A S y).card then excess A S y else 0) + (inc A S y).card := by
    have := low y hy
    unfold excess
    split <;> omega
  have total := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,crossing A S S] at total
  exact Nat.le_of_add_le_add_right total
#print axioms netCost

def Eligible (S Q P : Finset V) (b : ℕ) (v : V) :=
  (inc A S v \ Q).filter fun y => b ≤ (out A S y \ P).card

include ori in
theorem demand (S Q P : Finset V) (v : V) (sub : P⊆Q)
    (hit : v∈Q) (pay : b+2+Q.card ≤ (inc A S v).card)
    (single : (Eligible A S Q P b v).card ≤ 1) :
    b+2 ≤ (S.filter fun y => A y v ∧ y∉P ∧ (out A S y \ P).card < b).card := by
  have e : (inc A S v \ Q).filter (fun y => (out A S y \ P).card < b) ⊆
      S.filter (fun y => A y v ∧ y ∉ P ∧ (out A S y \ P).card < b) := by
    intro y h; simp [inc] at h
    exact mem_filter.mpr ⟨h.1.1.1,h.1.1.2,fun k => h.1.2 (sub k),h.2⟩
  apply le_trans _ (card_le_card e)
  unfold Eligible at single
  have both := card_filter_add_card_filter_not (s:=inc A S v \ Q)
    (fun y => b ≤ (out A S y \ P).card)
  simp only [not_le] at both
  have := card_sdiff_add_card_inter (inc A S v) Q
  have strict : (inc A S v ∩ Q).card < Q.card := by
    apply card_lt_card
    refine ⟨inter_subset_right,fun h => ?_⟩
    have a := (mem_filter.mp (mem_inter.mp (h hit)).1).2
    exact ori _ _ a a
  omega
#print axioms demand
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BYNet
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b m l d : ℕ}
set_option maxHeartbeats 2600000
include ori in
theorem weightedObstruction (S : Finset V) (low : ∀ x∈S,m ≤ (inc A S x).card)
    (g : V → V) (stay : ∀ x∈S,g x∈S)
    (simple : ∀ x∈S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
    (t : V → V) (inj : Set.InjOn t (Surplus A S))
    (aim : ∀ x∈Surplus A S,t x=x ∨ t x=g x)
    (L J : V → ℕ) (room : ∀ x∈Surplus A S,L x+b+2≤m)
    (score : ∀ x∈Surplus A S,excess A S x+J x+b≤m+1)
    (cut : ∀ x∈Surplus A S,J x≤L x)
    (hit : ∀ x∈Surplus A S,t x∈Segment g (L x) x)
    (single : ∀ x∈Surplus A S,
      (Eligible A S (Segment g (L x) x) (Segment g (J x) x) b (t x)).card ≤ 1) :
    ¬ (Surplus A S).Nonempty := by
  intro ne
  let X := Surplus A S
  let w := excess A S
  have xs : X ⊆ S := filter_subset _ _
  have pos : 0 < ∑ x∈X,w x :=
    sum_pos (fun _ h => Nat.sub_pos_of_lt (mem_filter.mp h).2) ne
  have step (x) (hx : x∈X) : ∃ k≤1, g^[k] x=t x := by
    rcases aim x hx with e|e
    · exact ⟨0,by decide,e.symm⟩
    exact ⟨1,le_rfl,e.symm⟩
  have upper := sum_le_sum (s:=S) (fun y _ =>
    localBoundWeighted A S X xs g stay simple t inj step J w score y)
  rw [← sum_mul] at upper
  have total := upper.trans (Nat.mul_le_mul_right (b+1) (netCost A S low))
  let B (x : V) := S.filter (fun y => A y (t x) ∧ y∉Segment g (J x) x ∧
    (out A S y \ Segment g (J x) x).card < b)
  have swap : (∑ y∈S, ∑ x∈OwedVar A S X g t J b y,w x) =
      ∑ x∈X,(B x).card*w x := by
    simp only [B,OwedVar,← smul_eq_mul,← sum_const,sum_filter]
    exact sum_comm
  have bound (x) (hx : x∈X) : (b+2)*w x ≤ (B x).card*w x := by
    apply Nat.mul_le_mul_right
    have sub : Segment g (J x) x ⊆ Segment g (L x) x :=
      image_mono _ (range_mono (cut x hx))
    apply demand A ori S _ _ _ sub (hit x hx) _ (single x hx)
    have size : (Segment g (L x) x).card ≤ L x := card_image_le.trans (by simp)
    have tx : t x∈S := by
      rcases aim x hx with e|e
      · rw [e];exact xs hx
      rw [e];exact stay x (xs hx)
    have := low _ tx;have := room x hx;omega
  rw [swap] at total
  have h := (sum_le_sum bound).trans total
  rw [← mul_sum,Nat.mul_comm (b+2)] at h
  exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) pos).not_ge h
#print axioms weightedObstruction
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BYPair
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b m l d : ℕ}
set_option maxHeartbeats 2600000
include ori in
theorem fundedPair (S : Finset V) (low : ∀ x∈S,m ≤ (inc A S x).card)
    (g : V → V) (move : ∀ x∈S,g x∈S ∧ A x (g x))
    (simple : ∀ x∈S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
    (L : V → ℕ) (R : V → Prop)
    (len : ∀ x∈Surplus A S, 0<L x ∧ (R x → 2≤L x))
    (room : ∀ x∈Surplus A S,L x+b+2≤m)
    (score : ∀ x∈Surplus A S,excess A S x+L x+b≤m+1)
    (ne : (Surplus A S).Nonempty) :
    ∃ x∈Surplus A S, ∃ y∈Free A S (Segment g (L x) x) b x,
      R x → ∃ z∈Free A S (Segment g (L x) x) b (g x), y≠z := by
  by_contra no
  have sub : Surplus A S ⊆ S := filter_subset _ _
  have full (x) (h : x∈Surplus A S) : m ≤ (out A S x).card :=
    (low x (sub h)).trans (le_of_lt (mem_filter.mp h).2)
  obtain ⟨t,inj,step,hit,single⟩ := selectVar A ori S _ sub g (fun x h => (move x h).2)
    simple full L R len room no
  exact weightedObstruction A ori S low g (fun x h => (move x h).1) simple t inj step L L
    room score (fun _ _ => le_rfl) hit single ne
#print axioms fundedPair
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
