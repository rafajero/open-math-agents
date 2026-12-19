import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing a batch of bounded-degree graphs within fixed classes
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, Erdős 743, STAR-P01.
Each permutation reads from a host slot to a padded guest vertex. The
switching argument adapts StarRoute.partner and the Sauer–Spencer method.
This file does not assume or prove an asymptotic packing theorem.
-/

namespace StarBalance
open Finset
open scoped Classical
variable {V I C : Type} [Fintype V]

/-- Put the largest new entries on the smallest old loads. -/
theorem opposite (a b : V → ℕ) :
    ∃ f : Equiv.Perm V, ∀ x y, a y < a x → b (f x) ≤ b (f y) := by
  let e := (Fintype.equivFin V).symm
  let u := (Tuple.sort (a ∘ e)).trans e
  let v := (Tuple.sort (fun j => OrderDual.toDual (b (e j)))).trans e
  have hu : Monotone (a ∘ u) := Tuple.monotone_sort (a ∘ e)
  have hv : Antitone (b ∘ v) := Tuple.monotone_sort (fun j => OrderDual.toDual (b (e j)))
  refine ⟨u.symm.trans v, fun x y h => hv ?_⟩
  by_contra! h'
  have w := hu h'.le
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at w
  exact h.not_ge w

/-- Opposite ordering can be performed independently in every class. -/
theorem layer (c : V → C) (a b : V → ℕ) (d : ℕ)
    (ha : ∀ x y, c x = c y → a x ≤ a y + d) (hb : ∀ x, b x ≤ d) :
    ∃ f : Equiv.Perm V, (∀ x, c (f x) = c x) ∧
      ∀ x y, c x = c y → a x + b (f x) ≤ a y + b (f y) + d := by
  classical
  choose g hg using fun k : C => opposite (fun x : {x // c x = k} => a x)
    (fun x => b x)
  let e := Equiv.sigmaFiberEquiv c
  let f := e.symm.trans ((Equiv.sigmaCongrRight g).trans e)
  have eval (k : C) (x : {x // c x = k}) : f x.val = (g k x).val := by
    change f (e ⟨k,x⟩) = _
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨f,fun x => ?_,fun x y h => ?_⟩
  · exact (g (c x) ⟨x,rfl⟩).property
  · have h₁ := ha x y h
    have h₂ := hb (f x)
    by_cases hl : a y < a x
    · have h₃ : b (f x) ≤ b (f y) := by
        rw [eval (c x) ⟨x,rfl⟩,eval (c x) ⟨y,h.symm⟩]
        exact hg _ _ _ hl
      omega
    omega

/-- Sum of reindexed rows, one entry per slot and guest. -/
noncomputable def load (s : Finset I) (p : I → V → ℕ) (f : I → Equiv.Perm V) (x : V) :=
  ∑ i ∈ s, p i (f i x)

/-- The range of all provisional loads in a class is at most d,
    independently of the number of rows. -/
theorem balance (c : V → C) (s : Finset I) (p : I → V → ℕ)
    (d : ℕ) (hp : ∀ i x, p i x ≤ d) :
    ∃ f : I → Equiv.Perm V, (∀ i x, c (f i x) = c x) ∧
      ∀ x y, c x = c y → load s p f x ≤ load s p f y + d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Equiv.refl _,fun _ _ => rfl,by simp [load]⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,h⟩ := ih
    obtain ⟨g,hg,hd⟩ := layer c (load s p f) (p i) d h (hp i)
    let F := Function.update f i g
    have hF (j) (hj : j ∈ s) : F j = f j :=
      Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    have add (x) : load (insert i s) p F x = load s p f x + p i (g x) := by
      unfold load
      rw [sum_insert hi,add_comm,show F i = g by simp [F]]
      exact congrArg (· + p i (g x)) (sum_congr rfl (fun j hj => by rw [hF j hj]))
    refine ⟨F,fun j x => ?_,fun x y hxy => ?_⟩
    · by_cases e : j = i
      · simpa [F,e] using hg x
      simpa [F,e] using hf j x
    rw [add,add]
    exact hd x y hxy


/-- Finite undirected graph given by its neighbourhoods. -/
structure Graph (V : Type) where
  adj : V → Finset V
  symm : ∀ x y, x ∈ adj y → y ∈ adj x
  loop : ∀ x, x ∉ adj x

def Graph.deg (G : Graph V) (x : V) := (G.adj x).card

omit [Fintype V] in
theorem cost (J : Finset V) (D : V → Finset V) (k : ℕ)
    (hk : ∀ i, (D i).card ≤ k) : (J.biUnion D).card ≤ J.card * k := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul J (fun i => (D i).card) k (fun i _ => hk i)

/-- A same-class, same-weight swap partner. The extra exclusion X only
    applies when the displaced vertex is special. -/
theorem partner (H G : Graph V) (a d : ℕ) (ha : ∀ x, H.deg x ≤ a)
    (hd : ∀ x, G.deg x ≤ d) (f : Equiv.Perm V) (i : V) (P X : Finset V)
    (hp : a*d+d*a+a+1+X.card < P.card) :
    ∃ j, f j ∈ P ∧ j ∉ X ∧ j ≠ i ∧ j ∉ H.adj i ∧
      (∀ r ∈ H.adj i, f j ∉ G.adj (f r)) ∧ (∀ r ∈ H.adj j, f i ∉ G.adj (f r)) := by
  classical
  let T := fun x => univ.filter fun j => f j ∈ G.adj x
  have hT (x) : (T x).card ≤ d :=
    le_trans (card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) f.injective.injOn
      (s := T x) (t := G.adj x)) (hd x)
  let A := (H.adj i).biUnion fun r => T (f r)
  let B := (T (f i)).biUnion H.adj
  have hA : A.card ≤ a*d := (cost (H.adj i) (fun r => T (f r)) d
    (fun r => hT (f r))).trans (Nat.mul_le_mul_right d (ha i))
  have hB : B.card ≤ d*a := (cost (T (f i)) H.adj a ha).trans
    (Nat.mul_le_mul_right a (hT (f i)))
  let Z := X ∪ insert i (H.adj i ∪ (A ∪ B))
  have hZ : Z.card < (P.image f.symm).card := by
    rw [card_image_of_injective _ f.symm.injective]
    have := card_union_le A B
    have := card_union_le (H.adj i) (A ∪ B)
    have := card_insert_le i (H.adj i ∪ (A ∪ B))
    have := card_union_le X (insert i (H.adj i ∪ (A ∪ B)))
    have hh : (H.adj i).card ≤ a := ha i
    unfold Z
    omega
  obtain ⟨j,hj,hno⟩ := exists_mem_notMem_of_card_lt_card hZ
  simp only [Z,mem_insert,mem_union,not_or] at hno
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
  refine ⟨_,by simpa using hu,hno.1,hno.2.1,hno.2.2.1,?_,?_⟩
  · intro r hr h
    exact hno.2.2.2.1 (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  · intro r hr h
    exact hno.2.2.2.2 (mem_biUnion.mpr
      ⟨r,mem_filter.mpr ⟨mem_univ _,G.symm _ _ h⟩,H.symm _ _ hr⟩)

/-- Relabel a guest against used edges H and occupied slots X.
    Labels k may encode any combination of class and provisional degree. -/
theorem repair [DecidableEq C] (H G : Graph V) (a d : ℕ) (ha : ∀ x, H.deg x ≤ a)
    (hd : ∀ x, G.deg x ≤ d) (k : V → C) (M X : Finset V)
    (many : ∀ v, a*d+d*a+a+1+(if v ∈ M then X.card else 0) <
      (univ.filter fun w => k w = k v ∧ w ∉ M).card)
    (g : Equiv.Perm V) :
    ∃ f : Equiv.Perm V, (∀ x, k (f x) = k (g x)) ∧
      (∀ x ∈ X, f x ∉ M) ∧ ∀ x y, y ∈ H.adj x → f x ∉ G.adj (f y) := by
  classical
  let Ω := univ.filter fun f : Equiv.Perm V => ∀ x, k (f x) = k (g x)
  let faults (f : Equiv.Perm V) := univ.filter fun x =>
    (x ∈ X ∧ f x ∈ M) ∨ ∃ y ∈ H.adj x, f x ∈ G.adj (f y)
  obtain ⟨f,hf,optimal⟩ := exists_min_image Ω (fun f => (faults f).card)
    ⟨g,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  have key := (mem_filter.mp hf).2
  suffices clean : ∀ x, x ∉ faults f by
    exact ⟨f,key,fun x hx h => clean x (mem_filter.mpr ⟨mem_univ _,.inl ⟨hx,h⟩⟩),
      fun x y h e => clean x (mem_filter.mpr ⟨mem_univ _,.inr ⟨y,h,e⟩⟩)⟩
  intro i hi
  let Y := if f i ∈ M then X else ∅
  let P := univ.filter fun w => k w = k (f i) ∧ w ∉ M
  have hP : a*d+d*a+a+1+Y.card < P.card := by
    simpa [Y,P,apply_ite Finset.card] using many (f i)
  obtain ⟨j,hj,out,ne,far,left,right⟩ := partner H G a d ha hd f i P Y hP
  obtain ⟨eq,free⟩ := (mem_filter.mp hj).2
  let F := (Equiv.swap i j).trans f
  have fi : F i = f j := by simp [F]
  have fj : F j = f i := by simp [F]
  have stable (r) (ri : r ≠ i) (rj : r ≠ j) : F r = f r := by
    simp [F, Equiv.swap_apply_of_ne_of_ne ri rj]
  have hF : F ∈ Ω := by
    refine mem_filter.mpr ⟨mem_univ _,fun x => ?_⟩
    by_cases e : x = i
    · rw [e,fi,eq,key]
    by_cases w : x = j
    · rw [w,fj,← eq,key]
    rw [stable x e w,key]
  have safe (x r) (hx : x = i ∨ x = j) (hr : r ∈ H.adj x) : F x ∉ G.adj (F r) := by
    rcases hx with rfl|rfl
    · rw [fi,stable r (fun e => H.loop _ (e ▸ hr)) (fun e => far (e ▸ hr))]
      exact left r hr
    · rw [fj,stable r (fun e => far (H.symm _ _ (e ▸ hr))) (fun e => H.loop _ (e ▸ hr))]
      exact right r hr
  have old (x) (hx : x ∈ faults F) : x ≠ i ∧ x ∈ faults f := by
    rcases (mem_filter.mp hx).2 with ⟨u,v⟩|⟨y,hy,he⟩
    · have xi : x ≠ i := by rintro rfl; rw [fi] at v; contradiction
      have xj : x ≠ j := by
        rintro rfl
        rw [fj] at v
        exact out (by simpa [Y,v] using u)
      rw [stable x xi xj] at v
      exact ⟨xi,mem_filter.mpr ⟨mem_univ _,.inl ⟨u,v⟩⟩⟩
    have nx := not_or.mp (show ¬(x = i ∨ x = j) from fun h => safe x y h hy he)
    have ny := not_or.mp (show ¬(y = i ∨ y = j) from fun h =>
      safe y x h (H.symm _ _ hy) (G.symm _ _ he))
    rw [stable x nx.1 nx.2,stable y ny.1 ny.2] at he
    exact ⟨nx.1,mem_filter.mpr ⟨mem_univ _,.inr ⟨y,hy,he⟩⟩⟩
  have lt : faults F ⊂ faults f :=
    ⟨fun {_} h => (old _ h).2,fun sub => (old i (sub hi)).1 rfl⟩
  exact (optimal F hF).not_gt (card_lt_card lt)


/-- Guest neighbourhood in host coordinates. -/
noncomputable def row (G : Graph V) (f : Equiv.Perm V) (x : V) :=
  (G.adj (f x)).image f.symm

omit [Fintype V] in
theorem mem_row (G : Graph V) (f : Equiv.Perm V) (x y : V) :
    y ∈ row G f x ↔ f y ∈ G.adj (f x) := by
  unfold row
  rw [mem_image]
  exact ⟨by rintro ⟨z,hz,rfl⟩; simpa using hz,
    fun h => ⟨f y,h,f.symm_apply_apply y⟩⟩

omit [Fintype V] in
theorem card_row (G : Graph V) (f : Equiv.Perm V) (x : V) :
    (row G f x).card = G.deg (f x) :=
  card_image_of_injective _ f.symm.injective

noncomputable def unionGraph (s : Finset I) (G : I → Graph V)
    (f : I → Equiv.Perm V) : Graph V where
  adj x := s.biUnion fun i => row (G i) (f i) x
  symm x y h := by
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
    rw [mem_row] at he
    exact mem_biUnion.mpr ⟨i,hi,(mem_row _ _ _ _).mpr ((G i).symm _ _ he)⟩
  loop x h := by
    obtain ⟨i,_,he⟩ := mem_biUnion.mp h
    exact (G i).loop _ ((mem_row _ _ _ _).mp he)

/-- No two rows use a common edge or mark the same slot. -/
def Separate (s : Finset I) (G : I → Graph V) (M : I → Finset V)
    (f : I → Equiv.Perm V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x,
    (f i x ∈ M i → f j x ∉ M j) ∧ Disjoint (row (G i) (f i) x) (row (G j) (f j) x)

omit [Fintype V] in
theorem exact_load (s : Finset I) (G : I → Graph V) (M : I → Finset V)
    (f : I → Equiv.Perm V) (sep : Separate s G M f) (x : V) :
    (unionGraph s G f).deg x = load s (fun i => (G i).deg) f x := by
  unfold Graph.deg unionGraph load
  dsimp only
  rw [card_biUnion (fun i hi j hj ne => (sep i hi j hj ne x).2)]
  exact sum_congr rfl (fun _ _ => card_row _ _ _)

/-- Repair all layers, preserving the prescribed slot labels. -/
theorem pack [DecidableEq C] (s : Finset I) (G : I → Graph V) (M : I → Finset V)
    (d a m : ℕ) (da : s.card*d ≤ a) (ma : ∑ i ∈ s, (M i).card ≤ m)
    (hd : ∀ i x, (G i).deg x ≤ d) (k : I → V → C)
    (many : ∀ i ∈ s, ∀ v, a*d+d*a+a+1+(if v ∈ M i then m else 0) <
      (univ.filter fun w => k i w = k i v ∧ w ∉ M i).card)
    (g : I → Equiv.Perm V) :
    ∃ f : I → Equiv.Perm V, (∀ i ∈ s, ∀ x, k i (f i x) = k i (g i x)) ∧
      Separate s G M f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨g,by simp,by simp [Separate]⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_mul] at da
    rw [sum_insert hi] at ma
    obtain ⟨f,hf,sep⟩ := ih (by omega) (by omega)
      (fun j hj => many j (mem_insert_of_mem hj))
    let H := unionGraph s G f
    have bound (x) : H.deg x ≤ a := by
      unfold H
      rw [exact_load s G M f sep]
      have hx := sum_le_card_nsmul s (fun j => (G j).deg (f j x)) d (fun j _ => hd j _)
      rw [smul_eq_mul] at hx
      exact hx.trans (by omega)
    let X := s.biUnion fun j => (M j).image (f j).symm
    have hX : X.card ≤ m := by
      refine card_biUnion_le.trans ((sum_le_sum (g := fun j => (M j).card) fun j _ => ?_).trans ?_)
      · exact card_image_le
      · omega
    obtain ⟨u,hu,mark,edges⟩ := repair H (G i) a d bound (hd i) (k i) (M i) X
      (fun v => lt_of_le_of_lt (Nat.add_le_add_left
        (by split; exact hX; exact le_rfl) _) (many i (mem_insert_self _ _) v)) (g i)
    let F := Function.update f i u
    have Fi : F i = u := by simp [F]
    have Fs (j) (hj : j ∈ s) : F j = f j :=
      Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    have fresh (j) (hj : j ∈ s) (x) :
        (u x ∈ M i → f j x ∉ M j) ∧ Disjoint (row (G i) u x) (row (G j) (f j) x) := by
      constructor
      · intro h e
        exact mark x (mem_biUnion.mpr ⟨j,hj,mem_image.mpr
          ⟨f j x,e,(f j).symm_apply_apply _⟩⟩) h
      rw [disjoint_left]
      intro y hy hz
      exact edges y x (H.symm _ _ (mem_biUnion.mpr ⟨j,hj,hz⟩)) ((mem_row _ _ _ _).mp hy)
    refine ⟨F,?_,?_⟩
    · intro j hj x
      rcases mem_insert.mp hj with rfl|h
      · rw [Fi,hu]
      rw [Fs _ h,hf _ h]
    intro j hj l hl ne x
    rcases mem_insert.mp hj with rfl|h <;> rcases mem_insert.mp hl with rfl|w
    · exact (ne rfl).elim
    · rw [Fi,Fs _ w]
      exact fresh _ w x
    · rw [Fs _ h,Fi]
      exact ⟨fun e z => (fresh _ h x).1 z e,(fresh _ h x).2.symm⟩
    rw [Fs _ h,Fs _ w]
    exact sep _ h _ w ne x


/-- Unmarked vertices of a given class and actual degree. -/
noncomputable def bucket (c : V → C) (G : Graph V) (B : Finset V) (z : C) (r : ℕ) :=
  univ.filter fun x => c x = z ∧ G.deg x = r ∧ x ∉ B

/-- Charge the marked vertices and all small multiplicities to the zero bucket. -/
noncomputable def special (c : V → C) (G : Graph V) (B : Finset V) (t : ℕ) :=
  univ.filter fun x => x ∈ B ∨ (bucket c G B (c x) (G.deg x)).card ≤ t

theorem few [Fintype C] (c : V → C) (G : Graph V) (B : Finset V) (d t : ℕ)
    (hd : ∀ x, G.deg x ≤ d) :
    (special c G B t).card ≤ B.card + Fintype.card C * (d+1) * t := by
  classical
  let S := (univ : Finset C) ×ˢ range (d+1)
  let D := fun z : C × ℕ => bucket c G B z.1 z.2
  let A := S.filter fun z => (D z).card ≤ t
  have sub : special c G B t ⊆ B ∪ A.biUnion D := by
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union_left _ h
    have ht := (mem_filter.mp hx).2.resolve_left h
    exact mem_union_right _ (mem_biUnion.mpr ⟨(c x,G.deg x),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (hd x))⟩,ht⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl,h⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ?_
  have u := sum_le_card_nsmul A (fun z => (D z).card) t (fun _ h => (mem_filter.mp h).2)
  rw [smul_eq_mul] at u
  apply u.trans
  apply Nat.mul_le_mul_right
  simpa [S] using (show A.card ≤ S.card from card_filter_le _ _)

noncomputable def proxy (G : Graph V) (M : Finset V) (x : V) :=
  if x ∈ M then 0 else G.deg x

/-- After rounding down, the zero bucket can draw on the isolated padding.
    All other buckets need only clear the ordinary switch threshold. -/
theorem supply (c : V → C) (G : Graph V) (B : Finset V) (t m : ℕ)
    (pad : ∀ z, t + m < (bucket c G B z 0).card) (v : V) :
    let M := special c G B t
    t + (if v ∈ M then m else 0) <
      (univ.filter fun w => (c w,proxy G M w) = (c v,proxy G M v) ∧ w ∉ M).card := by
  classical
  let M := special c G B t
  have plenty (z r) (h : t < (bucket c G B z r).card) (w) (hw : w ∈ bucket c G B z r) :
      (c w,proxy G M w) = (z,r) ∧ w ∉ M := by
    obtain ⟨e,q,b⟩ := (mem_filter.mp hw).2
    have u : w ∉ M := by
      intro a
      have l := (mem_filter.mp a).2.resolve_left b
      rw [e,q] at l
      exact h.not_ge l
    exact ⟨by simp [proxy,u,e,q],u⟩
  change t + (if v ∈ M then m else 0) < _
  by_cases h : v ∈ M
  · rw [if_pos h]
    refine (pad (c v)).trans_le (card_le_card ?_)
    intro w hw
    have pp := plenty (c v) 0 ((Nat.le_add_right t m).trans_lt (pad _)) w hw
    rw [mem_filter]
    exact ⟨mem_univ _,pp.1.trans (congrArg (Prod.mk (c v)) (show proxy G M v = 0 from if_pos h).symm),pp.2⟩
  rw [if_neg h,add_zero]
  have hv : t < (bucket c G B (c v) (G.deg v)).card := by
    by_contra! bad
    exact h (mem_filter.mpr ⟨mem_univ _,.inr bad⟩)
  refine hv.trans_le (card_le_card ?_)
  intro w hw
  have pp := plenty _ _ hv w hw
  exact mem_filter.mpr ⟨mem_univ _,pp.1.trans (congrArg (Prod.mk (c v)) (show proxy G M v = G.deg v from if_neg h).symm),pp.2⟩

omit [Fintype V] in
/-- In one slot at most one provisional weight needs a correction. -/
theorem corrected (s : Finset I) (G : I → Graph V) (M : I → Finset V)
    (f : I → Equiv.Perm V) (sep : Separate s G M f) (d : ℕ)
    (hd : ∀ i x, (G i).deg x ≤ d) (x : V) :
    let L := load s (fun i => proxy (G i) (M i)) f x
    L ≤ (unionGraph s G f).deg x ∧ (unionGraph s G f).deg x ≤ L + d := by
  classical
  rw [exact_load s G M f sep]
  have eq (j) (h : f j x ∉ M j) : proxy (G j) (M j) (f j x) = (G j).deg (f j x) :=
    if_neg h
  constructor
  · exact sum_le_sum fun _ _ => by simp only [proxy]; split <;> simp
  by_cases e : ∃ i ∈ s, f i x ∈ M i
  · obtain ⟨i,hi,h⟩ := e
    unfold load
    rw [← sum_erase_add _ _ hi,← sum_erase_add s (fun j => proxy (G j) (M j) (f j x)) hi]
    have u := sum_congr (s₁ := s.erase i) (s₂ := s.erase i) rfl
      (fun j hj => eq j ((sep i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm x).1 h))
    rw [u]
    have := hd i (f i x)
    dsimp only
    omega
  push Not at e
  have q := sum_congr (s₁ := s) (s₂ := s) rfl (fun j hj => eq j (e j hj))
  unfold load
  rw [q]
  exact Nat.le_add_right _ _


/-- Neighbourhood counts in one class, before or after reindexing. -/
noncomputable def cell (c : V → C) (z : C) : Finset V :=
  univ.filter fun v => c v = z

theorem mass (s : Finset I) (c : V → C) (G : I → Graph V) (M : I → Finset V)
    (f : I → Equiv.Perm V) (sep : Separate s G M f)
    (hf : ∀ i ∈ s, ∀ v, c (f i v) = c v) (z : C) :
    ∑ y ∈ cell c z, (unionGraph s G f).deg y =
      ∑ i ∈ s, ∑ y ∈ cell c z, (G i).deg y := by
  simp_rw [exact_load s G M f sep,load]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_equiv (f i) ?_ (fun _ _ => rfl)
  intro x
  simp [cell,hf i hi]

/-- If a class has input mean within e of A, each output degree lies
    within 2d + e of A. This formulation avoids dividing by empty sizes. -/
theorem deviation (s : Finset I) (c : V → C) (G : I → Graph V) (M : I → Finset V)
    (f : I → Equiv.Perm V) (sep : Separate s G M f)
    (hf : ∀ i ∈ s, ∀ v, c (f i v) = c v)
    (d : ℕ) (A e : ℝ)
    (avg : ∀ z, |((∑ i ∈ s, ∑ y ∈ cell c z, (G i).deg y : ℕ) : ℝ) -
      (cell c z).card * A| ≤ (cell c z).card * e)
    (spread : ∀ x y, c x = c y →
      (unionGraph s G f).deg x ≤ (unionGraph s G f).deg y + 2*d)
    (x : V) : |((unionGraph s G f).deg x : ℝ) - A| ≤ 2*d + e := by
  let L := (unionGraph s G f).deg
  let S := cell c (c x)
  have h : 0 < (S.card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ : 0 < S.card)
  have u : S.card * L x ≤ ∑ y ∈ S, L y + S.card * (2*d) := by
    have t := sum_le_sum (s := S) (f := fun _ => L x) (g := fun y => L y + 2*d)
      (fun y hy => spread _ _ (mem_filter.mp hy).2.symm)
    simpa only [sum_add_distrib,sum_const,smul_eq_mul] using t
  have v : ∑ y ∈ S, L y ≤ S.card * (L x + 2*d) := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul S L (L x + 2*d)
      (fun y hy => spread _ _ (mem_filter.mp hy).2)
  have w := avg (c x)
  rw [← mass s c G M f sep hf] at w
  change |((∑ y ∈ S, L y : ℕ) : ℝ) - S.card * A| ≤ S.card * e at w
  have ur : (S.card : ℝ) * L x ≤ ((∑ y ∈ S, L y : ℕ) : ℝ) + S.card * (2*(d : ℝ)) := by
    exact_mod_cast u
  have vr : ((∑ y ∈ S, L y : ℕ) : ℝ) ≤ (S.card : ℝ) * (L x + 2*(d : ℝ)) := by
    exact_mod_cast v
  change |(L x : ℝ) - A| ≤ _
  rw [abs_le] at w ⊢
  constructor <;> apply le_of_mul_le_mul_left _ h <;> linarith

/-- Main finite batch lemma. Every guest has the same slot set after
    adding isolated vertices. B marks any prescribed vertices. Put a = b*d,
    t = 2*a*d+a+1, m = b*(r + number of classes * (d+1)*t).
    More than t+m unmarked isolated slots per class per guest suffice.
    The conclusion includes exact disjointness and actual degrees of the
    union, not only the provisional degree matrix. -/
theorem batch [Fintype C] (s : Finset I) (c : V → C) (G : I → Graph V)
    (B : I → Finset V) (d r : ℕ) (hd : ∀ i x, (G i).deg x ≤ d)
    (hr : ∀ i ∈ s, (B i).card ≤ r)
    (pad : let a := s.card*d
           let t := a*d+d*a+a+1
           let m := s.card*(r+Fintype.card C*(d+1)*t)
           ∀ i ∈ s, ∀ z, t+m < (bucket c (G i) (B i) z 0).card) :
    ∃ f : I → Equiv.Perm V, (∀ i ∈ s, ∀ v, c (f i v) = c v) ∧ Separate s G B f ∧
      (∀ x y, c x = c y → (unionGraph s G f).deg x ≤ (unionGraph s G f).deg y + 2*d) ∧
      ∀ A e : ℝ, (∀ z, |((∑ i ∈ s, ∑ y ∈ cell c z, (G i).deg y : ℕ) : ℝ) -
        (cell c z).card * A| ≤ (cell c z).card * e) →
        ∀ x, |((unionGraph s G f).deg x : ℝ) - A| ≤ 2*d + e := by
  classical
  let a := s.card*d
  let t := a*d+d*a+a+1
  let m := s.card*(r+Fintype.card C*(d+1)*t)
  let M := fun i => special c (G i) (B i) t
  let p := fun i => proxy (G i) (M i)
  let k := fun i v => (c v,p i v)
  have small : ∑ i ∈ s, (M i).card ≤ m := by
    unfold m
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun i h => (few c (G i) (B i) d t (hd i)).trans
      (Nat.add_le_add_right (hr i h) _))
  have bd (i x) : p i x ≤ d := by
    simp only [p,proxy]
    split
    · exact Nat.zero_le _
    exact hd i x
  obtain ⟨g,hg,hb⟩ := balance c s p d bd
  obtain ⟨f,hf,sep⟩ := pack s G M d a m le_rfl small hd k
    (fun i hi => supply c (G i) (B i) t m (pad i hi)) g
  have cls (i) (hi : i ∈ s) (v) : c (f i v) = c v :=
    (congrArg Prod.fst (hf i hi v)).trans (hg i v)
  have sub (i) : B i ⊆ M i :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,.inl h⟩
  have sepB : Separate s G B f := by
    intro i hi j hj ne x
    obtain ⟨l,u⟩ := sep i hi j hj ne x
    exact ⟨fun e h => l (sub i e) (sub j h),u⟩
  have readout (x) : load s p f x = load s p g x :=
    sum_congr rfl fun i hi => congrArg Prod.snd (hf i hi x)
  have spread (x y) (h : c x = c y) :
      (unionGraph s G f).deg x ≤ (unionGraph s G f).deg y + 2*d := by
    have l : (unionGraph s G f).deg x ≤ load s p f x + d := (corrected s G M f sep d hd x).2
    have u : load s p f y ≤ (unionGraph s G f).deg y := (corrected s G M f sep d hd y).1
    rw [readout] at l u
    have := hb x y h
    omega
  exact ⟨f,cls,sepB,spread,fun A e avg => deviation s c G B f sepB cls d A e avg spread⟩


/-- Balanced masks. Relative to the cell, weights are zero on excluded
    trees and 1/a on allowed trees. The width of the input degree interval
    is 2μ in the application. No division by a cell size is needed. -/
theorem masked (s : Finset I) (w q : I → ℝ) (L width eps n massIn : ℝ)
    (hn : 0 ≤ n) (hw : ∀ i ∈ s, 0 ≤ w i)
    (norm : ∑ i ∈ s, w i = s.card)
    (hq : ∀ i ∈ s, L ≤ q i ∧ q i ≤ L + width)
    (est : |massIn - n * ∑ i ∈ s, w i * q i| ≤ n * eps) :
    |massIn - n * ∑ i ∈ s, q i| ≤ n * (s.card * width + eps) := by
  have lo : (s.card : ℝ) * L ≤ ∑ i ∈ s, w i * q i := by
    rw [← norm,sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hq i hi).1 (hw i hi)
  have hi : ∑ i ∈ s, w i * q i ≤ (s.card : ℝ) * (L + width) := by
    rw [← norm,sum_mul]
    exact sum_le_sum fun i h => mul_le_mul_of_nonneg_left (hq i h).2 (hw i h)
  have low : (s.card : ℝ) * L ≤ ∑ i ∈ s, q i := by
    simpa using sum_le_sum (s := s) (f := fun _ => L) (g := q) (fun i h => (hq i h).1)
  have high : ∑ i ∈ s, q i ≤ (s.card : ℝ) * (L + width) := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul s q (L + width) (fun i h => (hq i h).2)
  rw [abs_le] at est ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left lo hn,mul_le_mul_of_nonneg_left high hn]
  linarith [mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left low hn]

/-- Degree conclusion for a masked batch. Each q i is the average
    degree of a padded guest. The weights can vary across classes. -/
theorem maskedBatch [Fintype C] (s : Finset I) (c : V → C) (G : I → Graph V)
    (B : I → Finset V) (d r : ℕ) (hd : ∀ i x, (G i).deg x ≤ d)
    (hr : ∀ i ∈ s, (B i).card ≤ r)
    (pad : let a := s.card*d
           let t := a*d+d*a+a+1
           let m := s.card*(r+Fintype.card C*(d+1)*t)
           ∀ i ∈ s, ∀ z, t+m < (bucket c (G i) (B i) z 0).card)
    (w : C → I → ℝ) (q : I → ℝ) (L μ eps : ℝ)
    (hw : ∀ z, ∀ i ∈ s, 0 ≤ w z i) (norm : ∀ z, ∑ i ∈ s, w z i = s.card)
    (hq : ∀ i ∈ s, L ≤ q i ∧ q i ≤ L + 2*μ)
    (est : ∀ z, |((∑ i ∈ s, ∑ y ∈ cell c z, (G i).deg y : ℕ) : ℝ) -
      (cell c z).card * ∑ i ∈ s, w z i * q i| ≤ (cell c z).card * eps) :
    ∃ f : I → Equiv.Perm V, (∀ i ∈ s, ∀ v, c (f i v) = c v) ∧ Separate s G B f ∧
      ∀ x, |((unionGraph s G f).deg x : ℝ) - ∑ i ∈ s, q i| ≤ 2*d + 2*μ*s.card + eps := by
  obtain ⟨f,hf,sep,_,bound⟩ := batch s c G B d r hd hr pad
  refine ⟨f,hf,sep,fun x => ?_⟩
  have h := bound (∑ i ∈ s, q i) (s.card * (2*μ) + eps) (fun z =>
    masked s (w z) q L (2*μ) eps _ _ (Nat.cast_nonneg _) (hw z) (norm z) hq (est z)) x
  linarith


end StarBalance

