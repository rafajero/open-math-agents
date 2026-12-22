import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation

/-!
# Local charges in a fixed embedding
Rafael Jerônimo de Lima e Silva with Codex.
All neighbor counts refer to the same free set. A charge is indexed by its
actual owner. Repeated incidences from different rows share the column bound.
-/

namespace ArmCharges
open Finset
open scoped Classical
variable {I V : Type}

/-- Conservation of weighted incidences with an additional local debit. -/
theorem budget (J : Finset I) (U : Finset V) (p : I → V → ℕ) (w : I → ℕ)
    (debit cap : V → ℕ) (pay : ∀ i ∈ J, w i ≤ ∑ z ∈ U, p i z)
    (safe : ∀ z ∈ U, (∑ i ∈ J, p i z) + debit z ≤ cap z) :
    (∑ i ∈ J, w i) + ∑ z ∈ U, debit z ≤ ∑ z ∈ U, cap z := by
  have a := sum_le_sum pay
  rw [sum_comm] at a
  refine (Nat.add_le_add_right a _).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum safe

noncomputable def deg (A : V → V → Prop) (U : Finset V) (y : V) :=
  (U.filter (A y)).card

/-- If an active column sees at most r high rows, then even an inactive
column can be debited for up to r exterior rows. The cap may vary by column. -/
theorem clipped (G : SimpleGraph V) (X Y U : Finset V) (r : V → ℕ)
    (sub : Y ⊆ X)
    (fail : ∀ z ∈ U, ∀ y ∈ Y, G.Adj y z → deg G.Adj X z ≤ r z) :
    (∑ y ∈ Y, deg G.Adj U y) + (∑ z ∈ U, min (r z) (deg G.Adj (X \ Y) z)) ≤
      ∑ z ∈ U, r z := by
  apply budget Y U (fun y z => if G.Adj z y then 1 else 0)
  · intro y _
    unfold deg
    rw [card_filter]
    exact sum_le_sum fun z _ => by
      by_cases e : G.Adj y z
      · simp [e,e.symm]
      simp [e]
  intro z hz
  rw [← card_filter]
  by_cases a : (Y.filter (G.Adj z)).Nonempty
  · obtain ⟨y,hy⟩ := a
    have h := fail z hz y (mem_filter.mp hy).1 (mem_filter.mp hy).2.symm
    refine (Nat.add_le_add_left (min_le_right _ _) _).trans (le_trans ?_ h)
    unfold deg
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro x hx
      rcases mem_union.mp hx with h'|h'
      · exact mem_filter.mpr ⟨sub (mem_filter.mp h').1,(mem_filter.mp h').2⟩
      · exact mem_filter.mpr ⟨sdiff_subset (mem_filter.mp h').1,(mem_filter.mp h').2⟩
    · exact disjoint_left.mpr fun _ m n =>
        (mem_sdiff.mp (mem_filter.mp n).1).2 (mem_filter.mp m).1
  rw [not_nonempty_iff_eq_empty.mp a,card_empty,zero_add]
  exact min_le_left _ _

/-- A uniform test with no separate equality case or previous-center credit. -/
theorem fork (G : SimpleGraph V) (X Y U : Finset V) (r d : ℕ)
    (sub : Y ⊆ X) (floorD : ∀ y ∈ X, d ≤ deg G.Adj U y)
    (room : U.card*r < (Y.card + min r (X.card - Y.card))*d) :
    ∃ z ∈ U, ∃ y ∈ Y, G.Adj y z ∧
      ∃ B : Finset V, B ⊆ X ∧ B.card = r ∧ y ∉ B ∧ z ∉ B ∧ ∀ b ∈ B, G.Adj z b := by
  obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (show min r (X.card - Y.card) ≤ (X \ Y).card
    from by rw [card_sdiff_of_subset sub]; exact min_le_right _ _)
  have cap : T.card ≤ r := ct.le.trans (min_le_left _ _)
  let L := Y ∪ T
  have ls : L ⊆ X := union_subset sub (ht.trans sdiff_subset)
  have cl : L.card = Y.card + min r (X.card - Y.card) := by
    rw [show L = Y ∪ T from rfl, card_union_of_disjoint,ct]
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp (ht b)).2 a
  have big : ∃ z ∈ U, r < deg G.Adj L z := by
    by_contra! small
    have h := clipped G L L U (fun _ => r) Subset.rfl (fun z hz _ _ _ => small z hz)
    have lo : (∑ _y ∈ L, d) ≤ ∑ y ∈ L, deg G.Adj U y :=
      sum_le_sum fun _ hy => floorD _ (ls hy)
    simp only [sum_const, smul_eq_mul, cl] at h lo
    omega
  obtain ⟨z,hz,bigz⟩ := big
  obtain ⟨y,hy,yz⟩ : ∃ y ∈ Y, G.Adj y z := by
    by_contra! no
    apply bigz.not_ge
    refine le_trans (card_le_card ?_) cap
    intro i m
    obtain ⟨il,e⟩ := mem_filter.mp m
    exact (mem_union.mp il).resolve_left (fun a => no i a e.symm)
  have b : r ≤ ((L.filter (G.Adj z)).erase y).card := by
    have ym : y ∈ L.filter (G.Adj z) := mem_filter.mpr ⟨mem_union_left _ hy,yz.symm⟩
    rw [card_erase_of_mem ym]
    unfold deg at bigz
    omega
  obtain ⟨B,bs,bc⟩ := exists_subset_card_eq b
  have adj (i) (m : i ∈ B) := (mem_filter.mp (mem_erase.mp (bs m)).2).2
  exact ⟨z,hz,y,hy,yz,B,fun _ m => ls (mem_filter.mp (mem_erase.mp (bs m)).2).1,
    bc,fun m => notMem_erase _ _ (bs m),fun m => (adj z m).ne rfl,adj⟩

/-- Every failed cut counts only actual neighbors outside the union of
the arm lists. The predecessor can itself be one of the requests. -/
theorem star [Fintype I] (G : SimpleGraph V) (A : I → Finset V) (C U : Finset V)
    (cap : V → ℕ) (volume : (∑ z ∈ U, cap z) < ∑ x ∈ C, deg G.Adj U x)
    (loss : ∀ z ∈ U, ∀ J : Finset I, J.Nonempty →
      ((C.filter (G.Adj z)) \ J.biUnion A).card + J.card ≤ cap z + 1) :
    ∃ z ∈ U, ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ A i ∧ G.Adj z (f i) := by
  have large : ∃ z ∈ U, cap z < deg G.Adj C z := by
    by_contra! small
    have bound := clipped G C C U cap Subset.rfl (fun z hz _ _ _ => small z hz)
    exact volume.not_ge ((Nat.le_add_right _ _).trans bound)
  obtain ⟨z,hz,large⟩ := large
  refine ⟨z,hz,?_⟩
  let M := fun i => (A i).filter (G.Adj z)
  suffices ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ M i by
    simpa only [M,mem_filter] using this
  rw [← all_card_le_biUnion_card_iff_existsInjective']
  intro J
  by_cases n : J.Nonempty
  · have b := loss z hz J n
    let D := C.filter (G.Adj z)
    have s : D ∩ J.biUnion A ⊆ J.biUnion M := by
      intro v hv
      obtain ⟨dv,m⟩ := mem_inter.mp hv
      obtain ⟨i,ij,vi⟩ := mem_biUnion.mp m
      exact mem_biUnion.mpr ⟨i,ij,mem_filter.mpr ⟨vi,(mem_filter.mp dv).2⟩⟩
    have a := card_le_card s
    have c := card_sdiff_add_card_inter D (J.biUnion A)
    change (D \ J.biUnion A).card + J.card ≤ cap z + 1 at b
    change cap z < D.card at large
    omega
  rw [not_nonempty_iff_eq_empty.mp n,card_empty]
  exact Nat.zero_le _

/-- Nodes surviving a backwards degree test. K counts the free vertices
to be used, including the center and all starts. -/
noncomputable def layer (G : SimpleGraph V) (U : Finset V) (K : ℕ) : ℕ → Finset V
  | 0 => U
  | n+1 => U.filter fun v => K - (n+1) ≤ deg G.Adj (layer G U K n) v

theorem layerSub (G : SimpleGraph V) (U : Finset V) (K n : ℕ) :
    layer G U K n ⊆ U := by
  cases n with
  | zero => exact Subset.rfl
  | succ n => exact filter_subset _ _

/-- Tails start at paid tips. All new vertices avoid every paid vertex. -/
def Tails (G : SimpleGraph V) (U P : Finset V) (tip : I → V) (n : I → ℕ) :=
  ∃ w : I → List V, (∀ i, (w i).length = n i ∧ (tip i :: w i).IsChain G.Adj ∧
    (w i).Nodup ∧ ∀ v ∈ w i, v ∈ U ∧ v ∉ P) ∧
    ∀ i j, i ≠ j → ∀ v ∈ w i, v ∉ w j

/-- Grow unequal arms on the same residual set, consuming one vertex
per step. The occupied tip itself costs no neighbor in a simple graph. -/
theorem grow [Fintype I] (G : SimpleGraph V) (U : Finset V) (K : ℕ)
    (P : Finset V) (tip : I → V) (n : I → ℕ)
    (paid : ∀ i, tip i ∈ P) (mass : P.card + ∑ i, n i ≤ K)
    (ready : ∀ i, tip i ∈ layer G U K (n i)) : Tails G U P tip n := by
  by_cases h : ∃ i, 0 < n i
  · obtain ⟨a,ha⟩ := h
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have tall := ready a
    rw [hm,layer,mem_filter] at tall
    have fresh : ∃ v ∈ layer G U K m, G.Adj (tip a) v ∧ v ∉ P := by
      by_contra! blocked
      have sub : (layer G U K m).filter (G.Adj (tip a)) ⊆ P.erase (tip a) := by
        intro x hx
        obtain ⟨l,e⟩ := mem_filter.mp hx
        exact mem_erase.mpr ⟨e.ne.symm,blocked x l e⟩
      have c := card_le_card sub
      rw [card_erase_of_mem (paid a)] at c
      have d : n a ≤ ∑ i, n i := single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ a)
      have k := tall.2
      unfold deg at k
      have pos := card_pos.mpr (show P.Nonempty from ⟨tip a,paid a⟩)
      omega
    obtain ⟨v,lv,e,vp⟩ := fresh
    let n' := fun i => if i = a then m else n i
    let t' := fun i => if i = a then v else tip i
    have dec : (∑ i, n' i) + 1 = ∑ i, n i := by
      rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ n (mem_univ a)]
      have q : (∑ i ∈ univ.erase a, n' i) = ∑ i ∈ univ.erase a, n i :=
        sum_congr rfl (fun _ hi => if_neg (mem_erase.mp hi).1)
      rw [q,show n' a = m by simp [n'],hm,Nat.add_assoc]
    have remain : (insert v P).card + ∑ i, n' i ≤ K := by
      rw [card_insert_of_notMem vp]
      omega
    have p' : ∀ i, t' i ∈ insert v P := by
      intro i
      by_cases a' : i = a
      · simp [t',a']
      simpa [t',a'] using (show tip i ∈ insert v P from mem_insert_of_mem (paid i))
    have r' : ∀ i, t' i ∈ layer G U K (n' i) := by
      intro i
      by_cases a' : i = a
      · simpa [t',n',a'] using lv
      simpa [t',n',a'] using ready i
    obtain ⟨w,hw,pair⟩ := grow G U K (insert v P) t' n' p' remain r'
    have free (i) (x) (l : x ∈ w i) : x ∈ U ∧ x ≠ v ∧ x ∉ P := by
      obtain ⟨xu,f⟩ := (hw i).2.2.2 x l
      exact ⟨xu,fun eq => f (mem_insert.mpr (.inl eq)),fun b => f (mem_insert_of_mem b)⟩
    refine ⟨fun i => if i = a then v :: w i else w i,?_,?_⟩
    · intro i
      obtain ⟨b,c,d,_⟩ := hw i
      by_cases hi : i = a
      · subst i
        simp only [t',n',if_true] at b c ⊢
        refine ⟨by simp [b,hm],List.isChain_cons_cons.mpr ⟨e,c⟩,
          List.nodup_cons.mpr ⟨fun l => (free a v l).2.1 rfl,d⟩,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|l
        · exact ⟨layerSub G U K m lv,vp⟩
        exact ⟨(free a x l).1,(free a x l).2.2⟩
      simp only [t',n',if_neg hi] at b c ⊢
      exact ⟨b,c,d,fun x l => ⟨(free i x l).1,(free i x l).2.2⟩⟩
    intro i j ij x xi xj
    change x ∈ (if i = a then v :: w i else w i) at xi
    change x ∈ (if j = a then v :: w j else w j) at xj
    by_cases ia : i = a
    · have ja : j ≠ a := fun h => ij (ia.trans h.symm)
      rw [if_pos ia] at xi
      rw [if_neg ja] at xj
      rcases List.mem_cons.mp xi with rfl|p
      · exact (free j _ xj).2.1 rfl
      exact pair i j ij x p xj
    rw [if_neg ia] at xi
    by_cases ja : j = a
    · rw [if_pos ja] at xj
      exact (List.mem_cons.mp xj).elim (free i x xi).2.1 (pair i j ij x xi)
    rw [if_neg ja] at xj
    exact pair i j ij x xi xj
  push Not at h
  refine ⟨fun _ => [],fun i => ?_,by simp⟩
  have z := h i
  simp [show n i = 0 by omega]
termination_by ∑ i, n i
decreasing_by
  change (∑ i, n' i) < ∑ i, n i
  exact Nat.lt_of_succ_le dec.le

/-- Simultaneous criterion for an arbitrary list of arm lengths n i + 1.
The lists A can include additional restrictions, e.g. on the predecessor. -/
theorem spider [Fintype I] (G : SimpleGraph V) (U C : Finset V) (n : I → ℕ)
    (K : ℕ) (A : I → Finset V) (cap : V → ℕ)
    (size : 1 + Fintype.card I + ∑ i, n i ≤ K)
    (viable : ∀ i, A i ⊆ layer G U K (n i))
    (volume : (∑ z ∈ U, cap z) < ∑ x ∈ C, deg G.Adj U x)
    (loss : ∀ z ∈ U, ∀ J : Finset I, J.Nonempty →
      ((C.filter (G.Adj z)) \ J.biUnion A).card + J.card ≤ cap z + 1) :
    ∃ z ∈ U, ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ A i ∧ G.Adj z (f i)) ∧
      Tails G U (insert z (univ.image f)) f n := by
  obtain ⟨z,hz,f,inj,h⟩ := star G A C U cap volume loss
  refine ⟨z,hz,f,inj,h,grow G U K _ _ _ (fun i => mem_insert_of_mem
    (mem_image_of_mem f (mem_univ i))) ?_ (fun i => viable i (h i).1)⟩
  have a := card_insert_le z (univ.image f)
  rw [card_image_of_injective _ inj,card_univ] at a
  omega

/-- Two length-two arms beyond the prescribed entry. No vertex of the
previous embedding belongs to U. -/
theorem twoArms (G : SimpleGraph V) (x : V) (X Y U : Finset V) (d : ℕ)
    (out : x ∉ U) (free : X ⊆ U) (sub : Y ⊆ X) (entry : ∀ y ∈ Y, G.Adj x y)
    (floorD : ∀ y ∈ X, d ≤ deg G.Adj U y) (leaves : 5 ≤ d)
    (room : U.card*2 < (Y.card + min 2 (X.card - Y.card))*d) :
    ∃ z ∈ U, ∃ y ∈ Y, G.Adj x y ∧ G.Adj y z ∧ ∃ B : Finset V, B ⊆ X ∧
      B.card = 2 ∧ y ∉ B ∧ z ∉ B ∧ (∀ b ∈ B, G.Adj z b) ∧
      Tails G U (insert z (insert y B)) (fun i : B => i.val) (fun _ => 1) ∧ x ≠ y := by
  obtain ⟨z,hz,y,hy,e,B,s,c,ny,nz,ad⟩ := fork G X Y U 2 d sub floorD room
  refine ⟨z,hz,y,hy,entry y hy,e,B,s,c,ny,nz,ad,?_,fun eq => out (eq ▸ free (sub hy))⟩
  apply grow G U 6
  · exact fun i => mem_insert_of_mem (mem_insert_of_mem i.property)
  · have ne : z ∉ insert y B := fun m => (mem_insert.mp m).elim e.ne.symm nz
    simp [ne,ny,c]
  intro i
  rw [layer,mem_filter,layer]
  exact ⟨free (s i.property),leaves.trans (floorD i (s i.property))⟩

/-- All four numerical regimes in the continuation with two length-two arms.
h and l are the two original reservoir sizes. No credit from an old center. -/
theorem fourCases (h l D u v q d X U : ℕ) (h₁ : h ≤ 19) (h₂ : l ≤ h)
    (q₁ : q + u = D + 1) (d₁ : d + u + v = 19)
    (xs : X + u = h) (us : U + u + v = h + l)
    (cases : (D = 14 ∧ u = 8 ∧ v = 4) ∨ (D = 14 ∧ u = 8 ∧ v = 5) ∨
      (D = 13 ∧ u = 7 ∧ v = 5) ∨ (D = 13 ∧ u = 8 ∧ v = 3)) :
    5 ≤ d ∧ U * 2 < (q + min 2 (X - q))*d := by
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show d = 7 by omega]
    omega
  · rw [show d = 6 by omega]
    omega
  · rw [show d = 7 by omega]
    omega
  rw [show d = 8 by omega]
  omega

variable {L : Type}
open Relation

/-- A directed dependency from a switched label to an unswitched one:
an image collision or one of the two possible broken arcs. -/
def link (D : Finset L) (g f : L → V) (T : L → L → Prop) (A : V → V → Prop)
    (i j : L) : Prop :=
  i ∈ D ∧ j ∈ D ∧ (f i = g j ∨ (T i j ∧ ¬ A (f i) (g j)) ∨ (T j i ∧ ¬ A (g j) (f i)))

def marked (D : Finset L) (g : L → V) (R : L → L → Prop) (N : Finset V) (j : L) : Prop :=
  ∃ i ∈ D, g i ∈ N ∧ ReflTransGen R i j

noncomputable def toggle (D : Finset L) (g f : L → V) (R : L → L → Prop) (N : Finset V)
    (j : L) := if marked D g R N j then f j else g j

def Valid (D : Finset L) (S : Finset V) (T : L → L → Prop) (A : V → V → Prop)
    (f : L → V) : Prop :=
  Set.MapsTo f D S ∧ Set.InjOn f D ∧ ∀ i ∈ D, ∀ j ∈ D, T i j → A (f i) (f j)

variable {D : Finset L} {S : Finset V} {T : L → L → Prop} {A : V → V → Prop}
  {g f : L → V} {N : Finset V} {R : L → L → Prop}

theorem propagate (h : Valid D S T A g) (k : Valid D S T A f) (N : Finset V)
    (cover : ∀ i j, link D g f T A i j → R i j) :
    Valid D S T A (toggle D g f R N) := by
  have step {i j} (a : marked D g R N i) (b : link D g f T A i j) : marked D g R N j := by
    obtain ⟨s,hs,l,r⟩ := a
    exact ⟨s,hs,l,r.tail (cover _ _ b)⟩
  unfold toggle
  refine ⟨fun i hi => ?_,?_,?_⟩
  · simp only
    split
    · exact k.1 hi
    exact h.1 hi
  · intro i hi j hj eq
    simp only at eq
    split at eq <;> split at eq
    · exact k.2.1 hi hj eq
    · rename_i a b
      exact (b (step a ⟨hi,hj,.inl eq⟩)).elim
    · rename_i a b
      exact (a (step b ⟨hj,hi,.inl eq.symm⟩)).elim
    exact h.2.1 hi hj eq
  intro i hi j hj edge
  simp only
  split <;> split
  · exact k.2.2 i hi j hj edge
  · rename_i a b
    exact Classical.byContradiction (fun bad => b (step a ⟨hi,hj,.inr (.inl ⟨edge,bad⟩)⟩))
  · rename_i a b
    exact Classical.byContradiction (fun bad => a (step b ⟨hj,hi,.inr (.inr ⟨edge,bad⟩)⟩))
  exact h.2.2 i hi j hj edge

/-- Only a reachable, fresh image in the same mandatory set can pay. -/
theorem reroute (h : Valid D S T A g) (k : Valid D S T A f) (a : L) (anchor : f a = g a)
    (force : ∀ u, Valid D S T A u → u a = g a → ∃ j ∈ D, u j ∈ N)
    (lost : Disjoint (D.image f) (D.image g ∩ N)) :
    ∃ j ∈ D, f j ∉ D.image g ∧ f j ∈ N ∧ marked D g (link D g f T A) N j := by
  have m := propagate h k N (R := link D g f T A) (fun _ _ e => e)
  obtain ⟨j,hj,p⟩ := force _ m (by simp [toggle,anchor])
  unfold toggle at p
  by_cases b : marked D g (link D g f T A) N j
  · rw [if_pos b] at p
    exact ⟨j,hj,fun l => disjoint_left.mp lost (mem_image_of_mem _ hj)
      (mem_inter.mpr ⟨l,p⟩),p,b⟩
  rw [if_neg b] at p
  exact (b ⟨j,hj,p,.refl⟩).elim

/-- With no broken cross arcs, two reachable charges at a label share an
actual old image. This controls even overlapping weighted requests. -/
theorem sameSource (inj : Set.InjOn f D)
    (clean : ∀ i j, link D g f T A i j → f i = g j) {s t j : L}
    (old : g s ∉ D.image f) (old' : g t ∉ D.image f)
    (p : ReflTransGen (link D g f T A) s j)
    (q : ReflTransGen (link D g f T A) t j) : s = t := by
  induction p with
  | refl =>
    rcases q.cases_tail with eq|⟨i,_,e⟩
    · exact eq
    exact (old (mem_image.mpr ⟨i,e.1,clean _ _ e⟩)).elim
  | @tail i j p e ih =>
    rcases q.cases_tail with eq|⟨l,r,b⟩
    · subst j
      exact (old' (mem_image.mpr ⟨i,e.1,clean _ _ e⟩)).elim
    have il := inj e.1 b.1 ((clean _ _ e).trans (clean _ _ b).symm)
    exact ih (il.symm ▸ r)

/-- All arcs between labels that really change are absent. -/
theorem independent (h : Valid D S T A g) (k : Valid D S T A f)
    (ind : ∀ i ∈ D, ∀ j ∈ D, T i j → f i = g i ∨ f j = g j) :
    ∀ i j, link D g f T A i j → f i = g j := by
  rintro i j ⟨a,b,eq|⟨e,bad⟩|⟨e,bad⟩⟩
  · exact eq
  · exfalso
    apply bad
    rcases ind i a j b e with l|l
    · rw [l]
      exact h.2.2 i a j b e
    rw [← l]
    exact k.2.2 i a j b e
  exfalso
  apply bad
  rcases ind j b i a e with l|l
  · rw [← l]
    exact k.2.2 j b i a e
  rw [l]
  exact h.2.2 j b i a e

def collision (D : Finset L) (g f : L → V) :=
  link D g f (fun _ _ => False) (fun _ _ => True)

def wall (D : Finset L) (g f : L → V) (T : L → L → Prop) (A : V → V → Prop) (i : L) :=
  ∃ j, link D g f T A i j ∧ f i ≠ g j

theorem firstWall {s j : L} (path : ReflTransGen (link D g f T A) s j) :
    ReflTransGen (collision D g f) s j ∨
      ∃ i ∈ D, ReflTransGen (collision D g f) s i ∧ wall D g f T A i := by
  induction path with
  | refl => exact .inl .refl
  | @tail i j _ e ih =>
    rcases ih with p|w
    · by_cases eq : f i = g j
      · exact .inl (p.tail ⟨e.1,e.2.1,.inl eq⟩)
      exact .inr ⟨i,e.1,p,j,e,eq⟩
    exact .inr w

/-- Physical payments and exceptional labels are recorded separately in
the predicate. A label of both types is counted just once. -/
noncomputable def pool (D : Finset L) (g f : L → V) (T : L → L → Prop)
    (A : V → V → Prop) (E : Finset I) (M : I → Finset V) :=
  D.filter fun j => (f j ∉ D.image g ∧ f j ∈ E.biUnion M) ∨ wall D g f T A j

/-- Each mandatory set reaches a real replacement or a first blocked
exchange. For pairwise disjoint old hits, these labels are all distinct. -/
theorem tickets (h : Valid D S T A g) (k : Valid D S T A f) (a : L) (anchor : f a = g a)
    (E : Finset I) (M : I → Finset V)
    (force : ∀ i ∈ E, ∀ u, Valid D S T A u → u a = g a → ∃ j ∈ D, u j ∈ M i)
    (lost : ∀ i ∈ E, Disjoint (D.image f) (D.image g ∩ M i))
    (i : I) (hi : i ∈ E) :
    ∃ j ∈ pool D g f T A E M, marked D g (collision D g f) (M i) j ∧
      ((f j ∉ D.image g ∧ f j ∈ M i) ∨ wall D g f T A j) := by
  obtain ⟨j,hj,fresh,inM,s,hs,old,r⟩ := reroute h k a anchor (force i hi) (lost i hi)
  rcases firstWall r with p|⟨l,hl,t,w⟩
  · exact ⟨j,mem_filter.mpr ⟨hj,.inl ⟨fresh,mem_biUnion.mpr ⟨i,hi,inM⟩⟩⟩,
      ⟨s,hs,old,p⟩,.inl ⟨fresh,inM⟩⟩
  exact ⟨l,mem_filter.mpr ⟨hl,.inr w⟩,⟨s,hs,old,t⟩,.inr w⟩

/-- Charge a fiber to a single old image. This uses the old incidence
bound only on images actually lost. -/
theorem oldLoad (inj : Set.InjOn f D) (E : Finset I) (M : I → Finset V) (w : I → ℕ)
    (lost : ∀ i ∈ E, Disjoint (D.image f) (D.image g ∩ M i)) (c : ℕ)
    (cap : ∀ x ∈ D.image g \ D.image f, (∑ i ∈ E, if x ∈ M i then w i else 0) ≤ c)
    (j : L) :
    (∑ i ∈ E, if marked D g (collision D g f) (M i) j then w i else 0) ≤ c := by
  have old (i) (hi : i ∈ E) (s) (hs : s ∈ D) (m : g s ∈ M i) : g s ∉ D.image f :=
    fun bad => disjoint_left.mp (lost i hi) bad (mem_inter.mpr ⟨mem_image_of_mem _ hs,m⟩)
  by_cases b : ∃ i ∈ E, marked D g (collision D g f) (M i) j
  · obtain ⟨i,hi,s,hs,m,p⟩ := b
    have os := old i hi s hs m
    refine le_trans ?_ (cap (g s) (mem_sdiff.mpr ⟨mem_image_of_mem _ hs,os⟩))
    apply sum_le_sum
    intro l hl
    split
    · rename_i a
      obtain ⟨t,ht,n,q⟩ := a
      have eq := sameSource (T := fun _ _ => False) (A := fun _ _ => True) inj
        (fun _ _ e => e.2.2.elim id fun z => z.elim (fun v => v.1.elim) (fun v => v.1.elim))
        os (old l hl t ht n) p q
      rw [if_pos (show g s ∈ M l from eq.symm ▸ n)]
    exact Nat.zero_le _
  push Not at b
  rw [sum_eq_zero (fun i hi => if_neg (b i hi))]
  exact Nat.zero_le _

/-- The excess beyond real payments forces distinct blocked labels.
There is no assumed bound on the new-image incidences. -/
theorem wallBudget (h : Valid D S T A g) (k : Valid D S T A f) (a : L) (anchor : f a = g a)
    (E : Finset I) (M : I → Finset V) (w : I → ℕ)
    (force : ∀ i ∈ E, ∀ u, Valid D S T A u → u a = g a → ∃ j ∈ D, u j ∈ M i)
    (lost : ∀ i ∈ E, Disjoint (D.image f) (D.image g ∩ M i)) (c : ℕ)
    (cap : ∀ x ∈ D.image g \ D.image f, (∑ i ∈ E, if x ∈ M i then w i else 0) ≤ c) :
    (∑ i ∈ E, w i) ≤ (pool D g f T A E M).card * c := by
  let P := pool D g f T A E M
  let p := fun i j => if marked D g (collision D g f) (M i) j then w i else 0
  have pay (i) (hi : i ∈ E) : w i ≤ ∑ j ∈ P, p i j := by
    obtain ⟨j,hj,m,_⟩ := tickets h k a anchor E M force lost i hi
    exact (show w i = p i j from (if_pos m).symm).le.trans
      (single_le_sum (f := p i) (fun _ _ => Nat.zero_le _) hj)
  have b := budget E P p w (fun _ => 0) (fun _ => c) pay
    (fun j _ => oldLoad k.2.1 E M w lost c cap j)
  simpa [P] using b

/-- One real charge per request in the full dependency graph. -/
theorem routedPrice (h : Valid D S T A g) (k : Valid D S T A f) (a : L) (anchor : f a = g a)
    (E : Finset I) (M : I → Finset V) (w : I → ℕ)
    (force : ∀ i ∈ E, ∀ u, Valid D S T A u → u a = g a → ∃ j ∈ D, u j ∈ M i)
    (lost : ∀ i ∈ E, Disjoint (D.image f) (D.image g ∩ M i)) (cost : L → ℕ) (q : V → ℕ)
    (cap : ∀ j ∈ D, f j ∉ D.image g →
      (∑ i ∈ E, if f j ∈ M i ∧ marked D g (link D g f T A) (M i) j then w i else 0)
        ≤ cost j + q (f j)) :
    (∑ i ∈ E, w i) ≤ (∑ j ∈ D.filter (fun j => f j ∉ D.image g), cost j) +
      ∑ x ∈ S \ D.image g, q x := by
  let F := D.filter fun j => f j ∉ D.image g
  let p := fun i j => if f j ∈ M i ∧ marked D g (link D g f T A) (M i) j then w i else 0
  have pay (i) (hi : i ∈ E) : w i ≤ ∑ j ∈ F, p i j := by
    obtain ⟨j,hj,fr,m,r⟩ := reroute h k a anchor (force i hi) (lost i hi)
    exact (show w i = p i j from (if_pos ⟨m,r⟩).symm).le.trans
      (single_le_sum (f := p i) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hj,fr⟩))
  have b := budget E F p w (fun _ => 0) (fun j => cost j + q (f j)) pay
    (fun j hj => cap j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  have inj : Set.InjOn f F := k.2.1.mono (show (F : Set L) ⊆ D from filter_subset _ _)
  have sub : F.image f ⊆ S \ D.image g :=
    image_subset_iff.mpr fun _ j => mem_sdiff.mpr ⟨k.1 (mem_filter.mp j).1,(mem_filter.mp j).2⟩
  rw [sum_const_zero,add_zero,sum_add_distrib,← sum_image inj] at b
  exact b.trans (Nat.add_le_add_left (sum_le_sum_of_subset sub) _)

end ArmCharges

/- A local obstruction with no chromatic hypothesis. All labels are
   explicit. The retained path has arcs h → i ← j and the removed arm
   has arcs h → p → t. -/
namespace SharedExit
open Finset
abbrev V := Fin 5

def arcs : Finset (V × V) := {(0,1),(0,3),(1,3),(2,1),(3,2),(4,3)}

def old : Finset V := {0,1,2}
def new : Finset V := {0,3,4}
def first : Finset V := {1,3}
def second : Finset V := {2,3}

theorem placements :
    (0,1) ∈ arcs ∧ (2,1) ∈ arcs ∧ (0,3) ∈ arcs ∧ (4,3) ∈ arcs ∧
    (1,3) ∈ arcs ∧ (3,2) ∈ arcs ∧ (4,1) ∉ arcs ∧ (2,3) ∉ arcs ∧
    (∀ i j : V, (i,j) ∈ arcs → (j,i) ∉ arcs) := by decide

theorem forced :
    ∀ i j : V, (0,i) ∈ arcs → (j,i) ∈ arcs → j ≠ 0 →
      (i ∈ first ∨ j ∈ first) ∧ (i ∈ second ∨ j ∈ second) := by decide

theorem shared :
    old ∩ first = {1} ∧ old ∩ second = {2} ∧ (new \ old) ∩ first = {3} ∧
    (new \ old) ∩ second = {3} ∧ new ∩ (old ∩ first) = ∅ ∧ new ∩ (old ∩ second) = ∅ ∧
    ((new \ old) ∩ (first ∪ second)).card = 1 := by decide

theorem noTree :
    ∀ h i j p t : V, (h,i) ∈ arcs → (j,i) ∈ arcs → (h,p) ∈ arcs → (p,t) ∈ arcs →
      ({h,i,j,p,t} : Finset V).card < 5 := by decide
end SharedExit
