import Both
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.Order
import Mixed
section
section
-- Contacts




/-!
# LKS-09. Counting active contacts across a cut

@rafajero with Codex. This formalizes the incidence weights in §4 of
the written linear-bound argument.
-/

open Finset SimpleGraph LKS_H2

namespace LKS.Contacts

variable {α β : Type*} (active : α → β → Prop) [DecidableRel active]

/-- Each active incidence at the same low vertex gets an equal share
of one unit of weight. -/
def lowWeight (H : Finset α) (y : β) : ℚ :=
  1 / ((H.filter fun x => active x y).card : ℚ)

/-- Total weight of the active low neighbors of a high vertex. -/
def rowWeight (H : Finset α) (L : Finset β) (x : α) : ℚ :=
  ∑ y ∈ L.filter (active x), lowWeight active H y

/-- Summing by low vertices instead of high vertices gives at most
one unit of weight per low vertex. -/
theorem total_weight_le (H : Finset α) (L : Finset β) :
    (∑ x ∈ H, rowWeight active H L x) ≤ (L.card : ℚ) := by
  calc
    (∑ x ∈ H, rowWeight active H L x) =
        ∑ x ∈ H, ∑ y ∈ L, if active x y then lowWeight active H y else 0 := by
      simp only [rowWeight, sum_filter]
    _ = ∑ y ∈ L, ∑ _ ∈ H.filter (fun x => active x y), lowWeight active H y := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ _ ∈ L, (1 : ℚ) := by
      apply sum_le_sum
      intro y _
      simp only [sum_const, nsmul_eq_mul, lowWeight]
      rw [← mul_div_assoc, mul_one]
      by_cases hz : (H.filter fun x => active x y).card = 0
      · simp [hz]
      · rw [div_self (by exact_mod_cast hz)]
    _ = (L.card : ℚ) := by simp

end LKS.Contacts

end

section
-- MatchCut



/-!
# Perfect assignments on an irregular cut
LKS-20, @rafajero with Codex. This formalizes §1.1 of Owners.md,
the pair selection in §1.2 and the column surplus allowance of §3.
The cut need not consist of high and low vertices. There is no degree
assumption on an individual column.
-/

open SimpleGraph Finset LKS_H2 LKS.Contacts

namespace LKS.MatchCut

variable {n r : ℕ} {G : SimpleGraph (Fin n)}
variable {X₀ Y₀ X Y : Finset (Fin n)} {m : Fin n → Fin n}

/-- Each column is assigned to an adjacent row. No row is used twice. -/
def Owner (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) (m : Fin n → Fin n) : Prop :=
  Set.InjOn m (Y : Set (Fin n)) ∧ ∀ y ∈ Y, m y ∈ X ∧ G.Adj y (m y)

variable [DecidableRel G.Adj]

/-- The ith smallest return degree at this row is at least i. -/
def Ranked (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X Y : Finset (Fin n))
    (x : Fin n) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ((G.neighborFinset x ∩ Y).filter fun y => degIn G X y < i).card < i

/-- Every proper nonempty row set expands strictly. -/
def Strict (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X Y : Finset (Fin n)) : Prop :=
  ∀ A ⊆ X, A.Nonempty → A ≠ X →
    A.card < (A.biUnion fun x => G.neighborFinset x ∩ Y).card

/-- Choose a smallest nonexpanding row set. It retains every incident
column and has as many columns as rows, even in the singleton case. -/
theorem core (ne : X₀.Nonempty) (bal : Y₀.card ≤ X₀.card)
    (deg : ∀ x ∈ X₀, 1 ≤ degIn G Y₀ x) :
    ∃ X ⊆ X₀, ∃ Y ⊆ Y₀, X.Nonempty ∧ Y.card = X.card ∧
      (∀ x ∈ X, G.neighborFinset x ∩ Y₀ ⊆ Y) ∧ Strict G X Y := by
  classical
  let N (A : Finset (Fin n)) := A.biUnion fun x => G.neighborFinset x ∩ Y₀
  have sub (A) : N A ⊆ Y₀ := by
    intro y hy
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp h).2
  let F := X₀.powerset.filter fun A => A.Nonempty ∧ (N A).card ≤ A.card
  have h₀ : X₀ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,
    (card_le_card (sub X₀)).trans bal⟩
  obtain ⟨X,hX,small⟩ := exists_min_image F card ⟨X₀,h₀⟩
  obtain ⟨hsub,pos,le⟩ := mem_filter.mp hX
  have xs := mem_powerset.mp hsub
  let Y := N X
  have keep (x) (hx : x ∈ X) : G.neighborFinset x ∩ Y₀ ⊆ Y :=
    fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩
  have expand : Strict G X Y := by
    intro A ax an proper
    have gt : A.card < (N A).card := by
      by_contra! bad
      have hA : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (ax.trans xs),an,bad⟩
      exact proper (eq_of_subset_of_card_le ax (small A hA))
    apply gt.trans_le
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨(mem_inter.mp h).1,keep x (ax hx) h⟩⟩
  refine ⟨X,xs,Y,sub X,pos,le.antisymm ?_,keep,expand⟩
  obtain ⟨x,hx⟩ := pos
  have erase := card_erase_add_one hx
  change X.card ≤ Y.card
  by_cases other : (X.erase x).Nonempty
  · have gt := expand _ (erase_subset _ _) other
      (fun e => notMem_erase x X (e.symm ▸ hx))
    have limit : ((X.erase x).biUnion fun v => G.neighborFinset v ∩ Y).card ≤ Y.card := by
      apply card_le_card
      intro y hy
      obtain ⟨_,_,h⟩ := mem_biUnion.mp hy
      exact (mem_inter.mp h).2
    omega
  · have one : 1 ≤ Y.card := (deg x (xs hx)).trans (card_le_card (keep x hx))
    have zero : (X.erase x).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp other)
    omega

/-- Remove any row and column. For a set of surviving columns, the rows
not reached form a proper set in the original cut. Strict expansion on
that set proves Hall's condition on the surviving columns. -/
theorem afterErase (eq : Y.card = X.card) (expand : Strict G X Y)
    {y x : Fin n} (hy : y ∈ Y) (hx : x ∈ X) :
    ∃ f : ↥(Y.erase y) → Fin n, Function.Injective f ∧
      ∀ z, f z ∈ G.neighborFinset z.val ∩ X.erase x := by
  classical
  let valid (z : ↥(Y.erase y)) := G.neighborFinset z.val ∩ X.erase x
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' valid).mp
  intro S
  let C := S.image (fun z : ↥(Y.erase y) => z.val)
  have count : C.card = S.card := card_image_of_injective _ Subtype.val_injective
  have cy : C ⊆ Y.erase y := by
    intro w hw
    obtain ⟨z,_,rfl⟩ := mem_image.mp hw
    exact z.property
  let R := S.biUnion valid
  let A := X.erase x \ R
  have ax : A ⊆ X := sdiff_subset.trans (erase_subset _ _)
  have eraseX := card_erase_add_one hx
  have budget := card_sdiff_add_card_inter (X.erase x) R
  have reached : (X.erase x ∩ R).card ≤ R.card := card_le_card inter_subset_right
  change A.card + _ = _ at budget
  change S.card ≤ R.card
  by_cases an : A.Nonempty
  · have gt := expand A ax an (fun h => notMem_erase x X (mem_sdiff.mp
      (show x ∈ A by rw [h]; exact hx)).1)
    have cap : (A.biUnion fun u => G.neighborFinset u ∩ Y) ⊆ Y \ C := by
      intro w hw
      obtain ⟨u,hu,nbr⟩ := mem_biUnion.mp hw
      obtain ⟨ux,out⟩ := mem_sdiff.mp hu
      obtain ⟨uw,wy⟩ := mem_inter.mp nbr
      refine mem_sdiff.mpr ⟨wy,fun wc => out ?_⟩
      obtain ⟨z,zs,rfl⟩ := mem_image.mp wc
      exact mem_biUnion.mpr ⟨z,zs,mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp uw).symm,ux⟩⟩
    have := gt.trans_le (card_le_card cap)
    have left := card_sdiff_add_card_eq_card (cy.trans (erase_subset _ _))
    omega
  · have zero : A.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp an)
    have full := card_le_card cy
    have eraseY := card_erase_add_one hy
    omega

/-- Any chosen cut edge can be prescribed in the perfect assignment. -/
theorem prescribed (eq : Y.card = X.card) (expand : Strict G X Y)
    {y x : Fin n} (hy : y ∈ Y) (hx : x ∈ X) (adj : G.Adj y x) :
    ∃ m, Owner G X Y m ∧ m y = x := by
  obtain ⟨f,inj,hit⟩ := afterErase eq expand hy hx
  let m (z : Fin n) := if h : z ∈ Y.erase y then f ⟨z,h⟩ else x
  have atY : m y = x := dif_neg (notMem_erase y Y)
  have other (z) (hz : z ∈ Y.erase y) : m z = f ⟨z,hz⟩ := dif_pos hz
  have avoid (z) (hz : z ∈ Y.erase y) : m z ≠ x := by
    rw [other z hz]
    exact (mem_erase.mp (mem_inter.mp (hit ⟨z,hz⟩)).2).1
  refine ⟨m,⟨?_,?_⟩,atY⟩
  · intro u hu v hv e
    by_cases uy : u = y
    · subst u
      by_contra yv
      exact avoid v (mem_erase.mpr ⟨Ne.symm yv,hv⟩) (e.symm.trans atY)
    have ue := mem_erase.mpr ⟨uy,show u ∈ Y from hu⟩
    by_cases vy : v = y
    · subst v
      exact (avoid u ue (e.trans atY)).elim
    have ve := mem_erase.mpr ⟨vy,show v ∈ Y from hv⟩
    rw [other u ue,other v ve] at e
    exact congrArg Subtype.val (inj e)
  · intro z hz
    by_cases zy : z = y
    · rw [zy,atY]
      exact ⟨hx,adj⟩
    have ze := mem_erase.mpr ⟨zy,hz⟩
    rw [other z ze]
    obtain ⟨a,b⟩ := mem_inter.mp (hit ⟨z,ze⟩)
    exact ⟨(mem_erase.mp b).2,(G.mem_neighborFinset _ _).mp a⟩

/-- The incidence weights of L143 control the entire degree distribution
at one row. The cut need not have positive minimum degree for this step. -/
theorem ranked (ne : X.Nonempty) (bal : Y.card ≤ X.card) :
    ∃ x ∈ X, Ranked G X Y x := by
  have total : (∑ x ∈ X, rowWeight G.Adj X Y x) ≤ ∑ _ ∈ X, (1 : ℚ) := by
    apply (total_weight_le G.Adj X Y).trans
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast bal
  obtain ⟨x,hx,light⟩ := exists_le_of_sum_le ne total
  refine ⟨x,hx,fun i hi => ?_⟩
  let S := (G.neighborFinset x ∩ Y).filter fun y => degIn G X y < i
  have inside : S ⊆ Y.filter (G.Adj x) := by
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp (mem_filter.mp hy).1
    exact mem_filter.mpr ⟨b,(G.mem_neighborFinset _ _).mp a⟩
  have small (y) (hy : y ∈ S) : (1 : ℚ) / i < lowWeight G.Adj X y := by
    have adj := (mem_filter.mp (inside hy)).2
    have pos : 0 < (X.filter fun u => G.Adj u y).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,adj⟩⟩
    have below : (X.filter fun u => G.Adj u y).card < i := by
      have swap : (X.filter fun u => G.Adj u y) = X.filter (G.Adj y) := by
        ext u
        simp only [mem_filter,G.adj_comm]
      rw [swap,← degIn_eq_filter]
      exact (mem_filter.mp hy).2
    exact div_lt_div_of_pos_left zero_lt_one (by exact_mod_cast pos) (by exact_mod_cast below)
  change S.card < i
  by_contra! many
  have sp : S.Nonempty := card_pos.mp (by omega)
  have ip : (0 : ℚ) < i := by exact_mod_cast (show 0 < i by omega)
  apply (lt_irrefl (1 : ℚ))
  calc
    (1 : ℚ) ≤ ∑ _ ∈ S, (1 : ℚ) / i := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ ip,one_mul]
      exact_mod_cast many
    _ < ∑ y ∈ S, lowWeight G.Adj X y := sum_lt_sum_of_nonempty sp small
    _ ≤ rowWeight G.Adj X Y x := sum_le_sum_of_subset_of_nonneg inside
      (fun _ _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ 1 := light

/-- Excluding any previously chosen columns still leaves a column of
degree at least the requested rank if its rank plus the cost fits. -/
theorem richFree {x : Fin n} (h : Ranked G X Y x) (B : Finset (Fin n))
    {i : ℕ} (hi : 1 ≤ i) (room : i + B.card ≤ degIn G Y x) :
    ∃ y ∈ Y, G.Adj x y ∧ y ∉ B ∧ i ≤ degIn G X y := by
  by_contra! no
  let N := G.neighborFinset x ∩ Y
  have sub : N \ B ⊆ N.filter fun y => degIn G X y < i := by
    intro y hy
    obtain ⟨yn,yb⟩ := mem_sdiff.mp hy
    obtain ⟨a,b⟩ := mem_inter.mp yn
    exact mem_filter.mpr ⟨yn,no y b ((G.mem_neighborFinset _ _).mp a) yb⟩
  have few := (card_le_card sub).trans_lt (h i hi)
  have blocked : (N ∩ B).card ≤ B.card := card_le_card inter_subset_right
  have split := card_sdiff_add_card_inter N B
  change i + B.card ≤ N.card at room
  omega

/-- Pay only for the number of columns removed from a row. The payment
can depend on the row, so inaccessible removed columns cost nothing. -/
theorem trim {D : Finset (Fin n)} (ne : X₀.Nonempty) (sub : D ⊆ Y₀)
    (enough : Y₀.card ≤ X₀.card + D.card) (hr : 1 ≤ r)
    (deg : ∀ x ∈ X₀, r + degIn G D x ≤ degIn G Y₀ x) :
    ∃ X ⊆ X₀, ∃ Y ⊆ Y₀ \ D, X.Nonempty ∧ Y.card = X.card ∧
      (∀ x ∈ X, degIn G Y x + degIn G D x = degIn G Y₀ x) ∧
      (∀ x ∈ X, r ≤ degIn G Y x) ∧ Strict G X Y := by
  have bal : (Y₀ \ D).card ≤ X₀.card := by
    have := card_sdiff_add_card_eq_card sub
    omega
  have good (x) (hx : x ∈ X₀) : r ≤ degIn G (Y₀ \ D) x := by
    have cost := deg x hx
    have eq := degIn_sdiff_add G sub x
    omega
  obtain ⟨X,xs,Y,ys,pos,eq,keep,expand⟩ := core ne bal (fun x hx => hr.trans (good x hx))
  have same (x) (hx : x ∈ X) : degIn G Y x = degIn G (Y₀ \ D) x := by
    apply (degIn_mono G ys x).antisymm
    apply card_le_card
    exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, keep x hx h⟩
  refine ⟨X,xs,Y,ys,pos,eq,?_,?_,expand⟩
  · intro x hx
    rw [same x hx]
    exact degIn_sdiff_add G sub x
  · intro x hx
    rw [same x hx]
    exact good x (xs hx)

/-- A matched cut with a ranked row under the uniform surplus allowance
of §3. The final quantifier permits a different matching for each edge. -/
theorem prepare (dis : Disjoint X₀ Y₀) (ne : X₀.Nonempty) (hr : 1 ≤ r)
    (deg : ∀ x ∈ X₀, r + (Y₀.card - X₀.card) ≤ degIn G Y₀ x) :
    ∃ X ⊆ X₀, ∃ Y ⊆ Y₀, Disjoint X Y ∧ X.Nonempty ∧ Y.card = X.card ∧
      (∀ x ∈ X, r ≤ degIn G Y x) ∧ (∃ x ∈ X, Ranked G X Y x) ∧
      (∃ m, Owner G X Y m) ∧
      ∀ y ∈ Y, ∀ x ∈ X, G.Adj y x → ∃ m, Owner G X Y m ∧ m y = x := by
  obtain ⟨D,ds,dc⟩ := exists_subset_card_eq (Nat.sub_le Y₀.card X₀.card)
  have pay (x) (hx : x ∈ X₀) : r + degIn G D x ≤ degIn G Y₀ x := by
    have cost : degIn G D x ≤ D.card := card_le_card inter_subset_right
    have := deg x hx
    omega
  obtain ⟨X,xs,Y,ys,pos,eq,_,large,expand⟩ := trim ne ds (by omega) hr pay
  have yy : Y ⊆ Y₀ := ys.trans sdiff_subset
  refine ⟨X,xs,Y,yy,dis.mono xs yy,pos,eq,large,ranked pos eq.le,?_,
    fun _ hy _ hx edge => prescribed eq expand hy hx edge⟩
  obtain ⟨x,hx⟩ := pos
  obtain ⟨y,hy⟩ := card_pos.mp (hr.trans (large x hx))
  obtain ⟨a,b⟩ := mem_inter.mp hy
  obtain ⟨m,own,_⟩ := prescribed eq expand b hx ((G.mem_neighborFinset _ _).mp a).symm
  exact ⟨m,own⟩

/-- Extend a placed row at x by a fresh column and its fresh owner.
A is the set of occupied rows and B the set of occupied columns.
The exceptional owners in E may stay unoccupied throughout the growth. -/
theorem freshPair (own : Owner G X Y m) (A B E : Finset (Fin n))
    (covered : ∀ y ∈ B, m y ∈ A ∪ E) {x : Fin n}
    (room : A.card + E.card < degIn G Y x) :
    ∃ y ∈ Y, G.Adj x y ∧ y ∉ B ∧ m y ∈ X ∧ m y ∉ A ∪ E ∧ G.Adj y (m y) := by
  let N := G.neighborFinset x ∩ Y
  have sub : N ⊆ Y := inter_subset_right
  have inj : Set.InjOn m (N : Set (Fin n)) := own.1.mono (show ↑N ⊆ (Y : Set (Fin n)) from sub)
  have many : (A ∪ E).card < (N.image m).card := by
    rw [card_image_of_injOn inj]
    exact (card_union_le _ _).trans_lt room
  obtain ⟨u,hu⟩ := sdiff_nonempty.mpr (fun h => many.not_ge (card_le_card h))
  obtain ⟨hit,out⟩ := mem_sdiff.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hit
  obtain ⟨a,b⟩ := mem_inter.mp hy
  obtain ⟨mx,adj⟩ := own.2 y b
  exact ⟨y,b,(G.mem_neighborFinset _ _).mp a,fun h => out (covered y h),mx,out,adj⟩

end LKS.MatchCut

end

section
-- PairGrow


/-!
# Extending a partial embedding by matched pairs
LKS-20, @rafajero with Codex. This formalizes the continuation in §1.2
of Owners.md. The selected subtree K may be a proper part of T, as in
L105. Only degrees inside K matter here.
-/

open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.MatchCut

namespace LKS.PairGrow

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable {r i j l : Fin (k+1)} {K S J U : Finset (Fin (k+1))}
variable {X Y E X₀ Y₀ : Finset (Fin n)} {m : Fin n → Fin n}
variable {p : Fin (k+1) → Fin (k+1)}

/-- The two sides have the prescribed images. Each occupied column has
an occupied owner or an owner on the fixed list E of exceptions. -/
def Placed (S : Finset (Fin (k+1))) (X Y E : Finset (Fin n))
    (m : Fin n → Fin n) (f : PartEmb T G U) : Prop :=
  ∀ i ∈ U, (i ∉ S ∧ f.toFun i ∈ X) ∨
    (i ∈ S ∧ f.toFun i ∈ Y ∧ (m (f.toFun i) ∈ U.image f.toFun ∨ m (f.toFun i) ∈ E))

variable [DecidableRel T.Adj] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- A boundary column of degree two has a unique further neighbor in K.
Parent closure puts this neighbor outside the current domain. -/
theorem other (par : ∀ a b, T.Adj a b → p a = b ∨ p b = a)
    (uk : U ⊆ K) (closed : ∀ a ∈ U, p a ∈ U)
    (iu : i ∈ U) (ju : j ∉ U) (ij : T.Adj i j) (two : degIn T K j = 2) :
    ∃ l ∈ K, l ∉ U ∧ T.Adj j l ∧ T.neighborFinset j ∩ K ⊆ insert l U := by
  let N := T.neighborFinset j ∩ K
  have hit : i ∈ N := mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr ij.symm,uk iu⟩
  have single : (N.erase i).card = 1 := by
    have := card_erase_add_one hit
    change N.card = 2 at two
    omega
  obtain ⟨v,hv⟩ := card_eq_one.mp single
  have ve : v ∈ N.erase i := by rw [hv]; exact mem_singleton_self _
  obtain ⟨ne,vn⟩ := mem_erase.mp ve
  obtain ⟨adj,vk⟩ := mem_inter.mp vn
  have jv := (T.mem_neighborFinset _ _).mp adj
  refine ⟨v,vk,?_,jv,?_⟩
  · intro vu
    have a := (par _ _ ij.symm).resolve_right (fun e => ju (e ▸ closed _ iu))
    have b := (par _ _ jv).resolve_right (fun e => ju (e ▸ closed _ vu))
    exact ne (b.symm.trans a)
  · intro w hw
    by_cases wi : w = i
    · exact mem_insert_of_mem (wi.symm ▸ iu)
    have h : w ∈ N.erase i := mem_erase.mpr ⟨wi,hw⟩
    rw [hv] at h
    exact mem_insert.mpr (.inl (mem_singleton.mp h))

omit [DecidableRel T.Adj] in
/-- Add one column and its owner, preserving all old images and the
same set of exceptional owners. -/
theorem pairStep (par : ∀ a b, T.Adj a b → p a = b ∨ p b = a)
    (closed : ∀ a ∈ U, p a ∈ U) (f : PartEmb T G U)
    (placed : Placed S X Y E m f) (dis : Disjoint X Y) (own : Owner G X Y m)
    (iu : i ∈ U) (ju : j ∉ U) (lu : l ∉ U) (ij : T.Adj i j) (jl : T.Adj j l)
    (js : j ∈ S) (ls : l ∉ S)
    (room : (U \ S).card + E.card < degIn G Y (f.toFun i)) :
    ∃ g : PartEmb T G (insert l (insert j U)),
      (∀ a ∈ insert l (insert j U), p a ∈ insert l (insert j U)) ∧
      Placed S X Y E m g ∧ ∀ a ∈ U, g.toFun a = f.toFun a := by
  let A := U.image f.toFun ∩ X
  let B := U.image f.toFun ∩ Y
  have cap : A.card ≤ (U \ S).card := by
    have sub : A ⊆ (U \ S).image f.toFun := by
      intro z hz
      obtain ⟨hit,zx⟩ := mem_inter.mp hz
      obtain ⟨a,au,rfl⟩ := mem_image.mp hit
      have ns := ((placed a au).resolve_right (fun h => disjoint_left.mp dis zx h.2.1)).1
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨au,ns⟩)
    exact (card_le_card sub).trans card_image_le
  have covered (z) (hz : z ∈ B) : m z ∈ A ∪ E := by
    obtain ⟨hit,zy⟩ := mem_inter.mp hz
    obtain ⟨a,au,rfl⟩ := mem_image.mp hit
    have given := (placed a au).resolve_left (fun h => disjoint_left.mp dis h.2 zy)
    exact mem_union.mpr (given.2.2.imp_left (fun h => mem_inter.mpr ⟨h,(own.2 _ zy).1⟩))
  obtain ⟨y,yy,edge,fresh,mx,freeOwner,adj⟩ :=
    freshPair own A B E covered (x := f.toFun i) (by omega)
  have ynew : y ∉ U.image f.toFun := fun h => fresh (mem_inter.mpr ⟨h,yy⟩)
  obtain ⟨h,hp,hy,hf⟩ := attach par closed f iu ju ij ynew edge.symm
  have mnew : m y ∉ (insert j U).image h.toFun := by
    intro hit
    obtain ⟨a,ha,e⟩ := mem_image.mp hit
    rcases mem_insert.mp ha with rfl | au
    · rw [hy] at e
      exact disjoint_left.mp dis mx (e ▸ yy)
    rw [hf a au] at e
    exact freeOwner (mem_union_left _ (mem_inter.mpr ⟨mem_image.mpr ⟨a,au,e⟩,mx⟩))
  have ln : l ∉ insert j U := fun hh => lu ((mem_insert.mp hh).resolve_left jl.ne.symm)
  obtain ⟨g,gp,gl,gh⟩ := attach par hp h (mem_insert_self _ _) ln jl mnew
    (by rw [hy]; exact adj.symm)
  have agree (a) (ha : a ∈ U) : g.toFun a = f.toFun a :=
    (gh a (mem_insert_of_mem ha)).trans (hf _ ha)
  have incl : U.image f.toFun ⊆ (insert l (insert j U)).image g.toFun := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨a,mem_insert_of_mem (mem_insert_of_mem ha),agree _ ha⟩
  refine ⟨g,gp,?_,agree⟩
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · rw [gl]
    exact .inl ⟨ls,mx⟩
  rcases mem_insert.mp ha with rfl | au
  · rw [gh _ (mem_insert_self _ _),hy]
    exact .inr ⟨js,yy,.inl (mem_image.mpr ⟨_,mem_insert_self _ _,gl⟩)⟩
  rw [agree a au]
  exact (placed a au).imp_right fun h => ⟨h.1,h.2.1,h.2.2.imp_left (fun w => incl w)⟩

/-- Extend any parent-closed placement on J. Each column of J must have
all its K-neighbors already in J. Only the other columns need degree two.
The original placement remains fixed, including the exceptional owners. -/
theorem grow (par : ∀ a b, T.Adj a b → p a = b ∨ p b = a)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (rj : r ∈ J) (jk : J ⊆ K) (jp : ∀ i ∈ J, p i ∈ J)
    (settled : ∀ i ∈ J, i ∈ S → T.neighborFinset i ∩ K ⊆ J)
    (two : ∀ i ∈ K, i ∉ J → i ∈ S → degIn T K i = 2)
    (dis : Disjoint X Y) (own : Owner G X Y m)
    (degree : ∀ x ∈ X, (K \ S).card + E.card ≤ degIn G Y x)
    (f : PartEmb T G J) (placed : Placed S X Y E m f) :
    ∃ g : PartEmb T G K, (∀ i ∈ K, p i ∈ K) ∧ Placed S X Y E m g ∧
      ∀ i ∈ J, g.toFun i = f.toFun i := by
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    J ⊆ U ∧ U ⊆ K ∧ (∀ a ∈ U, p a ∈ U) ∧
      (∀ a ∈ U, a ∈ S → T.neighborFinset a ∩ K ⊆ U) ∧
      Placed S X Y E m g ∧ ∀ a ∈ J, g.toFun a = f.toFun a
  obtain ⟨U,g,⟨ju,uk,up,done,color,agree⟩,maximal⟩ :=
    best P f ⟨Subset.refl _,jk,jp,settled,placed,fun _ _ => rfl⟩
  have full : K ⊆ U := by
    by_contra miss
    obtain ⟨i,iu,j,jk',out,ij⟩ := reach U uk (ju rj) miss
    have ns : i ∉ S := fun h => out (done i iu h
      (mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr ij,jk'⟩))
    have js : j ∈ S := by
      by_contra h
      exact ns ((part _ (uk iu) _ jk' ij).mpr h)
    have ix := ((color i iu).resolve_right fun h => ns h.1).2
    obtain ⟨l,lk,lu,jl,complete⟩ := other par uk up iu out ij
      (two j jk' (fun h => out (ju h)) js)
    have ls := (part _ jk' _ lk jl).mp js
    have fewer : (U \ S).card < (K \ S).card := by
      apply card_lt_card
      exact ⟨sdiff_subset_sdiff uk (Subset.refl _),fun h =>
        lu (mem_sdiff.mp (h (mem_sdiff.mpr ⟨lk,ls⟩))).1⟩
    have room : (U \ S).card + E.card < degIn G Y (g.toFun i) :=
      (Nat.add_lt_add_right fewer _).trans_le (degree _ ix)
    obtain ⟨h,hp,hc,hg⟩ := pairStep par up g color dis own iu out lu ij jl js ls room
    have sub : U ⊆ insert l (insert j U) :=
      (subset_insert _ _).trans (subset_insert _ _)
    have next : P (insert l (insert j U)) h := by
      refine ⟨ju.trans sub,insert_subset lk (insert_subset jk' uk),hp,?_,hc,
        fun a ha => (hg a (ju ha)).trans (agree a ha)⟩
      intro a ha sa
      rcases mem_insert.mp ha with rfl | ha
      · exact (ls sa).elim
      rcases mem_insert.mp ha with rfl | au
      · exact complete.trans (insert_subset (mem_insert_self _ _) sub)
      exact (done _ au sa).trans sub
    have big : U.card < (insert l (insert j U)).card :=
      card_lt_card ⟨sub,fun h => lu (h (mem_insert_self _ _))⟩
    exact big.not_ge (maximal _ h next)
  have eq := Subset.antisymm uk full
  subst U
  exact ⟨g,up,color,agree⟩

/-- With all columns of degree two, the initial placement may be any
single row in the matched cut. No lower bound on column degrees in the
host is needed. The output is ready for the completion lemma L95. -/
theorem pairs (ht : T.IsTree) (rk : r ∈ K) (rs : r ∉ S)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (two : ∀ i ∈ K, i ∈ S → degIn T K i = 2)
    (dis : Disjoint X₀ Y₀) (ne : X₀.Nonempty)
    (degree : ∀ x ∈ X₀, (K \ S).card + (Y₀.card - X₀.card) ≤ degIn G Y₀ x) :
    ∃ p : Fin (k+1) → Fin (k+1), ∃ f : PartEmb T G K,
      (∀ i j, T.Adj i j → p i = j ∨ p j = i) ∧ (∀ i ∈ K, p i ∈ K) ∧
      ∀ i ∈ K, (i ∉ S ∧ f.toFun i ∈ X₀) ∨ (i ∈ S ∧ f.toFun i ∈ Y₀) := by
  have pos : 1 ≤ (K \ S).card := card_pos.mpr ⟨r,mem_sdiff.mpr ⟨rk,rs⟩⟩
  obtain ⟨X,xs,Y,ys,xy,⟨x,hx⟩,_,large,_,⟨m,own⟩,_⟩ := prepare dis ne pos degree
  obtain ⟨p,pr,par⟩ := parents ht r
  let f : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := by
      intro a ha b hb _
      exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
    mapAdj := by
      intro a ha b hb ab
      exact (ab.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim }
  have closed (i) (hi : i ∈ ({r} : Finset _)) : p i ∈ ({r} : Finset _) := by
    rw [mem_singleton.mp hi,pr]
    exact mem_singleton_self _
  have init : Placed S X Y ∅ m f := by
    intro a ha
    rw [mem_singleton.mp ha]
    exact .inl ⟨rs,hx⟩
  obtain ⟨g,gp,placed,_⟩ := grow par reach part (mem_singleton_self r)
    (singleton_subset_iff.mpr rk) closed
    (fun _ h hs => (rs (mem_singleton.mp h ▸ hs)).elim)
    (fun i hi _ => two i hi) xy own (fun _ h => by simpa using large _ h) f init
  refine ⟨p,g,par,gp,fun i hi => ?_⟩
  rcases placed i hi with ⟨ns,ix⟩|⟨is,iy,_⟩
  · exact .inl ⟨ns,xs ix⟩
  exact .inr ⟨is,ys iy⟩

end LKS.PairGrow

end
section
-- Branches


/-!
# A common neighbor of the branching columns
LKS-21, @rafajero with Codex. This completes the first case of
Owners.md, Theorem 1, using the ranked row and pair extension of LKS-20.

We select the column images in reverse order. At each recursive call
one row of the pattern and one column of the host are reserved. On the
way back, each selected column has enough row neighbors to receive all
its remaining children and include its owner in the image.
-/

open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame
open SimpleGraph Finset LKS_H2 LKS.MatchCut LKS.PairGrow
namespace LKS.Branches
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {r : Fin (k+1)} {K S : Finset (Fin (k+1))}
variable {X Y : Finset (Fin n)} {m : Fin n → Fin n}

variable {p : Fin (k+1) → Fin (k+1)} {i : Fin (k+1)}
variable {J N R Q : Finset (Fin (k+1))} {B : Finset (Fin n)} {x z : Fin n}

omit [DecidableRel T.Adj] in
/-- Complete the neighborhood N of a placed position i, covering a
specified image z. The positions using X are counted in R. We need at
least one unplaced position in N to be able to guarantee coverage. -/
theorem fan (par : ∀ a b, T.Adj a b → p a = b ∨ p b = a)
    (ij : i ∈ J) (closed : ∀ a ∈ J, p a ∈ J)
    (neighbors : ∀ v ∈ N, T.Adj i v) (missing : ¬ N ⊆ J) (sub : N ⊆ R)
    (f : PartEmb T G J) (count : ∀ a ∈ J, f.toFun a ∈ X → a ∈ R)
    (room : R.card ≤ degIn G X (f.toFun i)) (zx : z ∈ X) (adj : G.Adj z (f.toFun i)) :
    ∃ U, ∃ g : PartEmb T G U, J ⊆ U ∧ N ⊆ U ∧ (∀ a ∈ U, p a ∈ U) ∧
      (∀ a ∈ U, a ∉ J → a ∈ N ∧ g.toFun a ∈ X) ∧
      (∀ a ∈ J, g.toFun a = f.toFun a) ∧ z ∈ U.image g.toFun := by
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    J ⊆ U ∧ (∀ a ∈ U, p a ∈ U) ∧ (∀ a ∈ U, a ∉ J → a ∈ N ∧ g.toFun a ∈ X) ∧
      (∀ a ∈ J, g.toFun a = f.toFun a) ∧ (z ∈ U.image g.toFun ∨ U = J)
  obtain ⟨U,g,⟨ju,up,extra,fixed,first⟩,maximal⟩ :=
    best P f ⟨Subset.refl _,closed,fun _ h out => (out h).elim,fun _ _ => rfl,.inr rfl⟩
  have full : N ⊆ U := by
    intro v vn
    by_contra vu
    have fewer : (U ∩ R).card < R.card :=
      card_lt_card ⟨inter_subset_right,fun h => vu (mem_inter.mp (h (sub vn))).1⟩
    have used (a) (au : a ∈ U) (ax : g.toFun a ∈ X) : a ∈ R := by
      by_cases aj : a ∈ J
      · rw [fixed _ aj] at ax
        exact count _ aj ax
      exact sub (extra a au aj).1
    have good : ∃ w ∈ X, w ∉ U.image g.toFun ∧ G.Adj w (g.toFun i) ∧
        (z ∈ U.image g.toFun ∨ z = w) := by
      by_cases hit : z ∈ U.image g.toFun
      · have enough : (U ∩ R).card < degIn G X (g.toFun i) := by
          rw [fixed i ij]
          exact fewer.trans_le room
        obtain ⟨w,wx,out,edge⟩ := free g used enough
        exact ⟨w,wx,out,edge,.inl hit⟩
      exact ⟨z,zx,hit,by rw [fixed i ij]; exact adj,.inr rfl⟩
    obtain ⟨w,wx,out,edge,paid⟩ := good
    obtain ⟨h,hp,hw,hg⟩ := attach par up g (ju ij) vu (neighbors _ vn) out edge
    have next : P (insert v U) h := by
      refine ⟨ju.trans (subset_insert _ _),hp,?_,
        fun a ha => (hg a (ju ha)).trans (fixed a ha),.inl ?_⟩
      · intro a ha aj
        rcases mem_insert.mp ha with eq | au
        · rw [eq,hw]
          exact ⟨vn,wx⟩
        rw [hg a au]
        exact extra a au aj
      rcases paid with hit | eq
      · obtain ⟨a,au,az⟩ := mem_image.mp hit
        exact mem_image.mpr ⟨a,mem_insert_of_mem au,(hg a au).trans az⟩
      exact mem_image.mpr ⟨v,mem_insert_self _ _,hw.trans eq.symm⟩
    have := maximal _ h next
    rw [card_insert_of_notMem vu] at this
    omega
  exact ⟨U,g,ju,full,up,extra,fixed,first.resolve_right (fun eq => missing (eq ▸ full))⟩

/-- Plant the common neighbor r and every column in Q with all its
neighbors in K. The host columns in B must be left unused. R can be any
set of positions containing r and the required neighbors of Q, disjoint
from Q. The images of all assigned owners are occupied. -/
theorem plant (par : ∀ a b, T.Adj a b → p a = b ∨ p b = a) (pr : p r = r)
    (dis : Disjoint X Y) (own : Owner G X Y m) (hx : x ∈ X) (rank : Ranked G X Y x)
    (root : r ∈ R) (sep : Disjoint R Q) (star : ∀ i ∈ Q, T.Adj r i)
    (two : ∀ i ∈ Q, 2 ≤ degIn T K i)
    (nbr : ∀ i ∈ Q, T.neighborFinset i ∩ K ⊆ R)
    (space : R.card + B.card ≤ degIn G Y x) :
    ∃ J, ∃ f : PartEmb T G J, r ∈ J ∧ f.toFun r = x ∧ Q ⊆ J ∧
      (∀ a ∈ J, p a ∈ J) ∧ (∀ i ∈ Q, T.neighborFinset i ∩ K ⊆ J) ∧
      ∀ a ∈ J, (a ∈ R ∧ f.toFun a ∈ X) ∨
        (a ∈ Q ∧ f.toFun a ∈ Y \ B ∧ m (f.toFun a) ∈ J.image f.toFun) := by
  induction Q using Finset.induction_on generalizing R B with
  | empty =>
    let f : PartEmb T G {r} := {
      toFun := fun _ => x
      injOn := by
        intro a ha b hb _
        exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
      mapAdj := by
        intro a ha b hb ab
        exact (ab.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim }
    refine ⟨{r},f,mem_singleton_self _,rfl,empty_subset _,?_,?_,?_⟩
    · intro a ha
      rw [mem_singleton.mp ha,pr]
      exact mem_singleton_self _
    · intro i hi
      exact (notMem_empty i hi).elim
    intro a ha
    rw [mem_singleton.mp ha]
    exact .inl ⟨root,hx⟩
  | @insert b Q bq ih =>
    have bi : b ∈ insert b Q := mem_insert_self _ _
    let D := T.neighborFinset b ∩ K
    have pos : 0 < (D.erase r).card := by
      have deg : 2 ≤ D.card := two b bi
      have := pred_card_le_card_erase (s := D) (a := r)
      omega
    obtain ⟨v,hv⟩ := card_pos.mp pos
    obtain ⟨vr,vd⟩ := mem_erase.mp hv
    have vin := nbr b bi vd
    have parent (i) (hi : i ∈ insert b Q) (e : T.Adj i v) : p v = i := by
      have ri := star i hi
      have pi := (par _ _ ri).resolve_left (fun h => ri.ne (pr.symm.trans h))
      exact (par _ _ e).resolve_left (fun h => vr (h.symm.trans pi))
    have pv := parent b bi ((T.mem_neighborFinset _ _).mp (mem_inter.mp vd).1)
    have keep (i) (hi : i ∈ Q) : T.neighborFinset i ∩ K ⊆ R.erase v := by
      intro a ha
      have hi' : i ∈ insert b Q := mem_insert_of_mem hi
      refine mem_erase.mpr ⟨?_,nbr i hi' ha⟩
      intro eq
      subst a
      have pi := parent i hi' ((T.mem_neighborFinset _ _).mp (mem_inter.mp ha).1)
      exact bq (pi.symm.trans pv ▸ hi)
    obtain ⟨y,yy,xy,yb,rich⟩ := richFree rank B (card_pos.mpr ⟨r,root⟩) space
    have remain : (R.erase v).card + (insert y B).card ≤ degIn G Y x := by
      rw [card_insert_of_notMem yb]
      have := card_erase_add_one vin
      omega
    obtain ⟨J,f,rj,fx,qj,jp,done,place⟩ := ih (mem_erase.mpr ⟨vr.symm,root⟩)
      (sep.mono (erase_subset _ _) (subset_insert _ _)) (fun i hi => star i (mem_insert_of_mem hi))
      (fun i hi => two i (mem_insert_of_mem hi)) keep remain
    have bj : b ∉ J := by
      intro h
      rcases place b h with h | h
      · exact disjoint_left.mp sep (mem_erase.mp h.1).2 bi
      exact bq h.1
    have vj : v ∉ J := by
      intro h
      rcases place v h with h | h
      · exact notMem_erase _ _ h.1
      exact disjoint_left.mp sep vin (mem_insert_of_mem h.1)
    have fresh : y ∉ J.image f.toFun := by
      intro h
      obtain ⟨a,aj,eq⟩ := mem_image.mp h
      rcases place a aj with row | col
      · exact disjoint_left.mp dis (eq ▸ row.2) yy
      exact (mem_sdiff.mp col.2.1).2 (mem_insert.mpr (.inl eq))
    obtain ⟨h,hp,hy,hf⟩ := attach par jp f rj bj (star b bi) fresh
      (by rw [fx]; exact xy.symm)
    have count (a) (ha : a ∈ insert b J) (ax : h.toFun a ∈ X) : a ∈ R := by
      rcases mem_insert.mp ha with eq | aj
      · rw [eq,hy] at ax
        exact (disjoint_left.mp dis ax yy).elim
      rw [hf a aj] at ax
      have row := (place a aj).resolve_right
        (fun c => disjoint_left.mp dis ax (mem_sdiff.mp c.2.1).1)
      exact (mem_erase.mp row.1).2
    have missing : ¬ D ⊆ insert b J := by
      intro all
      have vb : v ≠ b := fun eq => disjoint_left.mp sep vin (eq.symm ▸ bi)
      exact vj ((mem_insert.mp (all vd)).resolve_left vb)
    obtain ⟨mx,ym⟩ := own.2 y yy
    obtain ⟨U,g,sub,full,up,extra,gh,paid⟩ := fan par (mem_insert_self b J) hp
      (fun a ha => (T.mem_neighborFinset _ _).mp (mem_inter.mp ha).1)
      missing (nbr b bi) h count (by rw [hy]; exact rich) mx (by rw [hy]; exact ym.symm)
    have ju : J ⊆ U := (subset_insert _ _).trans sub
    have old (a) (aj : a ∈ J) : g.toFun a = f.toFun a :=
      (gh a (mem_insert_of_mem aj)).trans (hf a aj)
    have incl : J.image f.toFun ⊆ U.image g.toFun := by
      intro w hw
      obtain ⟨a,aj,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨a,ju aj,old a aj⟩
    refine ⟨U,g,ju rj,(old r rj).trans fx,insert_subset (sub (mem_insert_self _ _))
      (qj.trans ju),up,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with eq | iq
      · rw [eq]
        exact full
      exact (done i iq).trans ju
    intro a au
    by_cases ha : a ∈ insert b J
    · rcases mem_insert.mp ha with eq | aj
      · rw [eq,gh b (mem_insert_self _ _),hy]
        exact .inr ⟨bi,mem_sdiff.mpr ⟨yy,yb⟩,paid⟩
      rw [old a aj]
      rcases place a aj with row | col
      · exact .inl ⟨(mem_erase.mp row.1).2,row.2⟩
      obtain ⟨ay,ab⟩ := mem_sdiff.mp col.2.1
      exact .inr ⟨mem_insert_of_mem col.1,mem_sdiff.mpr ⟨ay,fun h' => ab (mem_insert_of_mem h')⟩,
        incl col.2.2⟩
    obtain ⟨ad,ax⟩ := extra a au ha
    exact .inl ⟨nbr b bi ad,ax⟩

/-- Owners.md, Theorem 1(1), on a cut already equipped with an assignment
and a ranked row. Branching means degree at least three within K. Each
used column has its owner occupied in the resulting placement. -/
theorem embed (ht : T.IsTree) (rk : r ∈ K) (rs : r ∉ S)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (two : ∀ i ∈ K, i ∈ S → 2 ≤ degIn T K i)
    (common : ∀ i ∈ K, i ∈ S → 3 ≤ degIn T K i → T.Adj r i)
    (dis : Disjoint X Y) (own : Owner G X Y m)
    (degree : ∀ x ∈ X, (K \ S).card ≤ degIn G Y x)
    (start : ∃ x ∈ X, Ranked G X Y x) :
    ∃ p : Fin (k+1) → Fin (k+1), ∃ f : PartEmb T G K,
      (∀ i j, T.Adj i j → p i = j ∨ p j = i) ∧
      (∀ i ∈ K, p i ∈ K) ∧ Placed S X Y ∅ m f := by
  obtain ⟨p,pr,par⟩ := parents ht r
  obtain ⟨x,hx,rank⟩ := start
  let Q := (K ∩ S).filter fun i => 3 ≤ degIn T K i
  have qk : Q ⊆ K := (filter_subset _ _).trans inter_subset_left
  have qs : Q ⊆ S := (filter_subset _ _).trans inter_subset_right
  have radial (i) (hi : i ∈ Q) : T.Adj r i :=
    common i (qk hi) (qs hi) (mem_filter.mp hi).2
  have rows (i) (hi : i ∈ Q) : T.neighborFinset i ∩ K ⊆ K \ S := by
    intro a ha
    obtain ⟨na,ak⟩ := mem_inter.mp ha
    have adj := (T.mem_neighborFinset _ _).mp na
    exact mem_sdiff.mpr ⟨ak,(part i (qk hi) a ak adj).mp (qs hi)⟩
  have sep : Disjoint (K \ S) Q := sdiff_disjoint.mono_right qs
  obtain ⟨J,f,rj,_,qj,jp,complete,color⟩ := plant par pr dis own hx rank
    (mem_sdiff.mpr ⟨rk,rs⟩) sep radial (fun i hi => two i (qk hi) (qs hi)) rows
    (B := ∅) (by simpa using degree x hx)
  have jk : J ⊆ K := by
    intro a ha
    rcases color a ha with row | col
    · exact (mem_sdiff.mp row.1).1
    exact qk col.1
  have settled (a) (ha : a ∈ J) (sa : a ∈ S) : T.neighborFinset a ∩ K ⊆ J :=
    complete a ((color a ha).resolve_left (fun row => (mem_sdiff.mp row.1).2 sa)).1
  have rest (a) (ak : a ∈ K) (aj : a ∉ J) (sa : a ∈ S) : degIn T K a = 2 := by
    have low : ¬ 3 ≤ degIn T K a :=
      fun h => aj (qj (mem_filter.mpr ⟨mem_inter.mpr ⟨ak,sa⟩,h⟩))
    have := two a ak sa
    omega
  have placed : Placed S X Y ∅ m f := by
    intro a ha
    rcases color a ha with row | col
    · exact .inl ⟨(mem_sdiff.mp row.1).2,row.2⟩
    exact .inr ⟨qs col.1,(mem_sdiff.mp col.2.1).1,.inl col.2.2⟩
  obtain ⟨g,closed,done,_⟩ := grow par reach part rj jk jp settled rest dis own
    (fun a ha => by simpa using degree a ha) f placed
  exact ⟨p,g,par,closed,done⟩

/-- The common-neighbor criterion directly on the original cut. As in
PairGrow.pairs, a surplus of columns is allowed with the indicated cost.
When the rows outnumber the columns or tie, the cost is zero. -/
theorem cut (ht : T.IsTree) (rk : r ∈ K) (rs : r ∉ S)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (two : ∀ i ∈ K, i ∈ S → 2 ≤ degIn T K i)
    (common : ∀ i ∈ K, i ∈ S → 3 ≤ degIn T K i → T.Adj r i)
    {X₀ Y₀ : Finset (Fin n)} (dis : Disjoint X₀ Y₀) (ne : X₀.Nonempty)
    (degree : ∀ x ∈ X₀, (K \ S).card + (Y₀.card - X₀.card) ≤ degIn G Y₀ x) :
    ∃ p : Fin (k+1) → Fin (k+1), ∃ f : PartEmb T G K,
      (∀ i j, T.Adj i j → p i = j ∨ p j = i) ∧ (∀ i ∈ K, p i ∈ K) ∧
      ∀ i ∈ K, (i ∉ S ∧ f.toFun i ∈ X₀) ∨ (i ∈ S ∧ f.toFun i ∈ Y₀) := by
  have pos : 1 ≤ (K \ S).card := card_pos.mpr ⟨r,mem_sdiff.mpr ⟨rk,rs⟩⟩
  obtain ⟨X,xs,Y,ys,xy,_,_,large,start,⟨m,own⟩,_⟩ := prepare dis ne pos degree
  obtain ⟨p,f,par,closed,place⟩ := embed ht rk rs reach part two common xy own large start
  refine ⟨p,f,par,closed,fun i hi => ?_⟩
  rcases place i hi with ⟨ns,ix⟩|⟨is,iy,_⟩
  · exact .inl ⟨ns,xs ix⟩
  exact .inr ⟨is,ys iy⟩

end LKS.Branches

end

/-!
# Completing a planted subtree inside a set of high vertices

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Uses the LKS
partial embeddings of @PhantasticUniverse, the parent map of LKS-01,
Frame and Blend (LKS-05) and the cut construction of LKS-20 and LKS-21.
A copy need not be induced. The exposed boundary must return to R, but
the planted positions without further neighbors need not be high.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS

namespace E580.Return
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K S A C W : Finset (Fin (k+1))} {R X Y : Finset (Fin n)}
variable {r : Fin (k+1)} {s : ℕ}

/-- W contains the planted occupants of R and every unplanted nonleaf.
A single place is recovered because there are no loops. -/
theorem finish (ht : T.IsTree) (ne : K.Nonempty) (f : PartEmb T G K)
    {p : Fin (k+1) → Fin (k+1)}
    (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    (closed : ∀ i ∈ K, p i ∈ K)
    (used : ∀ i ∈ K, f.toFun i ∈ R → i ∈ W)
    (front : ∀ i ∈ K, ∀ j, j ∉ K → T.Adj i j → f.toFun i ∈ R)
    (rest : ∀ j, j ∉ K → 2 ≤ T.degree j → j ∈ W)
    (high : ∀ x ∈ R, k ≤ G.degree x)
    (room : (∀ x ∈ R, W.card ≤ degIn G R x + 1) ∨
      (∀ j, j ∉ K → 2 ≤ T.degree j → False)) : Nonempty (T.Copy G) := by
  by_contra fail
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    K ⊆ U ∧ (∀ i ∈ U, p i ∈ U) ∧
    (∀ i ∈ U, g.toFun i ∈ R → i ∈ W) ∧
    (∀ i ∈ U, ∀ j, j ∉ U → T.Adj i j → g.toFun i ∈ R)
  obtain ⟨U,g,⟨ku,up,occ,exp⟩,best⟩ := Frame.best P f ⟨Subset.refl _,closed,used,front⟩
  obtain ⟨i,iu,j,ju,ij,dj⟩ := Blend.barrier ht fail (ne.mono ku) g
    (fun a ha b hb ab => high _ (exp a ha b hb ab))
  have ir := exp i iu j ju ij
  have jk : j ∉ K := fun h => ju (ku h)
  have jw := rest j jk dj
  have small : (U ∩ W).card < W.card :=
    card_lt_card ⟨inter_subset_right,fun h => ju (mem_inter.mp (h jw)).1⟩
  have lim := room.resolve_right (fun h => h j jk dj) _ ir
  obtain ⟨z,zr,free,adj⟩ := Frame.internal g occ iu ir (by omega)
  obtain ⟨h,hp,hj,fixed⟩ := Frame.attach par up g iu ju ij free adj
  have better : P (insert j U) h := by
    refine ⟨ku.trans (subset_insert _ _),hp,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|aU
      · exact fun _ => jw
      rw [fixed a aU]
      exact occ _ aU
    · intro a ha b hb ab
      rcases mem_insert.mp ha with rfl|aU
      · rw [hj]; exact zr
      rw [fixed a aU]
      exact exp a aU b (fun h => hb (mem_insert_of_mem h)) ab
  have := best _ h better
  rw [card_insert_of_notMem ju] at this
  omega

/-- Plant a connected set of whole stars by the common-neighbor
criterion. Every column image is outside R. -/
theorem planted (ht : T.IsTree) (rk : r ∈ K) (rs : r ∉ S)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (two : ∀ i ∈ K, i ∈ S → 2 ≤ degIn T K i)
    (common : ∀ i ∈ K, i ∈ S → 3 ≤ degIn T K i → T.Adj r i)
    (full : ∀ i ∈ K, i ∈ S → T.neighborFinset i ⊆ K)
    (rows : X ⊆ R) (dis : Disjoint R Y) (ne : X.Nonempty)
    (degree : ∀ x ∈ X, (K \ S).card + (Y.card - X.card) ≤ degIn G Y x)
    (rest : ∀ j, j ∉ K → 2 ≤ T.degree j → j ∈ W)
    (cover : K \ S ⊆ W)
    (high : ∀ x ∈ R, k ≤ G.degree x)
    (room : (∀ x ∈ R, W.card ≤ degIn G R x + 1) ∨
      (∀ j, j ∉ K → 2 ≤ T.degree j → False)) : Nonempty (T.Copy G) := by
  obtain ⟨p,f,par,closed,placed⟩ :=
    Branches.cut ht rk rs reach part two common (dis.mono_left rows) ne degree
  have front (i) (hi : i ∈ K) (j) (hj : j ∉ K) (ij : T.Adj i j) : f.toFun i ∈ R :=
    rows ((placed i hi).resolve_right fun h =>
      hj (full i hi h.1 ((T.mem_neighborFinset _ _).mpr ij))).2
  refine finish ht ⟨r,rk⟩ f par closed ?_ front rest high room
  intro i hi ir
  exact cover (mem_sdiff.mpr ⟨hi,((placed i hi).resolve_right
    fun h => disjoint_left.mp dis ir h.2).1⟩)

/-- Every proper rooted subset has an edge to the rest of K. -/
def Rooted (T : SimpleGraph (Fin (k+1))) (r : Fin (k+1)) (K : Finset (Fin (k+1))) :=
  ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j


/-- Every size of connected star prefix is attainable. No ordering of
the branching columns is required. -/
theorem select (ht : T.IsTree) (ra : r ∈ A)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cols : ∀ i, i ∈ C ↔ i ∉ A ∧ 2 ≤ T.degree i)
    (size : s ≤ C.card) :
    ∃ K : Finset (Fin (k+1)), r ∈ K ∧ Rooted T r K ∧ K \ A ⊆ C ∧
      (K \ A).card = s ∧ ∀ i ∈ K, i ∉ A → T.neighborFinset i ⊆ K := by
  induction s with
  | zero =>
    refine ⟨{r},mem_singleton_self _,?_,?_,?_,?_⟩
    · exact fun _ _ h m => (m (singleton_subset_iff.mpr h)).elim
    · intro i hi
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      exact (v ((mem_singleton.mp u).symm ▸ ra)).elim
    · rw [sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr ra),card_empty]
    · exact fun _ h b => (b ((mem_singleton.mp h).symm ▸ ra)).elim
  | succ s ih =>
    obtain ⟨K,rk,reach,sub,num,full⟩ := ih (by omega)
    have edge : ∃ i ∈ K, ∃ j ∈ C, j ∉ K ∧ T.Adj i j := by
      by_contra! bad
      have low (i) (hi : i ∈ K) (j) (hj : j ∉ K) (ij : T.Adj i j) : T.degree j ≤ 1 := by
        have ia : i ∈ A := by
          by_contra h
          exact hj (full i hi h ((T.mem_neighborFinset _ _).mpr ij))
        by_contra! d
        exact bad i hi j ((cols _).mpr ⟨(part _ _ ij).mp ia,d⟩) hj ij
      have all : C ⊆ K \ A := by
        intro j jc
        refine mem_sdiff.mpr ⟨?_,((cols _).mp jc).1⟩
        by_contra h
        obtain ⟨i,hi,ji⟩ := GrowCut.stop ht ⟨r,rk⟩ low j h
        exact (low i hi j h ji.symm).not_gt ((cols _).mp jc).2
      have := card_le_card all
      omega
    obtain ⟨i,ik,j,jc,jk,ij⟩ := edge
    have ja := ((cols j).mp jc).1
    let L := insert j (K ∪ T.neighborFinset j)
    have kl : K ⊆ L := fun _ h => mem_insert_of_mem (mem_union_left _ h)
    have jl : j ∈ L := mem_insert_self _ _
    have nl : T.neighborFinset j ⊆ L := fun _ h => mem_insert_of_mem (mem_union_right _ h)
    have eq : L \ A = insert j (K \ A) := by
      ext v
      have va (h : v ∈ T.neighborFinset j) : v ∈ A :=
        (part _ _ ((T.mem_neighborFinset _ _).mp h).symm).mpr ja
      simp only [L,mem_sdiff,mem_insert,mem_union]
      grind
    refine ⟨L,kl rk,?_,eq ▸ insert_subset jc sub,?_,?_⟩
    · intro U _ ru missing
      by_cases ku : K ⊆ U
      · by_cases ju : j ∈ U
        · have m : ¬ T.neighborFinset j ⊆ U :=
            fun h => missing (insert_subset ju (union_subset ku h))
          obtain ⟨v,hv,vu⟩ := not_subset.mp m
          exact ⟨j,ju,v,nl hv,vu,(T.mem_neighborFinset _ _).mp hv⟩
        exact ⟨i,ku ik,j,jl,ju,ij⟩
      obtain ⟨a,ha,b,hb,bm,ab⟩ := reach (U ∩ K) inter_subset_right
        (mem_inter.mpr ⟨ru,rk⟩) (fun h => ku (h.trans inter_subset_left))
      exact ⟨a,(mem_inter.mp ha).1,b,kl hb,fun h => bm (mem_inter.mpr ⟨h,hb⟩),ab⟩
    · rw [eq,card_insert_of_notMem (fun h => jk (mem_sdiff.mp h).1),num]
    · intro a ha na
      have h := mem_sdiff.mpr ⟨ha,na⟩
      rw [eq] at h
      rcases mem_insert.mp h with rfl|h
      · exact nl
      exact (full a (mem_sdiff.mp h).1 na).trans kl

omit [DecidableRel T.Adj] in
theorem closedParents {p : Fin (k+1) → Fin (k+1)}
    (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    (pr : p r = r) (rk : r ∈ K) (reach : Rooted T r K) : ∀ i ∈ K, p i ∈ K := by
  let F := K.powerset.filter fun U => r ∈ U ∧ ∀ i ∈ U, p i ∈ U
  have seed : {r} ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr rk),mem_singleton_self _,?_⟩
    intro i hi
    rw [mem_singleton.mp hi,pr]
    exact mem_singleton_self _
  obtain ⟨U,hU,mx⟩ := exists_max_image F card ⟨_,seed⟩
  obtain ⟨pow,ru,up⟩ := mem_filter.mp hU
  have uk := mem_powerset.mp pow
  have ku : K ⊆ U := by
    by_contra h
    obtain ⟨i,hi,j,hj,ju,ij⟩ := reach U uk ru h
    have pj := (par _ _ ij).resolve_left (fun e => ju (e ▸ up _ hi))
    have step : insert j U ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj uk),mem_insert_of_mem ru,?_⟩
      intro a ha
      rcases mem_insert.mp ha with rfl|au
      · rw [pj]; exact mem_insert_of_mem hi
      exact mem_insert_of_mem (up a au)
    have := mx _ step
    rw [card_insert_of_notMem ju] at this
    omega
  exact fun _ hi => uk (up _ (ku hi))

/-- A branching column need not be planted first. If all of them see
one row r, the missing columns themselves certify how many rows fit. -/
theorem variableCut (ht : T.IsTree) (ra : r ∈ A)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cols : ∀ i, i ∈ C ↔ i ∉ A ∧ 2 ≤ T.degree i)
    (common : ∀ i ∈ C, 3 ≤ T.degree i → T.Adj r i)
    (size : s ≤ C.card) (high : ∀ x ∈ R, k ≤ G.degree x)
    (room : s < C.card → ∀ x ∈ R, A.card + C.card ≤ degIn G R x + 1 + s)
    (rows : X ⊆ R) (dis : Disjoint R Y) (ne : X.Nonempty)
    (degree : ∀ x ∈ X, A.card + s + (Y.card - X.card) ≤ degIn G Y x + C.card) :
    Nonempty (T.Copy G) := by
  obtain ⟨K,rk,reach,sub,num,full⟩ := select ht ra part cols size
  have kc : K ∩ C = K \ A := by
    refine Subset.antisymm ?_ (subset_inter sdiff_subset sub)
    exact fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,((cols _).mp (mem_inter.mp h).2).1⟩
  have side (i) (hi : i ∈ C) : T.neighborFinset i ⊆ A := by
    intro j hj
    exact (part _ _ ((T.mem_neighborFinset _ _).mp hj).symm).mpr ((cols _).mp hi).1
  obtain ⟨p,pr,par⟩ := parents ht r
  have count := Frame.children par (closedParents par pr rk reach) side
    (fun i hi => ((cols i).mp hi).2)
  rw [kc,num] at count
  have localdeg (i) (hi : i ∈ K) (ia : i ∈ Aᶜ) : degIn T K i = T.degree i := by
    unfold degIn
    rw [inter_eq_left.mpr (full i hi (mem_compl.mp ia)),card_neighborFinset_eq_degree]
  let W := A ∪ (C \ K)
  have disj : Disjoint A C := disjoint_left.mpr fun _ h hc => ((cols _).mp hc).1 h
  have total : W.card + s = A.card + C.card := by
    have h := card_sdiff_add_card_inter C K
    rw [inter_comm,kc,num] at h
    unfold W
    rw [card_union_of_disjoint (disj.mono_right sdiff_subset)]
    omega
  have rest (j) (jk : j ∉ K) (dj : 2 ≤ T.degree j) : j ∈ W := by
    by_cases ja : j ∈ A
    · exact mem_union_left _ ja
    exact mem_union_right _ (mem_sdiff.mpr ⟨(cols _).mpr ⟨ja,dj⟩,jk⟩)
  refine planted (S := Aᶜ) ht rk (fun h => mem_compl.mp h ra) reach ?_ ?_ ?_ ?_
    rows dis ne ?_ rest ?_ high ?_
  · intro i _ j _ ij
    simp only [mem_compl,not_not]
    exact (part _ _ ij.symm).symm
  · intro i hi ia
    rw [localdeg i hi ia]
    exact ((cols i).mp (sub (mem_sdiff.mpr ⟨hi,mem_compl.mp ia⟩))).2
  · intro i hi ia
    rw [localdeg i hi ia]
    exact common i (sub (mem_sdiff.mpr ⟨hi,mem_compl.mp ia⟩))
  · exact fun i hi ia => full i hi (mem_compl.mp ia)
  · intro x hx
    have eq : K \ Aᶜ = K ∩ A := by ext; simp
    rw [eq]
    have := degree x hx
    omega
  · intro i hi
    exact mem_union_left _ (of_not_not fun h => (mem_sdiff.mp hi).2 (mem_compl.mpr h))
  · by_cases more : s < C.card
    · left
      intro x hx
      have := room more x hx
      omega
    right
    have ck : C ⊆ K := (eq_of_subset_of_card_le sub (by omega)).symm ▸ sdiff_subset
    have low (i) (hi : i ∈ K) (j) (hj : j ∉ K) (ij : T.Adj i j) : T.degree j ≤ 1 := by
      have ia : i ∈ A := by
        by_contra h
        exact hj (full i hi h ((T.mem_neighborFinset _ _).mpr ij))
      by_contra! d
      exact hj (ck ((cols j).mpr ⟨(part _ _ ij).mp ia,d⟩))
    intro j hj dj
    obtain ⟨i,hi,ji⟩ := GrowCut.stop ht ⟨r,rk⟩ low j hj
    exact (low i hi j hj ji.symm).not_gt dj

/-- At most a single column can branch if there are at most two more
rows than internal columns. -/
theorem commonRoot (ht : T.IsTree) (an : A.Nonempty)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cols : ∀ i, i ∈ C ↔ i ∉ A ∧ 2 ≤ T.degree i)
    (shape : A.card ≤ C.card + 2) :
    ∃ r ∈ A, ∀ i ∈ C, 3 ≤ T.degree i → T.Adj r i := by
  let B := Aᶜ
  let D := B.filter fun i => 3 ≤ T.degree i
  by_cases yes : D.Nonempty
  · obtain ⟨i,hi⟩ := yes
    obtain ⟨bi,di⟩ := mem_filter.mp hi
    have bi' : T.IsBipartiteWith ↑B ↑A := by
      constructor
      · exact Set.disjoint_left.mpr (fun _ h1 h2 => mem_compl.mp h1 h2)
      intro x y e
      by_cases hx : x ∈ A
      · exact .inr ⟨hx,mem_compl.mpr ((part x y e).mp hx)⟩
      exact .inl ⟨mem_compl.mpr hx,(part y x e.symm).mpr hx⟩
    have bound := T.degree_lt_card_verts i
    have : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have order : Fintype.card (Fin (k+1)) = A.card + B.card := (card_add_card_compl A).symm
    have total : (∑ y ∈ B, T.degree y) + 1 = A.card + B.card := by
      rw [isBipartiteWith_sum_degrees_eq_card_edges bi',ht.card_edgeFinset,order]
    have eq : B.filter (fun i => 2 ≤ T.degree i) = C := by
      ext j
      simp only [B,mem_filter,mem_compl,cols]
    have cost : (∑ y ∈ B, (1 + (if 2 ≤ T.degree y then 1 else 0) +
        (if 3 ≤ T.degree y then 1 else 0))) ≤ ∑ y ∈ B, T.degree y := by
      refine sum_le_sum (fun y _ => ?_)
      obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
      have pos : 0 < T.degree y := by
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨u,(T.mem_neighborFinset _ _).mpr hu⟩
      split_ifs <;> omega
    rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,eq,sum_const_nat
      (m := 1) (fun _ _ => rfl),mul_one] at cost
    simp only [Nat.cast_id] at cost
    have small : D.card ≤ 1 := by unfold D; omega
    obtain ⟨r,ir⟩ := ht.connected.preconnected.exists_adj_of_nontrivial i
    refine ⟨r,(part _ _ ir.symm).mpr (mem_compl.mp bi),?_⟩
    intro j jc dj
    have jd : j ∈ D := mem_filter.mpr ⟨mem_compl.mpr ((cols j).mp jc).1,dj⟩
    rw [card_le_one.mp small _ jd _ hi]
    exact ir.symm
  obtain ⟨r,ra⟩ := an
  exact ⟨r,ra,fun j jc dj =>
    (yes ⟨j,mem_filter.mpr ⟨mem_compl.mpr ((cols j).mp jc).1,dj⟩⟩).elim⟩

/-- The zero-column case only needs the internal degree threshold. -/
theorem zero (ht : T.IsTree) (an : A.Nonempty)
    (cols : ∀ i, i ∈ C ↔ i ∉ A ∧ 2 ≤ T.degree i)
    (ne : R.Nonempty) (high : ∀ x ∈ R, k ≤ G.degree x)
    (room : ∀ x ∈ R, A.card + C.card ≤ degIn G R x + 1) :
    Nonempty (T.Copy G) := by
  obtain ⟨r,ra⟩ := an
  obtain ⟨x,xr⟩ := ne
  obtain ⟨p,pr,par⟩ := parents ht r
  let f : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := by
      intro a h b g _
      exact (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := by
      intro a h b g ab
      exact (ab.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  refine finish (W := A ∪ C) ht (singleton_nonempty _) f par ?_ ?_
    (fun _ _ _ _ _ => xr) ?_ high (.inl (fun y hy => card_union_le _ _ |>.trans (room y hy)))
  · intro i hi
    rw [mem_singleton.mp hi,pr]
    exact mem_singleton_self _
  · intro i hi _
    rw [mem_singleton.mp hi]
    exact mem_union_left _ ra
  · intro j _ dj
    by_cases ja : j ∈ A
    · exact mem_union_left _ ja
    exact mem_union_right _ ((cols _).mpr ⟨ja,dj⟩)

/-- A deficiency of at most one guarantees the common-root range.
Only the total leaf count and the number of vertices are used. -/
theorem shape (cols : ∀ i, i ∈ C ↔ i ∉ A ∧ 2 ≤ T.degree i)
    (leaves : (univ.filter fun i => T.degree i ≤ 1).card + 4 ≤ A.card)
    (order : 3 * A.card ≤ k + 1 + 6) : A.card ≤ C.card + 2 := by
  let L := univ.filter fun i => T.degree i ≤ 1
  have cover : univ ⊆ A ∪ C ∪ L := by
    intro i _
    by_cases ia : i ∈ A
    · exact mem_union_left _ (mem_union_left _ ia)
    by_cases il : T.degree i ≤ 1
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,il⟩)
    exact mem_union_left _ (mem_union_right _ ((cols i).mpr ⟨ia,by omega⟩))
  have h := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at h
  have := card_union_le A C
  change L.card + 4 ≤ A.card at leaves
  omega

/-- With the smallest quota guaranteed by the internal degree floor,
failure forces a strict shortage of eligible rows for every exterior set. -/
theorem shortage (ht : T.IsTree) (an : A.Nonempty)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cols : ∀ i, i ∈ C ↔ i ∉ A ∧ 2 ≤ T.degree i)
    (width : A.card ≤ C.card + 2) (cn : C.Nonempty)
    {τ : ℕ} (ne : R.Nonempty) (high : ∀ x ∈ R, k ≤ G.degree x)
    (inside : ∀ x ∈ R, τ ≤ degIn G R x)
    (quota : s = min C.card (A.card + C.card - 1 - τ))
    (fail : ¬ Nonempty (T.Copy G)) :
    1 ≤ s ∧ ∀ Y : Finset (Fin n), Disjoint R Y → Y.Nonempty →
      (R.filter fun x => A.card + s ≤ degIn G Y x + C.card).card < Y.card := by
  constructor
  · by_contra! neg
    have := card_pos.mpr cn
    exact fail (zero ht an cols ne high (fun x hx => by have := inside x hx; omega))
  intro Y dis yn
  by_contra! many
  let X := R.filter fun x => A.card + s ≤ degIn G Y x + C.card
  have xn : X.Nonempty := card_pos.mp ((card_pos.mpr yn).trans_le many)
  obtain ⟨r,ra,common⟩ := commonRoot ht an part cols width
  apply fail
  refine variableCut ht ra part cols common (s := s) (by omega) high ?_
    (filter_subset _ _) dis xn ?_
  · intro less x hx
    have := inside x hx
    omega
  intro x hx
  rw [Nat.sub_eq_zero_of_le many,Nat.add_zero]
  exact (mem_filter.mp hx).2

end E580.Return

end
section

/-! Erdős 580, STR04. Loss at the optimal subrectangle. -/
open Finset
namespace CutTail
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem tail (R Y : Finset V) (b d : ℕ)
    (cut : ∀ X ⊆ R, (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) ≤
      b * X.card + d * Y.card) :
    (∑ x ∈ R, ((G.neighborFinset x ∩ Y).card - b)) ≤ d * Y.card := by
  classical
  let X := R.filter fun x => b ≤ (G.neighborFinset x ∩ Y).card
  have e : (∑ x ∈ X, ((G.neighborFinset x ∩ Y).card - b)) =
      ∑ x ∈ R, ((G.neighborFinset x ∩ Y).card - b) := by
    apply sum_subset (filter_subset _ _)
    intro x hx hn
    exact Nat.sub_eq_zero_of_le (le_of_not_ge fun h => hn (mem_filter.mpr ⟨hx,h⟩))
  rw [← e]
  have h := cut X (filter_subset _ _)
  have a : (∑ x ∈ X, ((G.neighborFinset x ∩ Y).card - b)) + b * X.card =
      ∑ x ∈ X, (G.neighborFinset x ∩ Y).card := by
    rw [mul_comm b, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2
  omega

theorem floorBound {a s β h l M : ℕ} (hs : 1 ≤ s) (pos : 0 < h) (bal : l ≤ h)
    (hM : (a-2)*h ≤ M) (cut : M ≤ (s-1)*h+(s+β)*l) :
    a ≤ 2*s+β+1 := by
  have q : (a-2)*h ≤ (s-1+(s+β))*h := by
    rw [add_mul]
    exact hM.trans (cut.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bal) _))
  have := Nat.le_of_mul_le_mul_right q pos
  omega

end CutTail

end
section
/-! Erdős 580, STR04. Embedding the pruned core with a prescribed row list.
Uses the LKS-20 two-list inequality (see attribution in Both.lean). -/
open Finset
namespace AlmostCore
variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

theorem plant (T : SimpleGraph U) (ht : T.IsTree) (two : 2 ≤ Fintype.card U)
    (A : Finset U) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (ne : 0 < H.card) (med : Fintype.card V ≤ 2 * H.card)
    {K : ℕ} (high : ∀ x ∈ H, K ≤ G.degree x)
    (cap : (Aᶜ.card - 1) + 2 * (A.card - 1) < K) :
    ∃ f : T.Copy G, ∀ i ∈ A, f i ∈ H := by
  by_contra no
  have bound := LKS.Both.bound T ht two A part G H univ ∅ (fun _ => 0)
    (fun ⟨f,hf,_⟩ => no ⟨f,hf⟩)
  simp only [inter_univ, SimpleGraph.card_neighborFinset_eq_degree, card_univ,
    sum_const_zero, zero_mul, add_zero] at bound
  have ge : K * H.card ≤ ∑ x ∈ H, G.degree x := by
    simpa [mul_comm] using (sum_le_sum high : (∑ _x ∈ H, K) ≤ ∑ x ∈ H, G.degree x)
  have hh := Nat.mul_lt_mul_of_pos_right cap ne
  rw [add_mul, mul_assoc, mul_left_comm 2] at hh
  have := Nat.mul_le_mul_left (A.card - 1) med
  omega

theorem pruned {a α β j K : ℕ} (ha : 4 ≤ a) (hd : α+β ≤ 1)
    (hk : K + 5 + α + β = 3*a) (del : α ≤ j) :
    ((a-1-β-j)-1) + 2*((a-1)-1) < K := by
  omega
end AlmostCore

end
section
/-! Erdős 580, STR04. Embedding the pruned core with a prescribed row list.
Uses the LKS-20 two-list inequality (see attribution in Both.lean). -/
open Finset
namespace ChargedCore
variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

theorem plantWith (T : SimpleGraph U) (ht : T.IsTree) (two : 2 ≤ Fintype.card U)
    (A : Finset U) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (ne : 0 < H.card) (med : Fintype.card V ≤ 2 * H.card)
    {K : ℕ} (high : ∀ x ∈ H, K ≤ G.degree x)
    (t : U → ℕ)
    (cap : (Aᶜ.card - 1) + 2 * (A.card - 1) + (∑ i ∈ Aᶜ, t i) < K) :
    LKS.Both.valid T A G H univ Hᶜ t := by
  by_contra no
  have bound := LKS.Both.bound T ht two A part G H univ Hᶜ t no
  simp only [inter_univ, SimpleGraph.card_neighborFinset_eq_degree, card_univ,
    inter_compl, card_empty, mul_zero, zero_add, univ_inter] at bound
  rw [card_compl H] at bound
  have ge : K * H.card ≤ ∑ x ∈ H, G.degree x := by
    simpa [mul_comm] using (sum_le_sum high : (∑ _x ∈ H, K) ≤ ∑ x ∈ H, G.degree x)
  have hh := Nat.mul_lt_mul_of_pos_right cap ne
  rw [add_mul, add_mul, mul_assoc, mul_left_comm 2] at hh
  have hm := Nat.mul_le_mul_left (A.card - 1) med
  have := Nat.mul_le_mul_left (∑ i ∈ Aᶜ, t i) (show Fintype.card V - H.card ≤ H.card by omega)
  omega


theorem tip {K a r c α i j b : ℕ} (core : r+c+a = K+4)
    (rows : r+α=a) (rr : 1+i ≤ r) (cc : 1+j ≤ c)
    (save : 2*i+j+α ≥ 2+b) :
    (c-j-1)+2*(r-i-1)+b < K := by
  omega
end ChargedCore

end
section
/-! Adaptation of the canonical Hall obstruction of Burr B1893. -/
open Finset
namespace ReturnHall
variable {I V : Type} [Finite I] [DecidableEq I] [DecidableEq V]
def Vac (A : I → Finset V) (z : I) : Prop :=
  ∃ f : I → V, ∀ i, i ≠ z → f i ∈ A i ∧ ∀ j, j ≠ z → f i = f j → i = j

theorem closed (A : I → Finset V) (z : I) (old : Vac A z)
    (fail : ¬ ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ A i) :
    ∃ S : Finset I, z ∈ S ∧ (S.biUnion A).card + 1 = S.card ∧
      (∀ U : Finset I, (U.biUnion A).card < U.card → S ⊆ U) := by
  classical
  obtain ⟨f,hf⟩ := old
  have lower (U : Finset I) : (U.erase z).card ≤ (U.biUnion A).card := by
    have inj : Set.InjOn f ↑(U.erase z) := fun i hi j hj =>
      (hf i (mem_erase.mp hi).1).2 j (mem_erase.mp hj).1
    rw [← card_image_of_injOn inj]
    apply card_le_card
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨i,(mem_erase.mp hi).2,(hf i (mem_erase.mp hi).1).1⟩
  rw [← all_card_le_biUnion_card_iff_existsInjective'] at fail
  push Not at fail
  have ex : ∃ n, ∃ S : Finset I, (S.biUnion A).card < S.card ∧ S.card = n :=
    fail.elim fun S h => ⟨_, S,h,rfl⟩
  obtain ⟨S,hs,sz⟩ := Nat.find_spec ex
  have l := lower S
  have hz : z ∈ S := by
    by_contra no
    rw [erase_eq_of_notMem no] at l
    omega
  rw [card_erase_of_mem hz] at l
  refine ⟨S,hz,by omega,?_⟩
  intro U hu
  have m := lower (S ∪ U)
  rw [card_erase_of_mem (mem_union_left _ hz), union_biUnion] at m
  have sub : (S ∩ U).biUnion A ⊆ S.biUnion A ∩ U.biUnion A := by
    intro v hv
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,vi⟩,
      mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,vi⟩⟩
  have h := card_le_card sub
  have q := card_union_add_card_inter S U
  have p := card_union_add_card_inter (S.biUnion A) (U.biUnion A)
  have mn := Nat.find_min' ex (m := (S ∩ U).card) ⟨S ∩ U,by omega,rfl⟩
  have eq := eq_of_subset_of_card_le inter_subset_left (by omega : S.card ≤ (S ∩ U).card)
  exact eq ▸ (inter_subset_right : S ∩ U ⊆ U)

theorem transfer (A : I → Finset V) (z w : I) (old : Vac A z)
    (hit : ∀ U : Finset I, (U.biUnion A).card < U.card → w ∈ U) : Vac A w := by
  classical
  let B : {i // i ≠ w} → Finset V := fun i => A i
  have hall (U : Finset {i // i ≠ w}) : U.card ≤ (U.biUnion B).card := by
    have eq : (U.image Subtype.val).biUnion A = U.biUnion B := by
      ext x
      simp [B]
    rw [← eq, ← card_image_of_injective U Subtype.val_injective]
    by_contra! lt
    obtain ⟨i,_,hi⟩ := mem_image.mp (hit _ lt)
    exact i.property hi
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  obtain ⟨f,_⟩ := old
  refine ⟨fun i => if h : i ≠ w then g ⟨i,h⟩ else f z, ?_⟩
  intro i hi
  simp only [dif_pos hi]
  refine ⟨ok ⟨i,hi⟩,?_⟩
  intro j hj
  simp only [dif_pos hj]
  exact fun h => congrArg Subtype.val (inj h)
end ReturnHall

end
section
open Finset
namespace HeadLoss
variable {V : Type} [Fintype V] [DecidableEq V]
theorem optimized (C : Finset V) (cost d : V → ℕ) (mass : ℕ)
    (cut : ∀ Z : Finset V, mass + ∑ y ∈ Z, cost y ≤ (C \ Z).card + ∑ y ∈ Z, d y) :
    mass + ∑ y, (cost y + (if y ∈ C then 1 else 0) - d y) ≤ C.card := by
  classical
  let f := fun y => cost y + (if y ∈ C then 1 else 0)
  let Z := univ.filter fun y => d y ≤ f y
  have sub : (∑ y ∈ Z, (f y - d y)) = ∑ y, (f y - d y) := by
    apply sum_subset (subset_univ _)
    intro y _ hn
    exact Nat.sub_eq_zero_of_le (le_of_not_ge fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩))
  change mass + (∑ y, (f y - d y)) ≤ _
  rw [← sub]
  have eq : (∑ y ∈ Z, (f y - d y)) + (∑ y ∈ Z, d y) = ∑ y ∈ Z, f y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y hy => Nat.sub_add_cancel (mem_filter.mp hy).2
  have q : (∑ y ∈ Z, f y) = (∑ y ∈ Z, cost y) + (C ∩ Z).card := by
    simp only [f, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [filter_mem_eq_inter, inter_comm]
  have := card_sdiff_add_card_inter C Z
  have := cut Z
  omega
end HeadLoss

end
section
/-!
# Distinct possible images at a saturated root

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The word injection is adapted from LKS.Saturate.covers (LKS-18).
The lower count uses LKS.Both.rooted (LKS-20). The underlying permutation
argument is due to GPT-6 Astra in the FrontierMath Erdős benchmark,
Tom Adamczewski, Thomas Bloom and Epoch AI. See Both.lean, Erdos548.lean,
ES-NOTICE.md and ES-LICENSE.
-/
open SimpleGraph Erdos548 Finset LKS
namespace E580.Width
variable {U V : Type} [DecidableEq V]

/-- Saturation makes the cut position unique for each permutation. -/
theorem uniqueCut (l : List V) (hl : l.Nodup)
    (N : V → V → Prop) (A : V → Finset V → Prop)
    (used : ∀ b S w, A b S → N b w → w ∈ S) :
    Set.InjOn Prod.fst (fullGoodWordCuts l N A : Set (List V × ℕ)) := by
  classical
  let D := fullGoodWordCuts l N A
  have first : ∀ p ∈ D, ∀ j, j < p.2 → ¬FullWordQualifies N A p.1 j := by
    rintro ⟨u,k⟩ hp j hj hgood
    obtain ⟨perm,hk,b,z,rfl,hm,_⟩ := (mem_fullGoodWordCuts _ _ _ u k).mp hp
    have hkq : k ≤ z.length := by rw [← perm.length_eq,List.length_cons] at hk; omega
    have hnd := (List.nodup_cons.mp (perm.nodup_iff.mpr hl)).2
    have hjk : j < k := hj
    have hs := ((fullWordQualifies_cons N A b z j).mp hgood).2
    obtain ⟨pos,hw⟩ := (markedEnd_take_iff (N b) z k hkq).mp hm
    have h := used b _ _ hs hw
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp h)
    rw [List.getElem_take] at he
    have same := hnd.getElem_inj_iff.mp he
    rw [List.length_take] at hi
    omega
  intro p hp q hq he
  have a := (mem_fullGoodWordCuts l N A p.1 p.2).mp hp
  have b := (mem_fullGoodWordCuts l N A q.1 q.2).mp hq
  apply Prod.ext he
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact first q hq _ h (he ▸ a.2.2)
  · exact first p hp _ h (he.symm ▸ b.2.2)

/-- All good cuts together cost at most one factorial per distinct head. -/
theorem headCount (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l)
    (N : V → V → Prop) (A : V → Finset V → Prop) (X : Finset V)
    (head : ∀ b S, A b S → b ∈ X)
    (used : ∀ b S w, A b S → N b w → w ∈ S) :
    fullWordCount l N A ≤ X.card * (l.length-1).factorial := by
  classical
  let F := fun b => (permutationWords (l.erase b)).image (List.cons b)
  have bound : (X.biUnion F).card ≤ X.card * (l.length-1).factorial := by
    apply card_biUnion_le_card_mul
    intro b _
    apply card_image_le.trans
    rw [permutationWords_card _ (hl.erase b),List.length_erase_of_mem (hall b)]
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ (uniqueCut l hl N A used)) bound
  rintro ⟨u,k⟩ hp
  obtain ⟨perm,_,b,z,rfl,_,hA⟩ := (mem_fullGoodWordCuts _ _ _ u k).mp hp
  exact mem_biUnion.mpr ⟨b,head _ _ hA,mem_image.mpr
    ⟨z,(mem_permutationWords _ _).mpr (List.cons_perm_iff_perm_erase.mp perm).2,rfl⟩⟩

variable [Fintype U] [DecidableEq U] [Fintype V]

/-- Both lists may be arbitrary and may intersect. C may be taken to
be precisely the set of supported images of the distinguished column r. -/
theorem rectangle (T : SimpleGraph U) (ht : T.IsTree) (two : 2 ≤ Fintype.card U)
    (r : U) (A : Finset U) (hr : r ∉ A)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y low : Finset V) (t : U → ℕ)
    (C : Finset V)
    (head : ∀ b S, Both.family T r (fun i => decide (i ∈ A)) G
      (fun z => if z then X else Y) low t b S → b ∈ C)
    (used : ∀ b S w, Both.family T r (fun i => decide (i ∈ A)) G
      (fun z => if z then X else Y) low t b S → w ∈ X → G.Adj b w → w ∈ S) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) ≤
      (Aᶜ.card-1)*X.card + (A.card-1)*Y.card +
        ((∑ i ∈ A, t i) * (X ∩ low).card + (∑ i ∈ Aᶜ, t i) * (Y ∩ low).card) +
        (Y ∩ C).card := by
  classical
  let l : List V := univ.toList
  have hl : l.Nodup := nodup_toList _
  have hall (x : V) : x ∈ l := by simp [l]
  have h := Both.rooted T ht two r A part G X Y low t l hl hall
  let c := fun i => decide (i ∈ A)
  let L : Bool → Finset V := fun z => if z then X else Y
  have cr : c r = false := by simp [c,hr]
  have cap : Both.count T r c G L low t l ≤ (Y ∩ C).card * (l.length-1).factorial := by
    apply headCount l hl hall
    · intro b S ok
      refine mem_inter.mpr ⟨?_,head b S ok⟩
      obtain ⟨f,fr,fc,_⟩ := ok
      have mem := fc r
      rw [fr,cr] at mem
      exact mem
    intro b S w ok mark
    rw [cr] at mark
    exact used b S w ok mark.2.1 mark.2.2
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos (l.length-1))
  rw [Nat.add_mul _ (Y ∩ C).card, Nat.add_comm _ ((Y ∩ C).card * _)]
  exact h.trans (add_le_add cap le_rfl)

/-- Equality in the rectangle bound forces every eligible head to
support a copy and all its reservations just on the marked neighborhood. -/
theorem equality (T : SimpleGraph U) (ht : T.IsTree) (two : 2 ≤ Fintype.card U)
    (r : U) (A : Finset U) (hr : r ∉ A)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y low : Finset V) (t : U → ℕ)
    (C : Finset V)
    (head : ∀ b S, Both.family T r (fun i => decide (i ∈ A)) G
      (fun z => if z then X else Y) low t b S → b ∈ C)
    (used : ∀ b S w, Both.family T r (fun i => decide (i ∈ A)) G
      (fun z => if z then X else Y) low t b S → w ∈ X → G.Adj b w → w ∈ S)
    (eq : (Aᶜ.card-1)*X.card + (A.card-1)*Y.card +
        ((∑ i ∈ A, t i) * (X ∩ low).card + (∑ i ∈ Aᶜ, t i) * (Y ∩ low).card) +
        (Y ∩ C).card ≤ ∑ x ∈ X, (G.neighborFinset x ∩ Y).card)
    (b : V) (hb : b ∈ Y ∩ C) :
    Both.family T r (fun i => decide (i ∈ A)) G
      (fun z => if z then X else Y) low t b (G.neighborFinset b ∩ X) := by
  classical
  let c := fun i => decide (i ∈ A)
  let L : Bool → Finset V := fun z => if z then X else Y
  let N := Lists.mark G L (c r)
  let F := Both.family T r c G L low t
  have cr : c r = false := by simp [c,hr]
  have marks (y w) : N y w ↔ y ∈ Y ∧ w ∈ X ∧ G.Adj y w := by simp [N,Lists.mark,L,cr]
  have heads (y S) (ok : F y S) : y ∈ Y ∩ C := by
    refine mem_inter.mpr ⟨?_,head y S ok⟩
    obtain ⟨f,fy,fc,_⟩ := ok
    have mem := fc r
    rw [fy,cr] at mem
    exact mem
  refine Saturate.localize N F (Y ∩ C) heads (fun y S w ok e =>
    used y S w ok ((marks y w).mp e).2.1 ((marks y w).mp e).2.2) ?_ b hb _
    (by intro v; simp [marks,(mem_inter.mp hb).1,and_comm]) (by simp)
  intro l hl hall
  have h := Both.rooted T ht two r A part G X Y low t l hl hall
  have le := (Nat.mul_le_mul_right (l.length-1).factorial eq).trans h
  rw [Nat.add_mul _ (Y ∩ C).card] at le
  change _ ≤ Both.count T r (fun i => decide (i ∈ A)) G
    (fun z => if z then X else Y) low t l
  omega

omit [Fintype V] in
theorem whole (T : SimpleGraph U) (A : Finset U) (r : U)
    (G : SimpleGraph V) (X Y low : Finset V) (t : U → ℕ)
    (b : V) (S : Finset V)
    (ok : Both.family T r (fun i => decide (i ∈ A)) G
      (fun z => if z then X else Y) low t b S) : Both.valid T A G X Y low t := by
  obtain ⟨f,_,fc,_,W,sz,edge,dis,_⟩ := ok
  refine ⟨f,fun i hi => by simpa [hi] using fc i,
    fun i hi => by simpa [mem_compl.mp hi] using fc i,W,sz,?_,dis⟩
  intro i v hv
  have z := edge i v hv
  refine ⟨?_,z.2⟩
  by_cases hi : i ∈ A <;> simpa [hi] using z.1

omit [Fintype V] in
/-- If z has no demand, every marked neighbor of the image of its
parent already belongs to any prefix supporting the pruned tree. -/
theorem saturated (T : SimpleGraph U) (A : Finset U) (z r : U)
    (e : T.Adj z r) (tip : ∀ i, T.Adj z i → i = r)
    (za : z ∈ A) (ra : r ∉ A)
    (G : SimpleGraph V) (X Y low : Finset V) (t : U → ℕ)
    (zero : t z = 0) (fail : ¬ Both.valid T A G X Y low t)
    (b : V) (S : Finset V) (w : V)
    (ok : Both.family (T.induce {z}ᶜ) ⟨r,e.ne.symm⟩ (fun i => decide (i.val ∈ A)) G
      (fun d => if d then X else Y) low (fun i => t i.val) b S)
    (wx : w ∈ X) (bw : G.Adj b w) : w ∈ S := by
  by_contra free
  let c := fun i => decide (i ∈ A)
  let L : Bool → Finset V := fun d => if d then X else Y
  have flip : c z = !c r := by simp [c,za,ra]
  have by' : b ∈ Y := by
    obtain ⟨f,fr,fc,_⟩ := ok
    have h := fc ⟨r,e.ne.symm⟩
    rw [fr] at h
    simpa [ra] using h
  have mark : Lists.mark G L (c r) b w := by simp [Lists.mark,L,c,ra,by',wx,bw]
  apply fail
  apply whole T A z G X Y low t w (insert b S)
  exact Both.leaf T z r e tip c flip G L low t zero b w S _
    (mem_insert_self _ _) (subset_insert _ _) free mark ok

/-- Lists can be restricted for counting while the prohibited copy
and the possible images C are tested against the original lists. -/
theorem tipRectangle (T : SimpleGraph U) (ht : T.IsTree) (three : 3 ≤ Fintype.card U)
    (A : Finset U) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (z r : U) (e : T.Adj z r) (tip : ∀ i, T.Adj z i → i = r) (za : z ∈ A)
    (B : Finset ({z}ᶜ : Set U)) (color : ∀ i, i ∈ B ↔ i.val ∈ A)
    (G : SimpleGraph V) [DecidableRel G.Adj] (H Z low : Finset V) (t : U → ℕ)
    (zero : t z = 0) (fail : ¬ Both.valid T A G H Z low t)
    (C : Finset V)
    (head : ∀ b S, Both.family (T.induce {z}ᶜ) ⟨r,e.ne.symm⟩
      (fun i => decide (i.val ∈ A)) G (fun d => if d then H else Z) low
      (fun i => t i.val) b S → b ∈ C)
    (X Y : Finset V) (xh : X ⊆ H) (yz : Y ⊆ Z) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) ≤
      (Bᶜ.card-1)*X.card + (B.card-1)*Y.card +
        ((∑ i ∈ B, t i.val) * (X ∩ low).card + (∑ i ∈ Bᶜ, t i.val) * (Y ∩ low).card) +
        (Y ∩ C).card := by
  classical
  let D : Set U := {z}ᶜ
  let a : D := ⟨r,e.ne.symm⟩
  have ra := (part z r e).mp za
  have ab : a ∉ B := fun h => ra ((color a).mp h)
  have deg : T.degree z = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨r,e,tip⟩
  have tree : (T.induce D).IsTree :=
    ⟨ht.connected.induce_compl_singleton_of_degree_eq_one deg,ht.isAcyclic.induce D⟩
  have cardD : Fintype.card D = Fintype.card U - 1 := by
    simp only [D,Fintype.card_compl_set,Fintype.card_unique]
  have split (i j : D) (ij : (T.induce D).Adj i j) : i ∈ B ↔ j ∉ B := by
    rw [color,color]
    exact part _ _ ij
  have grow (b S) (ok : Both.family (T.induce D) a (fun i => decide (i ∈ B)) G
      (fun d => if d then X else Y) low (fun i => t i.val) b S) :
      Both.family (T.induce D) a (fun i => decide (i.val ∈ A)) G
        (fun d => if d then H else Z) low (fun i => t i.val) b S := by
    have eq : (fun i : D => decide (i ∈ B)) = fun i => decide (i.val ∈ A) := by
      funext i
      simp [color]
    rw [eq] at ok
    obtain ⟨f,fr,fc,span,W,sz,edge,dis,ws⟩ := ok
    have sub (d : Bool) : (if d then X else Y) ⊆ (if d then H else Z) := by
      cases d
      · exact yz
      exact xh
    exact ⟨f,fr,fun i => sub _ (fc i),span,W,sz,
      fun i w hw => ⟨sub _ (edge i w hw).1,(edge i w hw).2⟩,dis,ws⟩
  refine rectangle (T.induce D) tree (by omega) a B ab split G X Y low
    (fun i => t i.val) C (fun b S ok => head b S (grow b S ok)) ?_
  exact fun b S w ok wx bw =>
    saturated T A z r e tip za ra G H Z low t zero fail b S w (grow b S ok) (xh wx) bw

end E580.Width

end
section

/-!
# Later cuts after a saturated high neighborhood

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
This formalizes the high-endpoint estimate of LKS Root.md
using a transposition of letters. Permutation machinery from Erdos548,
GPT-6 Astra, Tom Adamczewski, Thomas Bloom and Epoch AI, and LKS.Both
by @rafajero with Codex. See ES-NOTICE.md and ES-LICENSE.
-/
open SimpleGraph Erdos548 Finset LKS
namespace E580.Later
variable {V : Type} [DecidableEq V]

/-- The cut k ends with y and covers the entire designated set S. -/
def Last (q : List V) (k : ℕ) (y : V) (S : Finset V) : Prop :=
  ∃ (_ : 0 < k) (_ : k ≤ q.length), q[k-1]'(by omega) = y ∧ ∀ w ∈ S, w ∈ q.take k

omit [DecidableEq V] in
theorem lastLe {q : List V} {i k : ℕ} {v : V} {S : Finset V}
    (nd : q.Nodup) (last : Last q k v S) (earlier : v ∈ q.take i) : k ≤ i := by
  obtain ⟨hk,_,eq,_⟩ := last
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp earlier
  rw [List.getElem_take] at e
  have := nd.getElem_inj_iff.mp (e.trans eq.symm)
  rw [List.length_take] at hj
  omega

theorem changeLast {q : List V} {k : ℕ} {y w : V} {S : Finset V}
    (last : Last q k y S) (hy : y ∈ S) (hw : w ∈ S) :
    Last (q.map (Equiv.swap y w)) k w S := by
  obtain ⟨hk,kl,eq,all⟩ := last
  refine ⟨hk,by simpa using kl,?_,?_⟩
  · rw [List.getElem_map,eq,Equiv.swap_apply_left]
  intro v hv
  rw [← List.map_take]
  refine List.mem_map.mpr ⟨Equiv.swap y w v,all _ ?_,Equiv.swap_apply_self _ _ _⟩
  by_cases a : v = y
  · rwa [a,Equiv.swap_apply_left]
  by_cases b : v = w
  · rwa [b,Equiv.swap_apply_right]
  rwa [Equiv.swap_apply_of_ne_of_ne a b]

/-- For a fixed y, recovering the last letter from S recovers the
transposition, the old word and the cut. -/
theorem swapBound (l : List V) (hl : l.Nodup) (S : Finset V) (y : V) (hy : y ∈ S)
    (D : Finset (List V × ℕ))
    (ok : ∀ p ∈ D, p.1.Perm l ∧ Last p.1 p.2 y S) :
    D.card * S.card ≤ l.length.factorial := by
  classical
  let f := fun p : (List V × ℕ) × V => p.1.1.map (Equiv.swap y p.2)
  rw [← card_product,← permutationWords_card _ hl]
  apply card_le_card_of_injOn f
  · rintro ⟨⟨q,k⟩,w⟩ h
    obtain ⟨pd,ws⟩ := mem_product.mp h
    obtain ⟨perm,last⟩ := ok _ pd
    have nd : q.Nodup := perm.nodup_iff.mpr hl
    have sub (v) (hv : v ∈ S) : v ∈ q := by
      obtain ⟨_,_,_,all⟩ := last
      exact List.mem_of_mem_take (all v hv)
    have keep (v) (hv : v ∈ q) : Equiv.swap y w v ∈ q := by
      by_cases a : v = y
      · rw [a,Equiv.swap_apply_left]; exact sub _ ws
      by_cases b : v = w
      · rw [b,Equiv.swap_apply_right]; exact sub _ hy
      rwa [Equiv.swap_apply_of_ne_of_ne a b]
    apply (mem_permutationWords _ _).mpr
    apply List.Perm.trans _ perm
    apply (List.perm_ext_iff_of_nodup (nd.map (Equiv.swap y w).injective) nd).mpr
    intro v
    constructor
    · intro hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      exact keep a ha
    exact fun hv => List.mem_map.mpr ⟨_,keep v hv,Equiv.swap_apply_self _ _ _⟩
  rintro ⟨⟨q,k⟩,w⟩ h ⟨⟨u,i⟩,v⟩ hu eq
  obtain ⟨pd,ws⟩ := mem_product.mp h
  obtain ⟨ud,vs⟩ := mem_product.mp hu
  obtain ⟨perm,lk⟩ := ok _ pd
  have nd : (q.map (Equiv.swap y w)).Nodup :=
    (perm.nodup_iff.mpr hl).map (Equiv.swap y w).injective
  have a : Last (q.map (Equiv.swap y w)) k w S := changeLast lk hy ws
  have b : Last (u.map (Equiv.swap y v)) i v S := changeLast (ok _ ud).2 hy vs
  change q.map (Equiv.swap y w) = u.map (Equiv.swap y v) at eq
  rw [← eq] at b
  have ak := a
  have bi := b
  obtain ⟨_,_,ew,allw⟩ := a
  obtain ⟨_,_,ev,allv⟩ := b
  have ik := le_antisymm (lastLe nd bi (allw _ vs)) (lastLe nd ak (allv _ ws))
  subst i
  have vw := ev.symm.trans ew
  rw [vw] at eq
  have uq := (List.map_injective_iff.mpr (Equiv.swap y w).injective) eq
  rw [uq,vw]

/-- At a fixed head, marks are split into high A and low B. Every good
prefix already contains A. Only later cuts incur the low-letter cost. -/
theorem perHead (l : List V) (hl : l.Nodup) (N : V → Prop) (P : Finset V → Prop)
    (A B : Finset V) (split : ∀ y, N y → y ∉ A → y ∈ B)
    (dis : Disjoint A B) (used : ∀ S, P S → A ⊆ S) :
    (goodWordCuts (permutationWords l) l.length N P).card * (A.card+1) ≤
      (A.card+1+B.card) * l.length.factorial := by
  classical
  let D := goodWordCuts (permutationWords l) l.length N P
  let F := D.filter fun p => ¬ ∃ j, j < p.2 ∧ (p.1,j) ∈ D
  have fd : F ⊆ D := filter_subset _ _
  have first : F.card ≤ l.length.factorial := by
    rw [← permutationWords_card _ hl]
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ h => (mem_product.mp (mem_filter.mp (fd h)).1).1
    rintro ⟨q,k⟩ hk ⟨u,i⟩ hi eq
    change q = u at eq
    subst u
    obtain ⟨dk,nk⟩ := mem_filter.mp hk
    obtain ⟨di,ni⟩ := mem_filter.mp hi
    by_cases lt : k < i
    · exact (ni ⟨k,lt,dk⟩).elim
    have ik : i = k := le_antisymm (le_of_not_gt lt) (le_of_not_gt fun h => nk ⟨i,h,di⟩)
    rw [ik]
  let E (y : V) := (D \ F).filter fun p => Last p.1 p.2 y (insert y A)
  have cover : D \ F ⊆ B.biUnion E := by
    rintro ⟨q,k⟩ hp
    obtain ⟨dk,nf⟩ := mem_sdiff.mp hp
    have earlier : ∃ j, j < k ∧ (q,j) ∈ D := by
      by_contra no
      exact nf (mem_filter.mpr ⟨dk,no⟩)
    obtain ⟨j,jk,dj⟩ := earlier
    obtain ⟨base,mark,_⟩ := mem_filter.mp dk
    obtain ⟨pq,kr⟩ := mem_product.mp base
    have perm : q.Perm l := (mem_permutationWords _ _).mp pq
    have nd := perm.nodup_iff.mpr hl
    have kl : k ≤ q.length := by
      have h : k < l.length+1 := mem_range.mp kr
      rw [perm.length_eq]
      omega
    obtain ⟨pos,n⟩ := (markedEnd_take_iff N q k kl).mp mark
    let y := q[k-1]'(by omega)
    have all (v) (va : v ∈ A) : v ∈ q.take j :=
      List.mem_toFinset.mp (used _ (mem_filter.mp dj).2.2 va)
    have before (v) (va : v ∈ A) : v ∈ q.take k := by
      have : v ∈ (q.take k).take j := by simpa [List.take_take,min_eq_left jk.le] using all v va
      exact List.mem_of_mem_take this
    have last : Last q k y (insert y A) := by
      refine ⟨pos,kl,rfl,?_⟩
      intro v hv
      rcases mem_insert.mp hv with rfl|va
      · have h : k-1 < (q.take k).length := by rw [List.length_take]; omega
        simpa only [List.getElem_take] using List.getElem_mem (l := q.take k) h
      exact before v va
    have ya : y ∉ A := fun h => jk.not_ge (lastLe nd last (all _ h))
    exact mem_biUnion.mpr ⟨y,split y n ya,mem_filter.mpr ⟨hp,last⟩⟩
  have bound : (D \ F).card * (A.card+1) ≤ B.card * l.length.factorial := by
    calc
      _ ≤ (∑ y ∈ B, (E y).card) * (A.card+1) :=
        Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)
      _ = ∑ y ∈ B, (E y).card * (A.card+1) := sum_mul _ _ _
      _ ≤ ∑ _ ∈ B, l.length.factorial := by
        apply sum_le_sum
        intro y hy
        have ya : y ∉ A := fun h => disjoint_left.mp dis h hy
        rw [← card_insert_of_notMem ya]
        refine swapBound l hl _ _ (mem_insert_self _ _) _ ?_
        intro p hp
        obtain ⟨df,last⟩ := mem_filter.mp hp
        have base := (mem_filter.mp (mem_sdiff.mp df).1).1
        exact ⟨(mem_permutationWords _ _).mp (mem_product.mp base).1,last⟩
      _ = _ := by simp
  change D.card * _ ≤ _
  rw [← card_sdiff_add_card_eq_card fd,add_mul,add_mul (A.card+1),add_comm]
  exact add_le_add ((Nat.mul_le_mul_right _ first).trans_eq (Nat.mul_comm _ _)) bound

variable {U : Type} [Fintype U] [DecidableEq U] [Fintype V]

/-- A supported copy missing a column z cannot leave a high neighbor
of the parent free. At a high image all the demands of z are inactive. -/
theorem highUsed (T : SimpleGraph U) (A : Finset U) (z r : U)
    (e : T.Adj z r) (tip : ∀ i, T.Adj z i → i = r)
    (za : z ∉ A) (ra : r ∈ A)
    (G : SimpleGraph V) (H : Finset V) (t : U → ℕ)
    (fail : ¬ Both.valid T A G H univ Hᶜ t)
    (b : V) (S : Finset V) (w : V)
    (ok : Both.family (T.induce {z}ᶜ) ⟨r,e.ne.symm⟩ (fun i => decide (i.val ∈ A)) G
      (fun d => if d then H else univ) Hᶜ (fun i => t i.val) b S)
    (wh : w ∈ H) (bw : G.Adj b w) : w ∈ S := by
  by_contra free
  let c := fun i => decide (i ∈ A)
  let L : Bool → Finset V := fun d => if d then H else univ
  let u := fun i => if i = z then 0 else t i
  have flip : c z = !c r := by simp [c,za,ra]
  have bh : b ∈ H := by
    obtain ⟨f,fr,fc,_⟩ := ok
    have h := fc ⟨r,e.ne.symm⟩
    rw [fr] at h
    simpa [ra] using h
  have mark : Lists.mark G L (c r) b w := by simp [Lists.mark,L,c,ra,bh,bw]
  have same : (fun i : ({z}ᶜ : Set U) => t i.val) = fun i => u i.val := by
    funext i
    exact (if_neg (show i.val ≠ z from i.property)).symm
  rw [same] at ok
  obtain ⟨f,fz,fc,span,W,sz,edge,dis,ws⟩ :=
    Both.leaf T z r e tip c flip G L Hᶜ u (by simp [u]) b w S (insert b S)
      (mem_insert_self _ _) (subset_insert _ _) free mark ok
  apply fail
  apply Width.whole T A z G H univ Hᶜ t w (insert b S)
  refine ⟨f,fz,fc,span,W,?_,edge,dis,ws⟩
  intro i
  rw [sz]
  by_cases iz : i = z
  · simp [iz,fz,wh]
  simp [u,iz]

/-- Produce the counts n(x) of cuts at individual high heads. No
regularity or median hypothesis is needed. -/
theorem mass (T : SimpleGraph U) (ht : T.IsTree) (two : 2 ≤ Fintype.card U)
    (r : U) (A : Finset U) (hr : r ∈ A)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (t : U → ℕ)
    (used : ∀ b S w, Both.family T r (fun i => decide (i ∈ A)) G
      (fun z => if z then H else univ) Hᶜ t b S → w ∈ H → G.Adj b w → w ∈ S) :
    ∃ F : ℕ, 0 < F ∧ ∃ n : V → ℕ,
      (∑ x ∈ H, G.degree x) * F ≤ (∑ x ∈ H, n x) +
        ((Aᶜ.card-1)*H.card + (A.card-1)*Fintype.card V + (∑ i ∈ Aᶜ, t i) * Hᶜ.card) * F ∧
      ∀ x ∈ H, ((G.neighborFinset x ∩ H).card + 1) * n x ≤ (G.degree x + 1) * F := by
  classical
  let l : List V := univ.toList
  have hl : l.Nodup := nodup_toList _
  have hall (x : V) : x ∈ l := by simp [l]
  let c := fun i => decide (i ∈ A)
  let L : Bool → Finset V := fun z => if z then H else univ
  let N := Lists.mark G L (c r)
  let P := Both.family T r c G L Hᶜ t
  let n := fun x => (goodWordCuts (permutationWords (l.erase x)) (l.length-1) (N x) (P x)).card
  have cr : c r = true := by simp [c,hr]
  have marks (x y) : N x y ↔ x ∈ H ∧ G.Adj x y := by simp [N,Lists.mark,L,cr]
  refine ⟨(l.length-1).factorial,Nat.factorial_pos _,n,?_,?_⟩
  · have h := Both.rooted T ht two r A part G H univ Hᶜ t l hl hall
    simp only [inter_univ,card_neighborFinset_eq_degree,card_univ,inter_compl,card_empty,
      mul_zero,zero_add,univ_inter] at h
    have total : Both.count T r c G L Hᶜ t l = ∑ x ∈ H, n x := by
      unfold Both.count
      rw [fullWordCount_eq_sum]
      change (∑ x ∈ l.toFinset, n x) = _
      have all : l.toFinset = univ := by ext; simp [l]
      rw [all]
      symm
      refine sum_subset (subset_univ _) ?_
      intro x _ xh
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_,_,f,fr,fc,_⟩ := mem_filter.mp hp
      have mem := fc r
      rw [fr,cr] at mem
      exact xh mem
    rw [← total]
    exact h
  intro x hx
  let J := G.neighborFinset x ∩ H
  let B := G.neighborFinset x \ H
  have split (y) (h : N x y) (yj : y ∉ J) : y ∈ B := by
    have yn := (G.mem_neighborFinset _ _).mpr ((marks _ _).mp h).2
    exact mem_sdiff.mpr ⟨yn,fun yh => yj (mem_inter.mpr ⟨yn,yh⟩)⟩
  have dis : Disjoint J B := disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 (mem_inter.mp h).2
  have inside (S) (ok : P x S) : J ⊆ S := by
    intro w hw
    obtain ⟨wn,wh⟩ := mem_inter.mp hw
    exact used x S w ok wh ((G.mem_neighborFinset _ _).mp wn)
  have b := perHead (l.erase x) (hl.erase x) (N x) (P x) J B split dis inside
  have eq : J.card+1+B.card = G.degree x+1 := by
    have h : J.card + B.card = G.degree x :=
      (card_inter_add_card_sdiff _ _).trans (card_neighborFinset_eq_degree _ _)
    omega
  rw [List.length_erase_of_mem (hall x),eq,mul_comm _ (J.card+1)] at b
  exact b

/-- Apply the estimate to the tree with one column tip removed,
charging exactly the demands of the remaining columns. -/
theorem pruned (T : SimpleGraph U) (ht : T.IsTree) (three : 3 ≤ Fintype.card U)
    (A : Finset U) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (z r : U) (e : T.Adj z r) (tip : ∀ i, T.Adj z i → i = r) (za : z ∉ A)
    (B : Finset ({z}ᶜ : Set U)) (color : ∀ i, i ∈ B ↔ i.val ∈ A)
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (t : U → ℕ)
    (fail : ¬ Both.valid T A G H univ Hᶜ t) :
    ∃ F : ℕ, 0 < F ∧ ∃ n : V → ℕ,
      (∑ x ∈ H, G.degree x) * F ≤ (∑ x ∈ H, n x) +
        ((Bᶜ.card-1)*H.card + (B.card-1)*Fintype.card V + (∑ i ∈ Bᶜ, t i.val) * Hᶜ.card) * F ∧
      ∀ x ∈ H, ((G.neighborFinset x ∩ H).card + 1) * n x ≤ (G.degree x + 1) * F := by
  classical
  let D : Set U := {z}ᶜ
  let a : D := ⟨r,e.ne.symm⟩
  have ra := (part r z e.symm).mpr za
  have ab : a ∈ B := (color a).mpr ra
  have deg : T.degree z = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨r,e,tip⟩
  have tree : (T.induce D).IsTree :=
    ⟨ht.connected.induce_compl_singleton_of_degree_eq_one deg,ht.isAcyclic.induce D⟩
  have cardD : Fintype.card D = Fintype.card U - 1 := by
    simp only [D,Fintype.card_compl_set,Fintype.card_unique]
  have split (i j : D) (ij : (T.induce D).Adj i j) : i ∈ B ↔ j ∉ B := by
    rw [color,color]
    exact part _ _ ij
  refine mass (T.induce D) tree (by omega) a B ab split G H (fun i => t i.val) ?_
  have eq : (fun i : D => decide (i ∈ B)) = fun i => decide (i.val ∈ A) := by
    funext i
    simp [color]
  rw [eq]
  exact highUsed T A z r e tip za ra G H t fail

end E580.Later

end
section
/-! Cost of repeated cuts for a deleted branch with w leaves. -/
open Finset
namespace BranchBudget
variable {V : Type}
theorem row {r m d : ℕ} (lo : m ≤ d) :
    r * (m+1) ≤ (m+1+(r-1-d)) * (d+1) := by
  have h := Nat.mul_le_mul_right (m+1) (show r ≤ d+1+(r-1-d) by omega)
  rw [add_mul, mul_comm (d+1)] at h
  rw [add_mul]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

theorem budget (H : Finset V) (d n : V → ℕ) (K r w m F : ℕ)
    (pos : 0 < H.card) (fac : 0 < F) (lo : ∀ x ∈ H, m ≤ d x)
    (tail : (∑ x ∈ H, (r-1-d x)) ≤ H.card)
    (mass : w * (H.card * F) ≤ ∑ x ∈ H, n x)
    (inj : ∀ x ∈ H, (d x+1) * n x ≤ (K+1)*F) :
    r * (m+1) * w ≤ (m+2) * (K+1) := by
  have point (x) (hx : x ∈ H) :
      r * (m+1) * n x ≤ (m+1+(r-1-d x)) * ((K+1)*F) := by
    apply (Nat.mul_le_mul_right _ (row (r := r) (lo x hx))).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (inj x hx)
  have cap : (∑ x ∈ H, (m+1+(r-1-d x))) ≤ (m+2)*H.card := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm H.card,
      show m+2 = m+1+1 from rfl, add_mul (m+1) 1, one_mul]
    exact Nat.add_le_add_left tail _
  have h := sum_le_sum point
  rw [← mul_sum, ← sum_mul] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos fac)
  rw [mul_assoc (r*(m+1))]
  apply (Nat.mul_le_mul_left _ mass).trans
  apply h.trans
  apply (Nat.mul_le_mul_right _ cap).trans
  exact le_of_eq (by ac_rfl)

end BranchBudget

end
section
open Finset
namespace TightSupport
variable {V I : Type} [DecidableEq V] [Fintype I]
/-- If a saturated root supports every other position and its reserves
inside its high neighborhood, the latter is exactly filled. -/
theorem size (N : Finset V) (f : I → V) (W : Finset V)
    (inj : Function.Injective f) (sep : Disjoint (univ.image f) W)
    (support : univ.image f ⊆ N) (paid : W ⊆ N)
    (used : N ⊆ univ.image f ∪ W) :
    N.card = Fintype.card I + W.card := by
  have eq := Subset.antisymm used (union_subset support paid)
  rw [eq, card_union_of_disjoint sep, card_image_of_injective _ inj, card_univ]

/-- A second leaf at a high parent cannot step outside the occupied
neighborhood, even if the root is itself low. -/
theorem shadow [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (b x : V)
    (blocked : ∀ u ∈ H, G.Adj x u → u = b ∨ G.Adj b u) :
    (G.neighborFinset x ∩ H).card ≤ (G.neighborFinset b ∩ H).card +
      (if b ∈ H ∧ G.Adj x b then 1 else 0) := by
  let U := G.neighborFinset x ∩ H
  let N := G.neighborFinset b ∩ H
  have h : U.erase b ⊆ N := by
    intro u hu
    obtain ⟨ne,mem⟩ := mem_erase.mp hu
    obtain ⟨e,hi⟩ := mem_inter.mp mem
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((blocked u hi ((G.mem_neighborFinset _ _).mp e)).resolve_left ne),hi⟩
  have bound := card_le_card h
  change U.card ≤ N.card + _
  split
  next p =>
    rw [card_erase_of_mem (show b ∈ U from
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr p.2,p.1⟩)] at bound
    omega
  next p =>
    have no : b ∉ U := fun h => p ⟨(mem_inter.mp h).2,
      (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1⟩
    rw [erase_eq_of_notMem no] at bound
    exact bound
end TightSupport

end
section
open SimpleGraph LKS Finset
namespace ReturnBudget
variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
theorem recover (T : SimpleGraph U) (ht : T.IsTree) (three : 3 ≤ Fintype.card U)
    (A : Finset U) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (z r : U) (e : T.Adj z r) (tip : ∀ i, T.Adj z i → i = r) (za : z ∉ A)
    (B : Finset ({z}ᶜ : Set U)) (color : ∀ i, i ∈ B ↔ i.val ∈ A)
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (t : U → ℕ)
    (K τ : ℕ) (pos : 0 < H.card) (deg : ∀ x ∈ H, G.degree x = K)
    (lo : ∀ x ∈ H, τ ≤ (G.neighborFinset x ∩ H).card)
    (tail : (∑ x ∈ H, (B.card-1-(G.neighborFinset x ∩ H).card)) ≤ H.card)
    (room : (Bᶜ.card-1)*H.card + (B.card-1)*Fintype.card V +
      (∑ i ∈ Bᶜ, t i.val) * Hᶜ.card + t z * H.card ≤ K * H.card)
    (large : (τ+2)*(K+1) < B.card*(τ+1)*t z) :
    Both.valid T A G H univ Hᶜ t := by
  by_contra fail
  obtain ⟨F,hF,n,mass,inj⟩ := E580.Later.pruned T ht three A part z r e tip za B color G H t fail
  apply large.not_ge
  apply BranchBudget.budget H (fun x => (G.neighborFinset x ∩ H).card) n K B.card
    (t z) τ F pos hF lo tail
  · have he : (∑ x ∈ H, G.degree x) = K * H.card := by
      rw [sum_congr rfl deg,sum_const,smul_eq_mul,mul_comm]
    rw [he] at mass
    have hm := Nat.mul_le_mul_right F room
    rw [add_mul,mul_assoc (t z)] at hm
    omega
  intro x hx
  simpa only [deg x hx] using inj x hx
end ReturnBudget

end
