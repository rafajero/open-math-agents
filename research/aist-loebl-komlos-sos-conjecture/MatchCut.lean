import Threshold
import Contacts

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
