import MovingBridge
import BurrExchange
/- BURR-P02.1. Attach any number of same-direction leaf groups in parallel.
All degrees of their parents are measured inside the new tree and in the
attachment direction. Only the largest degree is charged, once. -/
namespace BurrP1.Batch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {k : ℕ} (D : Digraph V) (T : Digraph (Fin k))

def arc {W : Type} (A : Digraph W) (b : Bool) (x y : W) :=
  if b then A.Adj x y else A.Adj y x

theorem adj {W : Type} (A : Digraph W) (b : Bool) {x y : W} (ne : x ≠ y)
    (h : arc A b x y) : (fromRel A.Adj).Adj x y := by
  apply (fromRel_adj _ _ _).mpr
  exact ⟨ne,by cases b <;> simp [arc] at h <;> tauto⟩

def Supply (S : Set (Fin k)) (c : ℕ) :=
  ∀ A : Set V, (c : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber →
    ∃ f, Piece D T S A f

theorem seed (ht : IsOrientedTree T) (x : Fin k) : Supply D T {x} 1 := by
  intro A h
  have ne : A.Nonempty := by
    by_contra no
    have c : ((fromRel D.Adj).induce A).Colorable 0 :=
      ⟨Coloring.mk (fun v => (no ⟨v.val,v.property⟩).elim)
        (fun {v} => (no ⟨v.val,v.property⟩).elim)⟩
    have : 1 ≤ (0 : ℕ) := by exact_mod_cast h.trans (chromaticNumber_le_iff_colorable.mpr c)
    omega
  obtain ⟨y,hy⟩ := ne
  refine ⟨fun _ => y,fun _ _ _ => Subsingleton.elim _ _,fun _ => hy,?_⟩
  intro u v a
  obtain rfl := Subsingleton.elim u v
  exact (ht.1 _ _ a a).elim

/-- Every embedded connected proper part is induced in the undirected shadow. -/
theorem reflect [Fintype V] {B : Set (Fin k)} {A : Set V} {f : ↥B → V}
    (ac : ∀ W : Set V, W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic)
    (small : B ≠ Set.univ) (con : ((fromRel T.Adj).induce B).Connected)
    (pf : Piece D T B A f) {u v : ↥B} (e : (fromRel D.Adj).Adj (f u) (f v)) :
    (fromRel T.Adj).Adj u.val v.val := by
  classical
  let G := (fromRel T.Adj).induce B
  let H := (fromRel D.Adj).comap f
  have sub : G ≤ H := by
    intro x y a
    change (fromRel D.Adj).Adj (f x) (f y)
    apply (fromRel_adj _ _ _).mpr
    refine ⟨fun eq => a.ne (pf.1 eq),?_⟩
    exact (((fromRel_adj _ _ _).mp (induce_adj.mp a)).2).imp (pf.2.2 x y) (pf.2.2 y x)
  have n : (Set.range f).ncard < k := by
    rw [Set.ncard_range_of_injective pf.1,Nat.card_coe_set_eq]
    have h := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr small)
    rwa [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  let F : H →g (fromRel D.Adj).induce (Set.range f) :=
    ⟨Set.rangeFactorization f, fun a => a⟩
  have tree : H.IsTree := ⟨con.mono sub,(ac _ n).comap F (fun _ _ h => pf.1 (congrArg Subtype.val h))⟩
  have back : H ≤ G := (isTree_iff_minimal_connected.mp tree).2 con sub
  exact induce_adj.mp (back (show H.Adj u v from e))

/-- Cost of discarding all vertices below degree m+1 in one direction. -/
theorem reserve [Fintype V] (b : Bool) {c m : ℕ} (hc : 0 < c) (A : Set V)
    (chi : ((c+(2*m+1) : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber) :
    ∃ W ⊆ A, (c : ℕ∞) ≤ ((fromRel D.Adj).induce W).chromaticNumber ∧
      ∀ x ∈ W, m < {y | y ∈ A ∧ arc D b x y}.ncard := by
  classical
  let N (x : V) := {y | y ∈ A ∧ arc D b x y}
  let W := {x | x ∈ A ∧ m < (N x).ncard}
  refine ⟨W,fun _ h => h.1,keepSide D hc chi ?_,fun _ h => h.2⟩
  by_contra cost
  obtain ⟨x,hx,y,hy,a,no,rev⟩ := Moving.unpaid D cost (fun x => (N x).toFinset) (by
    intro x hx
    rw [← Set.ncard_eq_toFinset_card']
    exact le_of_not_gt (fun h => hx.2 ⟨hx.1,h⟩))
  cases b
  · exact rev (Set.mem_toFinset.mpr ⟨hx.1,a⟩)
  · exact no (Set.mem_toFinset.mpr ⟨hy.1,a⟩)

variable {B U : Set (Fin k)}
def Group (b : Bool) (B U : Set (Fin k)) (m : ℕ) :=
  ∀ z ∈ U, z ∉ B → ∃ p ∈ B, arc T b p z ∧
    (∀ x ∈ U, (fromRel T.Adj).Adj z x → x = p) ∧
    {x | x ∈ U ∧ arc T b p x}.ncard ≤ m+1

theorem connectedPart (conn : ((fromRel T.Adj).induce B).Connected)
    {b m} (grp : Group T b B U m) {C} (bc : B ⊆ C) (cu : C ⊆ U) :
    ((fromRel T.Adj).induce C).Connected := by
  let G := fromRel T.Adj
  let F := (induceHomOfLE G bc).toHom
  have reach (z : ↥C) : ∃ p : ↥B, (G.induce C).Reachable z (F p) := by
    by_cases h : z.val ∈ B
    · exact ⟨⟨z.val,h⟩,.rfl⟩
    obtain ⟨p,hp,a,_⟩ := grp _ (cu z.property) h
    exact ⟨⟨p,hp⟩,Adj.reachable (induce_adj.mpr (adj T b (by rintro rfl; contradiction) a).symm)⟩
  obtain ⟨x⟩ := conn.nonempty
  let : Nonempty ↥C := ⟨F x⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨a,ha⟩ := reach u
  obtain ⟨c,hc⟩ := reach v
  exact (ha.trans (Reachable.map F (conn.preconnected a c))).trans hc.symm

theorem grow [Fintype V] {b m} (ht : IsOrientedTree T)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (ac : ∀ W : Set V, W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic)
    (conn : ((fromRel T.Adj).induce B).Connected) (grp : Group T b B U m)
    {A : Set V} {C : Set (Fin k)} (bc : B ⊆ C) (cu : C ⊆ U)
    (f : Fin k → V) (inj : Set.InjOn f C) (inside : Set.MapsTo f C A)
    (pres : ∀ x ∈ C, ∀ y ∈ C, T.Adj x y → D.Adj (f x) (f y))
    (ready : ∀ x ∈ B, m < {y | y ∈ A ∧ arc D b (f x) y}.ncard) :
    ∃ g, Piece D T U A g := by
  classical
  by_cases done : U ⊆ C
  · exact ⟨fun u => f u.val,fun x y h => Subtype.ext (inj (done x.property) (done y.property) h),
      fun x => inside (done x.property),fun x y => pres _ (done x.property) _ (done y.property)⟩
  obtain ⟨z,hz,out⟩ := Set.not_subset.mp done
  obtain ⟨p,hp,a,only,cost⟩ := grp z hz (fun h => out (bc h))
  have pf : Piece D T C A (fun i => f i.val) := ⟨
    fun x y h => Subtype.ext (inj x.property y.property h),
    fun x => inside x.property,fun x y => pres _ x.property _ y.property⟩
  have small : C ≠ Set.univ := fun h => out (by rw [h]; trivial)
  let N := {y | y ∈ A ∧ arc D b (f p) y}
  let R := {x | x ∈ C ∧ arc T b p x}
  have pay : R.ncard < m+1 := by
    refine lt_of_lt_of_le (Set.ncard_lt_ncard ?_) cost
    exact ⟨fun _ h => ⟨cu h.1,h.2⟩,fun h => out (h (show z ∈ {x | x ∈ U ∧ arc T b p x} from ⟨hz,a⟩)).1⟩
  have spare : ¬ N ⊆ f '' C := by
    intro h
    have cover : N ⊆ f '' R := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := h hy
      have e : arc D b (f p) (f x) := hy.2
      have ne : f p ≠ f x := by
        intro he
        rw [he] at e
        cases b <;> simp [arc] at e <;> exact ori _ _ e e
      have old : (fromRel T.Adj).Adj p x :=
        reflect D T ac small (connectedPart T conn grp bc cu) pf
          (u := ⟨p,bc hp⟩) (v := ⟨x,hx⟩) (adj D b ne e)
      refine ⟨x,⟨hx,?_⟩,rfl⟩
      rcases ((fromRel_adj _ _ _).mp old).2 with hpx|hxp
      · cases b
        · exact (ori _ _ (pres _ (bc hp) _ hx hpx) e).elim
        · exact hpx
      · cases b
        · exact hxp
        · exact (ori _ _ (pres _ hx _ (bc hp) hxp) e).elim
    have lo : m < N.ncard := ready _ hp
    have hi := (Set.ncard_le_ncard cover).trans Set.ncard_image_le
    omega
  obtain ⟨y,hy,unused⟩ := Set.not_subset.mp spare
  let g := Function.update f z y
  have old (x) (hx : x ∈ C) : g x = f x :=
    Function.update_of_ne (show x ≠ z from fun h => out (h ▸ hx)) _ _
  have zy : g z = y := Function.update_self ..
  have fresh (x) (hx : x ∈ C) : g x ≠ g z := by
    rw [old _ hx,zy]
    exact fun h => unused ⟨x,hx,h⟩
  have localEdge : arc D b (g p) (g z) := by rw [old _ (bc hp),zy]; exact hy.2
  refine grow ht ori ac conn grp (C := insert z C)
    (bc.trans (Set.subset_insert ..)) (Set.insert_subset hz cu) g ?_ ?_ ?_ ?_
  · rintro x (rfl|hx) w (rfl|hw) e
    · rfl
    · exact ((fresh _ hw) e.symm).elim
    · exact ((fresh _ hx) e).elim
    · rw [old _ hx,old _ hw] at e
      exact inj hx hw e
  · rintro x (rfl|hx)
    · rw [zy]; exact hy.1
    · rw [old _ hx]; exact inside hx
  · rintro x (rfl|hx) w (rfl|hw) e
    · exact (ht.1 _ _ e e).elim
    · have eq := only w (cu hw) ((fromRel_adj _ _ _).mpr
        ⟨fun h => out (h.symm ▸ hw),Or.inl e⟩)
      subst w
      cases b
      · exact localEdge
      · exact (ht.1 _ _ e a).elim
    · have eq := only x (cu hx) ((fromRel_adj _ _ _).mpr
        ⟨fun h => out (h.symm ▸ hx),Or.inr e⟩)
      subst x
      cases b
      · exact (ht.1 _ _ e a).elim
      · exact localEdge
    · rw [old _ hx,old _ hw]; exact pres _ hx _ hw e
  · intro x hx
    rw [old _ (bc hx)]
    exact ready x hx
termination_by k - C.ncard
decreasing_by
  rw [Set.ncard_insert_of_notMem out]
  have h := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr small)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  omega

/-- The increase is twice the maximum relevant degree minus one,
independently of the number of different parents. -/
theorem attach [Fintype V] {b m c} (ht : IsOrientedTree T)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (ac : ∀ W : Set V, W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic)
    (conn : ((fromRel T.Adj).induce B).Connected) (sub : B ⊆ U) (grp : Group T b B U m)
    (hc : 0 < c) (base : Supply D T B c) : Supply D T U (c+(2*m+1)) := by
  classical
  intro A chi
  obtain ⟨W,hW,cW,ready⟩ := reserve D b hc A chi
  obtain ⟨f,fi,fw,fe⟩ := base W cW
  obtain ⟨r⟩ := conn.nonempty
  let h (i : Fin k) := if hi : i ∈ B then f ⟨i,hi⟩ else f r
  refine grow D T ht ori ac conn grp (Set.Subset.refl B) sub h ?_ ?_ ?_ ?_
  · intro i hi j hj eq
    simp only [h,dif_pos hi,dif_pos hj] at eq
    exact congrArg Subtype.val (fi eq)
  · intro i hi
    simp only [h,dif_pos hi]
    exact hW (fw _)
  · intro i hi j hj e
    simp only [h,dif_pos hi,dif_pos hj]
    exact fe _ _ e
  · intro i hi
    simp only [h,dif_pos hi]
    exact ready _ (fw _)

theorem finish [Fintype V] {c : ℕ} (chi : (c : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (base : Supply D T Set.univ c) : ContainsSubdigraph D T := by
  by_cases h : (c : ℕ∞) ≤ ((fromRel D.Adj).induce Set.univ).chromaticNumber
  · obtain ⟨f,inj,_,pres⟩ := base _ h
    exact ⟨fun i => f ⟨i,trivial⟩,fun _ _ e => congrArg Subtype.val (inj e),
      fun i j => pres ⟨i,trivial⟩ ⟨j,trivial⟩⟩
  have p : 1 ≤ c := Nat.pos_of_ne_zero (by intro z; simp [z] at h)
  have lt : ((fromRel D.Adj).induce Set.univ).chromaticNumber < ((c-1 : ℕ) : ℕ∞)+1 := by
    rw [← Nat.cast_add_one,Nat.sub_add_cancel p]
    exact lt_of_not_ge h
  have col := Colorable.of_hom (induceUnivIso (fromRel D.Adj)).symm.toHom
    (chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one lt))
  have : c ≤ c-1 := by exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega

end BurrP1.Batch
#print axioms BurrP1.Batch.adj
#print axioms BurrP1.Batch.seed
#print axioms BurrP1.Batch.reflect
#print axioms BurrP1.Batch.reserve
#print axioms BurrP1.Batch.connectedPart
#print axioms BurrP1.Batch.grow
#print axioms BurrP1.Batch.attach
#print axioms BurrP1.Batch.finish

namespace BurrP1.Batch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open SimpleGraph BurrExchange
variable {V : Type} {k : ℕ} (T : Digraph (Fin k))

/-- Bottom-up certificates. A nonempty group adds one or many leaf sets
of the same orientation, paying for the largest relevant parent degree.
An optional double-star seed uses the existing BurrExchange theorem. -/
inductive Plan : Set (Fin k) → ℕ → Prop
  | single (x : Fin k) : Plan {x} 1
  | pair {S : Set (Fin k)} {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
      (e : ↥S ↪ Shape r s)
      (fits : ∀ i j : ↥S, T.Adj i.val j.val → shapeAdj true (e i) (e j)) :
      Plan S (2*(r+s)+2)
  | step {S U : Set (Fin k)} {b : Bool} {m c : ℕ}
      (prev : Plan S c) (conn : ((fromRel T.Adj).induce S).Connected)
      (sub : S ⊆ U) (grp : Group T b S U m) :
      Plan U (c+(2*m+1))

theorem valid [Fintype V] (D : Digraph V) (ht : IsOrientedTree T)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (ac : ∀ W : Set V, W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic)
    {S : Set (Fin k)} {c : ℕ} (cert : Plan T S c) :
    0 < c ∧ Supply D T S c := by
  classical
  induction cert with
  | single x => exact ⟨by decide,seed D T ht x⟩
  | @pair S r s hr hs e fits =>
    refine ⟨by omega,?_⟩
    intro A chi
    let R (x y : ↥A) := D.Adj x.val y.val
    have bound : ((2*(r+s)+1+(if true = true then 1 else 0) : ℕ) : ℕ∞) ≤
        (fromRel R).chromaticNumber := by
      unfold R
      rw [inducedShadow]
      exact chi
    obtain ⟨g,pg⟩ := realize R (choosePair R r s hr hs true bound)
    exact ⟨fun i => (g (e i)).val, fun _ _ h => e.injective (g.injective (Subtype.ext h)),
      fun _ => (g _).property,fun i j a => pg _ _ (fits i j a)⟩
  | step prev conn sub grp ih =>
    exact ⟨by omega,attach D T ht ori ac conn sub grp ih.1 ih.2⟩

/-- No induction hypothesis on Burr is required here. -/
theorem certified [Fintype V] (D : Digraph V) (ht : IsOrientedTree T)
    (ac : ∀ W : Set V, W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic)
    {c : ℕ} (cert : Plan T Set.univ c) (le : c ≤ 2*k-2)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  obtain ⟨E,o,sub,eq⟩ := orientHost D
  have h := (valid T E ht o (by rwa [eq]) cert).2
  obtain ⟨f,inj,pres⟩ := finish E T (by rw [eq]; exact (ENat.natCast_le_natCast.mpr le).trans chi) h
  exact ⟨f,inj,fun i j e => sub _ _ (pres i j e)⟩
end BurrP1.Batch
#print axioms BurrP1.Batch.valid
#print axioms BurrP1.Batch.certified
