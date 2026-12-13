import BurrCut
import Boundary

/- BURR-P02.1. Reuse rootCost (BurrCut) and chargedExtension (Boundary).
The induction hypothesis is explicit. No prescribed partition of the host.
"bills" count just the neighbours that could fold onto the joining edge.
The final theorem needs no undirected cycle shorter than k, expressed by
acyclicity of all induced subgraphs on fewer than k vertices. -/
namespace BurrP1.Moving
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph Finset
open scoped Classical
variable {V : Type} (D : Digraph V) {k : ℕ} (T : Digraph (Fin k))

def Smaller (k : ℕ) : Prop :=
  ∀ m < k, 2 ≤ m → ∀ (U : Type) [Fintype U] (E : Digraph U),
    ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber →
    ∀ F : Digraph (Fin m), IsOrientedTree F → ContainsSubdigraph E F

theorem nested [Fintype V] {a b q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (sz : a+b=k)
    (ih : Smaller k) (S : Set (Fin k)) (card : S.ncard = a) (i : ↥S) (j : ↥Sᶜ)
    (ht : IsOrientedTree T)
    (chi : ((2*k-5+q : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ¬ ((fromRel D.Adj).induce (Roots D T Sᶜ (Roots D T S Set.univ i) j)).Colorable q := by
  let X := Roots D T S Set.univ i
  have rest : Sᶜ.ncard = b := by
    rw [Set.ncard_compl S,Nat.card_eq_fintype_card,Fintype.card_fin]; omega
  have big : ((2*a-2+(2*b-3+q) : ℕ) : ℕ∞) ≤
      ((fromRel D.Adj).induce Set.univ).chromaticNumber := by
    rw [show 2*a-2+(2*b-3+q) = 2*k-5+q by omega]
    by_contra! lt
    let n := 2*k-5+q
    have le : ((fromRel D.Adj).induce Set.univ).chromaticNumber < ((n-1 : ℕ) : ℕ∞)+1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (show 1 ≤ n by unfold n; omega)]
      exact lt
    have h := chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one le)
    have c := Colorable.of_hom (induceUnivIso (fromRel D.Adj)).symm.toHom h
    have : 2*k-5+q ≤ n-1 := by exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr c)
    unfold n at this; omega
  have nx := rootCost D T ha (by omega) ih _ S card i big ht
  apply rootCost D T hb (by omega) ih X Sᶜ rest j _ ht
  by_contra! lt
  apply nx
  apply chromaticNumber_le_iff_colorable.mp
  apply Order.le_of_lt_add_one
  rw [← Nat.cast_add_one, show 2*b-3+q+1=2*b-2+q by omega]
  exact lt

/-- A graph too expensive to colour has an edge not charged to an endpoint. -/
theorem unpaid [Fintype V] {Y : Set V} {m : ℕ}
    (cost : ¬ ((fromRel D.Adj).induce Y).Colorable (2*m+1))
    (bill : V → Finset V) (budget : ∀ x ∈ Y, (bill x).card ≤ m) :
    ∃ x ∈ Y, ∃ y ∈ Y, D.Adj x y ∧ y ∉ bill x ∧ x ∉ bill y := by
  classical
  by_contra! h
  have pay (x y : V) (hx : x ∈ Y) (hy : y ∈ Y) (e : D.Adj x y) :
      y ∈ bill x ∨ x ∈ bill y := or_iff_not_imp_left.mpr (h x hx y hy e)
  obtain ⟨g,_,pg⟩ := BurrBoundary.chargedExtension (fromRel D.Adj)
    (B := Y.toFinset) (F := ∅) (by simp) bill (by simpa using budget)
    (by
      intro x hx y hy e
      simp only [Set.mem_toFinset] at hx hy
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact pay x y hx hy a
      · exact (pay y x hy hx a).symm)
    (by simp) (fun _ => ⟨0,by omega⟩) (by simp)
  apply cost
  refine ⟨Coloring.mk (fun x => g x.val) ?_⟩
  intro x y e
  exact pg x.val (by simp) y.val (by simp) e

variable {S : Set (Fin k)}

/-- No backtracking across the joint. The two pieces can still meet farther out. -/
def Free (i : ↥S) (j : ↥Sᶜ) (f : ↥S → V) (g : ↥Sᶜ → V) : Prop :=
  D.Adj (f i) (g j) ∧
  (∀ u : ↥S, T.Adj i.val u.val → f u ≠ g j) ∧
  (∀ v : ↥Sᶜ, T.Adj v.val j.val → g v ≠ f i)

theorem chooseFree [Fintype V] {m : ℕ} (i : ↥S) (j : ↥Sᶜ)
    (cost : ¬ ((fromRel D.Adj).induce (Roots D T Sᶜ (Roots D T S Set.univ i) j)).Colorable (2*m+1))
    (thin : (univ.filter (fun u : ↥S => T.Adj i.val u.val)).card +
            (univ.filter (fun v : ↥Sᶜ => T.Adj v.val j.val)).card ≤ m) :
    ∃ f g, Piece D T S Set.univ f ∧ Piece D T Sᶜ Set.univ g ∧ Free D T i j f g := by
  classical
  let X := Roots D T S Set.univ i
  let Y := Roots D T Sᶜ X j
  have reps (x : ↥Y) : ∃ f g, Piece D T S Set.univ f ∧ Piece D T Sᶜ Set.univ g ∧
      f i = x.val ∧ g j = x.val := by
    obtain ⟨g,hg,eq⟩ := x.property
    obtain ⟨f,hf,ex⟩ := hg.2.1 j
    exact ⟨f,g,hf,⟨hg.1,fun _ => trivial,hg.2.2⟩,ex.trans eq,eq⟩
  choose f g rep using reps
  let L := univ.filter fun u : ↥S => T.Adj i.val u.val
  let R := univ.filter fun v : ↥Sᶜ => T.Adj v.val j.val
  let bill (x : V) := if h : x ∈ Y then L.image (f ⟨x,h⟩) ∪ R.image (g ⟨x,h⟩) else ∅
  have cap : ∀ x ∈ Y, (bill x).card ≤ m := by
    intro x hx
    simp only [bill,dif_pos hx]
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans thin)
  obtain ⟨x,hx,y,hy,e,ex,ey⟩ := unpaid D cost bill cap
  change x ∈ Y at hx
  change y ∈ Y at hy
  simp only [bill,dif_pos hx] at ex
  simp only [bill,dif_pos hy] at ey
  obtain ⟨hf,_,fx,_⟩ := rep ⟨x,hx⟩
  obtain ⟨_,hg,_,gy⟩ := rep ⟨y,hy⟩
  refine ⟨_,_,hf,hg,?_⟩
  unfold Free
  rw [fx,gy]
  exact ⟨e,fun u a eq => ex (mem_union_left _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,a⟩,eq⟩)),
    fun v a eq => ey (mem_union_right _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,a⟩,eq⟩))⟩

/-- Reachability through a copy whose internal arcs never use the marked arc.
Antisymmetry of D rules out use in the opposite direction. -/
theorem avoid {U : Set (Fin k)} (conn : ((fromRel T.Adj).induce U).Preconnected)
    (oriented : ∀ x y, D.Adj x y → ¬D.Adj y x)
    {f : ↥U → V} (pf : Piece D T U Set.univ f)
    {W : Set V} (inW : ∀ u, f u ∈ W) {x y : ↥W} (xy : D.Adj x.val y.val)
    (safe : ∀ u v : ↥U, T.Adj u.val v.val → f u = x.val → f v ≠ y.val)
    (p q : ↥U) :
    (((fromRel D.Adj).induce W).deleteEdges {s(x,y)}).Reachable
       ⟨f p,inW p⟩ ⟨f q,inW q⟩ := by
  let H := ((fromRel D.Adj).induce W).deleteEdges {s(x,y)}
  let F (u : ↥U) : ↥W := ⟨f u,inW u⟩
  have step (u v : ↥U) (a : T.Adj u.val v.val) : H.Adj (F u) (F v) := by
    have e := pf.2.2 u v a
    apply deleteEdges_adj.mpr
    constructor
    · apply induce_adj.mpr
      apply (fromRel_adj _ _ _).mpr
      exact ⟨fun h => oriented _ _ e (by change f u = f v at h; rw [h] at e ⊢; exact e),Or.inl e⟩
    · intro eq
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with ⟨u',v'⟩|⟨u',v'⟩
      · exact safe u v a (congrArg Subtype.val u') (congrArg Subtype.val v')
      · apply oriented _ _ xy
        rw [← v',← u']
        exact e
  let h : ((fromRel T.Adj).induce U) →g H := ⟨F,by
    intro u v huv
    rcases ((fromRel_adj _ _ _).mp (induce_adj.mp huv)).2 with a|a
    · exact step u v a
    · exact (step v u a).symm⟩
  exact Reachable.map h (conn p q)

/-- A remaining collision puts the bridge on a cycle using fewer than k images. -/
theorem separate [Fintype V] (oriented : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (ac : ∀ W : Set V, W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic)
    (lc : ((fromRel T.Adj).induce S).Preconnected)
    (rc : ((fromRel T.Adj).induce Sᶜ).Preconnected)
    {i : ↥S} {j : ↥Sᶜ} {f : ↥S → V} {g : ↥Sᶜ → V}
    (pf : Piece D T S Set.univ f) (pg : Piece D T Sᶜ Set.univ g) (free : Free D T i j f g) :
    Disjoint (Set.range f) (Set.range g) := by
  classical
  rw [Set.disjoint_left]
  rintro _ ⟨u,rfl⟩ ⟨v,eq⟩
  let W := Set.range f ∪ Set.range g
  have fw (a) : f a ∈ W := Or.inl ⟨a,rfl⟩
  have gw (a) : g a ∈ W := Or.inr ⟨a,rfl⟩
  have small : W.ncard < k := by
    have n : 0 < (Set.range f ∩ Set.range g).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,⟨u,rfl⟩,⟨v,eq⟩⟩
    have c := Set.ncard_union_add_ncard_inter (Set.range f) (Set.range g)
    rw [Set.ncard_range_of_injective pf.1,Set.ncard_range_of_injective pg.1,
        Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_compl S,
        Nat.card_eq_fintype_card,Fintype.card_fin] at c
    have z := Set.ncard_le_card S
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at z
    unfold W
    omega
  let x : ↥W := ⟨f i,fw i⟩
  let y : ↥W := ⟨g j,gw j⟩
  have a : D.Adj x.val y.val := free.1
  have neq : x.val ≠ y.val := by
    intro h
    apply oriented _ _ a
    rw [h] at a ⊢
    exact a
  have adj : ((fromRel D.Adj).induce W).Adj x y :=
    induce_adj.mpr ((fromRel_adj _ _ _).mpr ⟨neq,Or.inl a⟩)
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp (ac W small) adj)
  have p := avoid D T lc oriented pf fw (x := x) (y := y) a (by
    intro w z h e
    have r : w = i := pf.1 e
    subst w
    exact free.2.1 z h) i u
  have q := avoid D T rc oriented pg gw (x := x) (y := y) a (by
    intro w z h e t
    have r : z = j := pg.1 t
    subst z
    exact free.2.2 w h e) v j
  have r : (⟨g v,gw v⟩ : ↥W) = ⟨f u,fw u⟩ := Subtype.ext eq
  rw [r] at q
  exact p.trans q

/-- A bridge with m possible local folds costs 2m additional colours.
Here no side of the host has been fixed in advance. -/
theorem movingBridge [Fintype V] {a b m : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (sz : a+b=k)
    (ih : Smaller k) (card : S.ncard = a)
    (lc : ((fromRel T.Adj).induce S).Preconnected)
    (rc : ((fromRel T.Adj).induce Sᶜ).Preconnected)
    (down : ∀ i j, T.Adj i j → j ∈ S → i ∈ S)
    (i : ↥S) (j : ↥Sᶜ)
    (unique : ∀ u : ↥S, ∀ v : ↥Sᶜ, T.Adj u.val v.val → u = i ∧ v = j)
    (thin : (univ.filter (fun u : ↥S => T.Adj i.val u.val)).card +
            (univ.filter (fun v : ↥Sᶜ => T.Adj v.val j.val)).card ≤ m)
    (ht : IsOrientedTree T)
    (chi : ((2*k-4+2*m : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (ac : ∀ W : Set V, W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic) :
    ContainsSubdigraph D T := by
  obtain ⟨E,ori,sub,shadow⟩ := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3.orientHost D
  have c : ((2*k-5+(2*m+1) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rwa [shadow, show 2*k-5+(2*m+1)=2*k-4+2*m by omega]
  have ok := nested E T ha hb sz ih S card i j ht c
  obtain ⟨f,g,pf,pg,free⟩ := chooseFree E T i j ok thin
  have sep := separate E T ori (by rwa [shadow]) lc rc pf pg free
  have l : Piece E T S (Set.range f) f := ⟨pf.1,fun u => ⟨u,rfl⟩,pf.2.2⟩
  have r : Piece E T Sᶜ (Set.range g) g := ⟨pg.1,fun u => ⟨u,rfl⟩,pg.2.2⟩
  have cross : Cross E T S f g := by
    intro u v e
    obtain ⟨rfl,rfl⟩ := unique u v e
    exact free.1
  obtain ⟨h,inj,pres⟩ := glueCut E T sep down l r cross
  exact ⟨h,inj,fun u v e => sub _ _ (pres u v e)⟩

end BurrP1.Moving
#print axioms BurrP1.Moving.nested
#print axioms BurrP1.Moving.unpaid
#print axioms BurrP1.Moving.chooseFree
#print axioms BurrP1.Moving.avoid
#print axioms BurrP1.Moving.separate
#print axioms BurrP1.Moving.movingBridge
