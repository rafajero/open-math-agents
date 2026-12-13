import BurrGirth

/- BURR-P02.1.4. Spend saved colours on a transversal of short cycles.
The host may have arbitrarily many triangles. No restriction on edges
incident with the set being paid for, nor on its cardinality. -/
namespace BurrP1.Batch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ} (D : Digraph V) (T : Digraph (Fin k))

theorem payCycles (ht : IsOrientedTree T) {c h : ℕ} (pos : 0 < c)
    (p : Plan T Set.univ c) (A : Set V)
    (ac : ∀ W : Set V, W ⊆ A → W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic)
    (paid : ((fromRel D.Adj).induce Aᶜ).Colorable h)
    (chi : ((c+h : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have full : ((c+h : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce Set.univ).chromaticNumber := by
    by_contra! lt
    have hlt : ((fromRel D.Adj).induce Set.univ).chromaticNumber <
        ((c+h-1 : ℕ) : ℕ∞)+1 := by
      rw [← Nat.cast_add_one,Nat.sub_add_cancel (by omega : 1 ≤ c+h)]
      exact lt
    have col := Colorable.of_hom (induceUnivIso (fromRel D.Adj)).symm.toHom
      (chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one hlt))
    have : c+h ≤ c+h-1 := by exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    omega
  have ca := keepSide D (W:=A) pos full (by rw [show Set.univ \ A = Aᶜ by ext; simp]; exact paid)
  let E : Digraph ↥A := ⟨fun x y => D.Adj x.val y.val⟩
  have eq : fromRel E.Adj = (fromRel D.Adj).induce A := inducedShadow D A
  obtain ⟨F,ori,sub,shadow⟩ := orientHost E
  have localAc (W : Set ↥A) (hw : W.ncard < k) : ((fromRel F.Adj).induce W).IsAcyclic := by
    rw [shadow,eq]
    let Y : Set V := Subtype.val '' W
    have ys : Y ⊆ A := by rintro _ ⟨x,_,rfl⟩; exact x.property
    have ay := ac Y ys (lt_of_le_of_lt Set.ncard_image_le hw)
    let f : (((fromRel D.Adj).induce A).induce W) →g ((fromRel D.Adj).induce Y) :=
      ⟨fun z => ⟨z.val.val,z.val,z.property,rfl⟩,fun a => a⟩
    apply ay.comap f
    intro u v e
    have he : u.val.val = v.val.val := congrArg (fun z : ↥Y => z.val) e
    exact Subtype.ext (Subtype.ext he)
  have plan := (valid T F ht ori localAc p).2
  obtain ⟨f,inj,pres⟩ := finish F T (by rwa [shadow,eq]) plan
  exact ⟨fun x => (f x).val,fun _ _ e => inj (Subtype.ext e),fun _ _ e => sub _ _ (pres _ _ e)⟩

/-- Any strict saving permits all short cycles through an independent set. -/
theorem independentCycles (ht : IsOrientedTree T) {c : ℕ} (pos : 0 < c)
    (p : Plan T Set.univ c) (slack : c < 2*k-2) (A : Set V)
    (ac : ∀ W : Set V, W ⊆ A → W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic)
    (ind : ∀ x ∉ A, ∀ y ∉ A, ¬(fromRel D.Adj).Adj x y)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  apply payCycles D T ht pos p A ac (h:=1)
  · exact ⟨Coloring.mk (fun _ => 0) (fun {x y} e => (ind _ x.property _ y.property e).elim)⟩
  · exact (ENat.natCast_le_natCast.mpr slack).trans chi
end BurrP1.Batch
#print axioms BurrP1.Batch.payCycles
#print axioms BurrP1.Batch.independentCycles

namespace BurrP1.Batch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph
variable {V : Type} [Fintype V] {k : ℕ} (D : Digraph V) (T : Digraph (Fin k))
local notation "G" => (fromRel T.Adj)

/-- Two ends with same inner orientation and actual leaves always suffice.
Three such ends guarantee a pair by pigeonhole. -/
theorem twoTips {H : Set (Fin k)} {x y p q : Fin k} {b : Bool}
    (ht : IsOrientedTree T) (c : Core T Set.univ H)
    (tx : Tip G H x p) (ty : Tip G H y q) (diff : x ≠ y)
    (a : arc T b x p) (d : arc T b y q)
    (lx : ∃ z ∉ H, (G).Adj x z) (ly : ∃ z ∉ H, (G).Adj y z) :
    Cheap T Set.univ := by
  have tr : ((G).induce Set.univ).IsTree := (induceUnivIso _).isTree_iff.mpr ht.2
  by_contra no
  obtain ⟨u,hu,eu⟩ := lx
  obtain ⟨v,hv,ev⟩ := ly
  exact no (pairPeel T tr ht c tx ty diff
    ⟨u,trivial,hu,allPure T tr ht c tx no a u trivial eu⟩
    ⟨v,trivial,hv,allPure T tr ht c ty no d v trivial ev⟩)

def EndAt (H : Set (Fin k)) (x : Fin k) :=
  (∃ p, Tip G H x p) ∧ ∃ z ∉ H, (G).Adj x z

theorem branching {H : Set (Fin k)} {x y z : Fin k}
    (ht : IsOrientedTree T) (c : Core T Set.univ H)
    (tx : EndAt T H x) (ty : EndAt T H y) (tz : EndAt T H z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (A : Set V)
    (ac : ∀ W : Set V, W ⊆ A → W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic)
    (ind : ∀ u ∉ A, ∀ v ∉ A, ¬(fromRel D.Adj).Adj u v)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  obtain ⟨⟨p,hp⟩,lx⟩ := tx
  obtain ⟨⟨q,hq⟩,ly⟩ := ty
  obtain ⟨⟨r,hr⟩,lz⟩ := tz
  obtain ⟨a,ha⟩ := sign T hp.2.2.1
  obtain ⟨b,hb⟩ := sign T hq.2.2.1
  obtain ⟨e,he⟩ := sign T hr.2.2.1
  have easy : Cheap T Set.univ := by
    by_cases eq : a=b
    · subst b; exact twoTips T ht c hp hq xy ha hb lx ly
    by_cases eq' : a=e
    · subst e; exact twoTips T ht c hp hr xz ha he lx lz
    have be : b=e := by cases a <;> cases b <;> cases e <;> first | rfl | exact (eq rfl).elim | exact (eq' rfl).elim
    subst e; exact twoTips T ht c hq hr yz hb he ly lz
  obtain ⟨B,d,peel,save,n⟩ := easy
  obtain ⟨m,lt,plan⟩ := saveOne T peel save n (construct T (shapes T ht) n peel.conn)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at lt
  have positive : 0 < m := by
    have pos {U : Set (Fin k)} {n : ℕ} (h : Plan T U n) : 0 < n := by cases h <;> omega
    exact pos plan
  exact independentCycles D T ht positive plan lt A ac ind chi

end BurrP1.Batch
#print axioms BurrP1.Batch.twoTips
#print axioms BurrP1.Batch.branching
