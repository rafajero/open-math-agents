import BurrGirth
/- BURR-P02.1.4. Local changes of a partial embedding, not deletion
of all short cycles. The reserve must survive a move at an old parent. -/
namespace BurrP1.Batch.LocalMove
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open SimpleGraph BurrExchange
open scoped Classical
variable {V : Type} {k : ℕ} (D : Digraph V) (T : Digraph (Fin k))

def Ready (A : Set V) (b : Bool) (m : ℕ) (x : V) :=
  m < {y | y ∈ A ∧ arc D b x y}.ncard

def State (A : Set V) (b : Bool) (m : ℕ) (B C : Set (Fin k)) (f : Fin k → V) :=
  Set.InjOn f C ∧ Set.MapsTo f C A ∧
  (∀ i ∈ C, ∀ j ∈ C, T.Adj i j → D.Adj (f i) (f j)) ∧
  ∀ x ∈ B, Ready D A b m (f x)

/-- Replacing a single occupant frees its old position, preserving
every incident arc and the degree quota of all old parents. -/
theorem relocate (ht : IsOrientedTree T) {A : Set V} {b : Bool} {m : ℕ}
    {B C : Set (Fin k)} {f : Fin k → V} (s : State D T A b m B C f)
    {w : Fin k} (hw : w ∈ C) {y : V} (hy : y ∈ A) (fresh : y ∉ f '' C)
    (links : ∀ i ∈ C, (T.Adj w i → D.Adj y (f i)) ∧ (T.Adj i w → D.Adj (f i) y))
    (quota : w ∈ B → Ready D A b m y) :
    State D T A b m B C (Function.update f w y) ∧
      f w ∉ (Function.update f w y) '' C := by
  let g := Function.update f w y
  have old (i) (e : i ≠ w) : g i = f i := Function.update_of_ne e _ _
  have new : g w = y := Function.update_self ..
  have ne (i) (h : i ∈ C) : f i ≠ y := fun e => fresh ⟨_,h,e⟩
  change State D T A b m B C g ∧ f w ∉ g '' C
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi j hj eq
    by_cases a : i=w <;> by_cases d : j=w
    · exact a.trans d.symm
    · rw [a,new,old _ d] at eq; exact (ne _ hj eq.symm).elim
    · rw [d,new,old _ a] at eq; exact (ne _ hi eq).elim
    · rw [old _ a,old _ d] at eq; exact s.1 hi hj eq
  · intro i h
    by_cases e : i=w
    · rwa [e,new]
    rw [old _ e]; exact s.2.1 h
  · intro i hi j hj a
    by_cases e : i=w <;> by_cases d : j=w
    · rw [e,d] at a; exact (ht.1 _ _ a a).elim
    · subst i; rw [new,old _ d]; exact (links _ hj).1 a
    · subst j; rw [old _ e,new]; exact (links _ hi).2 a
    · rw [old _ e,old _ d]; exact s.2.2.1 _ hi _ hj a
  · intro i h
    by_cases e : i=w
    · subst i; rw [new]; exact quota h
    rw [old _ e]; exact s.2.2.2 _ h
  · rintro ⟨i,h,eq⟩
    by_cases e : i=w
    · rw [e,new] at eq; exact ne _ hw eq.symm
    rw [old _ e] at eq; exact e (s.1 h hw eq)

/-- Called only when the active parent's entire pool is occupied.
The parent p and occupant w are not neighbours in the tree. -/
def Escape :=
  ∀ (A : Set V) (b : Bool) (m : ℕ) (B C : Set (Fin k)) (f : Fin k → V),
    B ⊆ C → C ≠ Set.univ → ((fromRel T.Adj).induce C).Connected →
    State D T A b m B C f →
    ∀ p ∈ B, ∀ z ∉ C, arc T b p z → {y | y ∈ A ∧ arc D b (f p) y} ⊆ f '' C →
    ∀ w ∈ C, ¬ (fromRel T.Adj).Adj p w → arc D b (f p) (f w) →
    ∃ g, State D T A b m B C g ∧ g p = f p ∧ f w ∉ g '' C

variable {B U : Set (Fin k)}
theorem grow [Fintype V] {b m} (ht : IsOrientedTree T)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (ac : Escape D T)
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

  have cur : State D T A b m B C f := ⟨inj,inside,pres,ready⟩
  have free : ∃ g, State D T A b m B C g ∧
      ∃ y, (y ∈ A ∧ arc D b (g p) y) ∧ y ∉ g '' C := by
    by_cases h : N ⊆ f '' C
    · have lo : m < N.ncard := ready _ hp
      have miss : ¬ N ⊆ f '' R := by
        intro cover
        have hi := (Set.ncard_le_ncard cover).trans Set.ncard_image_le
        omega
      obtain ⟨v,hv,nv⟩ := Set.not_subset.mp miss
      obtain ⟨x,hx,rfl⟩ := h hv
      have e : arc D b (f p) (f x) := hv.2
      have no : ¬ (fromRel T.Adj).Adj p x := by
        intro old
        apply nv
        refine ⟨x,⟨hx,?_⟩,rfl⟩
        rcases ((fromRel_adj _ _ _).mp old).2 with hpx|hxp
        · cases b
          · exact (ori _ _ (pres _ (bc hp) _ hx hpx) e).elim
          · exact hpx
        · cases b
          · exact hxp
          · exact (ori _ _ (pres _ hx _ (bc hp) hxp) e).elim

      obtain ⟨g,hg,eq,vacant⟩ := ac A b m B C f bc small
        (connectedPart T conn grp bc cu) cur p hp z out a h x hx no e
      exact ⟨g,hg,f x,⟨hv.1,by rwa [eq]⟩,vacant⟩
    obtain ⟨y,hy,no⟩ := Set.not_subset.mp h
    exact ⟨f,cur,y,hy,no⟩
  clear pf cur pay cost R N ready pres inside inj f
  obtain ⟨f,⟨inj,inside,pres,ready⟩,y,hy,unused⟩ := free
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
    (ac : Escape D T)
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

theorem valid [Fintype V] (D : Digraph V) (ht : IsOrientedTree T)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (ac : Escape D T)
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

theorem viaEscape [Fintype V] (ht : IsOrientedTree T) (hk : 2 ≤ k)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (esc : Escape D T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  have n : (Set.univ : Set (Fin k)).ncard = k := by simp [Set.ncard_univ]
  have conn := ht.2.connected.map (induceUnivIso _).symm.toHom (induceUnivIso _).symm.surjective
  obtain ⟨c,h,p⟩ := construct T (shapes T ht) (by rwa [n]) conn
  rw [n] at h
  exact finish D T ((ENat.natCast_le_natCast.mpr h).trans chi) (valid T D ht ori esc p).2

/-- Checkable local alternative: a vertex outside the partial copy can
take over all incident arcs, and if needed the reserve obligation. -/
def CanMove :=
  ∀ (A : Set V) (b : Bool) (m : ℕ) (B C : Set (Fin k)) (f : Fin k → V),
    B ⊆ C → C ≠ Set.univ → ((fromRel T.Adj).induce C).Connected →
    State D T A b m B C f →
    ∀ p ∈ B, ∀ z ∉ C, arc T b p z → {y | y ∈ A ∧ arc D b (f p) y} ⊆ f '' C →
    ∀ w ∈ C, ¬ (fromRel T.Adj).Adj p w → arc D b (f p) (f w) →
    ∃ y ∈ A, y ∉ f '' C ∧
      (∀ i ∈ C, (T.Adj w i → D.Adj y (f i)) ∧ (T.Adj i w → D.Adj (f i) y)) ∧
      (w ∈ B → Ready D A b m y)

theorem viaMove [Fintype V] (ht : IsOrientedTree T) (hk : 2 ≤ k)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (can : CanMove D T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  apply viaEscape D T ht hk ori _ chi
  intro A b m B C f bc small conn s p hp z hz pending stuck w hw chord e
  obtain ⟨y,hy,fresh,links,quota⟩ := can A b m B C f bc small conn s p hp z hz pending stuck w hw chord e
  obtain ⟨ok,free⟩ := relocate D T ht s hw hy fresh links quota
  have ne : p ≠ w := by
    rintro rfl
    cases b <;> exact ori _ _ e e
  exact ⟨_,ok,Function.update_of_ne ne _ _,free⟩

/-- Mixed vertices have both incoming and outgoing edges. -/
def Mixed {X : Type} (R : X → X → Prop) : Set X :=
  {v | ∃ u w, R u v ∧ R v w}

/-- Forbid only short cyclic subgraphs that can be supported on at
most r mixed vertices. Subgraphs here need not be induced. -/
def SparseMixed (n r : ℕ) :=
  ∀ (X : Type) [Fintype X] (R : X → X → Prop) (f : X → V),
    Fintype.card X < n → Function.Injective f →
    (∀ u v, R u v → D.Adj (f u) (f v)) →
    (Mixed R).ncard ≤ r → (fromRel R).IsAcyclic

theorem mixedBound [Fintype V] (ht : IsOrientedTree T) (hk : 2 ≤ k)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (ac : SparseMixed D k ((Mixed T.Adj).ncard+1))
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  apply viaEscape D T ht hk ori _ chi
  intro A b m B C f bc small conn s p hp z hz pending stuck w hw chord e
  exfalso
  let R (i j : ↥C) := T.Adj i.val j.val ∨
    (if b then i.val=p ∧ j.val=w else i.val=w ∧ j.val=p)
  have map (u v : ↥C) (a : R u v) : D.Adj (f u.val) (f v.val) := by
    rcases a with a|a
    · exact s.2.2.1 _ u.property _ v.property a
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at a <;> rw [a.1,a.2] <;> exact e
  have count : (Mixed R).ncard ≤ (Mixed T.Adj).ncard+1 := by
    refine le_trans (Set.ncard_le_ncard_of_injOn Subtype.val (t:=insert w (Mixed T.Adj)) ?_
      Subtype.val_injective.injOn) (Set.ncard_insert_le _ _)
    rintro v ⟨i,j,a,h⟩
    by_cases eq : v.val=w
    · exact .inl eq
    right
    cases b
    · have a' : T.Adj i.val v.val ∨ i.val=w ∧ v.val=p := a
      have h' : T.Adj v.val j.val ∨ v.val=w ∧ j.val=p := h
      have hv := h'.resolve_right (fun f => eq f.1)
      rcases a' with old|extra
      · exact ⟨_,_,old,hv⟩
      exact ⟨z,_,by rw [extra.2]; exact pending,hv⟩
    · have a' : T.Adj i.val v.val ∨ i.val=p ∧ v.val=w := a
      have h' : T.Adj v.val j.val ∨ v.val=p ∧ j.val=w := h
      have iv := a'.resolve_right (fun f => eq f.2)
      rcases h' with old|extra
      · exact ⟨_,_,iv,old⟩
      exact ⟨_,z,iv,by rw [extra.1]; exact pending⟩
  have sz := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr small)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at sz
  have forest := ac ↥C R (fun i => f i.val) (by rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq])
    (fun u v h => Subtype.ext (s.1 u.property v.property h)) map count
  have sub : (fromRel T.Adj).induce C ≤ fromRel R := by
    intro u v a
    refine (fromRel_adj _ _ _).mpr ⟨a.ne,?_⟩
    exact (((fromRel_adj _ _ _).mp (induce_adj.mp a)).2).imp Or.inl Or.inl
  have tree : (fromRel R).IsTree := ⟨conn.mono sub,forest⟩
  have back : fromRel R ≤ (fromRel T.Adj).induce C :=
    (isTree_iff_minimal_connected.mp tree).2 conn sub
  have diff : p ≠ w := by
    rintro rfl
    cases b <;> exact ori _ _ e e
  apply chord
  apply (induce_adj (G:=fromRel T.Adj) (s:=C) (u:=⟨p,bc hp⟩) (v:=⟨w,hw⟩)).mp
  apply back
  refine (fromRel_adj _ _ _).mpr ⟨fun h => diff (congrArg Subtype.val h),?_⟩
  cases b
  · exact .inr (.inr ⟨rfl,rfl⟩)
  · exact .inl (.inr ⟨rfl,rfl⟩)
end BurrP1.Batch.LocalMove
#print axioms BurrP1.Batch.LocalMove.relocate
#print axioms BurrP1.Batch.LocalMove.grow
#print axioms BurrP1.Batch.LocalMove.attach
#print axioms BurrP1.Batch.LocalMove.valid
#print axioms BurrP1.Batch.LocalMove.viaEscape
#print axioms BurrP1.Batch.LocalMove.viaMove
#print axioms BurrP1.Batch.LocalMove.mixedBound
