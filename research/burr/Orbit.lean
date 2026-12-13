import LocalMove
/- BURR-P02.1.4. If p is blocked, exchange its role with that of an
interchangeable vertex. Count internal arcs only once. -/
namespace BurrP1.Batch.LocalMove
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {k : ℕ} (D : Digraph V) (T : Digraph (Fin k))

/-- If every point of X needs at least r internal neighbours in
the same direction, then X has at least 2r+1 points. -/
theorem pressure (b : Bool) (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (X : Finset V) (ne : X.Nonempty) {r : ℕ}
    (pay : ∀ x ∈ X, r ≤ (X.filter (arc D b x)).card) :
    2*r < X.card := by
  classical
  let F (x) := X.filter (arc D b x)
  let R (x) := X.filter fun y => arc D b y x
  have sum : ∑ x ∈ X, (F x).card = ∑ x ∈ X, (R x).card := by
    simp only [F,R,card_filter]
    exact sum_comm
  have anti (u v) (h : arc D b u v) (g : arc D b v u) : False := by
    cases b <;> exact ori _ _ h g
  by_contra! no
  have more : ∑ x ∈ X, (R x).card < ∑ x ∈ X, (F x).card := by
    apply sum_lt_sum_of_nonempty ne
    intro x hx
    have dis : Disjoint (F x) (R x) :=
      disjoint_left.mpr fun y hy hz => anti x y (mem_filter.mp hy).2 (mem_filter.mp hz).2
    have sub : F x ∪ R x ⊆ X.erase x := by
      intro y hy
      rcases mem_union.mp hy with a|a
      · obtain ⟨m,e⟩ := mem_filter.mp a
        exact mem_erase.mpr ⟨by rintro rfl; exact anti _ _ e e,m⟩
      · obtain ⟨m,e⟩ := mem_filter.mp a
        exact mem_erase.mpr ⟨by rintro rfl; exact anti _ _ e e,m⟩
    have le := card_le_card sub
    rw [card_union_of_disjoint dis] at le
    have := card_erase_add_one hx
    have lo : r ≤ (F x).card := pay x hx
    omega
  exact more.ne sum.symm

/-- g can move the parent. All old positions remain occupied,
so no reserve or incident arc is lost. -/
theorem orbit [Fintype V] {A : Set V} {b : Bool} {m t : ℕ} {B C : Set (Fin k)} {f : Fin k → V}
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (p : Fin k)
    (X : Finset V) (ne : X.Nonempty) (small : X.card ≤ 2*(m+1-t))
    (roles : ∀ x ∈ X, ∃ g, State D T A b m B C g ∧ g p = x ∧ g '' C = f '' C)
    (hp : p ∈ B)
    (few : ∀ x ∈ X, {y | y ∈ f '' C ∧ y ∉ X ∧ arc D b x y}.ncard ≤ t) :
    ∃ g, State D T A b m B C g ∧ g '' C = f '' C ∧
      ∃ y ∈ A, arc D b (g p) y ∧ y ∉ g '' C := by
  classical
  by_contra! blocked
  apply (pressure D b ori X ne (r:=m+1-t) ?_).not_ge small
  intro x hx
  obtain ⟨g,hg,e,eq⟩ := roles _ hx
  have lo := hg.2.2.2 p hp
  unfold Ready at lo
  rw [e] at lo
  let O := {y | y ∈ f '' C ∧ y ∉ X ∧ arc D b x y}
  let I := X.filter (arc D b x)
  have sub : {y | y ∈ A ∧ arc D b x y} ⊆ (↑I : Set V) ∪ O := by
    intro y hy
    by_cases h : y ∈ X
    · exact Or.inl (mem_filter.mpr ⟨h,hy.2⟩)
    have used := blocked g hg eq y hy.1 (by rw [e]; exact hy.2)
    rw [eq] at used
    exact Or.inr ⟨used,h,hy.2⟩
  have hi := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset] at hi
  have out : O.ncard ≤ t := few x hx
  change m+1-t ≤ I.card
  omega

theorem permute {A : Set V} {b : Bool} {m : ℕ} {B C : Set (Fin k)} {f : Fin k → V}
    (s : State D T A b m B C f) (σ : Equiv.Perm (Fin k))
    (core : ∀ i, σ i ∈ C ↔ i ∈ C) (quota : ∀ i ∈ B, σ i ∈ B)
    (links : ∀ i ∈ C, ∀ j ∈ C, T.Adj i j → T.Adj (σ i) (σ j)) :
    State D T A b m B C (f ∘ σ) ∧ (f ∘ σ) '' C = f '' C := by
  refine ⟨⟨fun i hi j hj e => σ.injective (s.1 ((core i).mpr hi) ((core j).mpr hj) e),
    fun i hi => s.2.1 ((core i).mpr hi),
    fun i hi j hj a => s.2.2.1 _ ((core i).mpr hi) _ ((core j).mpr hj) (links _ hi _ hj a),
    fun i h => s.2.2.2 _ (quota _ h)⟩,?_⟩
  ext y
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,(core i).mpr h,rfl⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨σ.symm i,(core _).mp (by simpa),by simp⟩
end BurrP1.Batch.LocalMove
#print axioms BurrP1.Batch.LocalMove.pressure
#print axioms BurrP1.Batch.LocalMove.orbit
#print axioms BurrP1.Batch.LocalMove.permute

namespace BurrP1.Batch.LocalMove.Flexible
open SimpleGraph BurrExchange
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open scoped Classical
variable {V : Type} {k : ℕ} (D : Digraph V) (T : Digraph (Fin k))

/-- At each actual obstruction the occupant or parent can move, or a set
of possible images of the parent passes the internal arc count.
The second alternative does not require preserving the parent's image. -/
def Repair :=
  ∀ (A : Set V) (b : Bool) (m : ℕ) (B C : Set (Fin k)) (f : Fin k → V),
    B ⊆ C → C ≠ Set.univ → ((fromRel T.Adj).induce C).Connected →
    State D T A b m B C f →
    ∀ p ∈ B, ∀ z ∉ C, arc T b p z → {y | y ∈ A ∧ arc D b (f p) y} ⊆ f '' C →
    ∀ w ∈ C, ¬ (fromRel T.Adj).Adj p w → arc D b (f p) (f w) →
    (∃ y ∈ A, y ∉ f '' C ∧
      (∀ i ∈ C, (T.Adj w i → D.Adj y (f i)) ∧ (T.Adj i w → D.Adj (f i) y)) ∧
      (w ∈ B → Ready D A b m y) ) ∨
    (∃ y ∈ A, y ∉ f '' C ∧
      (∀ i ∈ C, (T.Adj p i → D.Adj y (f i)) ∧ (T.Adj i p → D.Adj (f i) y)) ∧
      Ready D A b m y ∧
      {u | u ∈ f '' (C \ {p}) ∧ arc D b y u}.ncard < {u | u ∈ A ∧ arc D b y u}.ncard) ∨
    (∃ (X : Finset V) (t : ℕ), X.Nonempty ∧ X.card ≤ 2*(m+1-t) ∧
      (∀ x ∈ X, ∃ g, State D T A b m B C g ∧ g p = x ∧ g '' C = f '' C) ∧
      (∀ x ∈ X, {y | y ∈ f '' C ∧ y ∉ X ∧ arc D b x y}.ncard ≤ t))

variable {B U : Set (Fin k)}
theorem grow [Fintype V] {b m} (ht : IsOrientedTree T)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (ac : Repair D T)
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

      rcases ac A b m B C f bc small
        (connectedPart T conn grp bc cu) cur p hp z out a h x hx no e with
        ⟨w,hw,unused,links,quota⟩ | ⟨w,hw,unused,links,degree,limit⟩ | ⟨X,t,ne,sz,roles,few⟩
      · obtain ⟨ok,free⟩ := relocate D T ht cur hx hw unused links quota
        have diff : p ≠ x := by
          rintro rfl
          cases b <;> exact ori _ _ e e
        refine ⟨_,ok,f x,⟨hv.1,?_⟩,free⟩
        rw [Function.update_of_ne diff]
        exact e
      · obtain ⟨ok,_⟩ := relocate D T ht cur (bc hp) hw unused links (fun _ => degree)
        let Q := {u | u ∈ A ∧ arc D b w u}
        let R' := {u | u ∈ f '' (C \ {p}) ∧ arc D b w u}
        have miss : ¬ Q ⊆ R' := fun sub => (show R'.ncard < Q.ncard from limit).not_ge (Set.ncard_le_ncard sub)
        obtain ⟨u,hu,nr⟩ := Set.not_subset.mp miss
        refine ⟨_,ok,u,⟨hu.1,by rw [Function.update_self]; exact hu.2⟩,?_⟩
        rintro ⟨i,hi,eq⟩
        by_cases ip : i=p
        · subst i
          rw [Function.update_self] at eq
          have loop := hu.2
          rw [← eq] at loop
          cases b <;> exact ori _ _ loop loop
        rw [Function.update_of_ne ip] at eq
        exact nr ⟨⟨i,⟨hi,ip⟩,eq⟩,hu.2⟩
      · obtain ⟨g,hg,_,w,hw,step,fresh⟩ := orbit D T ori p X ne sz roles hp few
        exact ⟨g,hg,w,⟨hw,step⟩,fresh⟩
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
    (ac : Repair D T)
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
    (ac : Repair D T)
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

theorem viaRepair [Fintype V] (ht : IsOrientedTree T) (hk : 2 ≤ k)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (esc : Repair D T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  have n : (Set.univ : Set (Fin k)).ncard = k := by simp [Set.ncard_univ]
  have conn := ht.2.connected.map (induceUnivIso _).symm.toHom (induceUnivIso _).symm.surjective
  obtain ⟨c,h,p⟩ := construct T (shapes T ht) (by rwa [n]) conn
  rw [n] at h
  exact finish D T ((ENat.natCast_le_natCast.mpr h).trans chi) (valid T D ht ori esc p).2

end BurrP1.Batch.LocalMove.Flexible
#print axioms BurrP1.Batch.LocalMove.Flexible.grow
#print axioms BurrP1.Batch.LocalMove.Flexible.attach
#print axioms BurrP1.Batch.LocalMove.Flexible.valid
#print axioms BurrP1.Batch.LocalMove.Flexible.viaRepair
