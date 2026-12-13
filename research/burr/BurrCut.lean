import BurrP1B
/- BURR-P02. Import BurrP1B from research/burr at 943b3b4.
The construction reuses forest_part and the colouring argument of keep_chi.
No completeness of the cut is assumed. -/
namespace BurrP1
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open SimpleGraph Finset
open scoped Classical
variable {V : Type} (D : Digraph V) {k : ℕ} (T : Digraph (Fin k))

def Piece (S : Set (Fin k)) (A : Set V) (f : ↥S → V) :=
  Function.Injective f ∧ (∀ i, f i ∈ A) ∧
  ∀ i j, T.Adj i.val j.val → D.Adj (f i) (f j)

def Cross (S : Set (Fin k)) (f : ↥S → V) (g : ↥Sᶜ → V) :=
  ∀ i j, T.Adj i.val j.val → D.Adj (f i) (g j)

theorem glueCut {S : Set (Fin k)} {A B : Set V} (dis : Disjoint A B)
    (down : ∀ i j, T.Adj i j → j ∈ S → i ∈ S)
    {f : ↥S → V} {g : ↥Sᶜ → V} (left : Piece D T S A f) (right : Piece D T Sᶜ B g)
    (cross : Cross D T S f g) : ContainsSubdigraph D T := by
  obtain ⟨fi,fa,fe⟩ := left
  obtain ⟨gi,gb,ge⟩ := right
  let h (i) := if hi : i ∈ S then f ⟨i,hi⟩ else g ⟨i,hi⟩
  have diff (i : ↥S) (j : ↥Sᶜ) : f i ≠ g j :=
    fun eq => Set.disjoint_left.mp dis (fa i) (eq.symm ▸ gb j)
  refine ⟨h,?_,?_⟩
  · intro i j eq
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [h,dif_pos,hi,hj] at eq
    · exact congrArg Subtype.val (fi eq)
    · exact (diff _ _ eq).elim
    · exact (diff _ _ eq.symm).elim
    · exact congrArg Subtype.val (gi eq)
  · intro i j arc
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [h,dif_pos,hi,hj]
    · exact fe _ _ arc
    · exact cross ⟨i,hi⟩ ⟨j,hj⟩ arc
    · exact (hi (down i j arc hj)).elim
    · exact ge _ _ arc



/-- One forbidden pair of images blocks at most one pair of boundary-disjoint copies. -/
theorem packCut {S : Set (Fin k)} {A B : Set V} (dis : Disjoint A B)
    (down : ∀ i j, T.Adj i j → j ∈ S → i ∈ S)
    {l r : ℕ} (f : Fin l → ↥S → V) (g : Fin r → ↥Sᶜ → V)
    (left : ∀ u, Piece D T S A (f u)) (right : ∀ v, Piece D T Sᶜ B (g v))
    (lf : ∀ u u' (i i' : ↥S) (j j' : ↥Sᶜ), T.Adj i.val j.val → T.Adj i'.val j'.val → f u i = f u' i' → u = u')
    (rg : ∀ v v' (i i' : ↥S) (j j' : ↥Sᶜ), T.Adj i.val j.val → T.Adj i'.val j'.val → g v j = g v' j' → v = v')
    (M : Finset (V × V)) (few : M.card < l*r)
    (cover : ∀ u v (i : ↥S) (j : ↥Sᶜ), T.Adj i.val j.val → ¬ D.Adj (f u i) (g v j) →
       (f u i,g v j) ∈ M) : ContainsSubdigraph D T := by
  classical
  by_contra no
  have bad (p : Fin l × Fin r) : ∃ (i : ↥S) (j : ↥Sᶜ), T.Adj i.val j.val ∧ ¬ D.Adj (f p.1 i) (g p.2 j) := by
    by_contra! h
    exact no (glueCut D T dis down (left p.1) (right p.2) h)
  choose i j hij using bad
  let w (p : Fin l × Fin r) : ↥M :=
    ⟨(f p.1 (i p),g p.2 (j p)),cover _ _ _ _ (hij p).1 (hij p).2⟩
  have inj : Function.Injective w := by
    intro p q eq
    have e := congrArg Subtype.val eq
    exact Prod.ext (lf _ _ (i p) (i q) (j p) (j q) (hij p).1 (hij q).1 (congrArg Prod.fst e))
      (rg _ _ (i p) (i q) (j p) (j q) (hij p).1 (hij q).1 (congrArg Prod.snd e))
  have h := Fintype.card_le_of_injective w inj
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at h
  omega

def Good (S : Set (Fin k)) (B : Set V) (f : ↥S → V) : Set V :=
  {y | y ∈ B ∧ ∀ i : ↥S, (∃ j : ↥Sᶜ, T.Adj i.val j.val) → D.Adj (f i) y}

theorem afterLeft {S : Set (Fin k)} {A B : Set V} (dis : Disjoint A B)
    (down : ∀ i j, T.Adj i j → j ∈ S → i ∈ S)
    {f : ↥S → V} (left : Piece D T S A f) (ht : IsOrientedTree T)
    {b : ℕ} (hb : 0 < b) (sz : Sᶜ.ncard = b)
    (ub : universalAt D (Good D T S B f) b) : ContainsSubdigraph D T := by
  obtain ⟨g,gi,gb,ge⟩ := forest_part D T ht Sᶜ sz hb _ ub
  exact glueCut D T dis down left (g := g) ⟨gi,fun j => (gb j).1,ge⟩
    (fun i j e => (gb j).2 i ⟨j,e⟩)

theorem keepSide {W B : Set V} {p q : ℕ} (hp : 0 < p)
    (chi : ((p+q : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce B).chromaticNumber)
    (bad : ((fromRel D.Adj).induce (B \ W)).Colorable q) :
    ((p : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce W).chromaticNumber := by
  classical
  by_contra! small
  have ch : ((fromRel D.Adj).induce W).chromaticNumber < ((p-1 : ℕ) : ℕ∞) + 1 := by
    rw [← Nat.cast_add_one,Nat.sub_add_cancel hp]
    exact small
  obtain ⟨g⟩ := (chromaticNumber_le_iff_colorable (G := (fromRel D.Adj).induce W)).mp
    (Order.le_of_lt_add_one ch)
  obtain ⟨c⟩ := bad
  let F (x : ↥B) : Fin (p-1+q) :=
    if h : x.val ∈ W then ⟨(g ⟨x.val,h⟩).val,by have := (g ⟨x.val,h⟩).isLt; omega⟩
    else ⟨p-1+(c ⟨x.val,x.property,h⟩).val,by have := (c ⟨x.val,x.property,h⟩).isLt; omega⟩
  have ok : ((fromRel D.Adj).induce B).Colorable (p-1+q) := by
    refine ⟨Coloring.mk F ?_⟩
    intro i j e he
    have eq := congrArg Fin.val he
    by_cases hi : i.val ∈ W <;> by_cases hj : j.val ∈ W <;> simp only [F,hi,hj,↓reduceDIte] at eq
    · exact g.valid (v := ⟨i.val,hi⟩) (w := ⟨j.val,hj⟩) e (Fin.ext eq)
    · have := (g ⟨i.val,hi⟩).isLt; omega
    · have := (g ⟨j.val,hj⟩).isLt; omega
    · have eq' : c ⟨i.val,i.property,hi⟩ = c ⟨j.val,j.property,hj⟩ := Fin.ext (by omega)
      exact c.valid (v := ⟨i.val,i.property,hi⟩) (w := ⟨j.val,j.property,hj⟩) e eq'
  have h : p+q ≤ p-1+q := by exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr ok)
  omega

/-- Pay only for vertices missed by an actual boundary tail in the chosen copy. -/
theorem splitBudget [Fintype V] {a b q : ℕ} (ha : 0 < a) (hb : 2 ≤ b) (sz : a+b=k)
    (smaller : ∀ m < k, 2 ≤ m →
      ∀ (U : Type) [Fintype U] (E : Digraph U),
        ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber →
        ∀ F : Digraph (Fin m), IsOrientedTree F → ContainsSubdigraph E F)

    (A B : Set V) (dis : Disjoint A B)
    (S : Set (Fin k)) (card : S.ncard = a)
    (down : ∀ i j, T.Adj i j → j ∈ S → i ∈ S)
    (f : ↥S → V) (left : Piece D T S A f)
    (chi : ((2*b-2+q : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce B).chromaticNumber)
    (bad : ((fromRel D.Adj).induce (B \ Good D T S B f)).Colorable q)
    (ht : IsOrientedTree T) : ContainsSubdigraph D T := by
  classical
  let W := Good D T S B f
  have cw := keepSide D (W := W) (p := 2*b-2) (by omega) chi bad
  have ne : W.Nonempty := by
    by_contra hn
    have z : ((fromRel D.Adj).induce W).Colorable 0 :=
      ⟨Coloring.mk (fun x => (hn ⟨x.val,x.property⟩).elim) (fun {x} => (hn ⟨x.val,x.property⟩).elim)⟩
    have h : 2*b-2 ≤ 0 := by exact_mod_cast cw.trans (chromaticNumber_le_iff_colorable.mpr z)
    omega
  have atSide (m : ℕ) (hm : 0 < m) (lt : m < k) (S : Set V) (ne : S.Nonempty)
      (chi : ((2*m-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce S).chromaticNumber) :
      universalAt D S m := by
    by_cases e : m = 1
    · subst m; exact universal_one D S ne
    let E : Digraph ↥S := ⟨fun i j => D.Adj i.val j.val⟩
    have ce : ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
      change _ ≤ (fromRel (fun i j : ↥S => D.Adj i.val j.val)).chromaticNumber
      rwa [inducedShadow]
    intro F tr
    obtain ⟨g,gi,ge⟩ := smaller m lt (by omega) ↥S E ce F tr
    exact ⟨fun i => (g i).val,fun _ _ eq => gi (Subtype.ext eq),fun i => (g i).property,ge⟩

  have rest : Sᶜ.ncard = b := by
    rw [Set.ncard_compl S,Nat.card_eq_fintype_card,Fintype.card_fin]; omega
  exact afterLeft D T dis down left ht (by omega) rest (atSide b (by omega) (by omega) W ne cw)

theorem robustJoin [Fintype V] {a b q : ℕ} (ha : 0 < a) (hb : 2 ≤ b) (sz : a+b=k)
    (smaller : ∀ m < k, 2 ≤ m →
      ∀ (U : Type) [Fintype U] (E : Digraph U),
        ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber →
        ∀ F : Digraph (Fin m), IsOrientedTree F → ContainsSubdigraph E F)

    (A B : Set V) (dis : Disjoint A B) (ua : universalAt D A a)
    (chi : ((2*b-2+q : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce B).chromaticNumber)
    (bad : ∀ S : Set (Fin k), S.ncard = a → ∀ f : ↥S → V, Piece D T S A f →
      ((fromRel D.Adj).induce (B \ Good D T S B f)).Colorable q)
    (ht : IsOrientedTree T) : ContainsSubdigraph D T := by
  obtain ⟨S,h,down⟩ := initial_part (by omega) T ht a (by omega)
  obtain ⟨f,fi,fa,fe⟩ := forest_part D T ht S h ha A ua
  have left : Piece D T S A f := ⟨fi,fa,fe⟩
  exact splitBudget D T ha hb sz smaller A B dis S h down f left chi (bad S h f left) ht

def Roots (S : Set (Fin k)) (A : Set V) (i : ↥S) : Set V :=
  {x | ∃ f : ↥S → V, Piece D T S A f ∧ f i = x}

theorem rootCost [Fintype V] {m q : ℕ} (hm : 2 ≤ m) (lt : m < k)
    (smaller : ∀ m < k, 2 ≤ m →
      ∀ (U : Type) [Fintype U] (E : Digraph U),
        ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber →
        ∀ F : Digraph (Fin m), IsOrientedTree F → ContainsSubdigraph E F)

    (A : Set V) (S : Set (Fin k)) (size : S.ncard = m) (i : ↥S)
    (chi : ((2*m-2+q : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber)
    (ht : IsOrientedTree T) :
    ¬ ((fromRel D.Adj).induce (Roots D T S A i)).Colorable q := by
  classical
  intro bad
  let W := A \ Roots D T S A i
  have sub : A \ W ⊆ Roots D T S A i := by
    intro x h
    by_contra n
    exact h.2 ⟨h.1,n⟩
  obtain ⟨c⟩ := bad
  have col : ((fromRel D.Adj).induce (A \ W)).Colorable q := by
    refine ⟨Coloring.mk (fun x => c ⟨x.val,sub x.property⟩) ?_⟩
    intro u v e
    exact c.valid (v := ⟨u.val,sub u.property⟩) (w := ⟨v.val,sub v.property⟩) e
  have cw := keepSide D (W := W) (p := 2*m-2) (by omega) chi col
  let E : Digraph ↥W := ⟨fun x y => D.Adj x.val y.val⟩
  have ce : ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    change _ ≤ (fromRel (fun x y : ↥W => D.Adj x.val y.val)).chromaticNumber
    rwa [inducedShadow]
  have u : universalAt D W m := by
    intro F tree
    obtain ⟨g,gi,ge⟩ := smaller m lt hm ↥W E ce F tree
    exact ⟨fun j => (g j).val,fun _ _ eq => gi (Subtype.ext eq),fun j => (g j).property,ge⟩
  obtain ⟨f,fi,fw,fe⟩ := forest_part D T ht S size (by omega) W u
  exact (fw i).2 ⟨f,⟨fi,fun j => (fw j).1,fe⟩,rfl⟩

/-- Only one crossing edge of the tree. No directed empty rectangle
with the two indicated chromatic surpluses is sufficient. -/
theorem bridgeCut [Fintype V] {a b p q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (sz : a+b=k)
    (smaller : ∀ m < k, 2 ≤ m →
      ∀ (U : Type) [Fintype U] (E : Digraph U),
        ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber →
        ∀ F : Digraph (Fin m), IsOrientedTree F → ContainsSubdigraph E F)

    (A B : Set V) (dis : Disjoint A B)
    (ca : ((2*a-2+p : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber)
    (cb : ((2*b-2+q : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce B).chromaticNumber)
    (link : ∀ X ⊆ A, ∀ Y ⊆ B, ¬ ((fromRel D.Adj).induce X).Colorable p →
       ¬ ((fromRel D.Adj).induce Y).Colorable q → ∃ x ∈ X, ∃ y ∈ Y, D.Adj x y)
    (S : Set (Fin k)) (size : S.ncard = a) (down : ∀ i j, T.Adj i j → j ∈ S → i ∈ S)
    (i : ↥S) (j : ↥Sᶜ)
    (unique : ∀ u : ↥S, ∀ v : ↥Sᶜ, T.Adj u.val v.val → u = i ∧ v = j)
    (ht : IsOrientedTree T) : ContainsSubdigraph D T := by
  have rest : Sᶜ.ncard = b := by
    rw [Set.ncard_compl S,Nat.card_eq_fintype_card,Fintype.card_fin]; omega
  have sub (U : Set (Fin k)) (C : Set V) (w : ↥U) : Roots D T U C w ⊆ C := by
    rintro x ⟨f,h,rfl⟩
    exact h.2.1 w
  obtain ⟨_,⟨f,hf,rfl⟩,_,⟨g,hg,rfl⟩,e⟩ := link _ (sub S A i) _ (sub Sᶜ B j)
    (rootCost D T ha (by omega) smaller A S size i ca ht)
    (rootCost D T hb (by omega) smaller B Sᶜ rest j cb ht)
  apply glueCut D T dis down hf hg
  intro u v a'
  obtain ⟨rfl,rfl⟩ := unique u v a'
  exact e

theorem adjacentWitness (X : Set V) (h : ¬ ((fromRel D.Adj).induce X).Colorable 1) :
    ∃ x ∈ X, ∃ y ∈ X, (fromRel D.Adj).Adj x y := by
  by_contra! no
  apply h
  refine ⟨Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
  intro i j e
  exact (no _ i.property _ j.property e).elim

theorem twoEdgesCut [Fintype V] {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (sz : a+b=k)
    (smaller : ∀ m < k, 2 ≤ m →
      ∀ (U : Type) [Fintype U] (E : Digraph U),
        ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber →
        ∀ F : Digraph (Fin m), IsOrientedTree F → ContainsSubdigraph E F)

    (A B : Set V) (dis : Disjoint A B)
    (ca : ((2*a-2+1 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber)
    (cb : ((2*b-2+1 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce B).chromaticNumber)
    (edges : ∀ x ∈ A, ∀ z ∈ A, (fromRel D.Adj).Adj x z →
      ∀ y ∈ B, ∀ w ∈ B, (fromRel D.Adj).Adj y w →
        D.Adj x y ∨ D.Adj x w ∨ D.Adj z y ∨ D.Adj z w)
    (S : Set (Fin k)) (size : S.ncard = a) (down : ∀ i j, T.Adj i j → j ∈ S → i ∈ S)
    (i : ↥S) (j : ↥Sᶜ)
    (unique : ∀ u : ↥S, ∀ v : ↥Sᶜ, T.Adj u.val v.val → u = i ∧ v = j)
    (ht : IsOrientedTree T) : ContainsSubdigraph D T := by
  refine bridgeCut D T ha hb sz smaller A B dis ca cb ?_ S size down i j unique ht
  intro X hx Y hy nx ny
  obtain ⟨x,xx,z,zx,ex⟩ := adjacentWitness D X nx
  obtain ⟨y,yy,w,wy,ey⟩ := adjacentWitness D Y ny
  rcases edges x (hx xx) z (hx zx) ex y (hy yy) w (hy wy) ey with e|e|e|e
  · exact ⟨x,xx,y,yy,e⟩
  · exact ⟨x,xx,w,wy,e⟩
  · exact ⟨z,zx,y,yy,e⟩
  · exact ⟨z,zx,w,wy,e⟩
end BurrP1
#print axioms BurrP1.glueCut
#print axioms BurrP1.packCut
#print axioms BurrP1.afterLeft
#print axioms BurrP1.keepSide
#print axioms BurrP1.splitBudget
#print axioms BurrP1.robustJoin
#print axioms BurrP1.rootCost
#print axioms BurrP1.bridgeCut
#print axioms BurrP1.adjacentWitness
#print axioms BurrP1.twoEdgesCut
