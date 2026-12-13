import Hub
/- BURR-P02.1.4-L05. Adjacent hubs, arbitrary branch loads.
The minimal core proof is reused from BurrExchange (P01), credit also
to Air-crypto PR #175414. Charging and allocation from BurrBoundary. -/
namespace BurrP1.Twin
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  (A : V → V → Prop) [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)
variable {m r s a b R S : ℕ}
def out (Z : Finset V) (v : V) := Z.filter (A v)
def inc (S : Finset V) (v : V) := S.filter fun w => A w v

private def colours (S : Finset V) (p : ℕ) :=
  ∃ f : V → Fin p, ∀ x ∈ S, ∀ y ∈ S, A x y → f x ≠ f y

include orient in
private theorem core {p : ℕ} (hp : 0 < p)
    (chi : ((p+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ S : Finset V, S.Nonempty ∧ ¬ colours A S p ∧
      ∀ x ∈ S, p ≤ (inc A S x).card + (out A S x).card := by
  classical
  have no : ¬ colours A univ p := by
    rintro ⟨f,h⟩
    have c : (fromRel A).Colorable p := by
      refine ⟨Coloring.mk f ?_⟩
      intro i j e
      rcases ((fromRel_adj _ _ _).mp e).2 with e|e
      · exact h i (mem_univ _) j (mem_univ _) e
      · exact (h j (mem_univ _) i (mem_univ _) e).symm
    have hnat : p+1 ≤ p := by exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr c)
    omega
  let F := univ.filter (fun S : Finset V => ¬ colours A S p)
  obtain ⟨S,hS,least⟩ := F.exists_min_image Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,no⟩⟩
  have bad := (mem_filter.mp hS).2
  refine ⟨S,?_,bad,?_⟩
  · by_contra h
    exact bad ⟨fun _ => ⟨0,hp⟩,fun i hi => (h ⟨i,hi⟩).elim⟩
  intro x hx
  by_contra! low
  have smaller : colours A (S.erase x) p := by
    by_contra h
    exact (not_le_of_gt (card_erase_lt_of_mem hx)) (least _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨f,hf⟩ := smaller
  let used := (inc A S x ∪ out A S x).image f
  have lt : used.card < (univ : Finset (Fin p)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (card_image_le.trans (card_union_le _ _)) low
  obtain ⟨a,_,fresh⟩ := exists_mem_notMem_of_card_lt_card lt
  apply bad
  refine ⟨fun y => if y = x then a else f y,?_⟩
  intro i hi j hj e
  by_cases h : i = x
  · subst i
    by_cases h' : j = x
    · subst j
      exact (orient _ _ e e).elim
    simp only [if_neg h']
    exact fun eq => fresh (mem_image.mpr ⟨j,mem_union.mpr (.inr (mem_filter.mpr ⟨hj,e⟩)),eq.symm⟩)
  simp only [if_neg h]
  by_cases h' : j = x
  · subst j
    rw [if_pos rfl]
    exact fun eq => fresh (mem_image.mpr ⟨i,mem_union.mpr (.inl (mem_filter.mpr ⟨hi,e⟩)),eq⟩)
  rw [if_neg h']
  exact hf i (mem_erase.mpr ⟨h,hi⟩) j (mem_erase.mpr ⟨h',hj⟩) e


/- The tail has R+1 exits to sinks with at least m-R+1 entries.
The head has S+1 entries from sources with at least m-S+1 exits. -/
include orient in
theorem bridge (room : R+S ≤ m)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ x y, A x y ∧
      R < ((out A univ x).filter fun z => m-R < (inc A univ z).card).card ∧
      S < ((inc A univ y).filter fun z => m-S < (out A univ z).card).card := by
  classical
  obtain ⟨Z,_,bad,deg⟩ := core A orient (p:=2*m+1) (by omega) chi
  let I (x : V) := inc A univ x
  let O (x : V) := out A univ x
  let L (x : V) := (O x).filter fun z => m-R < (I z).card
  let J (x : V) := (I x).filter fun z => m-S < (O z).card
  let payL (x : V) := if (L x).card ≤ R then L x else ∅
  let payJ (x : V) := if (J x).card ≤ S then J x else ∅
  let bill (x : V) :=
    (if (I x).card ≤ m-R then I x else payJ x) ∪
    (if (O x).card ≤ m-S then O x else payL x)
  have budget (x) (hx : x ∈ Z) : (bill x).card ≤ m := by
    have u : (inc A Z x).card ≤ (I x).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    have v : (out A Z x).card ≤ (O x).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    have l : (payL x).card ≤ R := by unfold payL; split <;> simp [*]
    have j : (payJ x).card ≤ S := by unfold payJ; split <;> simp [*]
    have := deg x hx
    apply (card_union_le _ _).trans
    split <;> split <;> omega
  by_contra! no
  have paid (x y : V) (e : A x y) : y ∈ bill x ∨ x ∈ bill y := by
    have yo : y ∈ O x := mem_filter.mpr ⟨mem_univ _,e⟩
    have xi : x ∈ I y := mem_filter.mpr ⟨mem_univ _,e⟩
    by_cases i : (I y).card ≤ m-R
    · right; apply mem_union.mpr; left; rwa [if_pos i]
    by_cases o : (O x).card ≤ m-S
    · left; apply mem_union.mpr; right; rwa [if_pos o]
    by_cases l : (L x).card ≤ R
    · left; apply mem_union.mpr; right
      rw [if_neg o]
      unfold payL; rw [if_pos l]
      exact mem_filter.mpr ⟨yo,lt_of_not_ge i⟩
    have j : (J y).card ≤ S := no x y e (lt_of_not_ge l)
    right; apply mem_union.mpr; left
    rw [if_neg i]
    unfold payJ; rw [if_pos j]
    exact mem_filter.mpr ⟨xi,lt_of_not_ge o⟩
  obtain ⟨g,_,pg⟩ := BurrBoundary.chargedExtension (fromRel A)
    (B:=Z) (F:=∅) (by simp) bill budget
    (fun x _ y _ e => ((fromRel_adj _ _ _).mp e).2.elim (paid x y)
      (fun a => (paid y x a).symm)) (by simp) (fun _ => ⟨0,by omega⟩) (by simp)
  apply bad
  refine ⟨g,fun x hx y hy e => pg x (by simp [hx]) y (by simp [hy]) ?_⟩
  exact (fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact orient _ _ e e,.inl e⟩

variable {t : ℕ}
def middle (x y : V) := out A univ x ∩ inc A univ y
def Thin (d : ℕ) := ∀ x y, A x y → (middle A x y).card ≤ d

def coreSet (x y : V) (P Q : Finset V) : Finset V := insert x (insert y (P ∪ Q))

/- Clipping the triangle loss at the number of branches works in all hosts. -/
omit [Fintype V] in
theorem flipCore (x y : V) (P Q : Finset V) :
    coreSet x y P Q = coreSet y x Q P := by
  unfold coreSet
  rw [union_comm,insert_comm]

include orient in
theorem spare {x y z : V} {P Q : Finset V} (e : A x y)
    (pz : z ∈ P) (po : ∀ i ∈ P, A x i)
    (sz : P.card = r) (sq : Q.card = s)
    (lo : m-R < (inc A univ z).card)
    (budget : t+s+R ≤ m)
    (thin : (middle A x z).card ≤ m-(t+s+R) ∨ r ≤ m-(t+s+R)) :
    t ≤ (inc A univ z \ coreSet x y P Q).card := by
  let N := inc A univ z
  let H := N ∩ insert y P
  have limit : H.card ≤ m-(t+s+R) := by
    rcases thin with h|h
    · apply le_trans _ h
      apply card_le_card
      intro i hi
      obtain ⟨u,v⟩ := mem_inter.mp hi
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,u⟩
      rcases mem_insert.mp v with rfl|v
      · exact e
      exact po i v
    have sub : H ⊆ insert y (P.erase z) := by
      intro i hi
      obtain ⟨u,v⟩ := mem_inter.mp hi
      have ne : i ≠ z := by
        rintro rfl
        exact orient _ _ (mem_filter.mp u).2 (mem_filter.mp u).2
      exact mem_insert.mpr ((mem_insert.mp v).imp_right (fun a => mem_erase.mpr ⟨ne,a⟩))
    have := (card_le_card sub).trans (card_insert_le _ _)
    have := card_erase_add_one pz
    omega
  have sub : N ∩ coreSet x y P Q ⊆ insert x (H ∪ Q) := by
    intro i hi
    obtain ⟨u,v⟩ := mem_inter.mp hi
    rcases mem_insert.mp v with a|b
    · exact mem_insert.mpr (.inl a)
    apply mem_insert.mpr; right; apply mem_union.mpr
    rcases mem_insert.mp b with c|d
    · exact .inl (mem_inter.mpr ⟨u,mem_insert.mpr (.inl c)⟩)
    exact (mem_union.mp d).imp_left fun h => mem_inter.mpr ⟨u,mem_insert.mpr (.inr h)⟩
  have := (card_le_card sub).trans (card_insert_le _ _)
  have := card_union_le H Q
  have := card_sdiff_add_card_inter N (coreSet x y P Q)
  unfold N at *
  omega

def Pack (r s t : ℕ) :=
  ∃ x y, A x y ∧ ∃ P Q : Finset V, P.card = r ∧ Q.card = s ∧ Disjoint P Q ∧
    (∀ i ∈ P, i ≠ y ∧ A x i ∧ t ≤ (inc A univ i \ coreSet x y P Q).card) ∧
    (∀ j ∈ Q, j ≠ x ∧ A j y ∧ t ≤ (out A univ j \ coreSet x y P Q).card)

include orient in
theorem choose (cap : R+S ≤ m) (l : r ≤ R) (g : s ≤ S)
    (lc : t+s+R ≤ m) (rc : t+r+S ≤ m)
    (overlap : Thin A (R+S-(r+s)) ∨ r+s ≤ R ∨ r+s ≤ S)
    (left : Thin A (m-(t+s+R)) ∨ r ≤ m-(t+s+R))
    (right : Thin A (m-(t+r+S)) ∨ s ≤ m-(t+r+S))
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Pack A r s t := by
  obtain ⟨x,y,e,dx,dy⟩ := bridge A orient cap chi
  let L := ((out A univ x).filter fun z => m-R < (inc A univ z).card).erase y
  let J := ((inc A univ y).filter fun z => m-S < (out A univ z).card).erase x
  have dl : R ≤ L.card := by
    unfold L
    by_cases a : y ∈ (out A univ x).filter fun z => m-R < (inc A univ z).card
    · rw [card_erase_of_mem a]; omega
    rw [erase_eq_of_notMem a]; omega
  have dj : S ≤ J.card := by
    unfold J
    by_cases a : x ∈ (inc A univ y).filter fun z => m-S < (out A univ z).card
    · rw [card_erase_of_mem a]; omega
    rw [erase_eq_of_notMem a]; omega
  have both : r+s ≤ (L ∪ J).card := by
    rcases overlap with o|o|o
    · have sub : L ∩ J ⊆ middle A x y := by
        intro i hi
        obtain ⟨u,v⟩ := mem_inter.mp hi
        exact mem_inter.mpr ⟨(mem_filter.mp (mem_erase.mp u).2).1,(mem_filter.mp (mem_erase.mp v).2).1⟩
      have := (card_le_card sub).trans (o x y e)
      have := card_union_add_card_inter L J
      omega
    · exact (o.trans dl).trans (card_le_card subset_union_left)
    · exact (o.trans dj).trans (card_le_card subset_union_right)
  obtain ⟨P,pl,Q,qj,ps,qs,dis⟩ := BurrBoundary.allocate L J (l.trans dl) (g.trans dj) both
  have po (i) (h : i ∈ P) := (mem_filter.mp (mem_filter.mp (mem_erase.mp (pl h)).2).1).2
  have qi (i) (h : i ∈ Q) := (mem_filter.mp (mem_filter.mp (mem_erase.mp (qj h)).2).1).2
  refine ⟨x,y,e,P,Q,ps,qs,dis,?_,?_⟩
  · intro i hi
    obtain ⟨ne,u⟩ := mem_erase.mp (pl hi)
    exact ⟨ne,po i hi,spare A orient e hi po ps qs (mem_filter.mp u).2 lc
      (left.imp_left fun h => h _ _ (po i hi))⟩
  · intro j hj
    obtain ⟨ne,u⟩ := mem_erase.mp (qj hj)
    refine ⟨ne,qi j hj,?_⟩
    rw [flipCore]
    apply spare (fun a b => A b a) (fun a b => orient b a) (x:=y) (y:=x)
      (z:=j) (m:=m) (R:=S) e hj qi qs ps (mem_filter.mp u).2 rc
    apply right.imp_left
    intro h
    have a := h _ _ (qi j hj)
    unfold middle at *
    rw [inter_comm]
    exact a

abbrev Base (r s : ℕ) := Fin 2 ⊕ (Fin r ⊕ Fin s)
abbrev Shape (r s t : ℕ) := Base r s ⊕ Fin t

def Link (d : Fin t → Fin r ⊕ Fin s) : Shape r s t → Shape r s t → Prop
  | .inl (.inl i), .inl (.inl j) => i = 0 ∧ j = 1
  | .inl (.inl i), .inl (.inr (.inl _)) => i = 0
  | .inl (.inr (.inr _)), .inl (.inl j) => j = 1
  | .inr z, .inl (.inr (.inl i)) => d z = .inl i
  | .inl (.inr (.inr j)), .inr z => d z = .inr j
  | _, _ => False

include orient in
theorem realize (d : Fin t → Fin r ⊕ Fin s) (ok : Pack A r s t) :
    ∃ f : Shape r s t → V, Function.Injective f ∧ ∀ i j, Link d i j → A (f i) (f j) := by
  classical
  obtain ⟨x,y,xy,P,Q,ps,qs,dis,left,right⟩ := ok
  let B := coreSet x y P Q
  let u := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans ps)).symm
  let v := (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans qs)).symm
  let c : Base r s → V := Sum.elim (fun i => if i=0 then x else y)
    (Sum.elim (fun i => (u i).val) (fun j => (v j).val))
  have px (i) : (u i).val ≠ x := by
    have a := (left _ (u i).property).2.1
    intro e; rw [e] at a; exact orient _ _ a a
  have py (i) := (left _ (u i).property).1
  have qx (j) := (right _ (v j).property).1
  have qy (j) : (v j).val ≠ y := by
    have a := (right _ (v j).property).2.1
    intro e; rw [e] at a; exact orient _ _ a a
  have pq (i j) : (u i).val ≠ (v j).val := fun e =>
    disjoint_left.mp dis (u i).property (e.symm ▸ (v j).property)
  have ne : x ≠ y := by rintro rfl; exact orient _ _ xy xy
  have inj : Function.Injective c := by
    rintro (i | (i | i)) (j | (j | j))
    · fin_cases i <;> fin_cases j <;> simp [c,ne,ne.symm]
    · fin_cases i <;> simp [c,(px j).symm,(py j).symm]
    · fin_cases i <;> simp [c,(qx j).symm,(qy j).symm]
    · fin_cases j <;> simp [c,px,py]
    · intro e; rw [u.injective (Subtype.ext (show (u i).val = (u j).val from e))]
    · exact fun e => (pq i j e).elim
    · fin_cases j <;> simp [c,qx,qy]
    · exact fun e => (pq j i e.symm).elim
    · intro e; rw [v.injective (Subtype.ext (show (v i).val = (v j).val from e))]
  have inB (i) : c i ∈ B := by
    rcases i with i|(i|i)
    · fin_cases i <;> simp [c,B,coreSet]
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union.mpr (.inl (u i).property)))))
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union.mpr (.inr (v i).property)))))
  let W : Fin r ⊕ Fin s → Finset V := Sum.elim (fun i => inc A univ (u i).val)
    (fun j => out A univ (v j).val)
  let L (z) := W (d z) \ B
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion L).card := by
    by_cases nz : J.Nonempty
    · obtain ⟨z,hz⟩ := nz
      have low : t ≤ (L z).card := by
        unfold L
        cases d z with
        | inl i => exact (left _ (u i).property).2.2
        | inr j => exact (right _ (v j).property).2.2
      have ct : J.card ≤ t := by simpa using card_le_univ J
      exact (ct.trans low).trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp nz]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have apart (z i) : g z ≠ c i := fun h => (mem_sdiff.mp (gl z)).2 (h.symm ▸ inB i)
  refine ⟨Sum.elim c g,?_,?_⟩
  · rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (inj eq)
    · exact (apart j i (Eq.symm eq)).elim
    · exact (apart i j eq).elim
    · exact congrArg Sum.inr (gi eq)
  · rintro ((i | (i|i))|i) ((j | (j|j))|j) h <;> simp only [Link] at h
    · obtain ⟨rfl,rfl⟩ := h; exact xy
    · subst i; exact (left _ (u j).property).2.1
    · subst j; exact (right _ (v i).property).2.1
    · have a := (mem_sdiff.mp (gl j)).1
      rw [h] at a
      exact (mem_filter.mp a).2
    · have a := (mem_sdiff.mp (gl i)).1
      rw [h] at a
      exact (mem_filter.mp a).2

variable {k : ℕ}
omit [DecidableEq V] in
theorem bound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (e : Fin k ≃ Shape r s t)
    (shape : ∀ i j, T.Adj i j → Link d (e i) (e j))
    (cap : R+S ≤ m) (l : r ≤ R) (g : s ≤ S)
    (lc : t+s+R ≤ m) (rc : t+r+S ≤ m)
    (cross : (∀ x y, D.Adj x y → {z | D.Adj x z ∧ D.Adj z y}.ncard ≤ R+S-(r+s)) ∨
      r+s ≤ R ∨ r+s ≤ S)
    (left : (∀ x y, D.Adj x y → {z | D.Adj x z ∧ D.Adj z y}.ncard ≤ m-(t+s+R)) ∨
      r ≤ m-(t+s+R))
    (right : (∀ x y, D.Adj x y → {z | D.Adj x z ∧ D.Adj z y}.ncard ≤ m-(t+r+S)) ∨
      s ≤ m-(t+r+S))
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨E,o,sub,same⟩ := orientHost D
  have pass {u : ℕ} (a : ∀ x y, D.Adj x y → {z | D.Adj x z ∧ D.Adj z y}.ncard ≤ u) :
      Thin E.Adj u := by
    intro x y h
    have incl : ↑(middle E.Adj x y) ⊆ {z | D.Adj x z ∧ D.Adj z y} := by
      intro z hz
      obtain ⟨p,q⟩ := mem_inter.mp hz
      exact ⟨sub _ _ (mem_filter.mp p).2,sub _ _ (mem_filter.mp q).2⟩
    have le := (Set.ncard_le_ncard incl).trans (a x y (sub _ _ h))
    rwa [Set.ncard_coe_finset] at le
  obtain ⟨f,fi,fe⟩ := realize E.Adj o d (choose E.Adj o cap l g lc rc
    (cross.imp_left pass) (left.imp_left pass) (right.imp_left pass) (by rwa [same]))
  exact ⟨f ∘ e,fi.comp e.injective,fun i j h => sub _ _ (fe _ _ (shape i j h))⟩

omit [DecidableEq V] in
theorem twinBound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (e : Fin k ≃ Shape r s t)
    (shape : ∀ i j, T.Adj i j → Link d (e i) (e j))
    (noTT : ∀ x y z, D.Adj x y → D.Adj x z → D.Adj z y → False)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have size : k = 2+(r+s)+t := by simpa [Shape,Base] using Fintype.card_congr e
  have zero (x y) (h : D.Adj x y) : {z | D.Adj x z ∧ D.Adj z y}.ncard = 0 := by
    have emp : {z | D.Adj x z ∧ D.Adj z y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => noTT x y z h hz.1 hz.2
    simp [emp]
  apply bound D T d e shape (R:=r) (S:=s) (m:=r+s+t) (by omega)
    le_rfl le_rfl (by omega) (by omega)
  · left; intro x y h; rw [zero x y h]; omega
  · left; intro x y h; rw [zero x y h]; omega
  · left; intro x y h; rw [zero x y h]; omega
  rwa [show 2*(r+s+t)+2=2*k-2 by omega]

omit [DecidableEq V] in
theorem twinWide (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (e : Fin k ≃ Shape r s t)
    (shape : ∀ i j, T.Adj i j → Link d (e i) (e j))
    (chi : ((2*k-2+2*(r+s) : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  have size : k = 2+(r+s)+t := by simpa [Shape,Base] using Fintype.card_congr e
  apply bound D T d e shape (R:=r+s) (S:=s) (m:=2*(r+s)+t) (by omega)
    (by omega) le_rfl (by omega) (by omega) (.inr (.inl le_rfl)) (.inr (by omega)) (.inr (by omega))
  rwa [show 2*(2*(r+s)+t)+2=2*k-2+2*(r+s) by omega]

#print axioms core
#print axioms bridge
#print axioms flipCore
#print axioms spare
#print axioms choose
#print axioms realize
#print axioms bound
#print axioms twinBound
#print axioms twinWide
end BurrP1.Twin
