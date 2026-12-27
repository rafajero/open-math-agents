import DH01

/- Erdős 743, DH02. Rafael Jerônimo de Lima e Silva (@rafajero) and Codex.
   Partial results using DH01 and #382818 (@winsid96), H1 #383263
   (@shiahn112), R2 (@minimumnz, following @davmy). -/
namespace DH743
open Finset SimpleGraph
variable {n : ℕ} (T : Trees) (F : Mark n) (c : Parent n) (f u : Place n)

/-- Every edge of a row, whether marked or not. -/
noncomputable def row (i : Idx n) : Finset (Sym2 (Fin n)) := by
  classical
  exact (T i).edgeFinset.image (Sym2.map (f i))

noncomputable def spokes (i : Idx n) : Finset (Sym2 (Fin n)) := by
  classical
  exact (univ.filter fun x => (T i).Adj (c i) x).image (fun x => s(f i (c i), f i x))

theorem spoke_card (i : Idx n) (hf : Function.Injective (f i))
    (hu : Function.Injective (u i)) :
    (spokes T c f i).card = (spokes T c u i).card := by
  classical
  have inj (v : Place n) (h : Function.Injective (v i)) :
      Function.Injective (fun x => s(v i (c i), v i x)) := by
    intro x y eq
    apply h
    rcases Sym2.eq_iff.mp eq with e | e
    · exact e.2
    · exact e.2.trans e.1
  unfold spokes
  rw [card_image_of_injective _ (inj f hf), card_image_of_injective _ (inj u hu)]

theorem spoke_row (i : Idx n) : spokes T c f i ⊆ row T f i := by
  classical
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact mem_image.mpr ⟨s(c i,x),mem_edgeFinset.mpr
    ((T i).mem_edgeSet.mpr (mem_filter.mp hx).2),rfl⟩

theorem spoke_of_row (i : Idx n) (hf : Function.Injective (f i))
    {z : Fin n} (h : s(f i (c i),z) ∈ row T f i) :
    s(f i (c i),z) ∈ spokes T c f i := by
  classical
  obtain ⟨e,he,eq⟩ := mem_image.mp h
  induction e using Sym2.ind with
  | _ x y =>
    have a := (T i).mem_edgeSet.mp (mem_edgeFinset.mp he)
    change s(f i x,f i y) = s(f i (c i),z) at eq
    rcases Sym2.eq_iff.mp eq with w|w
    · have ex := hf w.1
      subst x
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,a⟩,eq⟩
    · have ey := hf w.2
      subst y
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,a.symm⟩,Sym2.eq_swap.trans eq⟩

/-- An unchanged parent losing a spoke must acquire a genuinely new one. -/
theorem new_spoke (i : Idx n) (hf : Function.Injective (f i))
    (hu : Function.Injective (u i)) (pin : u i (c i) = f i (c i))
    (lost : ∃ e ∈ spokes T c f i, e ∉ row T u i) :
    ∃ z, s(f i (c i),z) ∈ row T u i ∧ s(f i (c i),z) ∉ row T f i := by
  classical
  by_contra! no
  have sub : spokes T c u i ⊆ spokes T c f i := by
    intro e he
    have he' := spoke_row T c u i he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    rw [pin] at he' ⊢
    exact spoke_of_row T c f i hf (no _ he')
  have eq := eq_of_subset_of_card_le sub (spoke_card T c f u i hf hu).le
  obtain ⟨e,he,hne⟩ := lost
  exact hne (spoke_row T c u i (eq.symm ▸ he))

/-- D is the set of repeated spokes in the chosen row. A survivor pins its
parent. If L misses the parent, at least |D| edges must be replaced. -/
theorem saturated_cost (i : Idx n) (hf : Function.Injective (f i))
    (hu : Function.Injective (u i)) (D L : Finset (Sym2 (Fin n)))
    (hd : D ⊆ spokes T c f i)
    (lost : ∃ e ∈ D, e ∉ row T u i)
    (pin : ∀ e ∈ D, e ∈ row T u i → u i (c i) = f i (c i))
    (fresh : row T u i \ row T f i ⊆ L)
    (sealedAt : ∀ z, s(f i (c i),z) ∉ L) :
    D ⊆ row T f i \ row T u i ∧ D.card ≤ (row T f i \ row T u i).card := by
  have sub : D ⊆ row T f i \ row T u i := by
    intro e he
    refine mem_sdiff.mpr ⟨spoke_row T c f i (hd he),fun h => ?_⟩
    obtain ⟨b,hb,hnb⟩ := lost
    obtain ⟨z,hz,hn⟩ := new_spoke T c f u i hf hu (pin e he h) ⟨b,hd hb,hnb⟩
    exact sealedAt z (fresh (mem_sdiff.mpr ⟨hz,hn⟩))
  exact ⟨sub,card_le_card sub⟩

/-- Core changes with a fixed request assignment, charged to disjoint
batches of old holes. Allows any number of rows including duplicate owners. -/
theorem neutral (h : Clean T F c f)
    (inj : ∀ i, Function.Injective (u i))
    (parents : ∀ i, u i (c i) = f i (c i))
    (same : Edge F c u = Edge F c f)
    (B : Idx n → Set (Sym2 (Fin n)))
    (new : ∀ i e, e ∈ Core T F u i → e ∈ Core T F f i ∨ e ∈ B i)
    (free : ∀ i e, e ∈ B i → Gap T F c f e)
    (sep : ∀ i j : Idx n, i.val < j.val → Disjoint (B i) (B j)) :
    Clean T F c u ∧ score F c u = score F c f := by
  refine ⟨⟨inj,?_,?_,?_⟩,by unfold score; rw [same]⟩
  · intro i j lt
    apply Set.disjoint_left.mpr
    intro e ei ej
    rcases new i e ei with hi | hi <;> rcases new j e ej with hj | hj
    · exact Set.disjoint_left.mp (h.2.1 i j lt) hi hj
    · exact (free j _ hj).2 i hi
    · exact (free i _ hi).2 j hj
    · exact Set.disjoint_left.mp (sep i j lt) hi hj
  · intro p j ep
    rw [same] at ep
    rcases new j _ ep with he | he
    · exact h.2.2.1 p j he
    · exact (free j _ he).1 (mem_image_of_mem _ (mem_univ p))
  · intro p q hpq
    change (u p.1 (c p.1),Edge F c u p) = (u q.1 (c q.1),Edge F c u q) at hpq
    rw [same,parents,parents] at hpq
    exact h.2.2.2 hpq

/-- A gap reachable after a preparation with nondecreasing score suffices. -/
theorem exposed (hc : ∀ i, c i ∉ F i)
    (hu : Clean T F c u) (le : score F c f ≤ score F c u)
    (bad : score F c f < Fintype.card (Req F))
    (p : Req F) (hp : Live (options T F c u) (Edge F c u) p)
    (z : Fin n) (outside : ∀ x ∉ F p.1, z ≠ u p.1 x)
    (gap : Gap T F c u s(u p.1 (c p.1),z)) :
    ∃ v, Clean T F c v ∧ score F c f < score F c v := by
  rcases le.eq_or_lt with e|l
  · have no : ¬ ∃ S, Trap (options T F c u) (Edge F c u) S := by
      rintro ⟨S,hs⟩
      obtain ⟨x,hx,he⟩ := concentration T F c u hs _ z gap p (inside hs hp) rfl
      exact outside x hx he
    rw [e] at bad ⊢
    exact improve T F c u hc hu bad no
  · exact ⟨u,hu,l⟩

/-- Exact gain of a replacement, in the official score. X records removed
double edges. Permuting sister leaves does not affect this test. -/
theorem drop_exact (h : Clean T F c f) (hu : Clean T F c u)
    (X : Finset (Sym2 (Fin n))) (sub : X ⊆ doubles F c f)
    (changeD : doubles F c u = doubles F c f \ X) :
    score F c u = score F c f + X.card := by
  have a := double_count T F c f h
  have b := double_count T F c u hu
  rw [changeD] at b
  have d := card_sdiff_add_card_eq_card sub
  omega

/-- The largest maximum-defect cut, dual to DH01's least cut. -/
theorem greatest_cut {P E : Type} [Fintype P] [DecidableEq P] [DecidableEq E]
    (A : P → Finset E) : ∃ S, Best A S ∧ ∀ U, Best A U → U ⊆ S := by
  classical
  obtain ⟨D,hD,_⟩ := canonical A
  let C := univ.filter (Best A)
  obtain ⟨S,hS,hm⟩ := exists_max_image C Finset.card
    ⟨D,mem_filter.mpr ⟨mem_univ _,hD⟩⟩
  have good := (mem_filter.mp hS).2
  refine ⟨S,good,fun U hU => ?_⟩
  have b := lattice good hU
  have t := hm (S ∪ U) (mem_filter.mpr ⟨mem_univ _,b.2⟩)
  exact (eq_of_subset_of_card_le subset_union_left t).symm ▸
    (show U ⊆ S ∪ U from subset_union_right)

/-- Reassign an unmarked leaf to a vertex omitted by its own row.
The donor can itself own repetitions. -/
theorem move_core_leaf (h : Clean T F c f)
    (i : Idx n) (x y : Fin i) (z : Fin n) (hx : x ∉ F i) (hy : y ∉ F i)
    (notParent : x ≠ c i) (leaf : ∀ t, (T i).Adj x t ↔ t = y)
    (outside : ∀ t, z ≠ f i t) (gap : Gap T F c f s(f i y,z)) :
    ∃ v, Clean T F c v ∧ score F c v = score F c f ∧
      Edge F c v = Edge F c f ∧ Outside f {i} v ∧
      Gap T F c v s(f i y,f i x) := by
  classical
  let v : Place n := Function.update f i (Function.update (f i) x z)
  have other (k : Idx n) (hk : k ≠ i) : v k = f k := Function.update_of_ne hk _ _
  have atx : v i x = z := by simp [v]
  have off (a : Fin i) (ha : a ≠ x) : v i a = f i a := by simp [v,ha]
  have inj : ∀ k, Function.Injective (v k) := by
    intro k
    by_cases e : k = i
    · subst k
      intro a b hab
      by_cases ea : a = x
      · subst a
        by_contra eb
        rw [atx,off b (Ne.symm eb)] at hab
        exact outside b hab
      by_cases eb : b = x
      · subst b
        rw [atx,off a ea] at hab
        exact (outside a hab.symm).elim
      rw [off a ea,off b eb] at hab
      exact h.1 i hab
    rw [other _ e]
    exact h.1 k
  have par (k) : v k (c k) = f k (c k) := by
    by_cases e : k = i
    · subst k
      exact off _ notParent.symm
    rw [other _ e]
  have same : Edge F c v = Edge F c f := by
    funext p
    obtain ⟨k,a,ha⟩ := p
    change s(v k (c k),v k a) = s(f k (c k),f k a)
    rw [par]
    by_cases e : k = i
    · subst k
      rw [off a (by rintro rfl; exact hx ha)]
    rw [other _ e]
  let B := fun k : Idx n => {e : Sym2 (Fin n) | k = i ∧ e = s(f i y,z)}
  have fresh : ∀ k e, e ∈ Core T F v k → e ∈ Core T F f k ∨ e ∈ B k := by
    rintro k e ⟨a,ha,b,hb,ab,rfl⟩
    by_cases eq : k = i
    · subst k
      by_cases ax : a = x
      · subst a
        have by' := (leaf b).mp ab
        subst b
        exact .inr ⟨rfl,by rw [atx,off y (Ne.symm ab.ne),Sym2.eq_swap]⟩
      by_cases bx : b = x
      · subst b
        have ay := (leaf a).mp ab.symm
        subst a
        exact .inr ⟨rfl,by rw [atx,off y ax]⟩
      exact .inl ⟨a,ha,b,hb,ab,by rw [off a ax,off b bx]⟩
    exact .inl ⟨a,ha,b,hb,ab,by rw [other _ eq]⟩
  have free : ∀ k e, e ∈ B k → Gap T F c f e := by
    rintro k e ⟨_,rfl⟩
    exact gap
  have sep : ∀ j k : Idx n, j.val < k.val → Disjoint (B j) (B k) := by
    intro j k jk
    apply Set.disjoint_left.mpr
    rintro e ⟨rfl,_⟩ ⟨rfl,_⟩
    exact lt_irrefl _ jk
  obtain ⟨hv,sc⟩ := neutral T F c f v h inj par same B fresh free sep
  have old : s(f i y,f i x) ∈ Core T F f i := ⟨y,hy,x,hx,((leaf y).mpr rfl).symm,rfl⟩
  refine ⟨v,hv,sc,same,fun k hk => other k (by simpa using hk),?_,?_⟩
  · rw [same]
    intro he
    obtain ⟨p,_,hp⟩ := mem_image.mp he
    exact h.2.2.1 p i (hp.symm ▸ old)
  intro k he
  by_cases eq : k = i
  · subst k
    have miss (a) : f i x ≠ v i a := by
      by_cases ax : a = x
      · rw [ax,atx]
        exact (outside x).symm
      rw [off a ax]
      exact fun e => ax (h.1 i e).symm
    obtain ⟨a,_,b,_,_,e⟩ := he
    rcases Sym2.eq_iff.mp e with w|w
    · exact miss b w.2
    · exact miss a w.2
  rcases fresh k _ he with hk|hb
  · rcases lt_or_gt_of_ne (show k.val ≠ i.val from fun e => eq (Subtype.ext e)) with l|l
    · exact Set.disjoint_left.mp (h.2.1 k i l) hk old
    · exact Set.disjoint_left.mp (h.2.1 i k l) old hk
  exact eq hb.1

/-- A certificate on the original placement. Distinct rows suffice to
make all intermediate moves legal without guessing any new embedding. -/
inductive Relay : Finset (Idx n) → Sym2 (Fin n) → Prop
  | start {e} (hole : Gap T F c f e) : Relay ∅ e
  | step {U} (i : Idx n) (x y : Fin i) (z : Fin n)
      (prev : Relay U s(f i y,z)) (unused : i ∉ U)
      (hx : x ∉ F i) (hy : y ∉ F i) (np : x ≠ c i)
      (leaf : ∀ t, (T i).Adj x t ↔ t = y) (out : ∀ t, z ≠ f i t) :
      Relay (insert i U) s(f i y,f i x)

theorem relay_realize (h : Clean T F c f) {U e} (path : Relay T F c f U e) :
    ∃ v, Clean T F c v ∧ score F c v = score F c f ∧
      Edge F c v = Edge F c f ∧ Outside f U v ∧ Gap T F c v e := by
  induction path with
  | start hole => exact ⟨f,h,rfl,rfl,fun _ _ => rfl,hole⟩
  | @step U i x y z _ unused hx hy np leaf out ih =>
    obtain ⟨a,ha,sc,eq,fixU,hole⟩ := ih
    have ai := fixU i unused
    obtain ⟨b,hb,sb,eb,fixI,hg⟩ := move_core_leaf T F c a ha i x y z hx hy np leaf
      (by rw [ai]; exact out) (by rw [ai]; exact hole)
    rw [ai] at hg
    refine ⟨b,hb,sb.trans sc,eb.trans eq,?_,hg⟩
    intro k hk
    exact (fixI k (fun e => hk (mem_insert.mpr (.inl (mem_singleton.mp e))))).trans
      (fixU k (fun e => hk (mem_insert.mpr (.inr e))))

/-- A repeated request needs only its own row untouched. Its partner may
be anywhere in the chain, because each transfer fixes every marked edge. -/
theorem relay_descent (hc : ∀ i, c i ∉ F i) (h : Clean T F c f)
    (bad : score F c f < Fintype.card (Req F))
    (p q : Req F) (ne : p ≠ q) (eq : Edge F c f p = Edge F c f q)
    {U : Finset (Idx n)} (avoid : p.1 ∉ U)
    (z : Fin n) (out : ∀ x ∉ F p.1, z ≠ f p.1 x)
    (path : Relay T F c f U s(f p.1 (c p.1),z)) :
    ∃ v, Clean T F c v ∧ score F c f < score F c v := by
  obtain ⟨a,ha,sc,same,fixU,gap⟩ := relay_realize T F c f h path
  have edge : Edge F c a p = Edge F c a q := by rw [same,eq]
  exact exposed T F c f a hc ha sc.ge bad p (.seed ne edge) z
    (by rw [fixU _ avoid]; exact out) (by rw [fixU _ avoid]; exact gap)

open OMA.R_Erdos743_erdos_743_R2_H2_R1

/-- Sharp external gain for one fixed preparation. A p are the old legal
occupied options, B p are the additional visible holes. -/
theorem gain_iff {P W E : Type} [Fintype P] [Fintype W] [Fintype E]
    [DecidableEq E] [DecidableEq W] (v : P → W) (A B : P → Finset E) (g : P → E)
    (legal : ∀ p, g p ∈ A p) (inj : Function.Injective fun p => (v p,g p))
    (sep : ∀ p q, Disjoint (A p) (B q)) (d t : ℕ) (ht : t ≤ d)
    (budget : (univ.image g).card + d = Fintype.card P) :
    (∃ b : P → E, (∀ p, b p ∈ A p ∪ B p) ∧
      Function.Injective (fun p => (v p,b p)) ∧
      (univ.image g).card + t ≤ (univ.image b).card) ↔
    ∀ S : Finset P, S.card + t ≤ d + (S.biUnion A).card + (S.biUnion B).card := by
  classical
  let C (p) := A p ∪ B p
  have size (S : Finset P) : (S.biUnion C).card = (S.biUnion A).card + (S.biUnion B).card := by
    have dis : Disjoint (S.biUnion A) (S.biUnion B) := by
      apply Finset.disjoint_left.mpr
      intro e he he'
      obtain ⟨p,_,hp⟩ := mem_biUnion.mp he
      obtain ⟨q,_,hq⟩ := mem_biUnion.mp he'
      exact Finset.disjoint_left.mp (sep p q) hp hq
    have eq : S.biUnion C = S.biUnion A ∪ S.biUnion B := by
      ext e
      simp only [C,mem_biUnion,mem_union]
      grind
    rw [eq,card_union_of_disjoint dis]
  constructor
  · rintro ⟨b,hb,_,gain⟩ S
    have sub : S.image b ⊆ S.biUnion C := by
      intro e he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact mem_biUnion.mpr ⟨p,hp,hb p⟩
    have := (loss_subset b (d-t) (by omega) S).trans
      (Nat.add_le_add_right (card_le_card sub) _)
    rw [size] at this
    omega
  intro hall
  have loc : ∀ S : Finset P, (∀ p ∈ S, ∀ q ∈ S, v p = v q) → S.card ≤ (S.biUnion C).card := by
    intro S hv
    refine card_le_card_of_injOn g ?_ ?_
    · exact fun p hp => mem_biUnion.mpr ⟨p,hp,mem_union_left _ (legal p)⟩
    · exact fun p hp q hq e => inj (Prod.ext (hv p hp q hq) e)
  obtain ⟨b,hb,hi,bound⟩ := h1_proved P W E v C (d-t) loc
    (fun S => by rw [size]; have := hall S; omega)
  exact ⟨b,hb,hi,by omega⟩
end DH743
