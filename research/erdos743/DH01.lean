import OMAReductions.R_Erdos743_erdos_743_R2_H2_R1

/- Erdős 743. Rafael Jerônimo de Lima e Silva (@rafajero) and Codex.
   Based on #382818 (@winsid96), H1 #383263 (@shiahn112), R2 (@minimumnz,
   following @davmy). The definitions below name the local lets of H2. -/
namespace DH743
open Finset OMA.R_Erdos743_erdos_743_R2_H2_R1

section Cuts
variable {P E : Type} [DecidableEq E]
def defect (A : P → Finset E) (S : Finset P) : ℤ :=
  (S.card : ℤ) - (S.biUnion A).card

theorem supermodular [DecidableEq P] (A : P → Finset E) (S T : Finset P) :
    defect A S + defect A T ≤ defect A (S ∪ T) + defect A (S ∩ T) := by
  have sub : (S ∩ T).biUnion A ⊆ S.biUnion A ∩ T.biUnion A := by
    intro e h
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp h
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨p,(mem_inter.mp hp).1,he⟩,
      mem_biUnion.mpr ⟨p,(mem_inter.mp hp).2,he⟩⟩
  have := card_le_card sub
  have h := card_union_add_card_inter S T
  have k := card_union_add_card_inter (S.biUnion A) (T.biUnion A)
  unfold defect
  rw [union_biUnion]
  omega

def Best (A : P → Finset E) (S : Finset P) := ∀ T, defect A T ≤ defect A S
def Least (A : P → Finset E) (S : Finset P) :=
  Best A S ∧ ∀ T, Best A T → S ⊆ T

theorem lattice [DecidableEq P] {A : P → Finset E} {S T : Finset P}
    (h : Best A S) (k : Best A T) : Best A (S ∩ T) ∧ Best A (S ∪ T) := by
  have m := supermodular A S T
  have u := h (S ∪ T)
  have v := h (S ∩ T)
  have w := k S
  constructor <;> intro U <;> have := h U <;> omega

theorem canonical [Fintype P] (A : P → Finset E) : ∃ S, Least A S := by
  classical
  obtain ⟨T,_,ht⟩ := exists_max_image univ (defect A) univ_nonempty
  have hn : (univ.filter (Best A)).Nonempty :=
    ⟨T,mem_filter.mpr ⟨mem_univ _,fun U => ht U (mem_univ _)⟩⟩
  obtain ⟨S,hs,hm⟩ := exists_min_image _ card hn
  have h := (mem_filter.mp hs).2
  refine ⟨S,h,fun U hu => ?_⟩
  have le := hm (S ∩ U) (mem_filter.mpr ⟨mem_univ _,(lattice h hu).1⟩)
  exact (eq_of_subset_of_card_le inter_subset_left le) ▸
    (show S ∩ U ⊆ U from inter_subset_right)

theorem grow {A B : P → Finset E} {S T : Finset P}
    (h : Least A S) (k : Least B T) (inc : ∀ p, A p ⊆ B p)
    (gain : ∃ p ∈ S, ∃ e ∈ B p, e ∉ S.biUnion A) :
    defect B T < defect A S ∨ (defect B T = defect A S ∧ S ⊂ T) := by
  have le (U : Finset P) : defect B U ≤ defect A U := by
    have sub : U.biUnion A ⊆ U.biUnion B := by
      intro e he
      obtain ⟨p,hp,hp'⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨p,hp,inc p hp'⟩
    have := card_le_card sub
    unfold defect
    omega
  rcases lt_or_eq_of_le ((le T).trans (h.1 T)) with l|r
  · exact Or.inl l
  have bt : Best A T := fun U => (h.1 U).trans (r.ge.trans (le T))
  refine Or.inr ⟨r,h.2 _ bt,fun back => ?_⟩
  have eq := Subset.antisymm (h.2 _ bt) back
  subst T
  obtain ⟨p,hp,e,he,ha⟩ := gain
  have sub : S.biUnion A ⊂ S.biUnion B := by
    refine ⟨?_,fun rev => ha (rev (mem_biUnion.mpr ⟨p,hp,he⟩))⟩
    intro x hx
    obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨q,hq,inc q hq'⟩
  have := card_lt_card sub
  unfold defect at r
  omega

def Trap (A : P → Finset E) (g : P → E) (S : Finset P) :=
  (∀ p q, p ≠ q → g p = g q → p ∈ S) ∧ ∀ p ∈ S, A p ⊆ S.image g

variable [Fintype P]

theorem trap_eq {A : P → Finset E} {g : P → E} {S : Finset P}
    (legal : ∀ p, g p ∈ A p) (h : Trap A g S) :
    defect A S = (Fintype.card P : ℤ) - (univ.image g).card := by
  classical
  have eq : S.biUnion A = S.image g := by
    apply Subset.antisymm (biUnion_subset_iff_forall_subset.mpr h.2)
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨p,hp,legal p⟩
  have hi : Set.InjOn g (↑(univ \ S) : Set P) := by
    intro p hp q _ he
    exact Classical.byContradiction fun hn => (mem_sdiff.mp hp).2 (h.1 p q hn he)
  have hd : Disjoint ((univ \ S).image g) (S.image g) := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨q,hq,heq⟩ := mem_image.mp he'
    have np := (mem_sdiff.mp hp).2
    exact np (h.1 p q (fun hh => np (hh.symm ▸ hq)) heq.symm)
  have c := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at c
  unfold defect
  rw [eq, ← sdiff_union_of_subset (subset_univ S), image_union,
    card_union_of_disjoint hd,card_image_of_injOn hi]
  omega

theorem best_iff {A : P → Finset E} {g : P → E} {D : Finset P}
    (legal : ∀ p, g p ∈ A p) (bad : (univ.image g).card < Fintype.card P)
    (locked : Trap A g D) (S : Finset P) : Best A S ↔ Trap A g S := by
  let d := Fintype.card P - (univ.image g).card - 1
  have bound : Fintype.card P ≤ (univ.image g).card + (d+1) := by dsimp [d]; omega
  have sub (U : Finset P) : U.image g ⊆ U.biUnion A := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨p,hp,legal p⟩
  constructor
  · intro h
    have l := h D
    rw [trap_eq legal locked] at l
    obtain ⟨eq,rep⟩ := closed_cut g d S _ bound (sub S)
      (by unfold defect at l; dsimp [d]; omega)
    exact ⟨rep,fun p hp e he => eq.symm ▸ mem_biUnion.mpr ⟨p,hp,he⟩⟩
  intro h U
  rw [trap_eq legal h]
  have := loss_subset g (d+1) bound U
  have k := card_le_card (sub U)
  unfold defect
  dsimp [d] at *
  omega
end Cuts

abbrev Idx (n : ℕ) := Set.Icc 2 n
abbrev Place (n : ℕ) := ∀ i : Idx n, Fin i → Fin n
abbrev Mark (n : ℕ) := ∀ i : Idx n, Finset (Fin i)
abbrev Parent (n : ℕ) := ∀ i : Idx n, Fin i
abbrev Req {n} (F : Mark n) := Σ i, ↥(F i)
abbrev Trees := (k : ℕ) → SimpleGraph (Fin k)
variable {n : ℕ} (T : Trees) (F : Mark n) (c : Parent n) (f : Place n)

def Core (i : Idx n) : Set (Sym2 (Fin n)) :=
  {e | ∃ x ∉ F i, ∃ y ∉ F i, (T i).Adj x y ∧ e = s(f i x,f i y)}
def Edge (p : Req F) := s(f p.1 (c p.1),f p.1 p.2)
def Clean : Prop :=
  (∀ i, Function.Injective (f i)) ∧
  (∀ i j : Idx n, i.val < j.val → Disjoint (Core T F f i) (Core T F f j)) ∧
  (∀ p j, Edge F c f p ∉ Core T F f j) ∧
  Function.Injective (fun p : Req F => (f p.1 (c p.1),Edge F c f p))
def score := (univ.image (Edge F c f)).card
def Gap (e : Sym2 (Fin n)) : Prop :=
  e ∉ univ.image (Edge F c f) ∧ ∀ j, e ∉ Core T F f j
noncomputable def options (p : Req F) : Finset (Sym2 (Fin n)) := by
  classical
  exact univ.filter fun e =>
    (∃ z, (∀ x ∉ F p.1, z ≠ f p.1 x) ∧ e = s(f p.1 (c p.1),z)) ∧
    ∀ j, e ∉ Core T F f j

theorem legal (h : Clean T F c f) (p : Req F) : Edge F c f p ∈ options T F c f p := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,⟨f p.1 p.2,fun x hx eq =>
    hx ((h.1 _ eq) ▸ p.2.property),rfl⟩,h.2.2.1 p⟩

theorem concentration {S : Finset (Req F)} (hs : Trap (options T F c f) (Edge F c f) S)
    (a z : Fin n) (hz : Gap T F c f s(a,z)) :
    ∀ p ∈ S, f p.1 (c p.1) = a → ∃ x ∉ F p.1, z = f p.1 x := by
  classical
  intro p hp ha
  by_contra! h
  have m := hs.2 p hp (show s(a,z) ∈ options T F c f p from
    mem_filter.mpr ⟨mem_univ _,⟨z,h,by rw [ha]⟩,hz.2⟩)
  exact hz.1 (image_mono _ (subset_univ S) m)

open SimpleGraph

theorem volume (n : ℕ) : (∑ i : Idx n, (i.val - 1)) = n.choose 2 := by
  refine (sum_subtype (p := fun i => i ∈ Set.Icc 2 n) (Icc 2 n) (fun i => mem_Icc) (fun i : ℕ => i - 1)).symm.trans ?_
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : 2 ≤ n+1
    · have he : Icc 2 (n+1) = insert (n+1) (Icc 2 n) := by
        ext k
        simp only [mem_Icc,mem_insert]
        omega
      rw [he,sum_insert (by simp),ih,Nat.choose_succ_succ n 1,Nat.choose_one_right]
      simp
    · have : n = 0 := by omega
      subst n
      simp

noncomputable def cores (i : Idx n) : Finset (Sym2 (Fin n)) := by
  classical
  exact univ.filter (· ∈ Core T F f i)

theorem cores_mem {e} {i} : e ∈ cores T F f i ↔ e ∈ Core T F f i := by
  classical
  simp [cores]

theorem row_volume (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hl : ∀ i, ∀ x ∈ F i, ∀ y, (T i).Adj x y ↔ y = c i)
    (h : Clean T F c f) (i : Idx n) :
    (cores T F f i).card + (F i).card = i.val - 1 := by
  classical
  let L := fun x => s(f i (c i),f i x)
  have eq : (T i).edgeFinset.image (Sym2.map (f i)) = cores T F f i ∪ (F i).image L := by
    ext e
    constructor
    · intro he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      induction d using Sym2.ind with
      | _ x y =>
        have a := (T i).mem_edgeSet.mp (mem_edgeFinset.mp hd)
        by_cases hx : x ∈ F i
        · have := (hl i x hx y).mp a
          subst y
          exact mem_union_right _ (mem_image.mpr ⟨x,hx,Sym2.eq_swap⟩)
        by_cases hy : y ∈ F i
        · have := (hl i y hy x).mp a.symm
          subst x
          exact mem_union_right _ (mem_image.mpr ⟨y,hy,rfl⟩)
        exact mem_union_left _ ((cores_mem ..).mpr ⟨x,hx,y,hy,a,rfl⟩)
    · intro he
      rcases mem_union.mp he with hm|hm
      · obtain ⟨x,_,y,_,a,rfl⟩ := (cores_mem ..).mp hm
        exact mem_image.mpr ⟨s(x,y),mem_edgeFinset.mpr ((T i).mem_edgeSet.mpr a),rfl⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨s(c i,x),mem_edgeFinset.mpr
        ((T i).mem_edgeSet.mpr ((hl i x hx _).mpr rfl).symm),rfl⟩
  have hd : Disjoint (cores T F f i) ((F i).image L) := by
    refine disjoint_left.mpr ?_
    intro e he he'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he'
    exact h.2.2.1 ⟨i,x,hx⟩ i ((cores_mem ..).mp he)
  have hi : Function.Injective L := by
    intro x y he
    apply h.1 i
    rcases Sym2.eq_iff.mp he with he|he
    · exact he.2
    · exact he.2.trans he.1
  have k := congrArg Finset.card eq
  rw [card_image_of_injective _ (Sym2.map.injective (h.1 i)),card_union_of_disjoint hd,
    card_image_of_injective _ hi] at k
  have w := (hT i i.property).card_edgeFinset
  rw [Fintype.card_fin] at w
  omega

def freq (e : Sym2 (Fin n)) := (univ.filter fun p => Edge F c f p = e).card
theorem freq_le (h : Clean T F c f) (e : Sym2 (Fin n)) : freq F c f e ≤ 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    apply le_trans _ (card_le_two (a := x) (b := y))
    apply card_le_card_of_injOn (fun p : Req F => f p.1 (c p.1))
    · intro p hp
      rcases Sym2.eq_iff.mp (mem_filter.mp hp).2 with he|he
      · exact mem_insert.mpr (.inl he.1)
      · exact mem_insert.mpr (.inr (mem_singleton.mpr he.1))
    · intro p hp q hq he
      exact h.2.2.2 (Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))

noncomputable def holes : Finset (Sym2 (Fin n)) := by
  classical
  exact (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (Gap T F c f)
def doubles := (univ.image (Edge F c f)).filter (fun e => freq F c f e = 2)

theorem double_count (h : Clean T F c f) :
    score F c f + (doubles F c f).card = Fintype.card (Req F) := by
  let R := univ.image (Edge F c f)
  have hv : ∀ e ∈ R, freq F c f e = 1 + if freq F c f e = 2 then 1 else 0 := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have hpos : 0 < freq F c f (Edge F c f p) :=
      card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    have := freq_le T F c f h (Edge F c f p)
    split <;> omega
  have k : (univ : Finset (Req F)).card = ∑ e ∈ R, freq F c f e :=
    card_eq_sum_card_fiberwise (fun p hp => mem_image_of_mem (Edge F c f) hp)
  rw [card_univ, sum_congr rfl hv, sum_add_distrib, ← sum_filter] at k
  simpa [score,doubles,R] using k.symm

theorem balance (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hc : ∀ i, c i ∉ F i) (hl : ∀ i, ∀ x ∈ F i, ∀ y, (T i).Adj x y ↔ y = c i)
    (h : Clean T F c f) : (holes T F c f).card = (doubles F c f).card := by
  classical
  let C := univ.biUnion (cores T F f)
  let R := univ.image (Edge F c f)
  let K := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have dc : (↑(univ : Finset (Idx n)) : Set _).PairwiseDisjoint (cores T F f) := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro e hi hj
    have a := (cores_mem ..).mp hi
    have b := (cores_mem ..).mp hj
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Subtype.ext e)) with l|l
    · exact Set.disjoint_left.mp (h.2.1 i j l) a b
    · exact Set.disjoint_left.mp (h.2.1 j i l) b a
  have dr : Disjoint R C := by
    refine disjoint_left.mpr ?_
    intro e he he'
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he'
    exact h.2.2.1 p i ((cores_mem ..).mp hi)
  have sub : R ∪ C ⊆ K := by
    intro e he
    rcases mem_union.mp he with hr|hr
    · obtain ⟨p,_,rfl⟩ := mem_image.mp hr
      exact mem_edgeFinset.mpr ((top_adj _ _).mpr (fun eq =>
        hc p.1 ((h.1 p.1 eq).symm ▸ p.2.property)))
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    obtain ⟨x,_,y,_,a,rfl⟩ := (cores_mem ..).mp hi
    exact mem_edgeFinset.mpr ((top_adj _ _).mpr (fun eq => a.ne (h.1 i eq)))
  have eq : holes T F c f = K \ (R ∪ C) := by
    ext e
    simp [holes,K,Gap,R,C,cores_mem]
  have tot : C.card + Fintype.card (Req F) = n.choose 2 := by
    unfold C Req
    rw [card_biUnion dc,Fintype.card_sigma,← sum_add_distrib,← volume]
    exact sum_congr rfl fun i _ => by
      rw [Fintype.card_coe]
      exact row_volume T F c f hT hl h i
  have k := card_sdiff_add_card_eq_card sub
  have kv : K.card = n.choose 2 := by
    unfold K
    rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  rw [← eq,card_union_of_disjoint dr,kv] at k
  have u : R.card + (doubles F c f).card = Fintype.card (Req F) :=
    double_count T F c f h
  omega

section Reach
variable {P E : Type} [Fintype P] [DecidableEq E]
inductive Live (A : P → Finset E) (g : P → E) : P → Prop
  | seed {p q} (ne : p ≠ q) (eq : g p = g q) : Live A g p
  | step {p q} (atP : Live A g p) (arc : g q ∈ A p) : Live A g q

omit [Fintype P] in
theorem inside {A : P → Finset E} {g : P → E} {S : Finset P} (h : Trap A g S)
    {p} (l : Live A g p) : p ∈ S := by
  induction l with
  | seed ne eq => exact h.1 _ _ ne eq
  | @step p q _ arc ih =>
    obtain ⟨r,hr,eq⟩ := mem_image.mp (h.2 p ih arc)
    by_cases e : q = r
    · exact e.symm ▸ hr
    exact h.1 q r e eq.symm

theorem live_min {A : P → Finset E} {g : P → E} {D S : Finset P}
    (legalA : ∀ p, g p ∈ A p) (bad : (univ.image g).card < Fintype.card P)
    (locked : Trap A g D) (h : Least A S) (p : P) : p ∈ S ↔ Live A g p := by
  classical
  let R := univ.filter (Live A g)
  have t : Trap A g R := by
    refine ⟨fun x y ne eq => mem_filter.mpr ⟨mem_univ _,.seed ne eq⟩,?_⟩
    intro x hx e he
    have l := (mem_filter.mp hx).2
    obtain ⟨y,_,rfl⟩ := mem_image.mp (locked.2 _ (inside locked l) he)
    exact mem_image_of_mem g (mem_filter.mpr ⟨mem_univ _,.step l he⟩)
  exact ⟨fun hp => (mem_filter.mp (h.2 R ((best_iff legalA bad locked _).mpr t) hp)).2,
    inside ((best_iff legalA bad locked _).mp h.1)⟩

theorem escape_budget {A : P → Finset E} {g : P → E} {d : ℕ}
    (legalA : ∀ p, g p ∈ A p) (budget : Fintype.card P ≤ (univ.image g).card + (d+1))
    (escape : ¬ ∃ S, Trap A g S) (S : Finset P) :
    S.card ≤ (S.biUnion A).card + d := by
  by_contra! fail
  have sub : S.image g ⊆ S.biUnion A := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨p,hp,legalA p⟩
  obtain ⟨eq,rep⟩ := closed_cut g d S _ budget sub fail
  exact escape ⟨S,rep,fun p hp e he => eq.symm ▸ mem_biUnion.mpr ⟨p,hp,he⟩⟩
end Reach

theorem improve (hc : ∀ i, c i ∉ F i) (h : Clean T F c f)
    (bad : score F c f < Fintype.card (Req F))
    (escape : ¬ ∃ S, Trap (options T F c f) (Edge F c f) S) :
    ∃ u, Clean T F c u ∧ score F c f < score F c u := by
  classical
  let d := Fintype.card (Req F) - score F c f - 1
  have budget : Fintype.card (Req F) ≤ (univ.image (Edge F c f)).card + (d+1) := by
    change _ ≤ score F c f + _
    dsimp [d]
    omega
  have loc : ∀ S : Finset (Req F),
      (∀ p ∈ S, ∀ q ∈ S, f p.1 (c p.1) = f q.1 (c q.1)) →
        S.card ≤ (S.biUnion (options T F c f)).card := by
    intro S hv
    refine card_le_card_of_injOn (Edge F c f) ?_ ?_
    · exact fun p hp => mem_biUnion.mpr ⟨p,hp,legal T F c f h p⟩
    · exact fun p hp q hq e => h.2.2.2 (Prod.ext (hv p hp q hq) e)
  obtain ⟨g,hg,hi,ht⟩ := h1_proved (Req F) (Fin n) (Sym2 (Fin n))
    (fun p => f p.1 (c p.1)) (options T F c f) d loc
    (escape_budget (legal T F c f h) budget escape)
  obtain ⟨u,hu,hold,he⟩ := attach_colored F c hc f (fun i => (h.1 i).injOn) g
    (fun p => (mem_filter.mp (hg p)).2.1) hi
  have eq : Edge F c u = g := funext he
  have sub (i) : Core T F u i ⊆ Core T F f i := by
    rintro _ ⟨x,hx,y,hy,a,rfl⟩
    rw [hold _ _ hx,hold _ _ hy]
    exact ⟨x,hx,y,hy,a,rfl⟩
  refine ⟨u,⟨hu,fun i j hij => (h.2.1 i j hij).mono (sub i) (sub j),?_,?_⟩,?_⟩
  · intro p j hm
    rw [eq] at hm
    exact (mem_filter.mp (hg p)).2.2 j (sub j hm)
  · intro p q hpq
    change (u p.1 (c p.1),Edge F c u p) = (u q.1 (c q.1),Edge F c u q) at hpq
    rw [eq,hold _ _ (hc _),hold _ _ (hc _)] at hpq
    exact hi hpq
  · unfold score at *
    rw [eq]
    dsimp [d,score] at ht
    omega

def Outside (U : Finset (Idx n)) (u : Place n) :=
  ∀ i ∉ U, u i = f i

/-- The choice of the edge precedes the choice of the new embeddings. -/
theorem first_entry (U : Finset (Idx n))
    (privateRows : ∀ p q, p ≠ q → Edge F c f p = Edge F c f q → p.1 ∉ U)
    {p} (live : Live (options T F c f) (Edge F c f) p) :
    (p.1 ∉ U ∧ ∀ u, Clean T F c u → Outside f U u →
      Live (options T F c u) (Edge F c u) p) ∨
    ∃ q : Req F, q.1 ∈ U ∧ ∀ u, Clean T F c u → Outside f U u →
      Gap T F c u (Edge F c f q) → ¬ ∃ S, Trap (options T F c u) (Edge F c u) S := by
  classical
  induction live with
  | @seed p q ne eq =>
    have a := privateRows _ _ ne eq
    have b := privateRows _ _ ne.symm eq.symm
    refine .inl ⟨a,fun u _ ho => .seed ne ?_⟩
    unfold Edge
    rw [ho _ a,ho _ b]
    exact eq
  | @step p q _ arc ih =>
    rcases ih with ⟨hp,path⟩|done
    · obtain ⟨z,hz,he⟩ := (mem_filter.mp arc).2.1
      by_cases hq : q.1 ∈ U
      · refine .inr ⟨q,hq,?_⟩
        intro u hu ho gap
        rintro ⟨S,hs⟩
        have m : Edge F c f q ∈ options T F c u p := by
          refine mem_filter.mpr ⟨mem_univ _,⟨z,?_,?_⟩,gap.2⟩
          · rw [ho _ hp]; exact hz
          · rw [ho _ hp]; exact he
        exact gap.1 (image_mono _ (subset_univ S) (hs.2 p (inside hs (path u hu ho)) m))
      refine .inl ⟨hq,?_⟩
      intro u hu ho
      refine .step (path u hu ho) (mem_filter.mpr ⟨mem_univ _,⟨z,?_,?_⟩,hu.2.2.1 q⟩)
      · rw [ho _ hp]; exact hz
      · unfold Edge
        rw [ho _ hp,ho _ hq]
        exact he
    · exact .inr done

theorem block (hc : ∀ i, c i ∉ F i)
    (bad : score F c f < Fintype.card (Req F))
    (U : Finset (Idx n))
    (privateRows : ∀ p q, p ≠ q → Edge F c f p = Edge F c f q → p.1 ∉ U)
    {p} (live : Live (options T F c f) (Edge F c f) p) (pin : p.1 ∈ U) :
    ∃ q : Req F, q.1 ∈ U ∧ ∀ u, Clean T F c u → Outside f U u →
      score F c f ≤ score F c u → Gap T F c u (Edge F c f q) →
      ∃ v, Clean T F c v ∧ score F c f < score F c v := by
  obtain ⟨q,hq,step⟩ := (first_entry T F c f U privateRows live).resolve_left (fun h => h.1 pin)
  refine ⟨q,hq,?_⟩
  intro u hu ho le gap
  rcases le.eq_or_lt with eq|lt
  · rw [eq] at bad ⊢
    exact improve T F c u hc hu bad (step u hu ho gap)
  exact ⟨u,hu,lt⟩

theorem no_new_pair (u : Place n)
    (h : ∀ p q, Edge F c u p = Edge F c u q → Edge F c f p = Edge F c f q) :
    score F c f ≤ score F c u := by
  classical
  let A := univ.image (Edge F c f)
  have rep (e : ↥A) : ∃ p, Edge F c f p = e.val := by
    obtain ⟨p,_,he⟩ := mem_image.mp e.property
    exact ⟨p,he⟩
  choose r hr using rep
  let b (e : ↥A) : ↥(univ.image (Edge F c u)) :=
    ⟨Edge F c u (r e),mem_image_of_mem _ (mem_univ _)⟩
  have hi : Function.Injective b := by
    intro e e' he
    apply Subtype.ext
    exact (hr e).symm.trans ((h _ _ (congrArg Subtype.val he)).trans (hr e'))
  have cLe := Fintype.card_le_of_injective b hi
  rw [Fintype.card_coe, Fintype.card_coe] at cLe
  exact cLe

/-- Every eligible exterior request blocks every hole attainable by repacking U.
The edge tested here may have been a core edge before the move. -/
def Rigid : Prop :=
  ∀ (U : Finset (Idx n)) (p : Req F), p.1 ∉ U →
    (∀ u, Clean T F c u → Outside f U u → Live (options T F c u) (Edge F c u) p) →
    ∀ u, Clean T F c u → Outside f U u → score F c f ≤ score F c u →
    ∀ z, Gap T F c u s(f p.1 (c p.1),z) → ∃ x ∉ F p.1, z = f p.1 x

theorem rigid_of_max (hc : ∀ i, c i ∉ F i)
    (bad : score F c f < Fintype.card (Req F))
    (maxi : ∀ u, Clean T F c u → score F c u ≤ score F c f) :
    Rigid T F c f := by
  classical
  intro U p hp path u hu ho le z hz
  have bu := (maxi u hu).trans_lt bad
  have locked : ∃ S, Trap (options T F c u) (Edge F c u) S := by
    by_contra no
    obtain ⟨v,hv,more⟩ := improve T F c u hc hu bu no
    exact (maxi v hv).not_gt (le.trans_lt more)
  obtain ⟨S,hs⟩ := locked
  have r := concentration T F c u hs _ z hz p (inside hs (path u hu ho))
    (by rw [ho _ hp])
  rw [ho _ hp] at r
  exact r

def Hard : Prop := ∀ (m : ℕ) (G : Trees),
  (∀ k ∈ Set.Icc 2 m, (G k).IsTree) →
  ∀ (M : Mark m) (b : Parent m), (∀ i, (M i).Nonempty) →
    (∀ i, b i ∉ M i) →
    (∀ i, ∀ x ∈ M i, ∀ y, (G i).Adj x y ↔ y = b i) →
    ∀ a, Clean G M b a → score M b a < Fintype.card (Req M) →
    (∃ S, Least (options G M b a) S ∧ Trap (options G M b a) (Edge M b a) S) →
    Rigid G M b a → ∃ u, Clean G M b u ∧ score M b a < score M b u

theorem to_H2 (step : Hard) : OMA.R_Erdos743_erdos_743_R2_H2_R1.H2 := by
  classical
  intro m G ht M b hn hc hl core edge clean sc a ha bad S rep closed
  change Clean G M b a at ha
  change score M b a < Fintype.card (Req M) at bad
  change ∃ u, Clean G M b u ∧ score M b a < score M b u
  have hs : Trap (options G M b a) (Edge M b a) S := by
    refine ⟨rep,?_⟩
    intro p hp e he
    obtain ⟨⟨z,hz,rfl⟩,h⟩ := (mem_filter.mp he).2
    exact closed p hp z hz h
  obtain ⟨D,hD⟩ := canonical (options G M b a)
  have htrap := (best_iff (legal G M b a ha) bad hs D).mp hD.1
  by_contra miss
  push Not at miss
  exact (step m G ht M b hn hc hl a ha bad ⟨D,hD,htrap⟩
    (rigid_of_max G M b a hc bad miss)).elim fun u hu => (miss u hu.1).not_gt hu.2

end DH743
