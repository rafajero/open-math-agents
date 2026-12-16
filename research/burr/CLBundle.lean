import BRResult
/- Burr L13.5 CL. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Partial result. Uses BR, BO and the ranked path construction. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c t b j n r s k : ℕ}
set_option maxHeartbeats 3000000
/-- Cap the demand only when every one of the t parents can be paid for. -/
def ticket (F : Finset V) (t j : ℕ) (x : V) :=
  if t ≤ (inc A F x).card then j else (inc A F x).card

/- At equality the uncoloured set has a regular core and an incoming
rank at least j-t. No assumption of aperiodicity or strong connectivity. -/
include ori in
theorem entryAtEquality (Z F : Finset V) {D E : ℕ} (hc : 0<c) (ht : t<j)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ D ∧ (out A univ x).card ≤ E)
    (bad : ¬ Density.colours A Z r) (cost : D+E+j=r+1)
    (pal : Density.colours A F n) (short : c-1+n≤r)
    (no : ¬ SpinePath A (Z \ F) (ticket A F t j) j c) :
    ∃ U ⊆ Z \ F, (∀ x∈U,D ≤ (inc A U x).card ∧ D ≤ (out A U x).card) ∧
      ∃ f : V → ℕ, Valid A (Z \ F) (ticket A F t j) j f ∧ (∀ x∈U,f x=0) ∧
      ∃ x∈U, ∃ y,A y x ∧ j-t ≤ f y := by
  let h := ticket A F t j
  obtain ⟨f,p,hf,pp,eq⟩ := palette A Z F h hc (r:=r) short pal no
  let G := Mark f ∪ F
  obtain ⟨U,su,ne,lim⟩ := obstruction A ori Z G p pp bad
  have rest {x} (hy : x ∈ U) : x ∈ Z \ F ∧ f x=0 := by
    obtain ⟨u,v⟩ := mem_sdiff.mp (su hy)
    have nz : ¬0 < f x := fun a => v (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩))
    exact ⟨mem_sdiff.mpr ⟨u,fun a => v (mem_union_right _ a)⟩,by omega⟩
  have cap (x) (hx : x∈U) : (out A U x).card ≤ D := by
    apply le_trans _ (thin x (mem_sdiff.mp (rest hx).1).2).1
    apply card_le_card
    intro y hy
    obtain ⟨mem,a⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,(mem_sdiff.mp (rest mem).1).2⟩
  have bill (x) (hx : x∈U) : D ≤ (inc A U x).card ∧
      ((inc A U x).card ≤ D → ∃ y,A y x ∧ j-t ≤ f y) := by
    obtain ⟨u,zero⟩ := rest hx
    have totalOut := (thin x (mem_sdiff.mp u).2).2
    let extra := (Mark f).filter fun y => A y x
    have low := start A _ _ _ hf u zero
    have few : (inc A F x).card < t := by unfold h ticket at low; split at low <;> omega
    have ident : h x=(inc A F x).card := if_neg (not_le.mpr few)
    have fee : (extra.image p).card ≤ j-1-(inc A F x).card := by
      apply little
      intro y hy
      obtain ⟨v,a⟩ := mem_filter.mp hy
      have high := (mem_filter.mp v).2
      have ny : y ≠ x := by intro e;subst x;omega
      have bound := promote A _ _ _ hf a ny high u (.inl zero)
      have := eq y v
      omega
    have split : Near A G x ⊆ (out A G x ∪ inc A F x) ∪ extra := by
      intro y hy
      rcases mem_union.mp hy with e|e
      · obtain ⟨mem,a⟩ := mem_filter.mp e
        rcases mem_union.mp mem with mf|ff
        · exact mem_union_right _ (mem_filter.mpr ⟨mf,a⟩)
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ff,a⟩))
      exact mem_union_left _ (mem_union_left _ e)
    have colors : ((Near A G x).image p).card ≤ (out A G x).card+(inc A F x).card+
        (extra.image p).card := by
      have h := card_le_card (image_mono (f:=p) split)
      rw [image_union] at h
      exact h.trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_image_le.trans (card_union_le _ _)) _))
    have dis : Disjoint (out A U x) (out A G x) :=
      Finset.disjoint_left.mpr fun _ h v => (mem_sdiff.mp (su (mem_filter.mp h).1)).2
          (mem_filter.mp v).1
    have sub : out A U x ∪ out A G x ⊆ out A univ x :=
      union_subset (filter_subset_filter _ (subset_univ _)) (filter_subset_filter _ (subset_univ _))
    have all := card_le_card sub
    rw [card_union_of_disjoint dis] at all
    have := lim x hx
    refine ⟨by omega,?_⟩
    intro tight
    by_contra! miss
    have lowRank : (extra.image p).card ≤ j-t-1 := by
      apply little
      intro y hy
      obtain ⟨v,a⟩ := mem_filter.mp hy
      have := eq y v
      have := miss y a
      omega
    omega
  have both := balance A U D (fun x hx => ⟨(bill x hx).1,cap x hx⟩)
  refine ⟨U,fun _ hx => (rest hx).1,both,f,hf.1,fun _ hx => (rest hx).2,?_⟩
  obtain ⟨x,hx,small⟩ : ∃ x∈U,(inc A U x).card ≤ D := by
    by_contra! all
    have less := sum_lt_sum_of_nonempty ne (fun x hx => (cap x hx).trans_lt (all x hx))
    simp only [inc,out,card_filter] at less
    exact less.ne (sum_comm)
  exact ⟨x,hx,(bill x hx).2 small⟩
#print axioms entryAtEquality

/- Greedy extension from a specified vertex, fixing the point of attachment. -/
omit [Fintype V] in
theorem startChain (U : Finset V) (x : V) (hx : x∈U)
    (deg : ∀ y∈U,n ≤ (out A U y).card) :
    ∃ q : ℕ → V, q 0=x ∧ (∀ i, i<n → q i∈U) ∧
      (∀ i l, i<n → l<n → q i=q l → i=l) ∧ ∀ i, i+1<n → A (q i) (q (i+1)) := by
  induction n with
  | zero => exact ⟨fun _ => x,rfl,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨q,first,inside,inj,path⟩ := ih (fun y hy => (Nat.le_succ _).trans (deg y hy))
    by_cases h : n=0
    · subst n
      exact ⟨q,first,fun i e => by rw [show i=0 by omega,first];exact hx,
        fun i l _ _ _ => by omega,by simp⟩
    have last := inside (n-1) (by omega)
    have small : ((range n).image q).card ≤ n := card_image_le.trans (by simp)
    obtain ⟨z,hz,fresh⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt (deg _ last))
    have diff (i) (hi : i<n) : q i ≠ z := fun e => fresh (mem_image.mpr ⟨i,mem_range.mpr hi,e⟩)
    refine ⟨fun i => if i=n then z else q i,by simp [Ne.symm h,first],?_,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · exact (mem_filter.mp hz).1
      exact inside i (by omega)
    · intro i l hi hl eq
      dsimp only at eq
      split_ifs at eq
      · omega
      · exact (diff l (by omega) eq.symm).elim
      · exact (diff i (by omega) eq).elim
      exact inj _ _ (by omega) (by omega) eq
    intro i hi
    dsimp only
    rw [if_neg (show i≠n by omega)]
    split
    · rw [show i=n-1 by omega]
      exact (mem_filter.mp hz).2
    exact path i (by omega)
#print axioms startChain

omit [Fintype V] in
theorem splice (Z F U : Finset V) (sub : U ⊆ Z \ F)
    (f : V → ℕ) (val : Valid A (Z \ F) (ticket A F t j) j f)
    (off : ∀ v∈U, f v=0) (x y : V) (hx : x∈U) (arc : A y x)
    (len : f y=n) (hn : 0<n) (hc : n<c)
    (deg : ∀ v∈U,c-n ≤ (out A U v).card) :
    ∃ p : Fin c → V, Function.Injective p ∧ (∀ i,p i∈Z \ F) ∧
      (∀ i, p i∈U ↔ n≤ i.val) ∧
      (∀ i,i.val<n → j ≤ ticket A F t j (p i)+i.val) ∧
      ∀ i l,i.val+1=l.val → A (p i) (p l) := by
  obtain ⟨d,last,rank,link⟩ := traceRank A _ _ _ val (n-1) y (by omega)
  obtain ⟨q,beg,mem,qi,chain⟩ := startChain A U x hx deg
  let p (i : Fin c) := if i.val<n then d i.val else q (i.val-n)
  have left (i : Fin c) (h : i.val<n) : p i=d i.val := if_pos h
  have right (i : Fin c) (h : n≤ i.val) : p i=q (i.val-n) := if_neg (by omega)
  have earlier (i : Fin c) (h : i.val<n) : f (p i)=i.val+1 := by
    rw [left i h]; exact rank _ (by omega)
  have part (i : Fin c) : p i∈U ↔ n≤ i.val := by
    by_cases h : i.val<n
    · have := earlier i h
      exact iff_of_false (fun u => by have := off _ u; omega) (by omega)
    rw [right i (by omega)]; exact iff_of_true (mem _ (by omega)) (by omega)
  refine ⟨p,?_,?_,part,?_,?_⟩
  · intro i l e
    have same : n≤ i.val ↔ n≤l.val := by rw [←part,←part,e]
    apply Fin.ext
    by_cases h : i.val<n
    · have r := earlier i h
      rw [e] at r
      have := earlier l (by omega)
      omega
    rw [right i (by omega),right l (by omega)] at e
    have := qi _ _ (by omega) (by omega) e
    omega
  · intro i
    by_cases h : i.val<n
    · have := earlier i h; exact (val _ (by omega : 0<f (p i))).1
    exact sub ((part i).mpr (by omega))
  · intro i hi
    have := earlier i hi
    have := (val _ (by omega : 0<f (p i))).2.1
    omega
  intro i l e
  by_cases h : l.val<n
  · rw [left l h,left i (by omega),← e];exact link _ (by omega)
  rw [right l (by omega)]
  by_cases h' : l.val=n
  · rw [left i (by omega),show i.val=n-1 by omega,last,h',Nat.sub_self,beg];exact arc
  rw [right i (by omega),show l.val-n=i.val-n+1 by omega];exact chain _ (by omega)
#print axioms splice
/- Expansion for two pools, after deleting the path. Only internal exits
are counted for a member of U. A mixed subset is certified on U alone. -/
include ori in
theorem jointExpansion (F U P : Finset V)
    (size : P.card ≤ c) (hb : 0<b)
    (exp : Expand (Thirteen.flip A) (b+c-1) t F)
    (supply : ∀ v∈U, b+(t-1)/2 ≤ (out A U v \ P).card) :
    Expand (Thirteen.flip (fun x y => A x y ∧ y∉P)) (b-1) t (F ∪ U) := by
  let R := fun x y => A x y ∧ y∉P
  let B := fun x y => A x y ∧ y∈U ∧ y∉P
  have asym (x y) (a : B x y) (e : B y x) := ori _ _ a.1 e.1
  have large (v) (hv : v∈U) : b-1+(t-1)/2 < (out B univ v).card := by
    have sub : out A U v \ P ⊆ out B univ v := by
      intro z hz
      obtain ⟨a,d⟩ := mem_sdiff.mp hz
      obtain ⟨mem,e⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨mem_univ _,e,mem,d⟩
    have := (supply v hv).trans (card_le_card sub)
    omega
  have funded := seed B asym U large
  intro J sub ne sz
  by_cases active : (J ∩ U).Nonempty
  · obtain ⟨x,hx,pay⟩ := funded _ inter_subset_right active ((card_le_card inter_subset_left).trans sz)
    refine ⟨x,(mem_inter.mp hx).1,?_⟩
    change b-1 < (out B univ x \ (J ∩ U)).card at pay
    change b-1 < (out R univ x \ J).card
    apply pay.trans_le
    apply card_le_card
    intro y hy
    obtain ⟨a,d⟩ := mem_sdiff.mp hy
    obtain ⟨mem,e,inside,free⟩ := mem_filter.mp a
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem,e,free⟩,fun k => d (mem_inter.mpr ⟨k,inside⟩)⟩
  have only : J ⊆ F := by
    intro y hy
    exact (mem_union.mp (sub hy)).resolve_right (fun h => active ⟨y,mem_inter.mpr ⟨hy,h⟩⟩)
  obtain ⟨x,hx,pay⟩ := exp J only ne sz
  refine ⟨x,hx,?_⟩
  change b+c-1 < (out A univ x \ J).card at pay
  change b-1 < (out R univ x \ J).card
  have cover : out A univ x \ J ⊆ P ∪ (out R univ x \ J) := by
    intro y hy
    by_cases h : y∈P
    · exact mem_union_left _ h
    obtain ⟨a,d⟩ := mem_sdiff.mp hy
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2,h⟩,d⟩)
  have := (card_le_card cover).trans (card_union_le _ _)
  omega
#print axioms jointExpansion

/-- Suffix demand counts equal sites with their multiplicities. -/
def Fits (a : Fin t → Fin c) (j : ℕ) :=
  ∀ z, (a z).val+(univ.filter fun u => (a z).val≤(a u).val).card ≤ j

omit [Fintype V] [DecidableEq V] in
theorem fitsDistinct (a : Fin t → Fin c) (ai : Function.Injective a)
    (pos : ∀ z,(a z).val<j) : Fits a j := by
  intro z
  let J := univ.filter fun u => (a z).val ≤ (a u).val
  have sub : J.image (Fin.val ∘ a) ⊆ Ico (a z).val j := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_Ico.mpr ⟨(mem_filter.mp hv).2,pos v⟩
  have := card_le_card sub
  rw [card_image_of_injective _ (Fin.val_injective.comp ai),Nat.card_Ico] at this
  change (a z).val+J.card ≤ j
  have := pos z
  omega
#print axioms fitsDistinct

/- Hall's condition follows from the earliest member of the request.
The internal vertices are available for every site on the tail. -/
omit [Fintype V] in
theorem splitParents (Z F U : Finset V)
    (p : Fin c → V) (members : ∀ i,p i∈Z \ F)
    (part : ∀ i,p i∈U ↔ n≤ i.val)
    (rich : ∀ i : Fin c,i.val<n → j ≤ ticket A F t j (p i)+i.val)
    (supply : ∀ x∈U,t≤(inc A U x \ univ.image p).card)
    (a : Fin t → Fin c) (fits : Fits a j) :
    ∃ g : Fin t → V, Function.Injective g ∧ ∀ z,
      g z ∈ F ∪ U ∧ A (g z) (p (a z)) ∧ g z ∉ univ.image p := by
  let L (z : Fin t) := inc A (F ∪ U) (p (a z)) \ univ.image p
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,low⟩ := J.exists_min_image (fun v => (a v).val) ne
      have sz : J.card ≤ t := by simpa using card_le_univ J
      have wd : J ⊆ univ.filter fun u => (a z).val ≤ (a u).val :=
        fun u hu => mem_filter.mpr ⟨mem_univ _, low _ hu⟩
      have := card_le_card wd
      have := fits z
      apply le_trans _ (card_le_card (show L z ⊆ J.biUnion L from fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
      by_cases before : (a z).val<n
      · have h := rich (a z) before
        have need : J.card ≤ (inc A F (p (a z))).card := by
          unfold ticket at h
          split at h <;> omega
        apply need.trans
        apply card_le_card
        intro y hy
        obtain ⟨yf,e⟩ := mem_filter.mp hy
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_union_left _ yf,e⟩,?_⟩
        intro inside
        obtain ⟨i,_,rfl⟩ := mem_image.mp inside
        exact (mem_sdiff.mp (members i)).2 yf
      apply (sz.trans (supply _ ((part (a z)).mpr (by omega)))).trans
      apply card_le_card
      exact sdiff_subset_sdiff (filter_subset_filter _ subset_union_right) Subset.rfl
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,pick⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  refine ⟨g,gi,fun z => ?_⟩
  obtain ⟨e,d⟩ := mem_sdiff.mp (pick z)
  exact ⟨(mem_filter.mp e).1,(mem_filter.mp e).2,d⟩
#print axioms splitParents
/-- The required embedding in the reversed, pruned host. -/
def PlacedMany (a : Fin t → Fin c) (w : Fin b → Fin t) :=
  ∃ f : Tree (c+1) t 0 b → V, Function.Injective f ∧
    ∀ x y, Edge (fun z => (a z).succ) Fin.elim0 w x y → A (f x) (f y)

/- Adapt the last-vertex restoration from BOFive.restoreLate to expansion
after deleting the path. No leaf is allowed on the path. -/
include ori in
theorem restoreMany (Z F U : Finset V) (hc : 0<c) (ht : 0<t)
    (a : Fin t → Fin c) (fits : Fits a j) (w : Fin b → Fin t) (onto : Function.Surjective w)
    (exp : Expand (Thirteen.flip A) (b+c-1) t F)
    (high : ∀ x∈Z \ F,c+t+b ≤ (inc A univ x).card)
    (p : Fin c → V) (pi : Function.Injective p) (members : ∀ i,p i∈Z \ F)
    (part : ∀ i,p i∈U ↔ n≤ i.val)
    (rich : ∀ i : Fin c,i.val<n → j ≤ ticket A F t j (p i)+i.val)
    (path : ∀ i l,i.val+1=l.val → A (p i) (p l))
    (supply : ∀ x∈U,t≤(inc A U x \ univ.image p).card ∧
      b+(t-1)/2 ≤ (out A U x \ univ.image p).card) : PlacedMany A a w := by
  have tb : t≤b := by simpa using Fintype.card_le_of_surjective w onto
  obtain ⟨g,gi,pick⟩ := splitParents A Z F U p members part rich (fun x h => (supply x h).1) a fits
  have att (z) := (pick z).2
  let o : Fin c := ⟨0,hc⟩
  have zero : o.val=0 := rfl
  have many : t+b+1 ≤ (inc A univ (p o) \ univ.image p).card := by
    have := outside A ori univ p o
    have := high _ (members o)
    omega
  let R := fun x y => A x y ∧ y∉univ.image p
  have pa : (univ.image p).card ≤ c := card_image_le.trans (by simp)
  have funded : Expand (Thirteen.flip R) (b+0+0-1) t (F ∪ U) :=
    jointExpansion A ori F U _ pa (by omega) exp (fun x hx => (supply x hx).2)
  have ga : (univ.image g).card ≤ 0+t+0 := card_image_le.trans (by simp)
  obtain ⟨l,li,good⟩ := privateLeaves R (d:=0) (c:=0) funded ga g gi
    (fun z => (pick z).1) (fun z => mem_image_of_mem _ (mem_univ z)) w onto
  have la (i) : l i ∉ univ.image p ∪ univ.image g ∧ A (g (w i)) (l i) := by
    exact ⟨fun h => (good i).1 ((mem_union.mp h).resolve_left (good i).2.2),(good i).2.1⟩
  have room : (univ.image g ∪ univ.image l).card < (inc A univ (p o) \ univ.image p).card := by
    have := card_union_le (univ.image g) (univ.image l)
    have ga : (univ.image g).card ≤ t := card_image_le.trans (by simp)
    have lb : (univ.image l).card ≤ b := card_image_le.trans (by simp)
    omega
  obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨mem,fresh⟩ := mem_sdiff.mp hv
  have first := (mem_filter.mp mem).2
  have ng (j) : g j ≠ v := fun h => off (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,h⟩))
  have nl (j) : l j ≠ v := fun h => off (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,h⟩))
  let P : Fin (c+1) → V := Fin.cons v p
  let G : Branch t 0 → V := Sum.elim g Fin.elim0
  have pii : Function.Injective P := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [P]
    · intro e;exfalso;exact fresh (mem_image.mpr ⟨_,mem_univ _,e.symm⟩)
    · intro e;exfalso;exact fresh (mem_image.mpr ⟨_,mem_univ _,e⟩)
    exact fun e => pi e
  have gii : Function.Injective G := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (gi h)
    all_goals first | exact Fin.elim0 i | exact Fin.elim0 j
  have dis (i : Fin (c+1)) (z : Branch t 0) : P i ≠ G z := by
    rcases z with z|z
    · cases i using Fin.cases with
      | zero => simpa [P,G] using (ng z).symm
      | succ i =>
        simp only [P,G,Fin.cons_succ,Sum.elim_inl]
        exact fun e => (att z).2 (mem_image.mpr ⟨i,mem_univ _,e⟩)
    exact Fin.elim0 z
  have edges (i j : Fin (c+1)) (eq : i.val+1=j.val) : A (P i) (P j) := by
    cases j using Fin.cases with
    | zero => simp at eq
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        rw [show j=o from Fin.ext (by simp at eq;omega)]
        simpa [P] using first
      | succ i => simpa [P] using path i j (by simp at eq;omega)
  let root := Sum.elim P G
  refine ⟨Sum.elim root l,joinInj (joinInj pii gii dis) li ?_,?_⟩
  · intro i j
    have hi := (la j).1
    rcases i with i|(z|z)
    · cases i using Fin.cases with
      | zero => simpa [root,P] using (nl j).symm
      | succ i =>
        simp only [root,P,Fin.cons_succ,Sum.elim_inl]
        exact fun e => hi (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,e⟩))
    · exact fun e => hi (mem_union_right _ (mem_image.mpr ⟨z,mem_univ _,e⟩))
    exact Fin.elim0 z
  rintro ((i|(i|i))|i) ((j|(j|j))|j) h <;> simp only [Edge] at h
  · exact edges i j h
  · subst j;simpa [root,G,P] using (att i).1
  · subst i;exact (la j).2
  · exact Fin.elim0 i
#print axioms restoreMany

/- The tail consumes at most c-n internal vertices, irrespective of
the number of requests on it. -/
omit [Fintype V] in
theorem tailCredit (U : Finset V) (p : Fin c → V)
    (part : ∀ i,p i∈U ↔ n≤ i.val) (hn : (t-1)/2<n) (nc : n≤c) (tb : t≤b)
    (both : ∀ x∈U,b+c-1 ≤ (inc A U x).card ∧ b+c-1 ≤ (out A U x).card) :
    ∀ x∈U,t≤(inc A U x \ univ.image p).card ∧ b+(t-1)/2 ≤ (out A U x \ univ.image p).card := by
  let I := univ.filter fun i : Fin c => n≤ i.val
  have sub : I.image Fin.val ⊆ Ico n c := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_Ico.mpr ⟨(mem_filter.mp hv).2,v.isLt⟩
  have size := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at size
  have remaining (B : Finset V) (bu : B ⊆ U) (big : b+c-1 ≤ B.card) :
      b+(t-1)/2 ≤ (B \ univ.image p).card := by
    have bound : B ∩ univ.image p ⊆ I.image p := by
      intro y hy
      obtain ⟨h,e⟩ := mem_inter.mp hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(part _).mp (bu h)⟩)
    have := (card_le_card bound).trans card_image_le
    have := card_sdiff_add_card_inter B (univ.image p)
    omega
  intro x hx
  obtain ⟨i,o⟩ := both _ hx
  exact ⟨tb.trans ((Nat.le_add_right _ _).trans (remaining _ (filter_subset _ _) i)),
    remaining _ (filter_subset _ _) o⟩
#print axioms tailCredit
/- The case of a colourable reserve, including equality. -/
include ori in
theorem colourable (Z F : Finset V) (hc : 0<c) (ht : 0<t)
    (a : Fin t → Fin c) (fits : Fits a (3*t/2+3+s))
    (w : Fin b → Fin t) (onto : Function.Surjective w)
    (exp : Expand (Thirteen.flip A) (b+c-1) t F)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ b+c-1 ∧
      (out A univ x).card ≤ b+c-1+(t-1)/2)
    (bad : ¬ Density.colours A Z (2*(c+t+b+1)-2+s-1))
    (pal : Density.colours A F (c+2*(t+b)+s))
    (high : ∀ x∈Z \ F,c+t+b ≤ (inc A univ x).card) : PlacedMany A a w := by
  let j := 3*t/2+3+s
  have tb : t≤b := by simpa using Fintype.card_le_of_surjective w onto
  by_cases full : SpinePath A (Z \ F) (ticket A F t j) j c
  · obtain ⟨p,pi,ok,path⟩ := full
    exact restoreMany A ori Z F ∅ hc ht a fits w onto exp high p pi
      (fun i => (ok i).1) (n:=c) (by simp) (fun i _ => (ok i).2) path (by simp)
  obtain ⟨U,sub,both,f,val,off,x,hx,y,arc,long⟩ :=
    entryAtEquality A ori Z F hc (show t<j by unfold j;omega)
      thin bad (by unfold j;omega) pal (by omega) full
  have small := bounded A _ _ _ hc full val y
  have hn : (t-1)/2 < f y := by unfold j at long;omega
  obtain ⟨p,pi,mem,part,rich,path⟩ := splice A Z F U sub f val off x y hx arc rfl
    (by omega) small (fun v hv => le_trans (by omega) (both v hv).2)
  exact restoreMany A ori Z F U hc ht a fits w onto exp high p pi mem part rich path
    (tailCredit A U p part hn small.le tb both)
#print axioms colourable
include ori in
theorem manySites (hc : 0<c) (ht : 0<t)
    (a : Fin t → Fin c) (fits : Fits a (3*t/2+3+s))
    (w : Fin b → Fin t) (onto : Function.Surjective w)
    (chi : ((2*(c+t+b+1)-2+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    PlacedMany A a w := by
  have tb : t≤b := by simpa using Fintype.card_le_of_surjective w onto
  obtain ⟨F,exp,thin⟩ := reserve A ori (D:=b+c-1) ht
  by_cases pal : Density.colours A F (c+2*(t+b)+s)
  · let r := 2*(c+t+b+1)-2+s-1
    have large : ((r+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
      rwa [show r+1=2*(c+t+b+1)-2+s by unfold r;omega]
    obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=r) (by unfold r;omega) large
    apply colourable A ori Z F hc ht a fits w onto exp thin bad pal
    intro x hx
    obtain ⟨xz,xf⟩ := mem_sdiff.mp hx
    have d : r ≤ (inc A Z x).card+(out A Z x).card := deg _ xz
    have := (thin x xf).2
    have := liftOut A x Z
    have i : (inc A Z x).card ≤ (inc A univ x).card := liftOut (Thirteen.flip A) x Z
    unfold r at d
    omega
  have pos (z) : (a z).val ≤ 2*b+2+s := by
    have suffix := fits z
    have one : 0 < (univ.filter fun u => (a z).val≤(a u).val).card :=
      card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
    omega
  exact restoreLate A F a w Fin.elim0 hc onto exp (inside A ori F a hc pos pal)
#print axioms manySites

/-- As in Seven.Window, but repeated pivots are permitted. The cumulative
condition counts all attachments at or beyond the current position. -/
def Profile (c t b j : ℕ) (T : Digraph (Fin k)) :=
  ∃ e : Fin k ≃ Tree (c+1) t 0 b, ∃ a : Fin t → Fin c, ∃ w : Fin b → Fin t,
    Fits a j ∧ Function.Surjective w ∧
    ∀ x y, T.Adj x y → Edge (fun z => (a z).succ) Fin.elim0 w (e y) (e x)

theorem profileBound (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2+s : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Profile c t b (3*t/2+3+s) T) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨e,a,w,fit,onto,arcs⟩ := shape
  have hc : 0<c := by have := (a ⟨0,ht⟩).isLt;omega
  have sz : k = c+1+(t+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  rw [← mirror D,← eq,show k=c+t+b+1 by omega] at chi
  obtain ⟨f,fi,fe⟩ := manySites E.Adj asym hc ht a fit w onto chi
  exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩
#print axioms profileBound

theorem profileDual (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2+s : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k))
    (shape : Profile c t b (3*t/2+3+s) T ∨ Profile c t b (3*t/2+3+s) (rev T)) :
    ContainsSubdigraph D T := by
  rcases shape with normal|backwards
  · exact profileBound D ht chi T normal
  rw [←mirror D] at chi
  obtain ⟨f,fi,arcs⟩ := profileBound (rev D) ht chi (rev T) backwards
  exact ⟨f,fi,fun x y e => arcs y x e⟩
#print axioms profileDual

omit [Fintype V] [DecidableEq V] in
theorem fromWindow (T : Digraph (Fin k)) (shape : Seven.Window c t b r T) (bound : min c r ≤ j) :
    Profile c t b j T := by
  obtain ⟨e,a,w,ai,onto,pos,arcs⟩ := shape
  exact ⟨e,a,w,fitsDistinct a ai (fun z => (lt_min (a z).isLt (pos z)).trans_le bound),onto,arcs⟩
#print axioms fromWindow

/-- Every number of distinct forks, with one extra site at no extra cost
relative to Seven.uniform's general branch. -/
theorem wider (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2+(min c r-(3*t/2+3)) : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Seven.Window c t b r T ∨ Seven.Window c t b r (rev T)) :
    ContainsSubdigraph D T := by
  apply profileDual (c:=c) (b:=b) D ht chi T
  exact shape.imp (fun h => fromWindow _ h (by omega)) (fun h => fromWindow _ h (by omega))
#print axioms wider

theorem atBurr (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k))
    (shape : Seven.Window c t b (3*t/2+3) T ∨ Seven.Window c t b (3*t/2+3) (rev T)) :
    ContainsSubdigraph D T := by
  apply wider D ht _ T shape
  rwa [Nat.sub_eq_zero_of_le (min_le_right _ _),Nat.add_zero]
#print axioms atBurr
end BurrP1.Twin.Spine.Multi.Seven.Many
