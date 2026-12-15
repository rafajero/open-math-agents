import Four
/-!
# A polynomial near-spanning range for Loebl–Komlós–Sós

Research by @rafajero, continuing Four.lean (838831f6).
Here d is the number of unused vertices, not n-k.
-/
open Finset SimpleGraph
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four
namespace LKS.Growing
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

/-- A family of edges indexed by E contains m disjoint pairs or m
pairs sharing a centre, assuming the usual quadratic size bound. -/
theorem petals {E A : Finset W} {N : W → Finset W}
    (sub : ∀ t ∈ E, N t ⊆ A) (pair : ∀ t ∈ E, (N t).card = 2)
    (simple : ∀ t ∈ E, ∀ s ∈ E, t ≠ s → (N t ∩ N s).card ≤ 1)
    {m : ℕ} (hm : 0 < m) (many : 2*m*m ≤ E.card) :
    ∃ P ⊆ E, m ≤ P.card ∧ ∃ K ⊆ A, K.card ≤ 1 ∧
      ∀ t ∈ P, ∀ s ∈ P, t ≠ s → N t ∩ N s ⊆ K := by
  by_cases star : ∃ x ∈ A, m ≤ (E.filter fun y => x ∈ N y).card
  · obtain ⟨x,hx,h⟩ := star
    refine ⟨_,filter_subset _ _,h,{x},singleton_subset_iff.mpr hx,by simp,?_⟩
    intro t ht s hs ne
    obtain ⟨te,tx⟩ := mem_filter.mp ht
    obtain ⟨se,sx⟩ := mem_filter.mp hs
    have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨tx,sx⟩))
      (by rw [card_singleton]; exact simple _ te _ se ne)
    exact he.ge
  push Not at star
  let Good (P : Finset W) := ∀ t ∈ P, ∀ s ∈ P, t ≠ s → N t ∩ N s ⊆ (∅ : Finset W)
  classical
  let D := E.powerset.filter Good
  have empty : ∅ ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Good]⟩
  obtain ⟨P,hP,mx⟩ := exists_max_image D card ⟨_,empty⟩
  obtain ⟨ps,pg⟩ := mem_filter.mp hP
  have pe := mem_powerset.mp ps
  refine ⟨P,pe,?_,∅,empty_subset _,by simp,pg⟩
  by_contra! short
  let Z := P.biUnion N
  have cover : E ⊆ Z.biUnion (fun x => E.filter fun t => x ∈ N t) := by
    intro t ht
    by_contra no
    have free (s) (hs : s ∈ P) : N t ∩ N s ⊆ ∅ := by
      intro x hx
      obtain ⟨xt,xs⟩ := mem_inter.mp hx
      exact (no (mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨s,hs,xs⟩,mem_filter.mpr ⟨ht,xt⟩⟩)).elim
    have out : t ∉ P := by
      intro h
      have q := card_le_card (free t h)
      rw [inter_self,card_empty,pair _ ht] at q
      omega
    have bigger : insert t P ∈ D := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨ht,pe⟩),?_⟩
      intro i hi j hj ij
      rcases mem_insert.mp hi with rfl|hi₀ <;> rcases mem_insert.mp hj with rfl|hj₀
      · contradiction
      · exact free _ hj₀
      · rw [inter_comm]; exact free _ hi₀
      exact pg i hi₀ j hj₀ ij
    have := mx _ bigger
    rw [card_insert_of_notMem out] at this
    omega
  have zc : Z.card ≤ P.card*2 :=
    card_biUnion_le_card_mul _ _ _ (fun t h => (pair _ (pe h)).le)
  have few : E.card ≤ Z.card*m := by
    refine (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ ?_)
    intro x hx
    obtain ⟨t,ht,xh⟩ := mem_biUnion.mp hx
    exact (star x (sub _ (pe ht) xh)).le
  have := Nat.mul_lt_mul_of_pos_right (show Z.card < 2*m by omega) hm
  omega

variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

omit [Fintype W] in
/-- Two-sided counting of the missing edges. -/
lemma miss_count {U X : Finset V} {d r : ℕ}
    (out : X ⊆ Uᶜ) (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d)
    (bad : ∀ w ∈ X, r ≤ (U \ G.neighborFinset w).card) :
    X.card*r ≤ U.card*d := by
  apply card_mul_le_card_mul (fun w u => ¬G.Adj w u)
  · intro w hw
    have h : bipartiteAbove (fun w u => ¬G.Adj w u) U w = U \ G.neighborFinset w := by
      ext u
      simp [mem_bipartiteAbove]
    rw [h]
    exact bad w hw
  intro u hu
  refine (card_le_card ?_).trans (cap _ hu)
  intro w hw
  obtain ⟨hw,no⟩ := mem_filter.mp hw
  exact mem_sdiff.mpr ⟨out hw,fun a => no ((G.mem_neighborFinset _ _).mp a).symm⟩

omit [Fintype W] in
/-- A row avoiding all columns with fewer than r available rows. -/
lemma seed {U : Finset V} {d r : ℕ}
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d)
    (large : (d+1)*r < U.card) :
    ∃ i ∈ U, ∀ w ∉ U, G.Adj i w → r ≤ (U ∩ G.neighborFinset w).card := by
  let X := Uᶜ.filter fun w => (U ∩ G.neighborFinset w).card < r
  have many : X.card ≤ d := by
    have cnt : X.card*(U.card-r) ≤ U.card*d := by
      apply miss_count (filter_subset _ _) cap
      intro w hw
      have lt := (mem_filter.mp hw).2
      have := card_sdiff_add_card_inter U (G.neighborFinset w)
      omega
    by_contra! big
    have h := (Nat.mul_le_mul_right _ big).trans cnt
    rw [Nat.add_mul,one_mul] at large
    rw [show d.succ = d+1 by rfl,Nat.add_mul,one_mul,Nat.mul_sub,Nat.mul_comm U.card] at h
    omega
  have sub : ¬ U ⊆ X.biUnion (fun w => U ∩ G.neighborFinset w) := by
    intro h
    have t : U.card ≤ X.card*r := (card_le_card h).trans
      (card_biUnion_le_card_mul _ _ _ (fun _ hw => (mem_filter.mp hw).2.le))
    have := t.trans (Nat.mul_le_mul_right r many)
    rw [Nat.add_mul,one_mul] at large
    omega
  obtain ⟨i,hi,no⟩ := not_subset.mp sub
  refine ⟨i,hi,?_⟩
  intro w hw iw
  by_contra! low
  exact no (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_compl.mpr hw,low⟩,
    mem_inter.mpr ⟨hi,(G.mem_neighborFinset _ _).mpr iw.symm⟩⟩)

/-- Allocate d different witnesses per selected column, preserving earlier
rows. R indexes the edges already assigned, including the initial ones. -/
lemma allocate {A P K I : Finset W} {U : Finset V} {i : V}
    (sub : ∀ t ∈ P, T.neighborFinset t ⊆ A)
    (pair : ∀ t ∈ P, (T.neighborFinset t).card = 2)
    (ks : K ⊆ A) (kc : K.card ≤ 1)
    (dis : ∀ t ∈ P, ∀ s ∈ P, t ≠ s → T.neighborFinset t ∩ T.neighborFinset s ⊆ K)
    (ip : I ⊆ P) {f : W → V} (fi : Set.InjOn f ↑A) (fu : A.image f = U)
    (fk : ∀ x ∈ K, f x = i) (C : Finset V)
    (good : ∀ w ∈ C, w ∉ U ∧ G.Adj i w ∧
      2*P.card+1 ≤ (U ∩ G.neighborFinset w).card)
    (d : ℕ) (room : I.card+C.card*d ≤ P.card) :
    ∃ R ⊆ P, I ⊆ R ∧ R.card ≤ I.card+C.card*d ∧
      ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ (∀ x ∈ K, g x = i) ∧
      (∀ t ∈ I, ∀ x ∈ T.neighborFinset t, g x = f x) ∧
      ∀ w ∈ C, ∃ J ⊆ R, d ≤ J.card ∧ ∀ t ∈ J, w ∈ options T G U g t := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨I,ip,Subset.refl _,by simp,f,fi,fu,fk,fun _ _ _ _ => rfl,by simp⟩
  | @insert w C wc ih =>
    rw [card_insert_of_notMem wc,Nat.add_mul,one_mul] at room ⊢
    obtain ⟨R,rp,ir,rc,g,gi,gu,gk,gf,ok⟩ := ih
      (fun t ht => good _ (mem_insert_of_mem ht)) (by omega)
    obtain ⟨out,iw,num⟩ := good w (mem_insert_self _ _)
    obtain ⟨S,sp,sc⟩ := exists_subset_card_eq
      (show d ≤ (P \ R).card by rw [card_sdiff_of_subset rp]; omega)
    let X := K ∪ R.biUnion (fun t => T.neighborFinset t)
    let Y := S.biUnion (fun t => T.neighborFinset t)
    have sx : X ⊆ A := by
      apply union_subset ks
      intro x h
      obtain ⟨t,ht,hx⟩ := mem_biUnion.mp h
      exact sub _ (rp ht) hx
    have sy : Y ⊆ A := by
      intro x h
      obtain ⟨t,ht,hx⟩ := mem_biUnion.mp h
      exact sub _ (mem_sdiff.mp (sp ht)).1 hx
    have cx : X.card ≤ 1+R.card*2 := (card_union_le _ _).trans (Nat.add_le_add kc
      (card_biUnion_le_card_mul _ _ _ (fun _ ht => (pair _ (rp ht)).le)))
    have cy : Y.card ≤ S.card*2 := card_biUnion_le_card_mul _ _ _
      (fun _ ht => (pair _ (mem_sdiff.mp (sp ht)).1).le)
    let L := (U ∩ G.neighborFinset w) \ X.image g
    have sl : L ⊆ (A \ X).image g := by
      intro u hu
      obtain ⟨hu,xu⟩ := mem_sdiff.mp hu
      have mem := (mem_inter.mp hu).1
      rw [← gu] at mem
      obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
      exact mem_image_of_mem g (mem_sdiff.mpr ⟨hx,fun h => xu (mem_image_of_mem g h)⟩)
    have en : (Y \ X).card ≤ L.card := by
      have low := card_le_card_sdiff_add_card (s := U ∩ G.neighborFinset w) (t := X.image g)
      have := card_image_le (s := X) (f := g)
      have := card_le_card (show Y \ X ⊆ Y from sdiff_subset)
      unfold L
      omega
    obtain ⟨h,hi,hu,hg,hl⟩ := refit i sx sy gi gu sl en
    have keep (t) (ht : t ∈ R) (x) (hx : x ∈ T.neighborFinset t) : h x = g x :=
      hg _ (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,hx⟩))
    have hk (x) (hx : x ∈ K) : h x = i := (hg x (mem_union_left _ hx)).trans (gk _ hx)
    refine ⟨R ∪ S,union_subset rp (sp.trans sdiff_subset),ir.trans subset_union_left,
      (card_union_le _ _).trans (by omega),h,hi,hu,hk,
      fun t ht x hx => (keep _ (ir ht) x hx).trans (gf _ ht _ hx),?_⟩
    intro u uC
    rcases mem_insert.mp uC with rfl|uC
    · refine ⟨S,subset_union_right,sc.ge,?_⟩
      intro t ht
      apply opt_iff.mpr
      refine ⟨out,?_⟩
      intro x hx
      by_cases kx : x ∈ K
      · rw [hk _ kx]; exact iw
      have nx : x ∉ X := by
        intro xh
        obtain ⟨a,ha,xa⟩ := mem_biUnion.mp ((mem_union.mp xh).resolve_left kx)
        obtain ⟨tp,tr⟩ := mem_sdiff.mp (sp ht)
        exact kx (dis t tp a (rp ha) (fun e => tr (e.symm ▸ ha)) (mem_inter.mpr ⟨hx,xa⟩))
      have nh := hl x (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨t,ht,hx⟩,nx⟩)
      exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_sdiff.mp nh).1).2).symm
    obtain ⟨J,jr,ej,hj⟩ := ok u uC
    refine ⟨J,jr.trans subset_union_left,ej,?_⟩
    intro t ht
    obtain ⟨ou,adj⟩ := opt_iff.mp (hj t ht)
    exact opt_iff.mpr ⟨ou,fun x hx => by rw [keep _ (jr ht) _ hx]; exact adj x hx⟩

/-- Number of two-element neighbourhoods required in the selected star or matching. -/
def width (d : ℕ) := 2*d+4*d*d

/-- Reserve d witnesses for every neighbour of a single high row. Thus
deleting fewer than d free-side vertices leaves at least b options in total. -/
theorem large_lists {A B : Finset W} {U : Finset V} {d : ℕ}
    (ht : T.IsTree) (pos : 1 ≤ d) (eq : U.card = A.card)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d)
    (size : (d+1)*(2*width d+1) < U.card)
    (sub : ∀ t ∈ B, T.neighborFinset t ⊆ A)
    (many : 2*width d*width d ≤ (B.filter fun y => T.degree y = 2).card) :
    ∃ f : W → V, Set.InjOn f ↑A ∧ A.image f = U ∧
      ∃ i ∈ U, ∀ w ∉ U, G.Adj i w →
        ∃ J ⊆ B, d ≤ J.card ∧ ∀ t ∈ J, w ∈ options T G U f t := by
  let E := B.filter fun y => T.degree y = 2
  have pe (t) (ht : t ∈ E) : (T.neighborFinset t).card = 2 :=
    (card_neighborFinset_eq_degree _ _).trans (mem_filter.mp ht).2
  have eb : E ⊆ B := filter_subset _ _
  obtain ⟨P₀,ps,pc,K,ks,kc,dis⟩ := petals
    (fun t (h : t ∈ E) => sub t (eb h)) pe (fun _ _ _ _ ne => overlap ht ne)
    (by unfold width; omega : 0 < width d) many
  obtain ⟨P,pp,cp⟩ := exists_subset_card_eq pc
  have pb := pp.trans (ps.trans eb)
  obtain ⟨i,iu,safe⟩ := seed cap size
  obtain ⟨f,fi,fu,hk⟩ := place_block i ks (singleton_subset_iff.mpr iu) eq
    (by rw [card_singleton]; exact kc)
  have fk (x) (hx : x ∈ K) : f x = i := mem_singleton.mp (hk x hx)
  obtain ⟨I,ip,ic⟩ := exists_subset_card_eq (show 2*d ≤ P.card by rw [cp]; unfold width; omega)
  let Z := Uᶜ ∩ G.neighborFinset i
  let C := Z.filter fun w => d ≤ (I.filter fun t => w ∉ options T G U f t).card
  have good (w) (hw : w ∈ C) : w ∉ U ∧ G.Adj i w ∧
      2*P.card+1 ≤ (U ∩ G.neighborFinset w).card := by
    obtain ⟨out,iw⟩ := mem_inter.mp (mem_filter.mp hw).1
    have a := (G.mem_neighborFinset _ _).mp iw
    exact ⟨mem_compl.mp out,a,by rw [cp]; exact safe _ (mem_compl.mp out) a⟩
  have cnt : C.card*d ≤ I.card*(2*d) := by
    apply card_mul_le_card_mul (fun w t => w ∉ options T G U f t)
    · intro w hw
      exact (mem_filter.mp hw).2
    intro t ht
    have low := opt_bound (U := U) (G := G) (T := T) (w := t) (f := f) (d := d)
      (fun x hx => cap _ (fu ▸ mem_image_of_mem f (sub _ (pb (ip ht)) hx)))
    rw [(mem_filter.mp (ps (pp (ip ht)))).2] at low
    have le : C.filter (fun w => w ∉ options T G U f t) ⊆ Uᶜ \ options T G U f t :=
      fun w hw => mem_sdiff.mpr ⟨mem_compl.mpr (good _ (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
    have out : options T G U f t ⊆ Uᶜ := sdiff_subset
    have := card_sdiff_add_card_eq_card out
    exact (card_le_card le).trans (by omega)
  have room : I.card+C.card*d ≤ P.card := by
    rw [ic,cp]
    rw [ic,Nat.mul_assoc 2 d (2*d),← Nat.mul_assoc d 2 d,Nat.mul_comm d 2,
      ← Nat.mul_assoc,← Nat.mul_assoc] at cnt
    exact Nat.add_le_add_left cnt _
  obtain ⟨R,rp,_,_,g,gi,gu,_,gf,gc⟩ := allocate (fun t h => sub t (pb h))
    (fun _ h => pe _ (ps (pp h))) ks kc (fun _ h _ h' => dis _ (pp h) _ (pp h'))
    ip fi fu fk C good d room
  refine ⟨g,gi,gu,i,iu,?_⟩
  intro w out iw
  by_cases hw : w ∈ C
  · obtain ⟨J,jr,big,ok⟩ := gc _ hw
    exact ⟨J,jr.trans (rp.trans pb),big,ok⟩
  have few : (I.filter fun t => w ∉ options T G U f t).card < d :=
    lt_of_not_ge (fun ge => hw (mem_filter.mpr
      ⟨mem_inter.mpr ⟨mem_compl.mpr out,(G.mem_neighborFinset _ _).mpr iw⟩,ge⟩))
  refine ⟨I.filter fun t => w ∈ options T G U f t,(filter_subset _ _).trans (ip.trans pb),?_,?_⟩
  · have := card_filter_add_card_filter_not (s := I) (fun t => w ∈ options T G U f t)
    omega
  intro t ht
  obtain ⟨it,a⟩ := mem_filter.mp ht
  exact opt_iff.mpr ⟨out,fun x hx => by rw [gf _ it _ hx]; exact (opt_iff.mp a).2 x hx⟩

/-- Reserve d columns that miss at most d rows each. All of the selected
neighbourhoods can then be placed into their common support. -/
lemma small_lists {A S : Finset W} {U : Finset V} {d b : ℕ}
    (i : V) (eq : U.card = A.card) (le : A.card ≤ b) (cv : Uᶜ.card = b+d)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d)
    (sub : S ⊆ A) (room : S.card+d*d ≤ A.card) :
    ∃ f : W → V, Set.InjOn f ↑A ∧ A.image f = U ∧
      ∃ Z : Finset V, Z.card = d ∧ ∀ y, T.neighborFinset y ⊆ S → Z ⊆ options T G U f y := by
  let X := Uᶜ.filter fun w => (U \ G.neighborFinset w).card ≤ d
  have xc : d ≤ X.card := by
    by_contra! low
    have cnt := miss_count (G := G) (U := U) (r := d+1)
      (show Uᶜ \ X ⊆ Uᶜ from sdiff_subset) cap (by
        intro w h
        obtain ⟨hw,nw⟩ := mem_sdiff.mp h
        exact Nat.lt_of_not_ge (fun he => nw (mem_filter.mpr ⟨hw,he⟩)))
    have := card_sdiff_add_card_eq_card (show X ⊆ Uᶜ from filter_subset _ _)
    have h := Nat.mul_le_mul_right d (show U.card ≤ (Uᶜ \ X).card by omega)
    rw [Nat.mul_add,mul_one] at cnt
    omega
  obtain ⟨Z,zx,zc⟩ := exists_subset_card_eq xc
  let M := Z.biUnion fun w => U \ G.neighborFinset w
  have mc : M.card ≤ d*d := by
    have m : M.card ≤ Z.card*d := card_biUnion_le_card_mul _ _ _
      (fun _ hw => (mem_filter.mp (zx hw)).2)
    rwa [zc] at m
  have := card_le_card_sdiff_add_card (s := U) (t := M)
  obtain ⟨f,fi,fu,fl⟩ := place_block i sub (show U \ M ⊆ U from sdiff_subset) eq (by omega)
  refine ⟨f,fi,fu,Z,zc,?_⟩
  intro y ys w wz
  apply opt_iff.mpr
  refine ⟨mem_compl.mp (mem_filter.mp (zx wz)).1,?_⟩
  intro x hx
  obtain ⟨xu,xm⟩ := mem_sdiff.mp (fl _ (ys hx))
  by_contra no
  exact xm (mem_biUnion.mpr ⟨w,wz,mem_sdiff.mpr ⟨xu,fun a => no
    ((G.mem_neighborFinset _ _).mp a).symm⟩⟩)

omit [Fintype W] [DecidableEq W] in
/-- A Hall witness lies at one of the two ends of the size range. -/
lemma ends {B J : Finset W} {e : W → ℕ} {d : ℕ} (sub : J ⊆ B)
    (large : d*(d+1) < B.card) (sum : (∑ t ∈ B, e t) ≤ B.card)
    (cost : ∀ t ∈ J, B.card+1-J.card ≤ e t*d) :
    J.card ≤ d ∨ B.card < J.card+d := by
  by_contra! no
  obtain ⟨big,small⟩ := no
  have prod : J.card*(B.card+1-J.card) ≤ B.card*d := by
    calc
      _ = ∑ _t ∈ J, (B.card+1-J.card) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ t ∈ J, e t*d := sum_le_sum cost
      _ ≤ ∑ t ∈ B, e t*d := sum_le_sum_of_subset sub
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right d sum
  have z := Nat.mul_le_mul_right (B.card-d-J.card) (show d+1 ≤ J.card from big)
  rw [show B.card+1-J.card = (B.card-d-J.card)+(d+1) by omega,Nat.mul_add,
    Nat.mul_add J.card d,mul_one,Nat.mul_comm J.card d,Nat.mul_comm B.card d] at prod
  rw [Nat.add_mul,one_mul,Nat.mul_sub,Nat.mul_sub] at z
  rw [Nat.mul_add,mul_one] at large
  omega

omit [Fintype W] in
/-- A large deficient set forces many pairs and leaves no very large degree. -/
lemma abundant {B J : Finset W} {e : W → ℕ} {d : ℕ}
    (sub : J ⊆ B) (pos : ∀ y ∈ J, 1 ≤ e y)
    (tot : (∑ y ∈ B, e y) ≤ B.card)
    (large : B.card < J.card+d) :
    B.card ≤ (B.filter fun t => e t = 1).card + 2*d ∧
      ∀ w ∈ B, e w ≤ d := by
  have mass : (∑ t ∈ J, e t) ≤ B.card := (sum_le_sum_of_subset sub).trans tot
  constructor
  · let S := J.filter fun t => e t = 1
    have le : S ⊆ B.filter fun t => e t = 1 := fun t h =>
      mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have sj : S ⊆ J := filter_subset _ _
    have ge : (J \ S).card*2 ≤ ∑ t ∈ J \ S, e t := by
      rw [← sum_const_nat (s := J \ S) (m := 2) (f := fun _ => 2) (fun _ _ => rfl)]
      apply sum_le_sum
      intro t ht
      obtain ⟨tj,ns⟩ := mem_sdiff.mp ht
      have := pos _ tj
      have no : e t ≠ 1 := fun he => ns (mem_filter.mpr ⟨tj,he⟩)
      omega
    have lo : (∑ _t ∈ S, 1) ≤ ∑ t ∈ S, e t := sum_le_sum (fun t h => pos _ (sj h))
    rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at lo
    have := sum_sdiff sj (f := e)
    have := card_sdiff_add_card_eq_card sj
    have := card_le_card le
    omega
  intro w hw
  have h : J.erase w ⊆ B.erase w := fun t ht =>
    mem_erase.mpr ⟨(mem_erase.mp ht).1,sub (mem_erase.mp ht).2⟩
  have p : (∑ _t ∈ J.erase w, 1) ≤ ∑ t ∈ B.erase w, e t :=
    (sum_le_sum (fun t ht => pos _ (mem_erase.mp ht).2)).trans (sum_le_sum_of_subset h)
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at p
  have := sum_erase_add B e hw
  have := pred_card_le_card_erase (s := J) (a := w)
  omega

/-- The first threshold ensures small obstructing lists have such large
degrees that even their union (omitting one list) has ample room. -/
def cubic (d : ℕ) := (d*d+d)*d+d

/-- Sufficient threshold on the larger bipartition class for all trees. -/
def quartic (d : ℕ) := 2*width d*width d + 2*d

lemma sizes {d b : ℕ} (pos : 1 ≤ d) (big : quartic d ≤ b) :
    cubic d ≤ b ∧ (d+1)*(2*width d+1)+d ≤ b := by
  have p := Nat.mul_le_mul_left d pos
  rw [mul_one] at p
  have h : d+2 ≤ width d ∧ d*d+d ≤ width d := by
    unfold width
    rw [Nat.mul_assoc 4]
    omega
  have h1 := Nat.mul_le_mul (show d*d+d ≤ 2*width d by omega) (show d ≤ width d by omega)
  have h2 := Nat.mul_le_mul_left (2*width d) h.1
  rw [show d+2 = d+1+1 by omega,Nat.mul_add (2*width d) (d+1),mul_one] at h2
  unfold quartic at big
  unfold cubic
  rw [Nat.mul_add (d+1),mul_one,Nat.mul_comm (d+1)]
  omega

omit [Fintype W] in
/-- Isolate at most d expensive lists. -/
lemma expensive {B : Finset W} {N : W → Finset W} {e : W → ℕ} {d a : ℕ}
    (pos : 1 ≤ d) (small : a ≤ B.card) (big : cubic d ≤ B.card)
    (tot : (∑ y ∈ B, e y)+1 = a)
    (sz : ∀ t ∈ B, (N t).card ≤ e t+1)
    {C : Finset W} (cb : C ⊆ B) (cost : ∀ y ∈ C, B.card+1-d ≤ e y*d)
    {w : W} (wc : w ∈ C) :
    d < e w ∧ ((C.erase w).biUnion N).card+d*d ≤ a := by
  unfold cubic at big
  have heavy (y) (cy : y ∈ C) : d*d+d < e y := by
    have l := cost _ cy
    exact Nat.lt_of_mul_lt_mul_right (by omega : (d*d+d)*d < e y*d)
  have cc : C.card ≤ d := by
    by_contra! no
    have u : (d+1)*(B.card+1-d) ≤ B.card*d := by
      calc
        _ ≤ C.card*(B.card+1-d) := Nat.mul_le_mul_right _ no
        _ = ∑ _t ∈ C, (B.card+1-d) := (sum_const_nat (fun _ _ => rfl)).symm
        _ ≤ ∑ t ∈ C, e t*d := sum_le_sum cost
        _ ≤ ∑ t ∈ B, e t*d := sum_le_sum_of_subset cb
        _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have help := Nat.mul_le_mul_left (d*d+d) pos
    rw [mul_one] at help
    rw [Nat.add_mul,one_mul,Nat.mul_sub,Nat.mul_add,mul_one,Nat.mul_comm B.card] at u
    omega
  have st : ((C.erase w).biUnion N).card ≤ ∑ t ∈ C.erase w, (e t+1) :=
    (card_biUnion_le).trans (sum_le_sum fun _ h => sz _ (cb (mem_erase.mp h).2))
  rw [sum_add_distrib,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at st
  have lim : (∑ t ∈ C, e t) ≤ ∑ t ∈ B, e t := sum_le_sum_of_subset cb
  have := sum_erase_add C e wc
  have := card_erase_add_one wc
  have := heavy w wc
  omega

/-- The cubic bound suffices unless the larger class consists almost
entirely of vertices of degree two. No diameter or maximum degree bound. -/
theorem polynomial (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) {d : ℕ} (pos : 1 ≤ d)
    (size : cubic d ≤ Aᶜ.card)
    (blocks : Aᶜ.card ≤ (Aᶜ.filter fun t => T.degree t = 2).card+2*d → quartic d ≤ Aᶜ.card)
    (hs : Fintype.card V = Fintype.card W + d)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  let B := Aᶜ
  let e (t : W) := T.degree t-1
  let C := B.filter fun y => B.card+1-d ≤ e y*d
  change A.card ≤ B.card at small
  change cubic d ≤ B.card at size
  have size' : d*(d+1) < B.card := by
    unfold cubic at size
    have u := Nat.mul_le_mul_left (d*d+d) pos
    rw [mul_one] at u
    rw [Nat.mul_add,mul_one]
    omega
  have order : A.card+B.card = Fintype.card W := card_add_card_compl A
  have ge : 1*(d+1) ≤ d*(d+1) := Nat.mul_le_mul_right (d+1) pos
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have bi : T.IsBipartiteWith ↑B ↑A := by
    constructor
    · exact Set.disjoint_left.mpr (fun _ h1 h2 => mem_compl.mp h1 h2)
    intro x y h
    by_cases hx : x ∈ A
    · exact .inr ⟨hx,mem_compl.mpr ((part x y h).mp hx)⟩
    exact .inl ⟨mem_compl.mpr hx,(part y x h.symm).mpr hx⟩
  have sub : ∀ w ∈ B, T.neighborFinset w ⊆ A :=
    fun _ hw => isBipartiteWith_neighborFinset_subset bi hw
  have sum : (∑ y ∈ B, T.degree y) + 1 = A.card + B.card := by
    rw [isBipartiteWith_sum_degrees_eq_card_edges bi,ht.card_edgeFinset,order]
  have one (y : W) (_ : y ∈ B) : 1 ≤ T.degree y := by
    obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨u,(T.mem_neighborFinset _ _).mpr hu⟩
  have tot : ∑ y ∈ B, e y = A.card-1 := by
    unfold e
    rw [sum_tsub_distrib B one,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one]
    omega
  let H := univ.filter fun x => Fintype.card W ≤ G.degree x + 1
  have hi : ∀ x ∈ H, Fintype.card W - 1 ≤ G.degree x := by
    intro x hx
    have h : Fintype.card W ≤ G.degree x + 1 := (mem_filter.mp hx).2
    omega
  obtain ⟨v,hv⟩ := common_pivot H A.card _ (by omega) med hi (by omega)
  obtain ⟨U,haveK,cU⟩ := exists_subset_card_eq hv
  have cV : Uᶜ.card = B.card + d := by have := card_add_card_compl U; omega
  let D (u : V) := Uᶜ \ G.neighborFinset u
  have cap (u : V) (hu : u ∈ U) : (D u).card ≤ d := by
    have h : Fintype.card W ≤ G.degree u + 1 :=
      (mem_filter.mp (mem_filter.mp (haveK hu)).1).2
    have bo := outside_bound (G := G) U u hu B.card (by omega)
    unfold D
    omega
  have common (u : V) (hu : u ∈ U) : G.Adj u v := (mem_filter.mp (haveK hu)).2
  have nv : v ∉ U := fun h => (common v h).ne rfl
  have positive : 1 ≤ A.card := by
    obtain ⟨t,h⟩ := card_pos.mp (show 0 < B.card by omega)
    have h1 := one _ h
    have h2 := card_le_card (sub _ h)
    rw [card_neighborFinset_eq_degree] at h2
    omega
  have tot' : (∑ t ∈ B, e t) ≤ B.card := by omega
  have obstruction (f : W → V) (fi : Set.InjOn f ↑A) (fu : A.image f = U) :
      ∃ J ⊆ B, ∃ R : Finset V, 2 ≤ J.card ∧ R.card < J.card ∧
        (∀ t ∈ J, options T G U f t ⊆ R) ∧
        ((J ⊆ C ∧ J.card ≤ d) ∨
        (B.card < J.card+d ∧ B.card ≤ (B.filter fun t => T.degree t = 2).card+2*d ∧
         ∀ w ∈ B, e w ≤ d)) := by
    obtain ⟨J,sj,R,low,le⟩ := deficit part fail fi fu
    change J ⊆ B at sj
    have mem (a) (ha : a ∈ A) : f a ∈ U := fu ▸ mem_image_of_mem f ha
    obtain ⟨t,h⟩ := card_pos.mp (show 0 < J.card by omega)
    have vr : v ∈ R := le t h (opt_iff.mpr ⟨nv,fun a ha => common _ (mem a (sub t (sj h) ha))⟩)
    have := card_pos.mpr (show R.Nonempty from ⟨_,vr⟩)
    have cost (y) (hy : y ∈ J) : B.card+1-J.card ≤ e y*d := by
      have h1 := opt_bound (T := T) (G := G) (U := U) (f := f) (w := y) (d := d)
        (fun a ha => cap _ (mem a (sub y (sj hy) ha)))
      have h2 := card_le_card (le y hy)
      have := one _ (sj hy)
      unfold e
      rw [Nat.sub_mul,one_mul]
      omega
    refine ⟨J,sj,R,by omega,low,le,?_⟩
    rcases ends sj size' tot' cost with few|many
    · exact .inl ⟨fun y hy => mem_filter.mpr ⟨sj hy,by have := cost y hy; omega⟩,few⟩
    have ge (y) (hy : y ∈ J) : 1 ≤ e y := by
      by_contra! bad
      have z := cost _ hy
      rw [show e y = 0 by omega,zero_mul] at z
      have := card_le_card sj
      omega
    obtain ⟨ab,bd⟩ := abundant sj ge tot' many
    have inc : (B.filter fun t => e t = 1) ⊆ B.filter fun t => T.degree t = 2 := by
      intro y hy
      obtain ⟨yb,ey⟩ := mem_filter.mp hy
      unfold e at ey
      exact mem_filter.mpr ⟨yb,by omega⟩
    exact .inr ⟨many,by have := card_le_card inc; omega,bd⟩
  by_cases pack : C.Nonempty
  · obtain ⟨w,wc⟩ := pack
    have cb : C ⊆ B := filter_subset _ _
    let S := (C.erase w).biUnion (fun t => T.neighborFinset t)
    have sa : S ⊆ A := by
      intro x hx
      obtain ⟨y,hy,xy⟩ := mem_biUnion.mp hx
      exact sub y (cb (mem_erase.mp hy).2) xy
    obtain ⟨heavy,room⟩ := expensive (N := fun t => T.neighborFinset t) (e := e) pos small size
      (by omega) (by intro t _; rw [card_neighborFinset_eq_degree]; unfold e; omega)
      cb (fun _ h => (mem_filter.mp h).2) wc
    obtain ⟨f,fi,fu,Z,zc,hz⟩ := small_lists (T := T) v cU small cV cap sa room
    obtain ⟨J,_,R,tj,low,le,kind⟩ := obstruction f fi fu
    rcases kind with ⟨jc,few⟩|⟨_,_,bd⟩
    · obtain ⟨y,yh⟩ := card_pos.mp (show 0 < (J.erase w).card by
        have := pred_card_le_card_erase (s := J) (a := w)
        omega)
      obtain ⟨yw,yj⟩ := mem_erase.mp yh
      have ys : T.neighborFinset y ⊆ S :=
        fun _ h => mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨yw,jc yj⟩,h⟩
      have := card_le_card ((hz y ys).trans (le y yj))
      omega
    exact heavy.not_ge (bd w (cb wc))
  have wide (f : W → V) (fi : Set.InjOn f ↑A) (fu : A.image f = U) :
      ∃ J ⊆ B, ∃ R : Finset V, R.card < J.card ∧
        (∀ t ∈ J, options T G U f t ⊆ R) ∧
        B.card < J.card+d ∧ B.card ≤ (B.filter fun t => T.degree t = 2).card+2*d ∧
        J.card < A.card := by
    obtain ⟨J,sj,R,tj,low,le,kind⟩ := obstruction f fi fu
    rcases kind with ⟨jc,_⟩|⟨many,ab,_⟩
    · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < J.card by omega)
      exact (pack ⟨y,jc hy⟩).elim
    have ge (y) (hy : y ∈ J) : 1 ≤ e y := by
      have h1 := opt_bound (T := T) (G := G) (U := U) (f := f) (w := y) (d := d)
        (fun a ha => cap _ (fu ▸ mem_image_of_mem f (sub y (sj hy) ha)))
      have h2 := card_le_card (le y hy)
      have := card_le_card sj
      have := one _ (sj hy)
      unfold e
      by_contra! h
      rw [show T.degree y = 1 by omega,one_mul] at h1
      omega
    have p : (∑ _t ∈ J, 1) ≤ ∑ t ∈ B, e t :=
      (sum_le_sum ge).trans (sum_le_sum_of_subset sj)
    rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at p
    exact ⟨J,sj,R,low,le,many,ab,by omega⟩
  obtain ⟨g,gi,gu,_⟩ := place_block (A := A) (C := A) (U := U) (L := U)
    v (Subset.refl _) (Subset.refl _) cU cU.ge
  obtain ⟨J₀,_,_,_,_,j₀,ab,jc⟩ := wide g gi gu
  have big : quartic d ≤ B.card := blocks ab
  have u := (sizes pos big).2
  have pairs : 2*width d*width d ≤ (B.filter fun y => T.degree y = 2).card := by
    unfold quartic at big
    omega
  obtain ⟨f,fi,fu,i,iu,hf⟩ := large_lists ht pos cU cap (by omega) sub pairs
  obtain ⟨J,sj,R,low,le,many,_,_⟩ := wide f fi fu
  have full : Uᶜ ∩ G.neighborFinset i ⊆ R := by
    intro w hw
    obtain ⟨out,iw⟩ := mem_inter.mp hw
    obtain ⟨L,lb,lc,hl⟩ := hf _ (mem_compl.mp out) ((G.mem_neighborFinset _ _).mp iw)
    by_contra no
    have lj : L ⊆ B \ J :=
      fun t ht => mem_sdiff.mpr ⟨lb ht,fun hj => no (le _ hj (hl _ ht))⟩
    have := card_le_card lj
    have := card_sdiff_add_card_eq_card sj
    omega
  have := card_le_card full
  have := card_le_card sj
  have := card_sdiff_add_card_inter Uᶜ (G.neighborFinset i)
  have h := cap _ iu
  unfold D at h
  omega

/-- All tree shapes, with an unbounded number d of extra vertices.
For d ≥ 1 the sole additional numerical hypothesis is
2 * (2 * (2*d + 4*d^2)^2 + 2*d) ≤ k+1. -/
theorem growing_slack (n k d : ℕ) (pos : 1 ≤ d) (eq : n = k+1+d)
    (size : 2*quartic d ≤ k+1)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  obtain ⟨A,sm,part⟩ := small_side ht
  have big : quartic d ≤ Aᶜ.card := by
    have h := card_add_card_compl A
    rw [Fintype.card_fin] at h
    omega
  apply polynomial ht A part sm pos (sizes pos big).1 (fun _ => big)
  · simpa only [Fintype.card_fin] using eq
  · simpa only [Fintype.card_fin,Nat.succ_le_succ_iff] using med

end LKS.Growing
