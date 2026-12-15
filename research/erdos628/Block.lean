import Near
import OMAReductions.R_Erdos628_erdos_628_R2_H2_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Erdős 628, P2. @rafajero with Codex. Auxiliary results, not the conjecture.
   Uses R2 of @aptimass and our reduction in PR #299239, commit 8d603697.
   The independent-class argument is related to Brown--Jung (1969) and
   Stiebitz (1988), as surveyed in Song (2022), Lemmas 2.1 and 3.1.
   The matching uses Mathlib's finite Hall theorem.
   Near.lean (commit 80ad607a) supplies the P1 overlap bound for denseOverlap.
   The key pair criterion splitOfCrossDeficit is independent of Near. -/
namespace E628.Block
open Finset OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def rk (S : Finset V) := (G.induce (S : Set V)).chromaticNumber.toNat
def Stable (S : Finset V) := ∀ p ∈ S, ∀ q ∈ S, ¬ G.Adj p q
def Proper (X : Finset V) (f : V → ℕ) :=
  ∀ p ∈ X, ∀ q ∈ X, G.Adj p q → f p ≠ f q
def Critical (B : Finset V) (b : ℕ) :=
  rk G B = b ∧ ∀ u ∈ B, rk G (B.erase u) < b
def LeastCore (W B : Finset V) (b : ℕ) :=
  B ⊆ W ∧ b ≤ rk G B ∧ ∀ D ⊆ W, b ≤ rk G D → B.card ≤ D.card
def Split (W : Finset V) (a b : ℕ) :=
  ∃ S ⊆ W, a ≤ rk G S ∧ b ≤ rk G (W \ S)
noncomputable def nb (B : Finset V) (x : V) : Finset V := by
  classical
  exact B.filter (G.Adj x)
noncomputable def pool (I B P : Finset V) (b : ℕ) : Finset V := by
  classical
  exact I.filter fun x => (∃ y ∈ P, G.Adj x y) ∧ b ≤ (nb G (B \ P) x).card + 1

variable {W B I P D X : Finset V} {a b : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem nbMem {x y : V} : y ∈ nb G B x ↔ y ∈ B ∧ G.Adj x y := by
  classical
  unfold nb
  exact mem_filter

omit [Fintype V] in
theorem poolMem {x : V} : x ∈ pool G I B P b ↔
    x ∈ I ∧ (∃ y ∈ P, G.Adj x y) ∧ b ≤ (nb G (B \ P) x).card + 1 := by
  classical
  unfold pool
  exact mem_filter

theorem rmono (h : D ⊆ B) : rk G D ≤ rk G B :=
  (join_facts G (rk G) (color_minimum G)).1 h

theorem runion (A B : Finset V) : rk G (A ∪ B) ≤ rk G A + rk G B :=
  (join_facts G (rk G) (color_minimum G)).2.1 A B

omit [DecidableEq V] in
theorem stableLow (h : Stable G P) : rk G P ≤ 1 := by
  let f := fun _ : V => (0 : ℕ)
  have hi : P.image f ⊆ {0} := by
    rintro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_singleton_self _
  have hv : rk G P ≤ (P.image f).card :=
    (color_minimum G P).2 ⟨f, fun x hx y hy e => False.elim (h x hx y hy e),rfl⟩
  exact hv.trans (by simpa using card_le_card hi)

theorem leastCritical (mn : LeastCore G W B b) : Critical G B b := by
  obtain ⟨D,db,rd,cd⟩ := rankCore (rankSmall G (rk G) (color_minimum G))
    (runion G) mn.2.1
  have h := eq_of_subset_of_card_le db (mn.2.2 D (db.trans mn.1) rd.ge)
  rw [← h]
  exact ⟨rd,cd⟩

/-- A vertex of a critical set has neighbours in all colours after deletion. -/
theorem minDegree (cr : Critical G D b) {x : V} (hx : x ∈ D) :
    b ≤ (nb G D x).card + 1 := by
  classical
  let T := D.erase x
  obtain ⟨f,hf,cf⟩ := (color_minimum G T).1
  have rt : rk G T < b := cr.2 x hx
  have su : T.image f ⊆ (nb G D x).image f := by
    intro c hc
    by_contra bad
    let g := fun y => if y = x then c else f y
    have proper : Proper G D g := by
      intro y hy z hz e
      by_cases ey : y = x
      · subst y
        have zne := e.ne.symm
        simp only [g,if_pos rfl,if_neg zne]
        exact fun h => bad (mem_image.mpr ⟨z,(nbMem G).mpr ⟨hz,e⟩,h.symm⟩)
      by_cases ez : z = x
      · subst z
        simp only [g,if_neg ey,if_pos rfl]
        exact fun h => bad (mem_image.mpr ⟨y,(nbMem G).mpr ⟨hy,e.symm⟩,h⟩)
      simp only [g,if_neg ey,if_neg ez]
      exact hf _ (mem_erase.mpr ⟨ey,hy⟩) _ (mem_erase.mpr ⟨ez,hz⟩) e
    have sub : D.image g ⊆ T.image f := by
      intro _ hm
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
      by_cases ey : y = x
      · simpa only [g,if_pos ey] using hc
      · simpa only [g,if_neg ey] using mem_image_of_mem f
          (show y ∈ T from mem_erase.mpr ⟨ey,hy⟩)
    have d : rk G D ≤ (D.image g).card := (color_minimum G D).2 ⟨g,proper,rfl⟩
    have e : (D.image g).card ≤ rk G T := (card_le_card sub).trans cf.le
    exact (not_lt.mpr (d.trans e)) (by rw [cr.1]; exact rt)
  have le := (card_le_card su).trans card_image_le
  have h := runion G {x} T
  have st := rankSmall G (rk G) (color_minimum G) {x}
  have et : insert x T = D := insert_erase hx
  rw [singleton_union,et,cr.1] at h
  rw [card_singleton] at st
  change (T.image f).card = rk G T at cf
  omega

/-- I may be any independent class whose removal saves one colour on the low side. -/
def Class (X I : Finset V) (a : ℕ) :=
  I ⊆ X ∧ Stable G I ∧ rk G (X \ I) + 2 ≤ a

/-- Transfer an independent block P across the cut. Only vertices of the
removed class that see P and have at least b-1 neighbours left in B are needed. -/
theorem blockExchange (bal : a + b = rk G W + 1)
    (cl : Class G (W \ B) I a) (ind : Stable G P) :
    ∃ D ⊆ (B \ P) ∪ pool G I B P b, Critical G D b := by
  classical
  let J := I.filter fun x => ∃ y ∈ P, G.Adj x y
  have ji : J ⊆ I := filter_subset _ _
  have anti : ∀ x ∈ I \ J, ∀ y ∈ P, ¬G.Adj x y := by
    intro x hx y hy e
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,y,hy,e⟩)
  have st : Stable G ((I \ J) ∪ P) := by
    intro x hx y hy
    rcases mem_union.mp hx with ax|bx <;> rcases mem_union.mp hy with ay|by'
    · exact cl.2.1 x (mem_sdiff.mp ax).1 y (mem_sdiff.mp ay).1
    · exact anti x ax y by'
    · exact fun h => anti y ay x bx h.symm
    · exact ind x bx y by'
  let Y := ((W \ B) \ I) ∪ ((I \ J) ∪ P)
  have ly : rk G Y < a := by
    have h := runion G ((W \ B) \ I) ((I \ J) ∪ P)
    have h' := stableLow G st
    have h'' := cl.2.2
    unfold Y
    omega
  have sw : W ⊆ Y ∪ ((B \ P) ∪ J) := by
    intro x hx
    by_cases xb : x ∈ B
    · by_cases xp : x ∈ P
      · exact mem_union_left _ (mem_union_right _ (mem_union_right _ xp))
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨xb,xp⟩))
    by_cases xi : x ∈ I
    · by_cases xj : x ∈ J
      · exact mem_union_right _ (mem_union_right _ xj)
      · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨xi,xj⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,xb⟩,xi⟩))
  have lb := (rmono G sw).trans (runion G Y ((B \ P) ∪ J))
  obtain ⟨D,sub,rd,cd⟩ := rankCore (rankSmall G (rk G) (color_minimum G))
    (runion G) (show b ≤ rk G ((B \ P) ∪ J) by omega)
  have cr : Critical G D b := ⟨rd,cd⟩
  refine ⟨D,?_,cr⟩
  intro x hx
  rcases mem_union.mp (sub hx) with left|right
  · exact mem_union_left _ left
  apply mem_union_right
  have below : nb G D x ⊆ nb G (B \ P) x := by
    intro y hy
    obtain ⟨yd,e⟩ := (nbMem G).mp hy
    exact (nbMem G).mpr ⟨(mem_union.mp (sub yd)).resolve_right
      (fun yj => cl.2.1 _ (ji right) _ (ji yj) e),e⟩
  exact (poolMem G).mpr ⟨ji right,(mem_filter.mp right).2,
    (minDegree G cr hx).trans (Nat.add_le_add_right (card_le_card below) _)⟩

theorem poolBound (bal : a + b = rk G W + 1) (mn : LeastCore G W B b)
    (cl : Class G (W \ B) I a) (pb : P ⊆ B) (ind : Stable G P) :
    P.card ≤ (pool G I B P b).card ∧
    (P.card = (pool G I B P b).card →
     LeastCore G W ((B \ P) ∪ pool G I B P b) b) := by
  obtain ⟨D,ds,cr⟩ := blockExchange G bal cl ind
  have su : pool G I B P b ⊆ I := fun _ hx => ((poolMem G).mp hx).1
  have sw : (B \ P) ∪ pool G I B P b ⊆ W :=
    union_subset (sdiff_subset.trans mn.1) ((su.trans cl.1).trans sdiff_subset)
  have high := cr.1.ge.trans (rmono G ds)
  have k := (mn.2.2 _ sw high).trans (card_union_le _ _)
  have l := card_sdiff_add_card_eq_card pb
  refine ⟨by omega,fun eq => ⟨sw,high,?_⟩⟩
  intro T tw ht
  refine (card_union_le _ _).trans ?_
  have := mn.2.2 _ tw ht
  omega

omit [Fintype V] in
theorem poolStrong {x : V} (pb : P ⊆ B) (hx : x ∈ pool G I B P b) :
    b ≤ (nb G B x).card := by
  obtain ⟨_,⟨y,yp,e⟩,d⟩ := (poolMem G).mp hx
  have sub : insert y (nb G (B \ P) x) ⊆ nb G B x := by
    apply insert_subset ((nbMem G).mpr ⟨pb yp,e⟩)
    intro v hv
    obtain ⟨m,h⟩ := (nbMem G).mp hv
    exact (nbMem G).mpr ⟨(mem_sdiff.mp m).1,h⟩
  have n : y ∉ nb G (B \ P) x := fun hy => (mem_sdiff.mp ((nbMem G).mp hy).1).2 yp
  have k := card_le_card sub
  rw [card_insert_of_notMem n] at k
  exact d.trans k

/-- There is a matching from every stable P into each colour class.
The matched neighbour has at least b neighbours in B, including its partner.
This does not assert that the matching itself is a legal simultaneous exchange. -/
theorem strongMatching (bal : a + b = rk G W + 1) (mn : LeastCore G W B b)
    (cl : Class G (W \ B) I a) (pb : P ⊆ B) (ind : Stable G P) :
    ∃ f : ↥P → V, Function.Injective f ∧
      ∀ y, f y ∈ I ∧ G.Adj (f y) y.val ∧ b ≤ (nb G B (f y)).card := by
  classical
  let t : ↥P → Finset V := fun y => I.filter fun x =>
    G.Adj x y.val ∧ b ≤ (nb G B x).card
  have hall : ∀ s : Finset ↥P, s.card ≤ (s.biUnion t).card := by
    intro s
    let T := s.image Subtype.val
    have tp : T ⊆ P := by
      intro _ h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact x.property
    have tb := tp.trans pb
    have st : Stable G T := fun x hx y hy => ind x (tp hx) y (tp hy)
    have lb := (poolBound G bal mn cl tb st).1
    have eq : T.card = s.card := card_image_of_injective s Subtype.val_injective
    rw [← eq]
    apply lb.trans
    apply card_le_card
    intro x hx
    obtain ⟨xi,⟨y,yt,e⟩,_⟩ := (poolMem G).mp hx
    obtain ⟨z,zs,rfl⟩ := mem_image.mp yt
    exact mem_biUnion.mpr ⟨z,zs,mem_filter.mpr ⟨xi,e,poolStrong G tb hx⟩⟩
  obtain ⟨f,hf,h⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,hf,fun y => mem_filter.mp (h y)⟩

/-- Recognize a removable class in a proper colouring taking fewer than a colours. -/
theorem colorClass {f : V → ℕ} (hf : Proper G X f) (size : (X.image f).card < a)
    {u : ℕ} (hu : u ∈ X.image f) : Class G X (X.filter (fun x => f x = u)) a := by
  let I := X.filter fun x => f x = u
  refine ⟨filter_subset _ _,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨xw,xe⟩ := mem_filter.mp hx
    obtain ⟨yw,ye⟩ := mem_filter.mp hy
    exact hf x xw y yw e (xe.trans ye.symm)
  have r : rk G (X \ I) ≤ ((X \ I).image f).card :=
    (color_minimum G (X \ I)).2 ⟨f,fun x hx y hy =>
      hf x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1,rfl⟩
  have sub : (X \ I).image f ⊆ (X.image f).erase u := by
    intro _ h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨xw,xn⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun e => xn (mem_filter.mpr ⟨xw,e⟩),mem_image_of_mem f xw⟩
  have lb := r.trans (card_le_card sub)
  have strict := card_lt_card (erase_ssubset hu)
  change rk G (X \ I) + 2 ≤ a
  omega

/-- Count eligible vertices over all colour classes. A lower bound on the
size of the cut follows without having to specify a colouring. -/
theorem outsideBound (bal : a + b = rk G W + 1) (mn : LeastCore G W B b)
    (lo : rk G (W \ B) < a) (pb : P ⊆ B) (ind : Stable G P) :
    (a - 1) * P.card ≤ (pool G (W \ B) B P b).card := by
  classical
  let X := W \ B
  let H := pool G X B P b
  obtain ⟨f,hf,eq⟩ := (color_minimum G X).1
  change (X.image f).card = rk G X at eq
  have e := runion G X B
  rw [show X ∪ B = W from sdiff_union_of_subset mn.1,(leastCritical G mn).1] at e
  change rk G X < a at lo
  have colors : (X.image f).card = a - 1 := by omega
  have l : ∀ u ∈ X.image f, P.card ≤ (H.filter (fun x => f x = u)).card := by
    intro u hu
    have cl := colorClass G (X := X) (f := f) hf (eq.trans_lt lo) hu
    apply (poolBound G bal mn cl pb ind).1.trans
    apply card_le_card
    intro x hx
    obtain ⟨hxi,hx'⟩ := (poolMem G).mp hx
    obtain ⟨hxX,fx⟩ := mem_filter.mp hxi
    exact mem_filter.mpr ⟨(poolMem G).mpr ⟨hxX,hx'⟩,fx⟩
  have h := Finset.sum_le_sum l
  rw [sum_const,smul_eq_mul,colors,sum_card_fiberwise_eq_card_filter] at h
  exact h.trans (card_filter_le _ _)

/-- Either orientation can certify a partition. The witness is the original
minimum core and its complement. No criticality or join hypothesis on W. -/
theorem splitOfScarce (bal : a + b = rk G W + 1) (mn : LeastCore G W B b)
    (pb : P ⊆ B) (ind : Stable G P)
    (scarce : (pool G (W \ B) B P b).card < (a - 1) * P.card) :
    a ≤ rk G (W \ B) ∧ Split G W a b ∧ Split G W b a := by
  have h : a ≤ rk G (W \ B) := by
    by_contra! bad
    exact (not_le.mpr scarce) (outsideBound G bal mn bad pb ind)
  exact ⟨h,⟨W \ B,sdiff_subset,h,by rw [Finset.sdiff_sdiff_eq_self mn.1]; exact mn.2.1⟩,
    ⟨B,mn.1,mn.2.1,h⟩⟩

noncomputable def band (W K : Finset V) (b : ℕ) : Finset V := by
  classical
  exact (W \ K).filter fun x => b ≤ (nb G K x).card + 1

omit [Fintype V] in
theorem bandMem {K : Finset V} {x : V} : x ∈ band G W K b ↔
    x ∈ W \ K ∧ b ≤ (nb G K x).card + 1 := by
  classical
  unfold band
  exact mem_filter

theorem stableInBand (mn : LeastCore G W B b) (pb : P ⊆ B) (ind : Stable G P) :
    P ⊆ band G W (B \ P) b := by
  intro x hx
  have bnd := minDegree G (leastCritical G mn) (pb hx)
  have inc : nb G B x ⊆ nb G (B \ P) x := by
    intro y hy
    obtain ⟨yb,hxy⟩ := (nbMem G).mp hy
    exact (nbMem G).mpr ⟨mem_sdiff.mpr ⟨yb,fun hy' => ind _ hx _ hy' hxy⟩,hxy⟩
  exact (bandMem G).mpr ⟨mem_sdiff.mpr ⟨mn.1 (pb hx), fun h => (mem_sdiff.mp h).2 hx⟩,
    bnd.trans (Nat.add_le_add_right (card_le_card inc) _)⟩

/-- Every minimum core through K that adds p stable vertices must
dominate all the other eligible vertices when there are at most a*p. -/
theorem tightDominates (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (mn : LeastCore G W B b) (lo : rk G (W \ B) < a)
    (pb : P ⊆ B) (ind : Stable G P)
    (tight : (band G W (B \ P) b).card ≤ a * P.card) :
    P ⊆ band G W (B \ P) b ∧
    pool G (W \ B) B P b = band G W (B \ P) b \ P ∧
    (band G W (B \ P) b).card = a * P.card := by
  let F := band G W (B \ P) b
  let H := pool G (W \ B) B P b
  have pf : P ⊆ F := stableInBand G mn pb ind
  have hf : H ⊆ F \ P := by
    intro x hx
    obtain ⟨xt,_,deg⟩ := (poolMem G).mp hx
    obtain ⟨xw,xb⟩ := mem_sdiff.mp xt
    exact mem_sdiff.mpr ⟨(bandMem G).mpr
      ⟨mem_sdiff.mpr ⟨xw,fun h => xb (mem_sdiff.mp h).1⟩,deg⟩,fun q => xb (pb q)⟩
  have lb : (a - 1) * P.card ≤ H.card := outsideBound G bal mn lo pb ind
  have eq := card_sdiff_add_card_eq_card pf
  have mul : (a - 1) * P.card + P.card = a * P.card := by
    rw [← Nat.succ_mul, show (a - 1).succ = a by omega]
  have h := card_le_card hf
  change F.card ≤ a * P.card at tight
  change P ⊆ F ∧ H = F \ P ∧ F.card = a * P.card
  exact ⟨pf,eq_of_subset_of_card_le hf (by omega),by omega⟩

/-- A whole colour fibre of the eligible region gives a second minimum core. -/
theorem fiberMove (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (mn : LeastCore G W B b) (pb : P ⊆ B) (ind : Stable G P)
    (tight : (band G W (B \ P) b).card ≤ a * P.card)
    {f : V → ℕ} (hf : Proper G (W \ B) f) (size : ((W \ B).image f).card = a - 1)
    {u : ℕ} (hu : u ∈ (W \ B).image f) :
    let R := (band G W (B \ P) b \ P).filter fun x => f x = u
    R.card = P.card ∧ Stable G R ∧ R ⊆ W \ B ∧
      LeastCore G W ((B \ P) ∪ R) b := by
  classical
  let X := W \ B
  let F := band G W (B \ P) b
  let I := fun c => X.filter fun x => f x = c
  let R := fun c => (F \ P).filter fun x => f x = c
  have lo : rk G X < a := by
    have h : rk G X ≤ (X.image f).card := (color_minimum G X).2 ⟨f,hf,rfl⟩
    change (X.image f).card = a - 1 at size
    omega
  obtain ⟨pf,full,feq⟩ := tightDominates G bal ha mn lo pb ind tight
  have eq : ∀ c, pool G (I c) B P b = R c := by
    intro c
    unfold R F
    rw [← full]
    ext x
    simp only [I,X,poolMem,mem_filter]
    tauto
  have cl : ∀ c ∈ X.image f, Class G X (I c) a :=
    fun c h => colorClass G hf (by omega) h
  have lbs : ∀ c ∈ X.image f, P.card ≤ (R c).card := by
    intro c hc
    rw [← eq]
    exact (poolBound G bal mn (cl c hc) pb ind).1
  have sz : (R u).card = P.card := by
    apply le_antisymm _ (lbs u hu)
    by_contra! bad
    have h := Finset.sum_lt_sum lbs ⟨u,hu,bad⟩
    change (∑ _c ∈ X.image f, P.card) <
      ∑ c ∈ X.image f, ((F \ P).filter fun x => f x = c).card at h
    change (X.image f).card = a - 1 at size
    rw [sum_const,smul_eq_mul,size,sum_card_fiberwise_eq_card_filter] at h
    have lb : (a - 1) * P.card < (F \ P).card := h.trans_le (card_filter_le _ _)
    have mul : (a - 1) * P.card + P.card = a * P.card := by
      rw [← Nat.succ_mul, show (a - 1).succ = a by omega]
    change F.card = a * P.card at feq
    have e := card_sdiff_add_card_eq_card (show P ⊆ F from pf)
    omega
  have rsub : R u ⊆ I u := by
    rw [← eq]
    exact fun _ hx => ((poolMem G).mp hx).1
  have cc := cl u hu
  refine ⟨sz,fun x h y g => cc.2.1 x (rsub h) y (rsub g),rsub.trans cc.1,?_⟩
  change LeastCore G W ((B \ P) ∪ R u) b
  rw [← eq]
  apply (poolBound G bal mn cc pb ind).2
  rw [eq,sz]

/-- The second move. At equality, a missing neighbour in a *different*
eligible fibre forces the new minimum core to have a winning complement. -/
theorem secondMove (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (mn : LeastCore G W B b) (pb : P ⊆ B) (ind : Stable G P)
    (tight : (band G W (B \ P) b).card ≤ a * P.card)
    {f : V → ℕ} (hf : Proper G (W \ B) f) (size : ((W \ B).image f).card = a - 1)
    {u : ℕ} (hu : u ∈ (W \ B).image f) :
    let F := band G W (B \ P) b
    let R := (F \ P).filter fun x => f x = u
    (∃ y ∈ F \ R, ∀ z ∈ R, ¬G.Adj y z) →
    LeastCore G W ((B \ P) ∪ R) b ∧ a ≤ rk G (W \ ((B \ P) ∪ R)) := by
  intro F R miss
  obtain ⟨y,hy,anti⟩ := miss
  obtain ⟨sz,st,sub,mr⟩ := fiberMove G bal ha mn pb ind tight hf size hu
  let D := (B \ P) ∪ R
  have rd : R ⊆ D := subset_union_right
  have eq : D \ R = B \ P := by
    ext x
    constructor
    · intro h
      obtain ⟨hm,hn⟩ := mem_sdiff.mp h
      exact (mem_union.mp hm).resolve_right hn
    · intro h
      exact mem_sdiff.mpr ⟨mem_union_left _ h,
        fun hx => (mem_sdiff.mp (sub hx)).2 (mem_sdiff.mp h).1⟩
  have t : (band G W (D \ R) b).card ≤ a * R.card := by
    change R.card = P.card at sz
    rw [eq,sz]
    exact tight
  refine ⟨mr,?_⟩
  change a ≤ rk G (W \ D)
  by_contra! low
  have hit := (tightDominates G bal ha mr low rd st t).2.1
  have mem : y ∈ pool G (W \ D) D R b := by rw [hit,eq]; exact hy
  obtain ⟨z,hz,e⟩ := ((poolMem G).mp mem).2.1
  exact anti z hz e

/-- A colouring-free sufficient condition. If the eligible region has at most
a*p vertices and some vertex has fewer than a-1 neighbours there, then the
partition is witnessed either by B itself or after one stable block replacement. -/
theorem splitOfSparseBand (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (mn : LeastCore G W B b) (pb : P ⊆ B) (ind : Stable G P)
    (tight : (band G W (B \ P) b).card ≤ a * P.card)
    (sparse : ∃ y ∈ band G W (B \ P) b, (nb G (band G W (B \ P) b) y).card < a - 1) :
    ∃ R ⊆ W, Stable G R ∧ R.card = P.card ∧
      LeastCore G W ((B \ P) ∪ R) b ∧ a ≤ rk G (W \ ((B \ P) ∪ R)) := by
  classical
  by_cases win : a ≤ rk G (W \ B)
  · exact ⟨P,pb.trans mn.1,ind,rfl,by rw [sdiff_union_of_subset pb]; exact mn,
      by rw [sdiff_union_of_subset pb]; exact win⟩
  let F := band G W (B \ P) b
  let X := W \ B
  have lo : rk G X < a := lt_of_not_ge win
  obtain ⟨y,yf,deg⟩ := sparse
  change (nb G F y).card < a - 1 at deg
  obtain ⟨f,hf,hcard⟩ := (color_minimum G X).1
  have e := runion G X B
  rw [show X ∪ B = W from sdiff_union_of_subset mn.1,(leastCritical G mn).1] at e
  change (X.image f).card = rk G X at hcard
  have size : (X.image f).card = a - 1 := by omega
  let Z := nb G (F \ P) y
  have zn : Z ⊆ nb G F y := by
    intro z hz
    obtain ⟨h,adj⟩ := (nbMem G).mp hz
    exact (nbMem G).mpr ⟨(mem_sdiff.mp h).1,adj⟩
  have choice : ∃ u ∈ X.image f, u ∉ Z.image f ∧ (y ∈ P ∨ f y ≠ u) := by
    by_cases yp : y ∈ P
    · have lt : (Z.image f).card < (X.image f).card :=
        lt_of_le_of_lt (card_image_le.trans (card_le_card zn)) (size.symm ▸ deg)
      obtain ⟨u,h,g⟩ := exists_mem_notMem_of_card_lt_card lt
      exact ⟨u,h,g,Or.inl yp⟩
    have hit := (tightDominates G bal ha mn lo pb ind tight).2.1
    have mem : y ∈ pool G (W \ B) B P b := by rw [hit]; exact mem_sdiff.mpr ⟨yf,yp⟩
    obtain ⟨z,zp,adj⟩ := ((poolMem G).mp mem).2.1
    have zf := (tightDominates G bal ha mn lo pb ind tight).1 zp
    have strict : Z.card < (nb G F y).card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨zn, fun eq => by
        have hz : z ∈ Z := eq.symm ▸ ((nbMem G).mpr ⟨zf,adj⟩ : z ∈ nb G F y)
        exact (mem_sdiff.mp ((nbMem G).mp hz).1).2 zp⟩)
    have l : (Z.image f).card ≤ Z.card := card_image_le
    have yh : f y ∈ X.image f := mem_image_of_mem f ((poolMem G).mp mem).1
    have lt : (Z.image f).card < ((X.image f).erase (f y)).card := by
      rw [card_erase_of_mem yh]
      omega
    obtain ⟨u,hu,nu⟩ := exists_mem_notMem_of_card_lt_card lt
    exact ⟨u,(mem_erase.mp hu).2,nu,Or.inr (mem_erase.mp hu).1.symm⟩
  obtain ⟨u,hu,nu,avoid⟩ := choice
  let R := (F \ P).filter fun x => f x = u
  have miss : ∃ w ∈ F \ R, ∀ z ∈ R, ¬ G.Adj w z := by
    refine ⟨y,mem_sdiff.mpr ⟨yf,?_⟩,?_⟩
    · intro h
      obtain ⟨hy,ey⟩ := mem_filter.mp h
      exact avoid.elim (mem_sdiff.mp hy).2 (fun he => he ey)
    · intro z hz adj
      obtain ⟨h,eq⟩ := mem_filter.mp hz
      exact nu (mem_image.mpr ⟨z,(nbMem G).mpr ⟨h,adj⟩,eq⟩)
  obtain ⟨sz,st,sub,_⟩ := fiberMove G bal ha mn pb ind tight hf size hu
  exact ⟨R,sub.trans sdiff_subset,st,sz,secondMove G bal ha mn pb ind tight hf size hu miss⟩

/-- Keep a fixed remainder K. The replacement Q need not have minimum
size. Only the original core B pays for the lower bound p = |B| - |K|. -/
theorem wideBound (bal : a + b = rk G W + 1) (mn : LeastCore G W B b)
    {K Q : Finset V} {p : ℕ} (cost : K.card + p = B.card)
    (dw : D ⊆ W) (ind : Stable G Q)
    (rem : D \ Q = K) (lo : rk G (W \ D) < a) :
    (a - 1) * p ≤ (pool G (W \ D) D Q b).card := by
  classical
  by_cases zp : p = 0
  · simp [zp]
  let X := W \ D
  let H := pool G X D Q b
  obtain ⟨f,hf,eq⟩ := (color_minimum G X).1
  change (X.image f).card = rk G X at eq
  have colors : (X.image f).card = a - 1 := by
    by_contra ne
    have low : rk G X + 2 ≤ a := by change rk G X < a at lo; omega
    have cl : Class G X ∅ a := ⟨empty_subset _, by simp [Stable],by simpa using low⟩
    obtain ⟨T,sub,hT⟩ := blockExchange G bal (B := D) cl ind
    have sk : T ⊆ K := by
      intro x hx
      rcases mem_union.mp (sub hx) with h | h
      · exact rem ▸ h
      · exact False.elim (notMem_empty _ ((poolMem G).mp h).1)
    have kw : K ⊆ W := rem ▸ (sdiff_subset.trans dw : D \ Q ⊆ W)
    have bound := (mn.2.2 T (sk.trans kw) hT.1.ge).trans (card_le_card sk)
    omega
  have l : ∀ u ∈ X.image f, p ≤ (H.filter (fun x => f x = u)).card := by
    intro u hu
    let I := X.filter fun x => f x = u
    have cl : Class G X I a := colorClass G hf (eq.trans_lt lo) hu
    obtain ⟨T,sub,ht⟩ := blockExchange G bal (B := D) cl ind
    have su : pool G I D Q b ⊆ H.filter (fun x => f x = u) := by
      intro x hx
      obtain ⟨hxi,hx'⟩ := (poolMem G).mp hx
      obtain ⟨hxX,fx⟩ := mem_filter.mp hxi
      exact mem_filter.mpr ⟨(poolMem G).mpr ⟨hxX,hx'⟩,fx⟩
    have tw : T ⊆ W := sub.trans (union_subset (sdiff_subset.trans dw)
      (fun _ hx => (mem_sdiff.mp (cl.1 ((poolMem G).mp hx).1)).1))
    have h := (mn.2.2 _ tw ht.1.ge).trans ((card_le_card sub).trans (card_union_le _ _))
    rw [rem] at h
    exact le_trans (by omega : p ≤ (pool G I D Q b).card) (card_le_card su)
  have h := Finset.sum_le_sum l
  rw [sum_const,smul_eq_mul,colors,sum_card_fiberwise_eq_card_filter] at h
  exact h.trans (card_filter_le _ _)

/-- A stable block avoiding the closed neighbourhood of Y is a winning
replacement if its size is at least p and K plus the block has rank at least b. -/
theorem hitBlock (bal : a + b = rk G W + 1) (ha : 2 ≤ a) (mn : LeastCore G W B b)
    {K Q Y Z : Finset V} {p : ℕ} (cost : K.card + p = B.card)
    (kw : K ⊆ W) (qf : Q ⊆ band G W K b) (ind : Stable G Q) (sq : p ≤ Q.card)
    (yf : Y ⊆ band G W K b) (cover : Y ⊆ Z)
    (closed : ∀ y ∈ Y, ∀ z ∈ band G W K b, G.Adj y z → z ∈ Z)
    (small : (band G W K b).card < a * p + Y.card)
    (lo : rk G (W \ (K ∪ Q)) < a) : ∃ z ∈ Q, z ∈ Z := by
  classical
  by_contra! miss
  let D := K ∪ Q
  let F := band G W K b
  let H := pool G (W \ D) D Q b
  have rem : D \ Q = K := by
    ext x
    constructor
    · intro h
      exact (mem_union.mp (mem_sdiff.mp h).1).resolve_right (mem_sdiff.mp h).2
    · intro h
      exact mem_sdiff.mpr ⟨mem_union_left _ h,
        fun hx => (mem_sdiff.mp ((bandMem G).mp (qf hx)).1).2 h⟩
  have dw : D ⊆ W := union_subset kw fun _ hx => (mem_sdiff.mp ((bandMem G).mp (qf hx)).1).1
  have lb : (a - 1) * p ≤ H.card := wideBound G bal mn cost dw ind rem lo
  have sub : H ⊆ (F \ Q) \ Y := by
    intro x hx
    obtain ⟨xt,⟨z,zq,e⟩,deg⟩ := (poolMem G).mp hx
    obtain ⟨xw,xd⟩ := mem_sdiff.mp xt
    rw [rem] at deg
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(bandMem G).mpr
      ⟨mem_sdiff.mpr ⟨xw,fun h => xd (mem_union_left _ h)⟩,deg⟩,
      fun h => xd (mem_union_right _ h)⟩,
      fun xy => miss z zq (closed x xy z (qf zq) e)⟩
  have yq : Y ⊆ F \ Q := fun x h => mem_sdiff.mpr ⟨yf h,fun hx => miss x hx (cover h)⟩
  have l := lb.trans (card_le_card sub)
  have e := card_sdiff_add_card_eq_card yq
  have e' := card_sdiff_add_card_eq_card (show Q ⊆ F from qf)
  have mul : (a - 1) * p + p = a * p := by
    rw [← Nat.succ_mul, show (a - 1).succ = a by omega]
  change F.card < a * p + Y.card at small
  omega

/-- Surplus version. If |F| < a*p + |Y| and Y is covered along with its neighbours by
a set of size below a, a stable replacement works. The
replacement may be larger than P. No criticality assumption on W. -/
theorem splitOfSmallNeighborhood (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (mn : LeastCore G W B b) (pb : P ⊆ B) (ind : Stable G P)
    {Y Z : Finset V} (yf : Y ⊆ band G W (B \ P) b) (cover : Y ⊆ Z)
    (closed : ∀ y ∈ Y, ∀ z ∈ band G W (B \ P) b, G.Adj y z → z ∈ Z)
    (small : (band G W (B \ P) b).card < a * P.card + Y.card) (few : Z.card < a) :
    ∃ Q ⊆ band G W (B \ P) b, Stable G Q ∧ P.card ≤ Q.card ∧
      b ≤ rk G ((B \ P) ∪ Q) ∧ a ≤ rk G (W \ ((B \ P) ∪ Q)) := by
  classical
  let K := B \ P
  let F := band G W K b
  let X := W \ B
  have pf : P ⊆ F := stableInBand G mn pb ind
  have ke : K ∪ P = B := sdiff_union_of_subset pb
  by_contra! no
  have hits : ∀ Q ⊆ F, Stable G Q → P.card ≤ Q.card → b ≤ rk G (K ∪ Q) →
      ∃ z ∈ Q, z ∈ Z := fun Q qf st sz r =>
    hitBlock G bal ha mn (card_sdiff_add_card_eq_card pb) (sdiff_subset.trans mn.1)
      qf st sz yf cover closed small (no Q qf st sz r)
  have good : b ≤ rk G (K ∪ P) := ke.symm ▸ mn.2.1
  obtain ⟨z,zp,zz⟩ := hits P pf ind le_rfl good
  have lo : rk G X < a := by
    have l : rk G (W \ (K ∪ P)) < a := no P pf ind le_rfl good
    rw [ke] at l
    exact l
  obtain ⟨f,hf,eq⟩ := (color_minimum G X).1
  change (X.image f).card = rk G X at eq
  have e := runion G X B
  rw [show X ∪ B = W from sdiff_union_of_subset mn.1,(leastCritical G mn).1] at e
  have colors : (X.image f).card = a - 1 := by omega
  have sub : X.image f ⊆ (Z \ P).image f := by
    intro u hu
    let I := X.filter fun x => f x = u
    let Q := pool G I B P b
    have cl : Class G X I a := colorClass G hf (eq.trans_lt lo) hu
    have sz : P.card ≤ Q.card := (poolBound G bal mn cl pb ind).1
    have qi : Q ⊆ I := fun _ h => ((poolMem G).mp h).1
    have st : Stable G Q := fun x hx y hy => cl.2.1 _ (qi hx) _ (qi hy)
    have qf : Q ⊆ F := by
      intro x hx
      obtain ⟨xi,_,deg⟩ := (poolMem G).mp hx
      obtain ⟨xw,xb⟩ := mem_sdiff.mp (cl.1 xi)
      exact (bandMem G).mpr ⟨mem_sdiff.mpr ⟨xw,fun h => xb (mem_sdiff.mp h).1⟩,deg⟩
    obtain ⟨T,ts,ht⟩ := blockExchange G bal cl ind
    obtain ⟨w,wq,wz⟩ := hits Q qf st sz (ht.1.ge.trans (rmono G ts))
    exact mem_image.mpr ⟨w,mem_sdiff.mpr ⟨wz,fun wp =>
      (mem_sdiff.mp (cl.1 (qi wq))).2 (pb wp)⟩,(mem_filter.mp (qi wq)).2⟩
  have lt : (Z \ P).card < Z.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset,fun eq' => (mem_sdiff.mp (show z ∈ Z \ P by rw [eq']; exact zz)).2 zp⟩)
  have l := (card_le_card sub).trans card_image_le
  omega

/-- Cross the two orientations. If A already witnesses the first rank
and P covers A ∩ B, each removable colour class must supply a candidate
in A, or the exchange produces a completely disjoint witness. -/
theorem splitOfCrossDeficit (bal : a + b = rk G W + 1)
    {A : Finset V} (aw : A ⊆ W) (ra : a ≤ rk G A)
    (bw : B ⊆ W) (rb : rk G B = b)
    (cover : A ∩ B ⊆ P) (ind : Stable G P)
    (few : (A ∩ pool G (W \ B) B P b).card < a - 1) : Split G W a b := by
  classical
  by_cases win : a ≤ rk G (W \ B)
  · exact ⟨W \ B,sdiff_subset,win,by rw [Finset.sdiff_sdiff_eq_self bw,rb]⟩
  let X := W \ B
  have lo : rk G X < a := lt_of_not_ge win
  obtain ⟨f,hf,eq⟩ := (color_minimum G X).1
  change (X.image f).card = rk G X at eq
  have e := runion G X B
  rw [show X ∪ B = W from sdiff_union_of_subset bw,rb] at e
  let M := A ∩ pool G X B P b
  have l : (M.image f).card ≤ M.card := card_image_le
  change M.card < a - 1 at few
  obtain ⟨u,hu,avoid⟩ := exists_mem_notMem_of_card_lt_card
    (show (M.image f).card < (X.image f).card by omega)
  have cl := colorClass G hf (eq.trans_lt lo) hu
  obtain ⟨D,sub,cr⟩ := blockExchange G bal (B := B) cl ind
  have dw : D ⊆ W \ A := by
    intro x hx
    rcases mem_union.mp (sub hx) with h | h
    · obtain ⟨xb,xp⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨bw xb,fun xa => xp (cover (mem_inter.mpr ⟨xa,xb⟩))⟩
    obtain ⟨xi,other⟩ := (poolMem G).mp h
    obtain ⟨xt,fx⟩ := mem_filter.mp xi
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp xt).1,fun xa => avoid (mem_image.mpr
      ⟨x,mem_inter.mpr ⟨xa,(poolMem G).mpr ⟨xt,other⟩⟩,fx⟩)⟩
  exact ⟨A,aw,ra,cr.1.ge.trans (rmono G dw)⟩

/-- The single common point of P1. The two bounds concern the very same
pair of critical sets. No minimality in cardinality is needed on either side. -/
theorem crossBoth (bal : a + b = rk G W + 1) (ns : ¬ Split G W a b)
    {A : Finset V} (aw : A ⊆ W) (ra : rk G A = a)
    (bw : B ⊆ W) (rb : rk G B = b)
    (cover : A ∩ B ⊆ P) (ind : Stable G P) :
    a - 1 ≤ (A ∩ pool G (W \ B) B P b).card ∧
    b - 1 ≤ (B ∩ pool G (W \ A) A P a).card := by
  constructor
  · by_contra! few
    exact ns (splitOfCrossDeficit G bal aw ra.ge bw rb cover ind few)
  · by_contra! few
    rw [inter_comm] at cover
    obtain ⟨T,tw,rt,rc⟩ := splitOfCrossDeficit G
      (show b + a = rk G W + 1 by omega) bw rb.ge aw ra cover ind few
    exact ns ⟨W \ T,sdiff_subset,rc,by rw [Finset.sdiff_sdiff_eq_self tw]; exact rt⟩

/-- Any remaining obstruction contains *one pair* with the size bound
from P1 and both local degree bounds from P2. -/
theorem denseOverlap (bal : a + b = rk G W + 1) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (noncl : ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬ G.Adj x y) (ns : ¬ Split G W a b) :
    ∃ A ⊆ W, ∃ B ⊆ W, ∃ t : V,
      Critical G A a ∧ Critical G B b ∧ A.card + B.card ≤ W.card ∧
      A ∩ B = {t} ∧
      a - 1 ≤ (A ∩ pool G (W \ B) B {t} b).card ∧
      b - 1 ≤ (B ∩ pool G (W \ A) A {t} a).card := by
  obtain ⟨A,aw,B,bw,ra,rb,ca,cb,cnt,one⟩ :=
    E628.almostDisjoint V G W noncl a b ha hb bal
  have ne : (A ∩ B).Nonempty := by
    by_contra h
    have sub : B ⊆ W \ A := fun x hx =>
      mem_sdiff.mpr ⟨bw hx,fun xa => h ⟨x,mem_inter.mpr ⟨xa,hx⟩⟩⟩
    exact ns ⟨A,aw,ra.ge,rb.ge.trans (rmono G sub)⟩
  obtain ⟨t,eq⟩ := card_eq_one.mp (one.antisymm (card_pos.mpr ne))
  have st : Stable G {t} := by
    intro x hx y hy e
    exact e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  exact ⟨A,aw,B,bw,t,⟨ra,ca⟩,⟨rb,cb⟩,cnt,eq,crossBoth G bal ns aw ra bw rb eq.subset st⟩

end E628.Block
