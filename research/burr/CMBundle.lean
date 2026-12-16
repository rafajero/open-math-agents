import CLBundle
import BVBundle
/- Burr L13.5 CM. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   The host hypotheses in this file are additional. No proof of general Burr. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c t b j n r s k h d l m : ℕ}
set_option maxHeartbeats 3000000

/-- The term rank of the adjacency matrix on B is at most d.
    Sources are distinct, targets are distinct. The two lists may overlap. -/
def Few (B : V → Prop) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (u v : Fin n → V), Function.Injective u → Function.Injective v →
    (∀ i, B (u i) ∧ B (v i) ∧ A (u i) (v i)) → n ≤ d

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem hits {B : V → Prop} (few : Few A B d) (p : Fin c → V)
    (pi : Function.Injective p) (path : ∀ i l, i.val+1=l.val → A (p i) (p l))
    (I : Finset (Fin c)) (inside : ∀ i∈I, i.val < r ∧ B (p i)) :
    2*I.card ≤ r+1+d := by
  let L := I.image Fin.val
  let T := L ∩ L.image Nat.succ
  let e : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  have pairs (i : Fin T.card) : ∃ u v : Fin c,
      u∈I ∧ v∈I ∧ u.val+1=v.val ∧ v.val=(e i).val := by
    obtain ⟨l,hl⟩ := mem_inter.mp (e i).property
    obtain ⟨v,hv,ev⟩ := mem_image.mp l
    obtain ⟨m,hm,em⟩ := mem_image.mp hl
    obtain ⟨u,hu,eu⟩ := mem_image.mp hm
    exact ⟨u,v,hu,hv,by omega,ev⟩
  choose u v hu hv adj num using pairs
  have ui : Function.Injective u := by
    intro i l eq
    apply e.injective
    apply Subtype.ext
    rw [← num i, ← num l, ← adj i, ← adj l,eq]
  have vi : Function.Injective v := by
    intro i l eq
    apply e.injective
    apply Subtype.ext
    rw [← num i, ← num l,eq]
  have cost := few T.card (p ∘ u) (p ∘ v) (pi.comp ui) (pi.comp vi)
    (fun i => ⟨(inside _ (hu i)).2,(inside _ (hv i)).2,path _ _ (adj i)⟩)
  have short (m) (hm : m ∈ L) : m<r := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact (inside i hi).1
  have sub : L ∪ L.image Nat.succ ⊆ range (r+1) := by
    intro m hm
    apply mem_range.mpr
    rcases mem_union.mp hm with a|a
    · exact Nat.lt_succ_of_lt (short _ a)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    exact Nat.succ_lt_succ (short _ hi)
  have small := card_le_card sub
  rw [card_range] at small
  have eq := card_union_add_card_inter L (L.image Nat.succ)
  rw [card_image_of_injective _ Nat.succ_injective] at eq
  have len : L.card=I.card := card_image_of_injective _ Fin.val_injective
  unfold T at cost
  omega
#print axioms hits

/-- Only vertices in a specific outdegree interval need the local bound. -/
def Strip (c t b h d : ℕ) : Prop :=
  ∀ x, b+h ≤ (out A univ x).card → (out A univ x).card < b+c+(t-1)/2 →
    Few A (A x) d

/-- The same pool works after deleting the targets of any directed c-path. -/
def Bank (c t b : ℕ) (F : Finset V) : Prop :=
  ∀ p : Fin c → V, Function.Injective p → (∀ i l,i.val+1=l.val → A (p i) (p l)) →
    Expand (Thirteen.flip (fun x y => A x y ∧ y ∉ univ.image p)) (b-1) t F

theorem survives (few : Strip A c t b h d) (cost : c+d ≤ 2*h ∨ c≤h)
    (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i l,i.val+1=l.val → A (p i) (p l))
    (x : V) (F : Finset V) (low : (out A univ x).card < b+c+(t-1)/2)
    (pay : b+h+r ≤ (out A univ x \ F).card) :
    b+r ≤ (out (fun x y => A x y ∧ y ∉ univ.image p) univ x \ F).card := by
  let I := univ.filter fun i => A x (p i)
  have all := card_le_card (sdiff_subset (s:=out A univ x) (t:=F))
  have hit := hits A (few x (by omega) low) p pi path I (r:=c)
    (fun i hi => ⟨i.isLt,(mem_filter.mp hi).2⟩)
  let R := fun x y => A x y ∧ y ∉ univ.image p
  have cover : out A univ x \ F ⊆ I.image p ∪ (out R univ x \ F) := by
    intro y hy
    obtain ⟨mem,off⟩ := mem_sdiff.mp hy
    have a := (mem_filter.mp mem).2
    by_cases e : y∈univ.image p
    · obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,e⟩,off⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have total : I.card≤c := (card_le_univ _).trans (by simp)
  have im : (I.image p).card ≤ I.card := card_image_le
  change b+r ≤ (out R univ x \ F).card
  omega
#print axioms survives

/- A reserve chosen before the path, with the cost of the actual hits. -/
include ori in
theorem pool (hb : 0<b) (few : Strip A c t b h d) (cost : c+d ≤ 2*h ∨ c≤h) (less : h≤c) :
    ∃ F, Bank A c t b F ∧ ∀ x ∉ F,
      (out A univ x \ F).card ≤ b+h-1 ∧ (out A univ x).card ≤ b+h-1+(t-1)/2 := by
  let H := univ.filter fun x => b+h-1+(t-1)/2 < (out A univ x).card
  let choices := univ.filter fun F => Bank A c t b F ∧ H ⊆ F
  have rich : Bank A c t b H := by
    intro p pi path
    let R := fun x y => A x y ∧ y ∉ univ.image p
    apply seed R (fun x y a e => ori x y a.1 e.1)
    intro x hx
    have deg := (mem_filter.mp hx).2
    by_cases low : (out A univ x).card < b+c+(t-1)/2
    · have go := survives A few cost p pi path x ∅ (r:=(t-1)/2) low (by rw [sdiff_empty];omega)
      rw [sdiff_empty] at go
      change b-1+(t-1)/2 < (out (fun x y => A x y ∧ y ∉ univ.image p) univ x).card
      omega
    have eq : out R univ x = out A univ x \ univ.image p := by ext; simp [out,R]
    rw [eq]
    have sub : (out A univ x ∩ univ.image p).card ≤ (univ.image p).card := card_le_card inter_subset_right
    have pa : (univ.image p).card ≤ c := card_image_le.trans (by simp)
    have := card_sdiff_add_card_inter (out A univ x) (univ.image p)
    omega
  have ne : choices.Nonempty := ⟨H,mem_filter.mpr ⟨mem_univ _,rich,Subset.rfl⟩⟩
  obtain ⟨F,hF,best⟩ := choices.exists_max_image Finset.card ne
  obtain ⟨exp,sub⟩ := (mem_filter.mp hF).2
  have small (x) (hx : x ∉ F) : (out A univ x).card ≤ b+h-1+(t-1)/2 :=
    le_of_not_gt fun e => hx (sub (mem_filter.mpr ⟨mem_univ _,e⟩))
  refine ⟨F,exp,fun x hx => ⟨?_,small x hx⟩⟩
  by_contra! many
  have bigger : Bank A c t b (insert x F) := by
    intro p pi path U su nu sz
    by_cases xu : x ∈ U
    · have := small x hx
      have go := survives A few cost p pi path x F (r:=0) (by omega) (by omega)
      let R := fun x y => A x y ∧ y ∉ univ.image p
      have pay : b-1 < (out R univ x \ F).card := lt_of_lt_of_le (by omega) go
      refine ⟨x,xu,pay.trans_le (card_le_card ?_)⟩
      intro y hy
      obtain ⟨o,v⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨o,fun yu => v ((mem_insert.mp (su yu)).resolve_left ?_)⟩
      rintro rfl
      exact ori _ _ (mem_filter.mp o).2.1 (mem_filter.mp o).2.1
    exact exp p pi path U (fun y hy => (mem_insert.mp (su hy)).resolve_left
      (fun e => xu (e ▸ hy))) nu sz
  exact (card_lt_card (ssubset_insert hx)).not_ge
    (best _ (mem_filter.mpr ⟨mem_univ _,bigger,sub.trans (subset_insert _ _)⟩))
#print axioms pool

/- Inside the pool, count the earlier senders, not the index of the fork. -/
include ori in
theorem internal (F : Finset V) (a : Fin t → Fin c) (hc : 0<c)
    (few : ∀ x∈F, Few A (fun y => y∈F ∧ A y x) (2*b+1))
    (bad : ¬ Density.colours A F (c+2*(t+b))) :
    Ready A F b a hc := by
  let R := fun x y : ↥F => A x.val y.val
  have chi := restrictedChi A ori F (by omega) bad
  obtain ⟨p,pi,path,slots⟩ := Eight.Nine.longPath R (fun x y => ori x.val y.val) hc (by omega) chi
  let L (i : Fin c) := inc R univ (p i) \ univ.image p
  let P := fun i => (p i).val
  have inj : Function.Injective P := fun _ _ e => pi (Subtype.ext e)
  let I (i : Fin c) := univ.filter fun l : Fin c => l.val < i.val ∧ R (p l) (p i)
  have cap (i : Fin c) : c+2*(t+b)+1 ≤ 2*(L i).card+(c-i.val)+2*(I i).card := by
    have small : (((I i).image p) ∩ univ.image p).card ≤ (I i).card :=
      (card_le_card inter_subset_left).trans card_image_le
    exact (slots _ Subset.rfl i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 small) _)
  have enough (i : Fin c) : t ≤ (L i).card := by
    have hit := hits A (few (P i) (p i).property) P inj path (I i) (r:=i.val)
      (fun l hl => ⟨(mem_filter.mp hl).2.1,(p l).property,(mem_filter.mp hl).2.2⟩)
    have := cap i
    omega
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion (L ∘ a)).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have ct : J.card ≤ t := by simpa using card_le_univ J
      have sz := ct.trans (enough (a z))
      exact sz.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' (L ∘ a)).mp hall
  refine ⟨P,fun z => (g z).val, ?_, ?_, ?_, path, ?_, fun z => (g z).property,?_⟩
  · intro i j eq;exact pi (Subtype.ext eq)
  · intro z w eq;exact gi (Subtype.ext eq)
  · intro i z eq;exact (mem_sdiff.mp (gl z)).2 (mem_image.mpr ⟨_,mem_univ i,Subtype.ext eq⟩)
  · intro z;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  let o : Fin c := ⟨0,hc⟩
  have big : t+b+1 ≤ (L o).card := by
    have zero : o.val=0 := rfl
    have nil : I o=∅ := by
      ext l
      simp only [I,mem_filter,zero,Nat.not_lt_zero,false_and,and_false,notMem_empty]
    have eq := cap o
    rw [nil,card_empty,zero] at eq
    omega
  apply big.trans
  rw [← card_image_of_injective (L o) (Subtype.val_injective (p:=fun x => x∈F))]
  apply card_le_card
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨mem,off⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2⟩,?_⟩
  intro inj
  obtain ⟨i,_,e⟩ := mem_image.mp inj
  exact off (mem_image.mpr ⟨i,mem_univ _,Subtype.ext e⟩)
#print axioms internal

/- The chromatic budget in the other case depends on h instead of c. -/
include ori in
theorem external (Z F : Finset V) (hc : 0<c) (hb : 0<b)
    (a : Fin t → Fin c) (fits : Fits a j)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ b+h-1 ∧
      (out A univ x).card ≤ b+h-1+(t-1)/2)
    (high : ∀ x ∈ Z \ F, c+t+b ≤ (inc A univ x).card)
    (bad : ¬ Density.colours A Z (2*(c+t+b)-1))
    (pal : Density.colours A F (c+2*(t+b)))
    (cost : 2*h+(t-1)/2+j ≤ 2*c+2*t+1) : Ready A F b a hc := by
  rcases account A ori Z F hc (j:=j) thin bad pal (by omega) with yes|⟨U,sub,ne,deg⟩
  · obtain ⟨p,pi,safe,e⟩ := yes
    have rich (i : Fin c) (_hi : i.val<c) : j ≤ ticket A F t j (p i)+i.val := by
      have v := (safe i).2
      unfold load at v
      unfold ticket
      split <;> omega
    obtain ⟨g,gi,pick⟩ := splitParents A Z F ∅ p (fun i => (safe i).1)
      (n:=c) (fun i => by simp) rich (by simp) a fits
    refine ⟨p,g,pi,gi,?_,e,fun z => (pick z).2.1,fun z => by simpa using (pick z).1,?_⟩
    · intro i z eq
      exact (pick z).2.2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
    have := outside A ori univ p ⟨0,hc⟩
    have := high _ (safe ⟨0,hc⟩).1
    omega
  obtain ⟨x,hx⟩ := ne
  have both := balance A U (b+h) (fun y hy => by
    obtain ⟨v,u,_⟩ := deg y hy
    have := (thin y (mem_sdiff.mp (sub hy)).2).2
    constructor <;> omega) x hx
  have := (deg x hx).2.1
  omega
#print axioms external

theorem fromBank (F : Finset V) (a : Fin t → Fin c) (w : Fin b → Fin t)
    (u : Fin 0 → Fin (c+1)) (hc : 0<c) (onto : Function.Surjective w)
    (bank : Bank A c t b F) (ok : Ready A F b a hc) :
    ∃ f : Tree (c+1) t 0 b → V, Function.Injective f ∧
      ∀ x y, Edge (fun z => (a z).succ) u w x y → A (f x) (f y) := by
  obtain ⟨p,g,pi,gi,disjoint,path,targets,gF,many⟩ := ok
  let o : Fin c := ⟨0,hc⟩
  have zero : o.val=0 := rfl
  have att (z) : A (g z) (p (a z)) ∧ g z ∉ univ.image p := by
    refine ⟨targets z,?_⟩
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact disjoint i z eq
  let R := fun x y => A x y ∧ y∉univ.image p
  have funded : Expand (Thirteen.flip R) (b+0+0-1) t F := bank p pi path
  have ga : (univ.image g).card ≤ 0+t+0 := card_image_le.trans (by simp)
  obtain ⟨l,li,good⟩ := privateLeaves R (d:=0) (c:=0) funded ga g gi
    gF (fun z => mem_image_of_mem _ (mem_univ z)) w onto
  have la (i) : l i ∉ univ.image p ∪ univ.image g ∧ A (g (w i)) (l i) := by
    exact ⟨fun h => (good i).1 ((mem_union.mp h).resolve_left (good i).2.2),(good i).2.1⟩
  have room : (univ.image g ∪ univ.image l).card < (inc A univ (p o) \ univ.image p).card := by
    have := card_union_le (univ.image g) (univ.image l)
    have ga : (univ.image g).card ≤ t := card_image_le.trans (by simp)
    have lb : (univ.image l).card ≤ b := card_image_le.trans (by simp)
    unfold o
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
#print axioms fromBank

/- Either the induced subgraph on F is colourable or only its internal
   in-neighbourhoods are tested. The small-position case is included. -/
include ori in
theorem localBound (hc : 0<c) (ht : 0<t)
    (a : Fin t → Fin c) (fits : Fits a j) (w : Fin b → Fin t) (onto : Function.Surjective w)
    (chi : ((2*(c+t+b+1)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (few : Strip A c t b h d) (cost : c+d ≤ 2*h) (less : h ≤ c)
    (bill : 2*h+(t-1)/2+j ≤ 2*c+2*t+1)
    (inner : ∀ F, Bank A c t b F → ¬ Density.colours A F (c+2*(t+b)) →
      (∀ z, (a z).val ≤ 2*b+2) ∨ (∀ x∈F, Few A (fun y => y∈F ∧ A y x) (2*b+1))) :
    PlacedMany A a w := by
  have tb : t≤b := by simpa using Fintype.card_le_of_surjective w onto
  obtain ⟨F,bank,thin⟩ := pool A ori (by omega) few (.inl cost) less
  apply fromBank A F a w Fin.elim0 hc onto bank
  by_cases pal : Density.colours A F (c+2*(t+b))
  · let r := 2*(c+t+b)-1
    have large : ((r+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
      rwa [show r+1=2*(c+t+b+1)-2 by unfold r;omega]
    obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=r) (by unfold r;omega) large
    apply external A ori Z F hc (by omega) a fits thin _ bad pal bill
    intro x hx
    obtain ⟨xz,xf⟩ := mem_sdiff.mp hx
    have degZ : r ≤ (inc A Z x).card+(out A Z x).card := deg _ xz
    have := (thin x xf).2
    have := liftOut A x Z
    have i : (inc A Z x).card ≤ (inc A univ x).card := liftOut (Thirteen.flip A) x Z
    unfold r at degZ
    omega
  rcases inner F bank pal with pos|fewF
  · exact inside A ori F a hc (s:=0) pos pal
  exact internal A ori F a hc fewF pal
#print axioms localBound

/-- In this orientation d is for out-neighbours and n is for in-neighbours. -/
def Guard (d n : ℕ) : Prop :=
  ∀ x, Few A (A x) d ∧ Few A (fun y => A y x) n

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem reverseGuard {R : V → V → Prop} (ok : Guard A d n)
    (sub : ∀ x y, R x y → A y x) : Guard R n d := by
  intro x
  constructor
  · intro m u v ui vi pairs
    exact (ok x).2 m v u vi ui (fun i =>
      ⟨sub _ _ (pairs i).2.1, sub _ _ (pairs i).1, sub _ _ (pairs i).2.2⟩)
  intro m u v ui vi pairs
  exact (ok x).1 m v u vi ui (fun i =>
    ⟨sub _ _ (pairs i).2.1, sub _ _ (pairs i).1, sub _ _ (pairs i).2.2⟩)
#print axioms reverseGuard

include ori in
theorem uniformBound (hc : 0<c) (ht : 0<t)
    (a : Fin t → Fin c) (fits : Fits a j) (w : Fin b → Fin t) (onto : Function.Surjective w)
    (chi : ((2*(c+t+b+1)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (guard : Guard A d (2*b+1)) (bill : d+(t-1)/2+j ≤ c+2*t) : PlacedMany A a w := by
  by_cases small : c<d
  · apply manySites A ori hc ht a (s:=0) _ w onto chi
    intro z
    have := fits z
    omega
  apply localBound A ori hc ht a fits w onto chi (h:=(c+d+1)/2) (d:=d)
    (fun x _ _ => (guard x).1) (by omega) (by omega) (by omega)
  intro F _ _
  right
  intro x _ m u v ui vi pairs
  exact (guard x).2 m u v ui vi (fun i => ⟨(pairs i).1.2,(pairs i).2.1.2,(pairs i).2.2⟩)
#print axioms uniformBound

/-- The natural orientation is x_c → ... → x_0, x_i → y ← leaves.
    The path endpoints and the private vertices have disjoint types. -/
def Shape (c t b : ℕ) (T : Digraph (Fin k)) :=
  ∃ e : Fin k ≃ Tree (c+1) t 0 b, ∃ a : Fin t → Fin c, ∃ w : Fin b → Fin t,
    Function.Surjective w ∧
    ∀ x y, T.Adj x y → Edge (fun z => (a z).succ) Fin.elim0 w (e y) (e x)

omit [Fintype V] [DecidableEq V] in
theorem unlimited (T : Digraph (Fin k)) (shape : Shape c t b T) :
    Profile c t b (c+t-1) T := by
  obtain ⟨e,a,w,onto,arcs⟩ := shape
  refine ⟨e,a,w,?_,onto,arcs⟩
  intro z
  have ct : (univ.filter fun u => (a z).val≤(a u).val).card ≤ t :=
    (card_le_univ _).trans (by simp)
  omega
#print axioms unlimited

theorem protectedProfile (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Profile c t b j T)
    (guard : Guard D.Adj (2*b+1) d) (bill : d+(t-1)/2+j ≤ c+2*t) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨e,a,w,fit,onto,arcs⟩ := shape
  have hc : 0<c := by have := (a ⟨0,ht⟩).isLt;omega
  have sz : k = c+1+(t+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  rw [← mirror D,← eq,show k=c+t+b+1 by omega] at chi
  have gd : Guard E.Adj d (2*b+1) := reverseGuard D.Adj guard sub
  obtain ⟨f,fi,fe⟩ := uniformBound E.Adj asym hc ht a fit w onto chi gd bill
  exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩
#print axioms protectedProfile

/-- All positive sites, allowing arbitrary multiplicities, under local host bounds. -/
theorem allSites (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape c t b T)
    (guard : Guard D.Adj (2*b+1) (t+1-(t-1)/2)) : ContainsSubdigraph D T :=
  protectedProfile D ht chi T (unlimited T shape) guard (by omega)
#print axioms allSites

/-- Distinct positions allow a larger bound in the in-neighbourhood. -/
theorem distinctSites (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Seven.Window c t b c T)
    (guard : Guard D.Adj (2*b+1) (2*t-(t-1)/2)) : ContainsSubdigraph D T :=
  protectedProfile D ht chi T (fromWindow T shape (j:=c) (by omega)) guard (by omega)
#print axioms distinctSites

/- Full path version. The index zero may support branches as well.
   l direct leaves may be distributed on the path without restrictions. -/
theorem assemble (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (onto : Function.Surjective w) (bank : Bank A c t (b+l) F) (ok : Chosen A F a u) :
    ∃ f : Tree c t l b → V, Function.Injective f ∧
      ∀ x y, Edge a u w x y → A (f x) (f y) := by
  obtain ⟨p,g,pi,gi,dis,path,att,active⟩ := ok
  let R := fun x y => A x y ∧ y∉univ.image p
  have funded : Expand (Thirteen.flip R) (b+l+0-1) t F := bank p pi path
  have ga : (univ.image g).card ≤ 0+t+l := card_image_le.trans (by simp [Branch])
  let v := fun z => g (Sum.inl z)
  have vi : Function.Injective v := fun _ _ e => Sum.inl.inj (gi e)
  obtain ⟨z,zi,good⟩ := privateLeaves R (d:=l) (c:=0) funded ga v vi active
    (fun i => mem_image_of_mem _ (mem_univ (Sum.inl i : Branch t l))) w onto
  let root := Sum.elim p g
  refine ⟨Sum.elim root z,joinInj (joinInj pi gi dis) zi ?_,?_⟩
  · rintro (i|i) j eq
    · exact (good j).2.2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
    exact (good j).1 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  rintro ((i|(i|i))|i) ((j|(j|j))|j) h <;> simp only [Edge] at h
  all_goals first
    | exact path _ _ h
    | subst j; exact att _
    | subst i; exact (good _).2.1
#print axioms assemble

include ori in
omit [Fintype V] in
theorem fullInside (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (hc : 0<c)
    (few : ∀ x∈F, Few A (fun y => y∈F ∧ A y x) m) (pay : c+2*(t+l)+m ≤ n+1)
    (bad : ¬ Density.colours A F n) (ht : 0<t) : Chosen A F a u := by
  let R := fun x y : ↥F => A x.val y.val
  have chi := restrictedChi A ori F (by omega) bad
  obtain ⟨p,pi,path,slots⟩ := Eight.Nine.longPath R (fun x y => ori x.val y.val) hc (by omega) chi
  let L (i : Fin c) := inc R univ (p i) \ univ.image p
  let P := fun i => (p i).val
  have inj : Function.Injective P := fun _ _ e => pi (Subtype.ext e)
  let I (i : Fin c) := univ.filter fun l : Fin c => l.val < i.val ∧ R (p l) (p i)
  have cap (i : Fin c) : n+1 ≤ 2*(L i).card+(c-i.val)+2*(I i).card := by
    have small : (((I i).image p) ∩ univ.image p).card ≤ (I i).card :=
      (card_le_card inter_subset_left).trans card_image_le
    exact (slots _ Subset.rfl i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 small) _)
  have enough (i : Fin c) : t+l ≤ (L i).card := by
    have hit := hits A (few (P i) (p i).property) P inj path (I i) (r:=i.val)
      (fun l hl => ⟨(mem_filter.mp hl).2.1,(p l).property,(mem_filter.mp hl).2.2⟩)
    have := cap i
    omega
  let idx := Sum.elim a u
  have hall (J : Finset (Branch t l)) : J.card ≤ (J.biUnion (L ∘ idx)).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have ct : J.card ≤ t+l := by simpa [Branch] using card_le_univ J
      have sz := ct.trans (enough (idx z))
      exact sz.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' (L ∘ idx)).mp hall
  refine ⟨P,fun z => (g z).val, ?_, ?_, ?_, path, ?_, fun z => (g (.inl z)).property⟩
  · intro i j eq;exact pi (Subtype.ext eq)
  · intro z w eq;exact gi (Subtype.ext eq)
  · intro i z eq;exact (mem_sdiff.mp (gl z)).2 (mem_image.mpr ⟨_,mem_univ i,Subtype.ext eq⟩)
  · intro z;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
#print axioms fullInside

include ori in
theorem fullOutside (Z F : Finset V) (hc : 0<c)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (fits : Fits a j)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ b+l+h-1 ∧
      (out A univ x).card ≤ b+l+h-1+(t-1)/2)
    (high : ∀ x ∈ Z \ F, c+t+l-1 ≤ (inc A univ x).card)
    (bad : ¬ Density.colours A Z r) (pal : Density.colours A F n)
    (room : c-1+n ≤ r) (cost : 2*(b+l+h)+(t-1)/2+j ≤ r+2) (hb : 0<b) :
    Chosen A F a u := by
  rcases account A ori Z F hc (j:=j) thin bad pal room with yes|⟨U,sub,ne,deg⟩
  · obtain ⟨p,pi,safe,e⟩ := yes
    let L := fun z : Branch t l => inc A (Sum.elim (fun _ => F) (fun _ => univ) z)
      (p (Sum.elim a u z)) \ univ.image p
    refine pickSlots A F a u p pi e L (fun _ => sdiff_subset_sdiff
      (filter_subset_filter _ (subset_univ _)) Subset.rfl)
      (fun _ => sdiff_subset.trans (filter_subset _ _)) ?_
    intro J ne
    by_cases direct : ∃ i : Fin l, Sum.inr i ∈ J
    · obtain ⟨i,hi⟩ := direct
      refine ⟨.inr i,hi,?_⟩
      have := high _ (safe (u i)).1
      have := outside A ori univ p (u i)
      have all : J.card ≤ t+l := by simpa [Branch] using card_le_univ J
      change J.card ≤ (inc A univ (p (u i)) \ univ.image p).card
      omega
    push Not at direct
    obtain ⟨z,hz,low⟩ := J.exists_min_image (fun z => (Sum.elim a u z).val) ne
    rcases z with z|z
    · refine ⟨.inl z,hz,?_⟩
      let S := univ.filter fun w => (a z).val ≤ (a w).val
      have sub : J ⊆ S.image (Sum.inl : Fin t → Branch t l) := by
        rintro (w|w) h
        · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,low _ h⟩)
        exact (direct w h).elim
      have count := (card_le_card sub).trans card_image_le
      have fit : (a z).val+S.card ≤ j := fits z
      have free : inc A F (p (a z)) ⊆ L (.inl z) := by
        intro x hx
        refine mem_sdiff.mpr ⟨hx,?_⟩
        rintro v
        obtain ⟨i,_,rfl⟩ := mem_image.mp v
        exact (mem_sdiff.mp (safe i).1).2 (mem_filter.mp hx).1
      have lower : j ≤ (inc A F (p (a z))).card + (a z).val := (safe _).2
      exact le_trans (by omega) (card_le_card free)
    exact (direct z hz).elim
  obtain ⟨x,hx⟩ := ne
  have both := balance A U (b+l+h) (fun y hy => by
    obtain ⟨v,u,_⟩ := deg y hy
    have := (thin y (mem_sdiff.mp (sub hy)).2).2
    constructor <;> omega) x hx
  have := (deg x hx).2.1
  omega
#print axioms fullOutside

/- The integer s is a saving from 2k-2. In particular, s can pay for
   deleting an exceptional s-colourable part of the host. -/
include ori in
theorem fullBound (hc : 0<c) (ht : 0<t)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (fits : Fits a j)
    (w : Fin b → Fin t) (onto : Function.Surjective w)
    (chi : ((2*(c+t+l+b)-2-s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (guard : Guard A d m) (inCost : m+s+1 ≤ 2*b)
    (outCost : d+s+(t-1)/2+j+2 ≤ c+2*t) (span : c≤j) :
    ∃ f : Tree c t l b → V, Function.Injective f ∧
      ∀ x y, Edge a u w x y → A (f x) (f y) := by
  have tb : t≤b := by simpa using Fintype.card_le_of_surjective w onto
  let h := min c ((c+d+1)/2)
  have cost : c+d ≤ 2*h ∨ c≤h := by unfold h;omega
  have less : h≤c := min_le_left _ _
  have cap : 2*h ≤ c+d+1 := by unfold h;omega
  have few : Strip A c t (b+l) h d := fun x _ _ => (guard x).1
  obtain ⟨F,bank,thin⟩ := pool A ori (by omega) few cost less
  apply assemble A F a u w onto bank
  let n := c+2*(t+b+l)-2-s
  by_cases pal : Density.colours A F n
  · let r := 2*(c+t+l+b)-3-s
    have large : ((r+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
      rwa [show r+1=2*(c+t+l+b)-2-s by unfold r;omega]
    obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=r) (by unfold r;omega) large
    apply fullOutside A ori Z F hc a u fits thin _ bad pal (by unfold r n;omega)
      (by unfold r;omega) (by omega)
    intro x hx
    obtain ⟨xz,xf⟩ := mem_sdiff.mp hx
    have degZ : r ≤ (inc A Z x).card+(out A Z x).card := deg _ xz
    have := (thin x xf).2
    have := liftOut A x Z
    have i : (inc A Z x).card ≤ (inc A univ x).card := liftOut (Thirteen.flip A) x Z
    unfold r at degZ
    omega
  apply fullInside A ori F a u hc (m:=m) _ (by unfold n;omega) pal ht
  intro x _ z v v' vi vi' pairs
  exact (guard x).2 z v v' vi vi' (fun i => ⟨(pairs i).1.2,(pairs i).2.1.2,(pairs i).2.2⟩)
#print axioms fullBound

/-- No position constraint, including at index zero. When separate=true
    the active parents are required to use distinct spine sites. -/
def Full (c t l b : ℕ) (separate : Bool) (T : Digraph (Fin k)) :=
  ∃ e : Fin k ≃ Tree c t l b, ∃ a : Fin t → Fin c, ∃ u : Fin l → Fin c,
    ∃ w : Fin b → Fin t, (separate = true → Function.Injective a) ∧ Function.Surjective w ∧
    ∀ x y, T.Adj x y → Edge a u w (e y) (e x)

/-- Maximum sum of the local term rank and the saved colours. -/
def budget (t : ℕ) (separate : Bool) :=
  if separate then 2*t-2-(t-1)/2 else t-1-(t-1)/2

variable {separate : Bool}
theorem fullSites (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2-s : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b separate T)
    (guard : Guard D.Adj m d) (outCost : m+s+1 ≤ 2*b)
    (inCost : d+s ≤ budget t separate) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨e,a,u,w,inj,onto,arcs⟩ := shape
  have hc : 0<c := by have := (a ⟨0,ht⟩).isLt;omega
  have sz : k = c+(t+l)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  rw [← mirror D,← eq,show k=c+t+l+b by omega] at chi
  have gd : Guard E.Adj d m := reverseGuard D.Adj guard sub
  let j := if separate then c else c+t-1
  have span : c≤j := by unfold j;split <;> omega
  have bill : d+s+(t-1)/2+j+2 ≤ c+2*t := by
    cases separate <;> simp [j,budget] at * <;> omega
  have fit : Fits a j := by
    unfold j
    split
    · exact fitsDistinct a (inj (by assumption)) (fun z => (a z).isLt)
    intro z
    have ct : (univ.filter fun v => (a z).val≤(a v).val).card ≤ t :=
      (card_le_univ _).trans (by simp)
    omega
  obtain ⟨f,fi,fe⟩ := fullBound E.Adj asym hc ht a u fit w onto chi gd outCost bill span
  exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩
#print axioms fullSites

/-- Only triangles with three distinct vertices matter. -/
def Clean : Prop :=
  ∀ x y z, x ≠ y → y ≠ z → x ≠ z → A x y → A y z → ¬ A x z

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem noTriangles (clean : Clean A) (R : V → V → Prop) (sub : ∀ x y, R x y → A x y)
    (asym : ∀ x y, R x y → ¬ R y x) : Guard R 0 0 := by
  have ne (x y) (a : R x y) : x≠y := by rintro rfl;exact asym _ _ a a
  intro x
  constructor
  · intro m u v _ _ pairs
    by_contra! big
    obtain ⟨a,b,e⟩ := pairs ⟨0,big⟩
    exact clean _ _ _ (ne _ _ a) (ne _ _ e) (ne _ _ b) (sub _ _ a) (sub _ _ e) (sub _ _ b)
  intro m u v _ _ pairs
  by_contra! big
  obtain ⟨a,b,e⟩ := pairs ⟨0,big⟩
  exact clean _ _ _ (ne _ _ e) (ne _ _ b) (ne _ _ a) (sub _ _ e) (sub _ _ b) (sub _ _ a)
#print axioms noTriangles

omit [Fintype V] [DecidableEq V] in
theorem sizes (T : Digraph (Fin k)) (shape : Full c t l b separate T) (ht : 0<t) :
    t≤b ∧ 0<c ∧ k=c+(t+l)+b ∧ budget t separate ≤ 2*t-2 := by
  obtain ⟨e,a,u,w,_,onto,_⟩ := shape
  have := (a ⟨0,ht⟩).isLt
  refine ⟨by simpa using Fintype.card_le_of_surjective w onto,by omega,?_,?_⟩
  · simpa [Tree,Branch] using Fintype.card_congr e
  unfold budget
  split <;> omega
#print axioms sizes

theorem cleanSites (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2-s : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b separate T)
    (clean : Clean D.Adj) (saving : s ≤ budget t separate) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨tb,_,_,cap⟩ := sizes T shape ht
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost D
  rw [←eq] at chi
  obtain ⟨f,fi,fe⟩ := fullSites E ht chi T shape (noTriangles _ clean _ sub asym)
    (by omega) (by omega)
  exact ⟨f,fi,fun x y a => sub _ _ (fe x y a)⟩
#print axioms cleanSites

theorem cleanDual (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2-s : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b separate T ∨ Full c t l b separate (rev T))
    (clean : Clean D.Adj) (saving : s ≤ budget t separate) :
    ContainsSubdigraph D T := by
  rcases shape with norm|back
  · exact cleanSites D ht chi T norm clean saving
  rw [←mirror D] at chi
  have revClean : Clean (rev D).Adj :=
    fun x y z a b e r s => clean z y x b.symm a.symm e.symm s r
  obtain ⟨f,fi,fe⟩ := cleanSites (rev D) ht chi (rev T) back revClean saving
  exact ⟨f,fi,fun x y e => fe y x e⟩
#print axioms cleanDual

/- Deletion of s colour classes. The empty exceptional set costs zero. -/
omit [Fintype V] [DecidableEq V] in
theorem keep (D : Digraph V) (W : Set V) (hn : 0<n)
    (chi : ((n+s : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (pal : (fromRel (fun x y : ↥(Wᶜ) => D.Adj x.val y.val)).Colorable s) :
    (n : ℕ∞) ≤ (fromRel (fun x y : ↥W => D.Adj x.val y.val)).chromaticNumber := by
  classical
  obtain ⟨p⟩ := pal
  by_cases hs : 0<s
  · let g (x : V) : Fin s := if h : x∈W then ⟨0,hs⟩ else p ⟨x,h⟩
    apply BurrExchange.keep_chi hn D W chi g
    intro x hx y hy ne a
    simp only [g,dif_neg hx,dif_neg hy]
    exact p.valid ((fromRel_adj _ _ _).mpr ⟨fun e => ne (congrArg Subtype.val e),Or.inl a⟩)
  have all (v : V) : v∈W := by
    by_contra miss
    exact hs (Nat.zero_lt_of_lt (p ⟨v,miss⟩).isLt)
  have embed : fromRel D.Adj →g (fromRel (fun x y : ↥W => D.Adj x.val y.val)) := by
    refine ⟨fun v => ⟨v,all v⟩,?_⟩
    intro x y h
    obtain ⟨ne,a⟩ := (fromRel_adj _ _ _).mp h
    exact (fromRel_adj _ _ _).mpr ⟨fun e => ne (congrArg Subtype.val e),a⟩
  rw [show n+s=n by omega] at chi
  exact chi.trans (chromaticNumber_mono_of_hom embed)
#print axioms keep

/-- An unconditional necessary property of any counterexample. Deleting
   any s-colourable set must leave an actual transitive triangle. -/
theorem obstructionTT (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b separate T ∨ Full c t l b separate (rev T))
    (miss : ¬ ContainsSubdigraph D T)
    (W : Set V) (pal : (fromRel (fun x y : ↥(Wᶜ) => D.Adj x.val y.val)).Colorable
      (budget t separate)) :
    ∃ x∈W, ∃ y∈W, ∃ z∈W, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ D.Adj x y ∧ D.Adj y z ∧ D.Adj x z := by
  classical
  have arith : budget t separate < 2*k-2 := by
    rcases shape with h|h <;> obtain ⟨_,_,_,_⟩ := sizes _ h ht <;> omega
  let R : Digraph ↥W := ⟨fun x y => D.Adj x.val y.val⟩
  have big : ((2*k-2-budget t separate : ℕ) : ℕ∞) ≤ (fromRel R.Adj).chromaticNumber :=
    keep D W (by omega) (by rwa [Nat.sub_add_cancel arith.le]) pal
  by_contra no
  have clean : Clean R.Adj := by
    intro x y z xy yz xz a b e
    exact no ⟨x.val,x.property,y.val,y.property,z.val,z.property,
      fun h => xy (Subtype.ext h),fun h => yz (Subtype.ext h),fun h => xz (Subtype.ext h),a,b,e⟩
  obtain ⟨f,fi,fe⟩ := cleanDual R ht big T shape clean le_rfl
  exact miss ⟨fun i => (f i).val,fun _ _ eq => fi (Subtype.ext eq),fe⟩
#print axioms obstructionTT

/-- Directed triangles sharing an extreme vertex. Different sources
    and different targets are required on their opposite arcs. -/
def Fan (x : V) (d : ℕ) :=
  ∃ n, d<n ∧ ∃ u v : Fin n → V, Function.Injective u ∧ Function.Injective v ∧
    (∀ i, x ≠ u i ∧ x ≠ v i ∧ u i ≠ v i ∧ A (u i) (v i)) ∧
    ((∀ i, A x (u i) ∧ A x (v i)) ∨ (∀ i, A (u i) x ∧ A (v i) x))

include ori in
omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem fanGuard (none : ∀ x, ¬ Fan A x d) : Guard A d d := by
  have ne (x y) (a : A x y) : x≠y := by rintro rfl;exact ori _ _ a a
  intro x
  constructor
  · intro n u v ui vi pairs
    by_contra! big
    apply none x
    refine ⟨n,big,u,v,ui,vi,fun i => ?_,.inl (fun i => ⟨(pairs i).1,(pairs i).2.1⟩)⟩
    obtain ⟨a,b,e⟩ := pairs i
    exact ⟨ne _ _ a,ne _ _ b,ne _ _ e,e⟩
  intro n u v ui vi pairs
  by_contra! big
  apply none x
  refine ⟨n,big,u,v,ui,vi,fun i => ?_,.inr (fun i => ⟨(pairs i).1,(pairs i).2.1⟩)⟩
  obtain ⟨a,b,e⟩ := pairs i
  exact ⟨(ne _ _ a).symm,(ne _ _ b).symm,ne _ _ e,e⟩
#print axioms fanGuard

/-- A trade-off at the Burr threshold. For every 0 ≤ s ≤ B, even
    after deleting s colour classes there must be a common extreme
    vertex with at least B+1-s distinct opposite arcs in the remainder. -/
theorem obstructionFan (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b separate T ∨ Full c t l b separate (rev T))
    (miss : ¬ ContainsSubdigraph D T) (saving : s ≤ budget t separate)
    (W : Set V) (pal : (fromRel (fun x y : ↥(Wᶜ) => D.Adj x.val y.val)).Colorable s) :
    ∃ x : ↥W, Fan (fun i j : ↥W => D.Adj i.val j.val) x (budget t separate-s) := by
  classical
  have arith : s < 2*k-2 ∧ budget t separate + 1 ≤ 2*b := by
    rcases shape with h|h <;> obtain ⟨_,_,_,_⟩ := sizes _ h ht <;> constructor <;> omega
  let R : Digraph ↥W := ⟨fun x y => D.Adj x.val y.val⟩
  have big : ((2*k-2-s : ℕ) : ℕ∞) ≤ (fromRel R.Adj).chromaticNumber :=
    keep D W (by omega) (by rwa [Nat.sub_add_cancel arith.1.le]) pal
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost R
  rw [←eq] at big
  by_contra! none
  have guard : Guard E.Adj (budget t separate-s) (budget t separate-s) := by
    apply fanGuard _ asym
    rintro x ⟨n,more,u,v,ui,vi,ed,dir⟩
    apply none x
    refine ⟨n,more,u,v,ui,vi,fun i => ?_,?_⟩
    · obtain ⟨a,b,h,e⟩ := ed i
      exact ⟨a,b,h,sub _ _ e⟩
    exact dir.imp (fun f i => ⟨sub _ _ (f i).1,sub _ _ (f i).2⟩)
      (fun f i => ⟨sub _ _ (f i).1,sub _ _ (f i).2⟩)
  have hit : ContainsSubdigraph E T := by
    rcases shape with norm|back
    · exact fullSites E ht big T norm guard (by omega) (by omega)
    rw [←mirror E] at big
    have g : Guard (rev E).Adj (budget t separate-s) (budget t separate-s) :=
      reverseGuard E.Adj guard (fun _ _ e => e)
    obtain ⟨f,fi,fe⟩ := fullSites (rev E) ht big (rev T) back g (by omega) (by omega)
    exact ⟨f,fi,fun x y a => fe y x a⟩
  obtain ⟨f,fi,fe⟩ := hit
  exact miss ⟨fun i => (f i).val,fun _ _ e => fi (Subtype.ext e),fun x y a => sub _ _ (fe x y a)⟩
#print axioms obstructionFan
end BurrP1.Twin.Spine.Multi.Seven.Many.Free
