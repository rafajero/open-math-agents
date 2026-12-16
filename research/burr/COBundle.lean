import CNContact
/- Burr L13.5 CO. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   The excluded vertices are forbidden on the spine. They can still
   serve as private leaves. The orientation A is asymmetric and reversed. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c t b l r m j s h k n d e f : ℕ} {separate : Bool}
set_option maxHeartbeats 4500000

/-- A palette on a subset. A zero budget is permitted exactly for the empty set. -/
def Paint (X : Finset V) (n : ℕ) :=
  ∃ p : V → ℕ, (∀ x∈X, p x < n) ∧ ∀ x∈X, ∀ y∈X, A x y → p x ≠ p y

omit [Fintype V] [DecidableRel A] in
theorem paintUnion (X Y : Finset V) (u : Paint A X r) (v : Paint A Y s) :
    Paint A (X ∪ Y) (r+s) := by
  obtain ⟨p,hp,pp⟩ := u
  obtain ⟨q,hq,qq⟩ := v
  refine ⟨fun x => if x∈X then p x else q x+r,?_,?_⟩
  · intro x hx
    dsimp only
    split
    · exact lt_of_lt_of_le (hp _ (by assumption)) (by omega)
    have := hq _ ((mem_union.mp hx).resolve_left (by assumption))
    omega
  intro x hx y hy arc
  dsimp only
  split <;> rename_i xi <;> split <;> rename_i yi
  · exact pp x xi y yi arc
  · have := hp x xi;omega
  · have := hp y yi;omega
  have := qq x ((mem_union.mp hx).resolve_left xi) y ((mem_union.mp hy).resolve_left yi) arc
  omega
#print axioms paintUnion

omit [DecidableEq V] [Fintype V] [DecidableRel A] in
theorem paintTo (X : Finset V) (u : Paint A X r) (pos : 0<n) (le : r≤n) :
    Density.colours A X n := by
  obtain ⟨p,lt,good⟩ := u
  refine ⟨fun x => ⟨p x % n,Nat.mod_lt _ pos⟩,?_⟩
  intro x hx y hy e eq
  have a := congrArg Fin.val eq
  change p x % n=p y % n at a
  rw [Nat.mod_eq_of_lt ((lt x hx).trans_le le),Nat.mod_eq_of_lt ((lt y hy).trans_le le)] at a
  exact good x hx y hy e a
#print axioms paintTo

omit [DecidableEq V] [Fintype V] [DecidableRel A] in
theorem paintFrom (X : Finset V) (u : Density.colours A X r) : Paint A X r := by
  obtain ⟨p,q⟩ := u
  exact ⟨fun x => (p x).val,fun _ _ => (p _).isLt,
    fun _ a _ b e h => q _ a _ b e (Fin.ext h)⟩
#print axioms paintFrom

omit [Fintype V] [DecidableRel A] in
theorem colorCost (H : Finset V)
    (col : (fromRel (fun x y : ↥H => A x.val y.val)).Colorable m)
    (irr : ∀ x, ¬ A x x) : Paint A H m := by
  obtain ⟨p⟩ := col
  refine ⟨fun x => if h : x ∈ H then (p ⟨x,h⟩).val else 0,?_,?_⟩
  · intro x hx
    simp only [dif_pos hx]
    exact (p _).isLt
  intro x hx y hy a eq
  simp only [dif_pos hx,dif_pos hy] at eq
  have ne : x ≠ y := by rintro rfl; exact irr _ a
  exact p.valid ((fromRel_adj _ _ _).mpr ⟨fun u => ne (congrArg Subtype.val u),.inl a⟩)
    (Fin.ext eq)
#print axioms colorCost

include ori in
omit [Fintype V] [DecidableRel A] in
theorem paintMark (X : Finset V) (v : V) (old : Paint A X r) :
    Paint A (insert v X) (r+1) := by
  rw [← union_singleton]
  apply paintUnion A _ _ old
  refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
  intro i hi j hj a
  rw [mem_singleton.mp hi,mem_singleton.mp hj] at a
  exact False.elim (ori _ _ a a)
#print axioms paintMark

/- Restrict the critical-subset proof from UnionCore to the complement
   of a paid set. Degrees in the conclusion may use the whole host. -/
include ori in
theorem paidCore (S : Finset V) (paid : Paint A S s) (hr : 0<r)
    (chi : ((r+1+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ Z : Finset V, Disjoint Z S ∧ ¬ Density.colours A Z r ∧
      ∀ x∈Z, r ≤ (inc A univ x).card+(out A univ x).card := by
  have no : ¬ Density.colours A (univ \ S) r := by
    intro good
    have both := paintUnion A _ _ (paintFrom A _ good) paid
    rw [sdiff_union_of_subset (subset_univ _)] at both
    obtain ⟨Z,_,bad,_⟩ := Density.core A ori (p:=r+s) (by omega)
      (by rwa [show r+s+1=r+1+s by omega])
    obtain ⟨g,gc⟩ := paintTo A _ both (n:=r+s) (by omega) (le_refl _)
    exact bad ⟨g,fun _ _ _ _ => gc _ (mem_univ _) _ (mem_univ _)⟩
  let D := (univ \ S).powerset.filter (fun Z => ¬ Density.colours A Z r)
  obtain ⟨Z,hZ,least⟩ := D.exists_min_image Finset.card
    ⟨univ \ S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,no⟩⟩
  obtain ⟨sub,bad⟩ := mem_filter.mp hZ
  have sub' := mem_powerset.mp sub
  refine ⟨Z,Finset.disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (sub' hx)).2),bad,?_⟩
  intro x hx
  by_contra! low
  have smaller : Density.colours A (Z.erase x) r := by
    by_contra h
    exact (card_erase_lt_of_mem hx).not_ge
      (least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub'),h⟩))
  obtain ⟨f,hf⟩ := smaller
  let used := (inc A univ x ∪ out A univ x).image f
  have lt : used.card < (univ : Finset (Fin r)).card := by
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
      exact (ori _ _ e e).elim
    simp only [if_neg h']
    exact fun eq => fresh (mem_image.mpr ⟨j,mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,e⟩)),eq.symm⟩)
  simp only [if_neg h]
  by_cases h' : j = x
  · subst j
    rw [if_pos rfl]
    exact fun eq => fresh (mem_image.mpr ⟨i,mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,e⟩)),eq⟩)
  rw [if_neg h']
  exact hf i (mem_erase.mpr ⟨h,hi⟩) j (mem_erase.mpr ⟨h',hj⟩) e

#print axioms paidCore

/- In the large-reserve case the path stays in the unspent part of F.
   In the other case the ranked path stays outside the whole reserve. -/
def Start (G W : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) :=
  ∃ p : Fin c → V, Path A p ∧ univ.image p ⊆ W ∧
    ∃ g, Parents A G (univ.image p) (p ∘ Sum.elim a u) g

include ori in
omit [Fintype V] in
theorem interior (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (hc : 0<c)
    (pay : c+2*(t+l)+m ≤ n+1) (bad : ¬ Density.colours A F n) (ht : 0<t) :
    Start A F F a u ∨ First A F a u m := by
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
  let idx := Sum.elim a u
  by_cases enough : ∀ z, t+l ≤ (L (idx z)).card
  case neg =>
    push Not at enough
    obtain ⟨z,small⟩ := enough
    let i := idx z
    have weak : (L i).card < t+l := small
    right
    refine ⟨P,⟨inj,path⟩,fun j => (p j).property,z,?_,?_⟩
    · have sub : inc A F (P i) \ univ.image P ⊆ (L i).image Subtype.val := by
        intro v hv
        obtain ⟨a,b⟩ := mem_sdiff.mp hv
        obtain ⟨vf,arc⟩ := mem_filter.mp a
        refine mem_image.mpr ⟨⟨v,vf⟩,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arc⟩,?_⟩,rfl⟩
        intro e
        obtain ⟨j,_,eq⟩ := mem_image.mp e
        exact b (mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val eq⟩)
      exact lt_of_le_of_lt ((card_le_card sub).trans card_image_le) weak
    apply track P (I i) (r:=i.val)
      (fun j h => ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2,j,(mem_filter.mp h).2.1,rfl⟩)
    have := cap i
    omega
  left
  have hall (J : Finset (Branch t l)) : J.card ≤ (J.biUnion (L ∘ idx)).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have ct : J.card ≤ t+l := by simpa [Branch] using card_le_univ J
      have sz := ct.trans (enough z)
      exact sz.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' (L ∘ idx)).mp hall
  refine ⟨P,⟨inj,path⟩,image_subset_iff.mpr (fun i _ => (p i).property),fun z => (g z).val,?_,?_,fun z => (g (.inl z)).property⟩
  · intro z w eq;exact gi (Subtype.ext eq)
  · intro z
    refine ⟨?_,(mem_filter.mp (mem_sdiff.mp (gl z)).1).2⟩
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact (mem_sdiff.mp (gl z)).2 (mem_image.mpr ⟨_,mem_univ i,Subtype.ext eq⟩)
#print axioms interior

theorem fixedSlots (W F : Finset V) (a : Fin t → Fin c) (u : Fin d → Fin c)
    (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i j, i.val+1=j.val → A (p i) (p j))
    (inside : univ.image p ⊆ W) (L : Branch t d → Finset V)
    (sub : ∀ z, L z ⊆ inc A univ (p (Sum.elim a u z)) \ univ.image p)
    (active : ∀ z, L (.inl z) ⊆ F)
    (hall : ∀ J : Finset (Branch t d), J.Nonempty → ∃ z ∈ J, J.card ≤ (L z).card) :
    Start A F W a u := by
  have all (J : Finset (Branch t d)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,sz⟩ := hall J ne
      exact sz.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp all
  refine ⟨p,⟨pi,path⟩,inside,g,gi,?_,fun w => active w (gl _)⟩
  exact fun z => ⟨(mem_sdiff.mp (sub z (gl z))).2,(mem_filter.mp (mem_sdiff.mp (sub z (gl z))).1).2⟩

#print axioms fixedSlots

include ori in
theorem exterior (Z F : Finset V) (hc : 0<c)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (fits : Fits a j)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ b+l+h-1 ∧
      (out A univ x).card ≤ b+l+h-1+(t-1)/2)
    (high : ∀ x ∈ Z \ F, c+t+l-1 ≤ (inc A univ x).card)
    (bad : ¬ Density.colours A Z r) (pal : Density.colours A F n)
    (room : c-1+n ≤ r) (cost : 2*(b+l+h)+(t-1)/2+j ≤ r+2) (hb : 0<b) :
    Start A F (Z \ F) a u := by
  rcases account A ori Z F hc (j:=j) thin bad pal room with yes|⟨U,sub,ne,deg⟩
  · obtain ⟨p,pi,safe,e⟩ := yes
    let L := fun z : Branch t l => inc A (Sum.elim (fun _ => F) (fun _ => univ) z)
      (p (Sum.elim a u z)) \ univ.image p
    refine fixedSlots A _ F a u p pi e (image_subset_iff.mpr fun i _ => (safe i).1) L (fun _ => sdiff_subset_sdiff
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
#print axioms exterior


/-- Only the spine has to stay inside W. -/
def Allowed (W : Finset V) (site : Branch t l → Fin c) (Q : Finset V)
    (aim : Branch t l → V) := Route A site Q aim ∧ Q ⊆ W

def Request (G W : Finset V) (site : Branch t l → Fin c) (w : Fin b → Fin t)
    (X : Finset (Fin b)) :=
  ∃ p : Fin c → V, Path A p ∧ univ.image p ⊆ W ∧
    Possible A G (univ.image p) (p ∘ site) w X

/- Adapt B308 to routes with an exclusion. Each mobile v uses only
   vertices in P plus v itself, so eligibility inside W suffices. -/
include ori in
theorem restrictedContact (W F P : Finset V) (site : Branch t l → Fin c)
    (g : Branch t l → V) (z : Fin t) (off : g (.inl z)∉P)
    (pw : P ⊆ W) (bar : Barrier A F P g z b r (Allowed A W site)) :
    ∃ (m : ℕ) (K : Finset V), 0<m ∧ m≤r ∧ g (.inl z)∉K ∧
      Disjoint P K ∧ K.card+m+1 ≤ t+l+b ∧
      ∀ H : Finset V, H ⊆ W → (∀ u∈H, u∉P ∪ K ∧ A u (g (.inl z)) ∧
        (u∈F ∨ K.card+m+1=t+l+b)) → Mobile A P site g z H →
      (∀ u∈H, (out A H u).card < m) ∧
      (fromRel (fun x y : ↥H => A x.val y.val)).Colorable (2*m-1) := by
  obtain ⟨m,K,pos,le,yk,dis,size,stop⟩ := bar
  refine ⟨m,K,pos,le,yk,dis,size,?_⟩
  intro H hw good mobile
  suffices low : ∀ u∈H, (out A H u).card < m from ⟨low,sparseContact A ori H pos low⟩
  intro u hu
  obtain ⟨up,uy,uf⟩ := good _ hu
  by_cases ne : (out A H u).Nonempty
  · obtain ⟨v,hv⟩ := ne
    obtain ⟨vH,uv⟩ := mem_filter.mp hv
    obtain ⟨vp,vy,_⟩ := good _ vH
    obtain ⟨q,path,atV,sub,att⟩ := mobile _ vH
    have apart : Disjoint (univ.image q) K := by
      apply Finset.disjoint_left.mpr
      intro i hi ki
      rcases mem_insert.mp (sub hi) with h|h
      · subst i;exact vp (mem_union_right _ ki)
      exact Finset.disjoint_left.mp dis h ki
    have free (x) (xp : x∉P ∪ K) (diff : x≠v) : x∉univ.image q ∪ K := by
      intro bad
      rcases mem_union.mp bad with p|k
      · exact xp (mem_union_left _ ((mem_insert.mp (sub p)).resolve_left diff))
      exact xp (mem_union_right _ k)
    have diff : u≠v := by rintro rfl;exact ori _ _ uv uv
    have low := stop _ _ ⟨⟨q,path,rfl,rfl⟩,sub.trans (insert_subset (hw vH) pw)⟩ apart att u uf (free _ up diff) (by
      change A u (q (site (.inl z)));rwa [atV])
    let y := g (.inl z)
    have yn : y∉out A H u := by
      intro hy
      have a := (good y (mem_filter.mp hy).1).2.1
      exact ori _ _ a a
    have sub' : insert y ((out A H u).erase v) ⊆ out A univ u \ (univ.image q ∪ K) := by
      intro x hx
      rcases mem_insert.mp hx with h|h
      · subst x
        have yv : y ≠ v := by intro e; change A v y at vy;rw [e] at vy;exact ori _ _ vy vy
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,uy⟩,
          free _ (fun c => (mem_union.mp c).elim off yk) yv⟩
      obtain ⟨di,hx⟩ := mem_erase.mp h
      obtain ⟨xh,a⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,free _ (good x xh).1 di⟩
    have tail := lt_of_le_of_lt (card_le_card sub') low
    rw [card_insert_of_notMem (fun h => yn (mem_erase.mp h).2),card_erase_add_one hv] at tail
    exact tail
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact pos
#print axioms restrictedContact

/-- All eligible mobile predecessors in G, not a selected subfamily. -/
noncomputable def Pool (G W P K : Finset V) (site : Branch t l → Fin c) (g : Branch t l → V)
    (z : Fin t) :=
  (G ∩ W).filter fun v => v∉P ∪ K ∧ A v (g (.inl z)) ∧
    ∃ q : Fin c → V, Path A q ∧ q (site (.inl z))=v ∧
       univ.image q ⊆ insert v P ∧ ∀ i, i≠.inl z → A (g i) (q (site i))

/-- m is the charge for the particular exposed branch. -/
def Stuck (G W : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (h d : ℕ) (p : Fin c → V) (v : V) (H : Finset V) (m : ℕ) :=
  let site := Sum.elim a u
  let P := univ.image p
  ∃ (g : Branch t l → V) (z : Fin t) (K : Finset V),
    let y := g (.inl z)
    Parents A G P (p ∘ site) g ∧ v=p (a z) ∧
    Locked A G P v y t l b h (univ.filter fun i => w i=z).card ∧
    Track p (A y) d ∧ 0<m ∧ m≤(univ.filter fun i => w i=z).card ∧
    y∉K ∧ Disjoint P K ∧ K.card+m+1 ≤ t+l+b ∧
    H=Pool A G W P K site g z ∧ (∀ x∈H, (out A H x).card < m) ∧
    Paint A H (2*m-1)

include ori in
theorem rebuild (W F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (onto : Function.Surjective w) (exp : Expand (Thirteen.flip A) (b+l+h-1) t F)
    (ok : Start A F W a u) (size : c+d ≤ 2*h ∨ c≤h)
    (fail : ¬ Placed A a u w) :
    ∃ p v H m, Path A p ∧ univ.image p ⊆ W ∧ Stuck A F W a u w h d p v H m := by
  let site := Sum.elim a u
  have empty : Request A F W site w ∅ := by
    obtain ⟨p,hp,pw,g,pg⟩ := ok
    refine ⟨p,hp,pw,g,pg,fun Y sy => ?_⟩
    simp [subset_empty.mp sy]
  have no : ¬ Request A F W site w univ := by
    rintro ⟨p,hp,_,good⟩
    exact fail (finish A F p hp a u w good)
  let D := univ.filter fun X => ¬Request A F W site w X
  obtain ⟨X,hx,least⟩ := D.exists_min_image Finset.card ⟨univ,mem_filter.mpr ⟨mem_univ _,no⟩⟩
  have bad := (mem_filter.mp hx).2
  have ne : X.Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty.mp n] at bad
    exact bad empty
  obtain ⟨i,hi⟩ := ne
  have smaller : Request A F W site w (X.erase i) := by
    by_contra n
    exact (card_erase_lt_of_mem hi).not_ge (least _ (mem_filter.mpr ⟨mem_univ _,n⟩))
  obtain ⟨p,hp,pw,g,pg,al⟩ := smaller
  let P := univ.image p
  have stuck : ¬Possible A F P (p ∘ site) w X := fun s => bad ⟨p,hp,pw,s⟩
  obtain ⟨J,sj,nj,eq,ex⟩ := expose _ X i (fun a => stuck ⟨g,pg,a⟩) al
  obtain ⟨j,hj,crowd⟩ := crowded A F P w onto g pg.1 pg.2.2 exp J nj eq
  let y := g (.inl (w j))
  have noAny (Q aim) (r : Allowed A W site Q aim) : ¬Possible A univ Q aim w univ := by
    obtain ⟨⟨q,path,rfl,rfl⟩,qw⟩ := r
    exact fun x => fail (finish A univ q path a u w x)
  have noX (Q aim) (r : Allowed A W site Q aim) : ¬Possible A F Q aim w X := by
    obtain ⟨⟨q,path,rfl,rfl⟩,qw⟩ := r
    exact fun x => bad ⟨q,path,qw,x⟩
  obtain ⟨lock,barrier⟩ := blocked A ori F P _ w X g pg (Allowed A W site)
    ⟨⟨p,hp,rfl,rfl⟩,pw⟩ noAny noX j (sj hj) (ex j hj) crowd
  obtain ⟨m,K,pos,lim,yk,dis,sz,pay⟩ :=
    restrictedContact A ori W F P site g (w j) (pg.2.1 _).1 pw barrier
  let H := Pool A F W P K site g (w j)
  have subH : H ⊆ W := (filter_subset _ _).trans inter_subset_right
  have mob : Mobile A P site g (w j) H := fun _ hx => (mem_filter.mp hx).2.2.2
  obtain ⟨deg,col⟩ := pay H subH (fun _ hx => by
    obtain ⟨q,free,toY,_⟩ := mem_filter.mp hx
    exact ⟨free,toY,.inl (mem_inter.mp q).1⟩) mob
  refine ⟨p,p (a (w j)),H,m,hp,pw,g,w j,K,pg,rfl,lock,?_,pos,lim,yk,dis,sz,rfl,deg,
    colorCost A H col (fun x h => ori x x h h)⟩
  let I := univ.filter fun i => A y (p i)
  have sub : out A univ y ∩ P ⊆ I.image p := by
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩,rfl⟩
  have many : h<I.card := lt_of_lt_of_le lock.2.2.2.1 ((card_le_card sub).trans card_image_le)
  have bound : I.card ≤ c := by simpa using card_le_univ I
  exact track p I (r:=c) (fun i hi => ⟨i.isLt,(mem_filter.mp hi).2⟩) (by omega)
#print axioms rebuild

/-- A mark v is always an actual attachment on p. With a failed
    initial assignment m=0 and H is empty. Otherwise H is the whole
    mobile pool in the unspent reserve for this witness. -/
def Event (G W : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (h d n : ℕ) (p : Fin c → V) (v : V) (H : Finset V) (m : ℕ) :=
  Path A p ∧ univ.image p ⊆ W ∧
  ((m=0 ∧ H=∅ ∧ ∃ z : Branch t l, let i := Sum.elim a u z
     v=p i ∧ v∈G ∧ n < i.val ∧ (inc A G v \ univ.image p).card<t+l ∧
       Track p (fun x => A x v ∧ ∃ j : Fin c, j.val < i.val ∧ p j=x) n) ∨
    Stuck A G W a u w h d p v H m)

theorem firstEvent (G : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (bad : First A G a u n) :
    ∃ p v H m, Event A G G a u w h d n p v H m := by
  obtain ⟨p,path,pg,z,low,tr⟩ := bad
  let i := Sum.elim a u z
  refine ⟨p,p i,∅,0,path,image_subset_iff.mpr (fun j _ => pg j),.inl ⟨rfl,rfl,z,rfl,pg _,?_,low,tr⟩⟩
  obtain ⟨q,big,x,y,xi,yi,dis,edges⟩ := tr
  let L := univ.filter fun j : Fin c => j.val < i.val
  have cover : univ.image x ∪ univ.image y ⊆ L := by
    intro j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hj with v|v
    · obtain ⟨r,_,rfl⟩ := mem_image.mp v
      obtain ⟨s,lt,eq⟩ := (edges r).2.1.2
      exact path.1 eq ▸ lt
    obtain ⟨r,_,rfl⟩ := mem_image.mp v
    obtain ⟨s,lt,eq⟩ := (edges r).2.2.2
    exact path.1 eq ▸ lt
  have apart : Disjoint (univ.image x) (univ.image y) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨r,_,rfl⟩ := mem_image.mp hv
    obtain ⟨s,_,eq⟩ := mem_image.mp hv'
    exact dis r s eq.symm
  have cnt := card_le_card cover
  rw [card_union_of_disjoint apart,card_image_of_injective _ xi,
    card_image_of_injective _ yi,card_univ,Fintype.card_fin] at cnt
  have sm : L.image Fin.val ⊆ range i.val :=
    image_subset_iff.mpr fun _ e => mem_range.mpr (mem_filter.mp e).2
  have len := card_le_card sm
  rw [card_image_of_injective _ Fin.val_injective,card_range] at len
  change n < i.val
  omega
#print axioms firstEvent

def Unspent (F R S : Finset V) (e f : ℕ) :=
  R ⊆ F ∧ Disjoint F S ∧ Paint A R e ∧ Paint A S f

/-- A single preselected reserve works against all affordable bans.
    R costs only in the initial assignment. S is the external part. -/
def RestartAt (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (h d s loss : ℕ) :=
  ∀ (R S : Finset V) (e f : ℕ), Unspent A F R S e f → f≤s → e+f+loss+1≤2*b →
    ∃ G W p v H m, G ⊆ F ∧ G ∩ W=F \ R ∧ Disjoint W (R ∪ S) ∧
      Event A G W a u w h d (2*b-1-(e+f+loss)) p v H m

include ori in
theorem restartAt {loss : ℕ} (hc : 0<c) (ht : 0<t) (a : Fin t → Fin c) (u : Fin l → Fin c)
    (fits : Fits a j) (span : c≤j) (w : Fin b → Fin t) (onto : Function.Surjective w)
    (chi : ((2*(c+t+l+b)-2-loss : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (bill : d+s+loss+(t-1)/2+j+2 ≤ c+2*t) (miss : ¬Placed A a u w) :
    ∃ F, let h := min c ((c+d+1)/2)
         Expand (Thirteen.flip A) (b+l+h-1) t F ∧
         (∀ x∉F, (out A univ x).card ≤ b+l+h-1+(t-1)/2) ∧
         RestartAt A F a u w h d s loss := by
  have tb : t≤b := by simpa using Fintype.card_le_of_surjective w onto
  let h := min c ((c+d+1)/2)
  have gap : c+d ≤ 2*h ∨ c≤h := by unfold h;omega
  have less : h≤c := min_le_left _ _
  have cap : 2*h ≤ c+d+1 := by unfold h;omega
  obtain ⟨F,exp,thin⟩ := reserve A ori (D:=b+l+h-1) ht
  refine ⟨F,exp,fun x hx => (thin x hx).2,?_⟩
  intro R S e f fees fs small
  obtain ⟨rf,apart,pr,ps⟩ := fees
  let n := c+2*(t+b+l)-2-f-loss
  let M := 2*b-1-(e+f+loss)
  by_cases pal : Density.colours A F n
  · let r := 2*(c+t+l+b)-3-f-loss
    have large : ((r+1+f : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber :=
      by rwa [show r+1+f=2*(c+t+l+b)-2-loss by unfold r;omega]
    obtain ⟨Z,zs,bad,deg⟩ := paidCore A ori S ps (r:=r) (by unfold r;omega) large
    have high (x) (hx : x∈Z \ F) : c+t+l-1 ≤ (inc A univ x).card := by
      obtain ⟨xz,xf⟩ := mem_sdiff.mp hx
      have bound := deg x xz
      have := (thin x xf).2
      unfold r at bound
      omega
    obtain ⟨p,path,inside,g,pg⟩ := exterior A ori Z F hc a u fits thin high bad pal
      (by unfold n r;omega) (by unfold r;omega) (by omega)
    let W := univ \ (R ∪ S)
    have eq : F ∩ W = F \ R := by
      ext x
      simp only [W,mem_inter,mem_sdiff,mem_univ,mem_union]
      have : x∈F → x∉S := fun hx => Finset.disjoint_left.mp apart hx
      tauto
    have sub : univ.image p ⊆ W := by
      intro x hx
      obtain ⟨xZ,xF⟩ := mem_sdiff.mp (inside hx)
      exact mem_sdiff.mpr ⟨mem_univ _,fun z => (mem_union.mp z).elim
        (fun r => xF (rf r)) (Finset.disjoint_left.mp zs xZ)⟩
    obtain ⟨p',v,H,m,path',pw,st⟩ := rebuild A ori W F a u w onto exp
      ⟨p,path,sub,g,pg⟩ gap miss
    exact ⟨F,W,p',v,H,m,Subset.rfl,eq,sdiff_disjoint, path',pw,.inr st⟩
  have large : ¬ Density.colours A (F \ R) (n-e) := by
    intro ok
    have both := paintUnion A _ _ (paintFrom A _ ok) pr
    rw [sdiff_union_of_subset rf] at both
    exact pal (paintTo A F both (by unfold n;omega) (by unfold n;omega))
  let G := F \ R
  have sf : G ⊆ F := sdiff_subset
  have clear : Disjoint G (R ∪ S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hit
    exact (mem_union.mp hit).elim (mem_sdiff.mp hx).2 (Finset.disjoint_left.mp apart (sf hx))
  have eg : Expand (Thirteen.flip A) (b+l+h-1) t G :=
    fun U su => exp U (su.trans sf)
  rcases interior A ori G a u hc (m:=M) (by unfold M n;omega) large ht with ok|fail
  · obtain ⟨p,v,H,m,path,pw,st⟩ := rebuild A ori G G a u w onto eg ok gap miss
    exact ⟨G,G,p,v,H,m,sf,inter_self _,clear,path,pw,.inr st⟩
  obtain ⟨p,v,H,m,ev⟩ := firstEvent A G a u w (h:=h) (d:=d) fail
  exact ⟨G,G,p,v,H,m,sf,inter_self _,clear,ev⟩
#print axioms restartAt

abbrev Restart (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (h d s : ℕ) := RestartAt A F a u w h d s 0

include ori in
theorem restart (hc : 0<c) (ht : 0<t) (a : Fin t → Fin c) (u : Fin l → Fin c)
    (fits : Fits a j) (span : c≤j) (w : Fin b → Fin t) (onto : Function.Surjective w)
    (chi : ((2*(c+t+l+b)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (bill : d+s+(t-1)/2+j+2 ≤ c+2*t) (miss : ¬Placed A a u w) :
    ∃ F, let h := min c ((c+d+1)/2)
         Expand (Thirteen.flip A) (b+l+h-1) t F ∧
         (∀ x∉F, (out A univ x).card ≤ b+l+h-1+(t-1)/2) ∧
         Restart A F a u w h d s := by
  exact restartAt A ori (loss:=0) hc ht a u fits span w onto chi bill miss
#print axioms restart

/-- The actual cost is one for a late site, or at most twice the
    exposed load for a blocked branch. The extra colour marks a real
    spine vertex even if the entire mobile pool is empty. -/
def charge (m : ℕ) := (2*m-1)+1

def Load (w : Fin b → Fin t) (r : ℕ) :=
  ∀ z, (univ.filter fun i => w i=z).card ≤ r

theorem inspectEvent (G W : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c)
    (w : Fin b → Fin t) (p : Fin c → V) (v : V) (H : Finset V)
    (ev : Event A G W a u w h d n p v H m) (cap : Load w r) (rp : 0<r) :
    v ∈ univ.image p ∧ H ⊆ G ∩ W ∧ Disjoint H (univ.image p) ∧
      Paint A H (2*m-1) ∧ charge m ≤ 2*r ∧ (m=0 → n+1<c) ∧
      (0<m → d<c) := by
  rcases ev.2.2 with ⟨z,empty,i,atV,_,late,_⟩|st
  · subst m H
    have := (Sum.elim a u i).isLt
    refine ⟨mem_image.mpr ⟨_,mem_univ _,atV.symm⟩,empty_subset _,disjoint_empty_left _,
      ⟨fun _ => 0,by simp,by simp⟩,by unfold charge;omega,?_,by omega⟩
    change n < (Sum.elim a u i).val at late
    omega
  obtain ⟨g,z,K,pg,atV,_,tr,pos,lim,_,_,_,eq,_,paid⟩ := st
  have le := cap z
  obtain ⟨q,big,x,y,xi,yi,dis,_⟩ := tr
  have apart : Disjoint (univ.image x) (univ.image y) := by
    apply Finset.disjoint_left.mpr
    intro i hv hv'
    obtain ⟨r,_,rfl⟩ := mem_image.mp hv
    obtain ⟨s,_,e⟩ := mem_image.mp hv'
    exact dis r s e.symm
  have cnt := card_le_univ (univ.image x ∪ univ.image y)
  rw [card_union_of_disjoint apart,card_image_of_injective _ xi,
    card_image_of_injective _ yi,card_univ,Fintype.card_fin,Fintype.card_fin] at cnt
  refine ⟨mem_image.mpr ⟨_,mem_univ _,atV.symm⟩,?_,?_,paid,
    by unfold charge;omega,by omega,?_⟩
  · rw [eq]; exact filter_subset _ _
  · rw [eq]
    exact Finset.disjoint_left.mpr fun _ hx hp =>
      (mem_filter.mp hx).2.1 (mem_union_left _ hp)
  omega
#print axioms inspectEvent

include ori in
omit [Fintype V] [DecidableRel A] in
theorem payNext (F R S H : Finset V) (v : V)
    (old : Unspent A F R S e f) (hf : H ⊆ F) (paid : Paint A H n) :
    ∃ R' S' e' f', Unspent A F R' S' e' f' ∧ f'≤f+1 ∧ e'+f'=e+f+n+1 ∧
       R' ∪ S'=insert v (H ∪ (R ∪ S)) := by
  obtain ⟨sub,dis,pr,ps⟩ := old
  have more := paintUnion A H R paid pr
  by_cases vf : v∈F
  · refine ⟨insert v (H ∪ R),S,n+e+1,f,⟨insert_subset vf (union_subset hf sub),
      dis,paintMark A ori _ _ more,ps⟩,by omega,by omega,?_⟩
    ext x
    simp only [mem_union,mem_insert]
    tauto
  refine ⟨H ∪ R,insert v S,n+e,f+1,⟨union_subset hf sub,?_,more,paintMark A ori _ _ ps⟩,
    by omega,by omega,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx h
    rcases mem_insert.mp h with eq|h
    · exact vf (eq ▸ hx)
    exact Finset.disjoint_left.mp dis hx h
  ext x
  simp only [mem_union,mem_insert]
  tauto
#print axioms payNext

structure Frame (V : Type) (c : ℕ) where
  p : Fin c → V
  mark : V
  pool : Finset V
  load : ℕ

def TracePoint (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (h d n : ℕ) (x : Frame V c) :=
  ∃ G W M, G ⊆ F ∧ n≤M ∧ Event A G W a u w h d M x.p x.mark x.pool x.load ∧
    x.mark∈univ.image x.p ∧ x.pool ⊆ F ∧ Disjoint x.pool (univ.image x.p) ∧
    Paint A x.pool (2*x.load-1) ∧ (c≤n+1 → 0<x.load)

/-- A later spine and its mobile pool avoid the marked site and
    the entire mobile pool of each earlier spine. -/
def Fresh (x y : Frame V c) :=
  Disjoint (univ.image y.p ∪ y.pool) (insert x.mark x.pool)

def Record (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (h d n : ℕ) (L : List (Frame V c)) :=
  L.Pairwise Fresh ∧ ∀ x∈L, TracePoint A F a u w h d n x

include ori in
theorem iterate (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (start : Restart A F a u w h d s) (cap : Load w r) (rp : 0<r)
    (n : ℕ) (R S : Finset V) (fees : Unspent A F R S e f)
    (allowed : f+n≤s) (room : e+f+2*r*n+j+1≤2*b) :
    ∃ L : List (Frame V c), L.length=n+1 ∧ Record A F a u w h d j L ∧
      ∀ x∈L, Disjoint (univ.image x.p ∪ x.pool) (R ∪ S) := by
  induction n generalizing R S e f with
  | zero =>
    obtain ⟨G,W,p,v,H,m,gf,_,off,ev⟩ := start R S e f fees (by omega) (by omega)
    obtain ⟨pv,hs,apart,paint,_,early,_⟩ := inspectEvent A G W a u w p v H ev cap rp
    let x : Frame V c := ⟨p,v,H,m⟩
    have fact : TracePoint A F a u w h d j x :=
      ⟨G,W,_,gf,by show j≤2*b-1-(e+f);omega,ev,pv,hs.trans (inter_subset_left.trans gf),
        apart,paint,by change c≤j+1 → 0<m;omega⟩
    have fresh : Disjoint (univ.image x.p ∪ x.pool) (R ∪ S) :=
      Disjoint.mono_left (union_subset ev.2.1 (hs.trans inter_subset_right)) off
    exact ⟨[x],rfl,⟨by simp,by simpa only [List.forall_mem_singleton]⟩,
      by simpa only [List.forall_mem_singleton]⟩
  | succ n ih =>
    rw [Nat.mul_succ] at room
    obtain ⟨G,W,p,v,H,m,gf,_,off,ev⟩ := start R S e f fees (by omega) (by omega)
    obtain ⟨pv,hs,apart,paint,cost,early,_⟩ := inspectEvent A G W a u w p v H ev cap rp
    let x : Frame V c := ⟨p,v,H,m⟩
    have hf : H ⊆ F := hs.trans (inter_subset_left.trans gf)
    have fact : TracePoint A F a u w h d j x :=
      ⟨G,W,_,gf,by show j≤2*b-1-(e+f);omega,ev,pv,hf,
        apart,paint,by change c≤j+1 → 0<m;omega⟩
    have fresh : Disjoint (univ.image x.p ∪ x.pool) (R ∪ S) :=
      Disjoint.mono_left (union_subset ev.2.1 (hs.trans inter_subset_right)) off
    obtain ⟨R',S',e',f',next,add,total,eq⟩ := payNext A ori F R S H v fees hf paint
    unfold charge at cost
    obtain ⟨L,len,⟨sep,each⟩,remote⟩ := ih R' S' next (by omega) (by omega)
    rw [eq] at remote
    refine ⟨x::L,by simp [len],⟨List.pairwise_cons.mpr ⟨?_,sep⟩,?_⟩,?_⟩
    · intro y hy
      exact Disjoint.mono_right (insert_subset (mem_insert_self _ _)
        (subset_union_left.trans (subset_insert _ _))) (remote y hy)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact fact
      exact each y mem
    intro y hy
    rcases List.mem_cons.mp hy with rfl|mem
    · exact fresh
    exact Disjoint.mono_right (subset_union_right.trans (subset_insert _ _)) (remote y mem)
#print axioms iterate

omit [Fintype V] [DecidableRel A] [DecidableEq V] in
theorem nilPaint : Paint A ∅ 0 :=
  ⟨fun _ => 0,by simp,by simp⟩
#print axioms nilPaint

theorem assignmentCost (a : Fin t → Fin c) (inj : separate=true → Function.Injective a)
    (ht : 0<t) (saving : s ≤ budget t separate) :
    ∃ j, c≤j ∧ Fits a j ∧ (budget t separate-s)+s+(t-1)/2+j+2 ≤ c+2*t := by
  let j := if separate then c else c+t-1
  refine ⟨j,by unfold j;split <;> omega,?_,?_⟩
  · unfold j
    split
    · exact fitsDistinct a (inj (by assumption)) (fun z => (a z).isLt)
    intro z
    have ct : (univ.filter fun v => (a z).val≤(a v).val).card ≤ t :=
      (card_le_univ _).trans (by simp)
    omega
  unfold j
  cases separate <;> simp [budget] at saving ⊢ <;> omega
#print axioms assignmentCost

theorem loadLimit (w : Fin b → Fin t) (onto : Function.Surjective w) :
    Load w (b-t+1) := by
  intro z
  let S := univ.filter fun i => w i=z
  have all : univ.image w=univ := by
    ext x
    obtain ⟨i,rfl⟩ := onto x
    exact iff_of_true (mem_image_of_mem _ (mem_univ i)) (mem_univ _)
  have sub : S.image w ⊆ {z} := image_subset_iff.mpr
    fun i hi => mem_singleton.mpr (mem_filter.mp hi).2
  have bound := card_le_card sub
  rw [card_singleton] at bound
  have n := Half.loadCount w S univ (subset_univ _)
  rw [all,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at n
  change S.card ≤ b-t+1
  omega
#print axioms loadLimit

include ori in
theorem series (hc : 0<c) (ht : 0<t) (a : Fin t → Fin c) (u : Fin l → Fin c)
    (inj : separate=true → Function.Injective a) (w : Fin b → Fin t)
    (onto : Function.Surjective w)
    (chi : ((2*(c+t+l+b)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (miss : ¬ Placed A a u w) (saving : s≤budget t separate) :
    let d := budget t separate-s
    let h := min c ((c+d+1)/2)
    ∃ F, Restart A F a u w h d s ∧
      ∀ n r, n≤s → 0<r → Load w r → 2*r*n+1 ≤ 2*b →
        ∃ L : List (Frame V c), L.length=n+1 ∧ Record A F a u w h d (2*b-1-2*r*n) L := by
  obtain ⟨j,span,fit,bill⟩ := assignmentCost a inj ht saving
  obtain ⟨F,_,_,st⟩ := restart A ori hc ht a u fit span w onto chi bill miss
  refine ⟨F,st,?_⟩
  intro n r ns rp cap room
  have emp : Unspent A F ∅ ∅ 0 0 := ⟨empty_subset _,disjoint_empty_right _,nilPaint A,nilPaint A⟩
  obtain ⟨L,len,rec,_⟩ := iterate A ori F a u w st cap rp n ∅ ∅ emp (by omega)
    (j:=2*b-1-2*r*n) (by omega)
  exact ⟨L,len,rec⟩
#print axioms series

/- Full deletion uses a separate ledger. Isolate the removed vertices.
   Positive chromatic lower bounds and nontrivial paths transfer exactly
   in the direction used below. -/
def Cut (E : Finset V) (x y : V) := A x y ∧ x∉E ∧ y∉E

include ori in
theorem cutChi (E : Finset V) (paid : Paint A E s) (hr : 0<r)
    (chi : ((r+1+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ((r+1 : ℕ) : ℕ∞) ≤ (fromRel (Cut A E)).chromaticNumber := by
  obtain ⟨Z,dis,bad,_⟩ := paidCore A ori E paid hr chi
  by_contra! low
  rw [ENat.natCast_add,Nat.cast_one,ENat.lt_add_one_iff (by simp)] at low
  obtain ⟨p⟩ := chromaticNumber_le_iff_colorable.mp low
  refine bad ⟨p,fun x hx y hy a => ?_⟩
  apply p.valid
  rw [fromRel_adj]
  exact ⟨by rintro rfl;exact ori _ _ a a,
    .inl ⟨a,Finset.disjoint_left.mp dis hx,Finset.disjoint_left.mp dis hy⟩⟩
#print axioms cutChi

omit [Fintype V] [DecidableRel A] in
theorem cutPath (E : Finset V) (p : Fin c → V) (hc : 1<c) (path : Path (Cut A E) p) :
    Path A p ∧ Disjoint (univ.image p) E := by
  refine ⟨⟨path.1,fun i j eq => (path.2 i j eq).1⟩,Finset.disjoint_left.mpr ?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  by_cases h : i.val=0
  · exact (path.2 i ⟨1,hc⟩ (by simp [h])).2.1
  exact (path.2 ⟨i.val-1,by omega⟩ i (by simp;omega)).2.2
#print axioms cutPath

/-- A genuine deletion. Both the spine and all vertices used by its
    attachment arcs lie in the induced remainder. -/
def Residual (E : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (h d n : ℕ) (x : Frame V c) :=
  ∃ G W, Event (Cut A E) G W a u w h d n x.p x.mark x.pool x.load ∧
    Path A x.p ∧ x.mark∈univ.image x.p ∧
    Disjoint (univ.image x.p ∪ x.pool) E ∧ Paint A x.pool (2*x.load-1)

include ori in
theorem remove (E : Finset V) (paid : Paint A E s) (hc : 1<c) (ht : 0<t)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (inj : separate=true → Function.Injective a)
    (w : Fin b → Fin t) (onto : Function.Surjective w) (cap : Load w r) (rp : 0<r)
    (chi : ((2*(c+t+l+b)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (saving : s≤budget t separate) (miss : ¬ Placed A a u w) :
    let d := budget t separate-s
    let h := min c ((c+d+1)/2)
    ∃ x : Frame V c, Residual A E a u w h d (2*b-1-s) x ∧
      charge x.load ≤ 2*r ∧ Paint A (insert x.mark (x.pool ∪ E)) (s+charge x.load) := by
  have tb : t≤b := by simpa using Fintype.card_le_of_surjective w onto
  have lim : budget t separate ≤ 2*t-2 := by unfold budget;split <;> omega
  have big : ((2*(c+t+l+b)-2-s : ℕ) : ℕ∞) ≤ (fromRel (Cut A E)).chromaticNumber := by
    rw [show 2*(c+t+l+b)-2-s=2*(c+t+l+b)-3-s+1 by omega]
    apply cutChi A ori E paid (by omega)
    rwa [show 2*(c+t+l+b)-3-s+1+s=2*(c+t+l+b)-2 by omega]
  have asym (x y) (a : Cut A E x y) (e : Cut A E y x) := ori _ _ a.1 e.1
  have no : ¬Placed (Cut A E) a u w := by
    rintro ⟨g,gi,ga⟩
    exact miss ⟨g,gi,fun x y h => (ga x y h).1⟩
  obtain ⟨j,span,fit,bill⟩ := assignmentCost a inj ht saving
  let d := budget t separate-s
  let h := min c ((c+d+1)/2)
  obtain ⟨F,exp,_,issue⟩ := dichotomy (Cut A E) asym (by omega) ht a u fit w onto big
    (m:=2*b-1-s) (by omega) bill span no
  have event : ∃ W p v H m, Event (Cut A E) F W a u w h d (2*b-1-s) p v H m := by
    rcases issue with failed|jam
    · exact ⟨F,firstEvent (Cut A E) F a u w failed⟩
    obtain ⟨p,path,g,_⟩ := jam
    obtain ⟨q,v,H,m,hq,sub,st⟩ := rebuild (Cut A E) asym univ F a u w onto exp
      ⟨p,path,subset_univ _,g⟩ (by change c+d≤2*h ∨ c≤h;unfold h;omega) no
    exact ⟨univ,q,v,H,m,hq,sub,.inr st⟩
  obtain ⟨W,p,v,H,m,ev⟩ := event
  obtain ⟨pv,hs,_,pal,fee,_⟩ := inspectEvent (Cut A E) F W a u w p v H ev cap rp
  have clear : Disjoint H E := by
    apply Finset.disjoint_left.mpr
    intro x hx
    have xf := (mem_inter.mp (hs hx)).1
    obtain ⟨y,mem,many⟩ := exp {x} (singleton_subset_iff.mpr xf) (singleton_nonempty _)
      (by rw [card_singleton];omega)
    rw [mem_singleton.mp mem] at many
    change b+l+h-1 < (out (Cut A E) univ x \ {x}).card at many
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_lt_of_lt many)
    exact (mem_filter.mp (mem_sdiff.mp hz).1).2.2.1
  have pay : Paint A H (2*m-1) := by
    obtain ⟨g,len,gg⟩ := pal
    exact ⟨g,len,fun x hx y hy a =>
      gg x hx y hy ⟨a,Finset.disjoint_left.mp clear hx,Finset.disjoint_left.mp clear hy⟩⟩
  obtain ⟨path,off⟩ := cutPath A E p hc ev.1
  refine ⟨⟨p,v,H,m⟩,⟨F,W,ev,path,pv,disjoint_union_left.mpr ⟨off,clear⟩,pay⟩,fee,?_⟩
  change Paint A (insert v (H ∪ E)) (s+charge m)
  rw [show s+charge m=(2*m-1+s)+1 by unfold charge;omega]
  exact paintMark A ori _ _ (paintUnion A _ _ pay paid)
#print axioms remove

/- Original host orientation. S is deleted from the graph. X may
   contain many exceptional sources. X costs NOTHING on the sink side. -/
omit [Fintype V] [DecidableRel A] in
theorem reversePaint {D : Digraph V} (sub : ∀ x y, A x y → D.Adj y x)
    (irr : ∀ x, ¬ A x x) (X : Finset V)
    (col : (fromRel (fun x y : ↥X => D.Adj x.val y.val)).Colorable e) :
    Paint A X e := by
  obtain ⟨p⟩ := col
  apply colorCost A X _ irr
  refine ⟨Coloring.mk p ?_⟩
  intro x y arc
  obtain ⟨ne,ed⟩ := (fromRel_adj _ _ _).mp arc
  apply p.valid
  rw [fromRel_adj]
  exact ⟨ne,ed.elim (fun e => .inr (sub _ _ e)) (fun e => .inl (sub _ _ e))⟩
#print axioms reversePaint

theorem cheapSources (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b separate T)
    (S X : Finset V)
    (del : (fromRel (fun x y : ↥S => D.Adj x.val y.val)).Colorable s)
    (exc : (fromRel (fun x y : ↥X => D.Adj x.val y.val)).Colorable e)
    (saving : s ≤ budget t separate) (room : e+s+1 ≤ 2*b)
    (sources : c+e+s≤2*b ∨ ∀ v∉S ∪ X,
      ¬Pairs D.Adj (fun x => x∉S ∧ v≠x ∧ D.Adj v x) (2*b-1-(e+s)))
    (sinks : c≤budget t separate-s+1 ∨ ∀ y∉S,
      ¬Pairs D.Adj (fun x => x∉S ∧ y≠x ∧ D.Adj x y) (budget t separate-s)) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨tb,hc,sz,lim⟩ := sizes T shape ht
  obtain ⟨iso,a,u,w,inj,onto,arcs⟩ := shape
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have revSub (x y) (a : E.Adj x y) : D.Adj y x := sub x y a
  have irr (x) (a : E.Adj x x) := asym x x a a
  rw [← mirror D,←eq,show k=c+t+l+b by omega] at chi
  let R := Cut E.Adj S
  have reverse (x y) (a : R x y) : D.Adj y x := revSub _ _ a.1
  have ori' (x y) (a : R x y) (f : R y x) := asym _ _ a.1 f.1
  have ne (x y) (a : R x y) : x≠y := by rintro rfl;exact ori' x x a a
  have ps := reversePaint E.Adj revSub irr S del
  have big : ((2*(c+t+l+b)-2-s : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber := by
    rw [show 2*(c+t+l+b)-2-s=2*(c+t+l+b)-3-s+1 by omega]
    apply cutChi E.Adj asym S ps (by omega)
    rwa [show 2*(c+t+l+b)-3-s+1+s=2*(c+t+l+b)-2 by omega]
  by_contra miss
  have no : ¬Placed R a u w := by
    rintro ⟨g,gi,ga⟩
    exact miss ⟨g ∘ iso,gi.comp iso.injective,fun x y h => reverse _ _ (ga _ _ (arcs x y h))⟩
  obtain ⟨j,span,fit,bill⟩ := assignmentCost a inj ht saving
  let d := budget t separate-s
  obtain ⟨F,exp,_,play⟩ := restartAt R ori' (loss:=s) hc ht a u fit span w onto big
    (s:=0) (d:=d) (by unfold d;omega) no
  have clear (x) (hx : x∈F) : x∉S := by
    obtain ⟨z,hz,large⟩ := exp {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _)
      (by rw [card_singleton];omega)
    rw [mem_singleton.mp hz] at large
    let h := min c ((c+d+1)/2)
    change b+l+h-1 < (out R univ x \ {x}).card at large
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt large)
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2.2.1
  have px := reversePaint R reverse (fun x a => ori' x x a a) X exc
  have fees : Unspent R F (F ∩ X) ∅ e 0 := by
    obtain ⟨g,lw,good⟩ := px
    exact ⟨inter_subset_left,disjoint_empty_right _,⟨g,fun _ h => lw _ (mem_inter.mp h).2,
      fun _ h _ h' => good _ (mem_inter.mp h).2 _ (mem_inter.mp h').2⟩,nilPaint R⟩
  obtain ⟨G,W,p,v,H,m,gf,eqW,_,path,pw,early|later⟩ := play _ _ _ _ fees (by omega) (by omega)
  · obtain ⟨_,_,z,atV,vg,late,_,tr⟩ := early
    let i := Sum.elim a u z
    change 2*b-1-(e+0+s) < i.val at late
    have long : 2*b<c+e+s := by have := i.isLt;omega
    have vw : v∈W := pw (mem_image.mpr ⟨_,mem_univ _,atV.symm⟩)
    have outX : v∉X := by
      have both : v∈G ∩ W := mem_inter.mpr ⟨vg,vw⟩
      rw [eqW] at both
      exact fun h => (mem_sdiff.mp both).2 (mem_inter.mpr ⟨gf vg,h⟩)
    have pairs := extract R p path tr (B:=fun x => R x v) (fun _ h => h.1)
    apply (sources.resolve_left (by omega)) v (fun z =>
      (mem_union.mp z).elim (clear _ (gf vg)) outX)
    exact turn R reverse pairs (fun x a => ⟨a.2.1,(ne _ _ a).symm,reverse _ _ a⟩)
  obtain ⟨g,z,K,pg,_,lock,tr,_⟩ := later
  let y := g (.inl z)
  have bound : (univ.image p).card ≤ c := card_image_le.trans (by simp)
  have hits := lt_of_lt_of_le lock.2.2.2.1 ((card_le_card inter_subset_right).trans bound)
  change min c ((c+d+1)/2) < c at hits
  apply (sinks.resolve_left (by unfold d at hits;omega)) y (clear _ (gf (pg.2.2 z)))
  exact turn R reverse (extract R p path tr (B:=R y) (fun _ h => h))
    (fun _ a => ⟨a.2.2,ne _ _ a,reverse _ _ a⟩)
#print axioms cheapSources

/-- A nonempty pool is charged using B308. An empty pool costs
    nothing, so the mark alone is charged one. -/
def debit (x : Frame V c) := if x.pool = ∅ then 1 else charge x.load

def Whole (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (B : ℕ) (E : Finset V) (s : ℕ) : List (Frame V c) → Prop
  | [] => True
  | x::xs => s≤B ∧ Paint A E s ∧
      Residual A E a u w (min c ((c+(B-s)+1)/2)) (B-s) (2*b-1-s) x ∧
      Whole a u w B (insert x.mark (x.pool ∪ E)) (s + debit x) xs

include ori in
theorem repeatCut (hc : 1<c) (ht : 0<t)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (inj : separate=true → Function.Injective a)
    (w : Fin b → Fin t) (onto : Function.Surjective w) (cap : Load w r) (rp : 0<r)
    (chi : ((2*(c+t+l+b)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (miss : ¬ Placed A a u w) (n : ℕ) (E : Finset V) (paid : Paint A E s)
    (room : s+2*r*n ≤ budget t separate) :
    ∃ L : List (Frame V c), L.length=n+1 ∧ L.Pairwise Fresh ∧
      Whole A a u w (budget t separate) E s L ∧
      ∀ x∈L, Disjoint (univ.image x.p ∪ x.pool) E := by
  induction n generalizing s E with
  | zero =>
    obtain ⟨x,ev,_,_⟩ := remove A ori E paid hc ht a u inj w onto cap rp chi (by omega) miss
    have off := ev.choose_spec.choose_spec.2.2.2.1
    exact ⟨[x],rfl,by simp,⟨by omega,paid,ev,trivial⟩,by simpa only [List.forall_mem_singleton]⟩
  | succ n ih =>
    rw [Nat.mul_succ] at room
    obtain ⟨x,ev,cost,more⟩ := remove A ori E paid hc ht a u inj w onto cap rp chi (by omega) miss
    have off := ev.choose_spec.choose_spec.2.2.2.1
    have limit : debit x ≤ 2*r := by unfold debit;split <;> omega
    have paid' : Paint A (insert x.mark (x.pool ∪ E)) (s+debit x) := by
      unfold debit
      split
      · rename_i h
        rw [h,empty_union]
        exact paintMark A ori E x.mark paid
      exact more
    obtain ⟨L,len,sep,seq,hidden⟩ := ih _ paid' (by omega)
    refine ⟨x::L,by simp [len],List.pairwise_cons.mpr ⟨?_,sep⟩,⟨by omega,paid,ev,seq⟩,?_⟩
    · intro y hy
      exact Disjoint.mono_right (insert_subset (mem_insert_self _ _)
        (subset_union_left.trans (subset_insert _ _))) (hidden y hy)
    intro y hy
    rcases List.mem_cons.mp hy with rfl|mem
    · exact off
    exact Disjoint.mono_right (subset_union_right.trans (subset_insert _ _)) (hidden y mem)
#print axioms repeatCut

/-- Both conclusions have the same original counterexample and the
    same working orientation. The fixed-reserve conclusion forbids
    re-use on the spine. Whole excludes every paid vertex altogether. -/
theorem forced (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b separate T)
    (miss : ¬ContainsSubdigraph D T) :
    ∃ (E : Digraph V) (_ : ∀ x y, E.Adj x y → ¬E.Adj y x)
      (_ : ∀ x y, E.Adj x y → D.Adj y x)
      (_ : fromRel E.Adj = fromRel (rev D).Adj)
      (iso : Fin k ≃ Tree c t l b) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t),
      (separate=true → Function.Injective a) ∧ Function.Surjective w ∧
      (∀ x y, T.Adj x y → Edge a u w (iso y) (iso x)) ∧
      (∀ s≤budget t separate, let d := budget t separate-s
        let h := min c ((c+d+1)/2)
        ∃ F, Restart E.Adj F a u w h d s ∧
          ∀ n r, n≤s → 0<r → Load w r → 2*r*n+1 ≤ 2*b →
            ∃ L : List (Frame V c), L.length=n+1 ∧ Record E.Adj F a u w h d (2*b-1-2*r*n) L) ∧
      (∀ n r, 0<r → Load w r → 2*r*n ≤ budget t separate →
        ∃ L : List (Frame V c), L.length=n+1 ∧ L.Pairwise Fresh ∧
          Whole E.Adj a u w (budget t separate) ∅ 0 L) := by
  classical
  have hc : 1<c := by
    by_contra! h
    exact miss (shortSpine D ht chi T (.inl shape) (by omega))
  obtain ⟨_,_,sz,_⟩ := sizes T shape ht
  obtain ⟨iso,a,u,w,inj,onto,arcs⟩ := shape
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  rw [←mirror D,←eq,show k=c+t+l+b by omega] at chi
  have no : ¬Placed E.Adj a u w := by
    rintro ⟨f,fi,fe⟩
    exact miss ⟨f ∘ iso,fi.comp iso.injective,fun x y ar => sub _ _ (fe _ _ (arcs x y ar))⟩
  refine ⟨E,asym,sub,eq,iso,a,u,w,inj,onto,arcs,?_,?_⟩
  · intro s saving
    exact series E.Adj asym (by omega) ht a u inj w onto chi no saving
  intro n r rp cap room
  obtain ⟨L,len,fresh,seq,_⟩ := repeatCut E.Adj asym hc ht a u inj w onto cap rp chi no
    n ∅ (nilPaint _) (by omega)
  exact ⟨L,len,fresh,seq⟩
#print axioms forced

omit [Fintype V] [DecidableRel A] in
theorem different (x y : Frame V c) (marked : x.mark∈univ.image x.p) (fresh : Fresh x y) :
    univ.image x.p ≠ univ.image y.p ∧ Disjoint x.pool y.pool ∧ x.mark ∉ univ.image y.p := by
  have gone : x.mark ∉ univ.image y.p := fun h =>
    Finset.disjoint_left.mp fresh (mem_union_left _ h) (mem_insert_self _ _)
  exact ⟨fun eq => gone (eq ▸ marked),Disjoint.symm
    ((Disjoint.mono_left subset_union_right fresh).mono_right (subset_insert _ _)),gone⟩
#print axioms different

theorem unitSeries (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l t true T)
    (miss : ¬ContainsSubdigraph D T) :
    ∃ (E : Digraph V) (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c)
      (w : Fin t → Fin t) (L : List (Frame V c)),
      (∀ x y, E.Adj x y → D.Adj y x) ∧ Function.Injective a ∧ Function.Surjective w ∧
      L.length=t ∧ Record E.Adj F a u w (min c ((c+(budget t true-(t-1))+1)/2))
        (budget t true-(t-1)) 1 L := by
  classical
  obtain ⟨E,_,sub,_,_,a,u,w,inj,onto,_,play,_⟩ := forced D ht chi T shape miss
  obtain ⟨F,_,use⟩ := play (t-1) (by simp [budget];omega)
  have load : Load w 1 := by simpa using loadLimit w onto
  obtain ⟨L,len,rec⟩ := use (t-1) 1 (le_refl _) (by omega) load (by omega)
  rw [show 2*t-1-2*1*(t-1)=1 by omega] at rec
  exact ⟨E,F,a,u,w,L,sub,inj rfl,onto,by omega,rec⟩
#print axioms unitSeries
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild
