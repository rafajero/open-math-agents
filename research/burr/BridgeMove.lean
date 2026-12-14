import CrookReduction

/- DualSlide -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

-- With too few free neighbours at w, a long enough contiguous
-- section admits a new fork. Its displacement is paid by early hits.
set_option maxHeartbeats 2200000 in
theorem slide (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (L : ℕ) (okL : (r.val+1)/2 ≤ L) (span : r.val+L<c)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (p : Fin c → V) (w : V) (pi : Function.Injective (f ∘ p))
    (sep : ∀ i, p i ≠ w) (path : ∀ i k, i.val+1=k.val → A (p k) (p i))
    (cap : ∀ i, 0 < f (p i) ∧ f (p i) ≤ c+(r.val+j)-1)
    (mono : ∀ i k : Fin c, i.val < k.val → f (p i)<f (p k))
    (edge : A (p r) w) (pay : r.val+j ≤ 2*t+2)
    (deg : c+(l+t) ≤ (inc A univ w).card+(r.val+1)/2)
    (absent : ¬ ContainsSubdigraph D (Relay.target r l t)) :
    ∃ i : Fin c, r.val < i.val ∧ i.val ≤ r.val+L ∧ A (p i) w ∧
      L+1 ≤ (hits A w p (i.val-r.val)).card+(r.val+1)/2 := by
  let y : Fin c := ⟨r.val-1,by omega⟩
  let z : Fin c := ⟨r.val-2,by omega⟩
  have a : y.val+1=r.val := by dsimp [y];omega
  have b : z.val+1=y.val := by dsimp [z,y];omega
  have mem (v) : p v ∈ univ.image p := mem_image_of_mem _ (mem_univ _)
  have lim := (Jump.inside A ori f ok.safe p pi cap (p r) (p y) (p z) w
    (mem r) (mem y) (mem z) (path _ _ a) (mono z y (by omega)) (mono y r (by omega))
    (a:=0) (d:=l+t) (by omega)).2 edge
  have bound := card_le_card (sdiff_subset_sdiff (Subset.rfl (s:=inc A univ (p r)))
    (subset_insert w (univ.image p)))
  have lack : ¬ l+t ≤ (inc A univ w \ univ.image p).card :=
    fun h => absent (readyDual D A ori sub r p w (Function.Injective.of_comp pi) sep path edge (by omega) h)
  obtain ⟨i,lo,high,hit,count⟩ := lastHit A r p w edge _ span
  have eq : (univ.filter fun z : Fin c => z.val+r.val < i.val) =
      (univ.filter fun z : Fin c => z.val < i.val-r.val) := by
    ext z
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  rw [eq] at count
  change (inc A univ w).card + L ≤ c +
    (inc A univ w \ univ.image p).card + (hits A w p (i.val-r.val)).card at count
  have lt : r.val < i.val := by
    by_contra bad
    rw [show i.val-r.val=0 by omega] at count
    simp [hits] at count
    omega
  exact ⟨i,lt,high,hit,by omega⟩
#print axioms slide

end BurrP1.Twin.Spine.Bridge

/- DualMove -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

theorem oneStep (A : V → V → Prop) [DecidableRel A] (w : V)
    (g : Fin n → V) (u v : ℕ) :
    (hits A w g v).card ≤ (hits A w g u).card + (v-u) := by
  let S := univ.filter fun i : Fin n => u ≤ i.val ∧ i.val < v
  have sub : hits A w g v ⊆ hits A w g u ∪ S.image g := by
    intro x hx
    obtain ⟨m,b⟩ := mem_inter.mp hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp b
    by_cases l : i.val < u
    · exact mem_union_left _ (mem_inter.mpr ⟨m,mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,l⟩,rfl⟩⟩)
    exact mem_union_right _ (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,le_of_not_gt l,(mem_filter.mp h).2⟩,rfl⟩)
  have sz := card_le_card (show S.image Fin.val ⊆ Ico u v from by
    intro k hk
    obtain ⟨i,h,rfl⟩ := mem_image.mp hk
    exact mem_Ico.mpr (mem_filter.mp h).2)
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at sz
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans sz) _))
#print axioms oneStep

set_option maxHeartbeats 5000000 in
theorem push (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 3 ≤ r.val) (span : r.val+(3*((r.val+1)/2)-3)<c)
    (large : r.val ≤ 2*t+2) (room : c+2*t ≤ n)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (g : Fin n → V) (w : V) (gi : Function.Injective (f ∘ g))
    (sep : ∀ i, g i ≠ w) (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (cap : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+r.val)
    (mono : ∀ i k : Fin n, i.val < k.val → f (g i)<f (g k))
    (base : Fin n) (start : base.val=r.val) (edge : A (g base) w)
    (deg : c+(l+t) ≤ (inc A univ w).card+(r.val+1)/2)
    (absent : ¬ ContainsSubdigraph D (Relay.target r l t)) :
    ∃ (K : Fin n) (j : ℕ), K.val=r.val+j ∧ A (g K) w ∧ j ≤ 2*t ∧
      t ≤ (hits A w g j).card ∧ ∀ v ≤ j, v ≤ 2*(hits A w g v).card+r.val := by
  let H := fun v => (hits A w g v).card
  let valid := fun k : Fin n =>
    r.val ≤ k.val ∧ A (g k) w ∧ k.val-r.val ≤ 2*t ∧
      (k.val-r.val ≤ 2*H (k.val-r.val) ∧ (r.val+(k.val-r.val) ≤ 2*t+2 ∨ t ≤ H (k.val-r.val))) ∧
      ∀ v ≤ k.val-r.val, v ≤ 2*H v+r.val
  let S := univ.filter valid
  have b : base ∈ S := mem_filter.mpr ⟨mem_univ _,start.ge,edge,by omega,⟨by omega,.inl (by omega)⟩,by intros;omega⟩
  obtain ⟨K,hK,mx⟩ := S.exists_max_image Fin.val ⟨base,b⟩
  obtain ⟨lo,br,paid,ratio,prior⟩ := (mem_filter.mp hK).2
  let j := K.val-r.val
  change j ≤ 2*H j ∧ (r.val+j ≤ 2*t+2 ∨ t ≤ H j) at ratio
  change j ≤ 2*t at paid
  have eqK : K.val=r.val+j := by unfold j;omega
  refine ⟨K,j,eqK,br,paid,?_,prior⟩
  change t ≤ H j
  by_contra poor
  let h := fun i : Fin c => (⟨j+i.val,by omega⟩ : Fin n)
  have idx (i) : (h i).val=j+i.val := rfl
  have hr : h r=K := Fin.ext (by rw [idx];omega)
  have hi : Function.Injective h := by
    intro i k a
    have := congrArg Fin.val a
    rw [idx,idx] at this;exact Fin.ext (by omega)
  let p := g ∘ h
  have fit (i) : 0 < f (p i) ∧ f (p i) ≤ c+(r.val+j)-1 :=
    ⟨(cap _).1,(cap (h i)).2.trans (by rw [idx];omega)⟩
  let b := (r.val+1)/2
  let L := if t-H j ≤ 2*b-2 then t-H j+b-1 else 2*b-2
  have lim : (r.val+1)/2 ≤ L ∧ L ≤ 3*b-3 := by unfold L b;split <;> omega
  obtain ⟨i,lt,le,tip,units⟩ := slide D A ori sub r (by omega) L lim.1 (by unfold b at lim;omega) budget f ok p w (gi.comp hi)
    (fun _ => sep _) (fun _ _ e => path _ _ (by rw [idx,idx];omega)) fit
    (fun _ _ e => mono _ _ (by rw [idx,idx];omega))
    (by simp only [p,Function.comp_apply,hr];exact br) (by omega) deg absent
  let e := i.val-r.val
  have extra : H j+(hits A w p e).card ≤ H (j+e) := grow A w g (Function.Injective.of_comp gi) h idx e
  have up : (h i).val-r.val=j+e := by rw [idx];unfold e;omega
  change L+1 ≤ (hits A w p e).card+(r.val+1)/2 at units
  have maxL : j+L ≤ 2*t := by unfold L b;split <;> omega
  have ne : (h i).val ≤ K.val := by
    apply mx
    refine mem_filter.mpr ⟨mem_univ _,by rw [idx];omega,tip,?_,?_,?_⟩
    · rw [idx];omega
    · rw [up]
      have : e ≤ L := by unfold e;omega
      change L+1 ≤ (hits A w p e).card+b at units
      have beq : b=(r.val+1)/2 := rfl
      unfold L at units this
      split_ifs at units this <;> constructor <;> omega
    intro v hv
    by_cases small : v ≤ j
    · exact prior v small
    have hh : H j ≤ H v := card_le_card (hits_mono A w g (by omega))
    rw [idx] at hv
    have cap' : v ≤ j+e := by unfold e;omega
    have pay' : H (j+e) ≤ H v+(j+e-v) := oneStep A w g _ _
    have el : e ≤ L := by unfold e;omega
    omega
  rw [idx] at ne;omega
#print axioms push

end BurrP1.Twin.Spine.Bridge

/- DualCut -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

-- Choose the t tip leaves after the reserve threshold q is known.
-- Old hits of rank at most q cost nothing against the fork's reserve.
theorem pick (A : V → V → Prop) [DecidableRel A] (g : Fin n → V) (w : V)
    (f : V → ℕ) (cap : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+R)
    (_pos : 2 ≤ R) (paid : j ≤ 2*t) (mass : t ≤ (hits A w g j).card)
    (early : ∀ v ≤ j, v ≤ 2*(hits A w g v).card+R)
    (q : ℕ) (lim : q < R+j+R) :
    ∃ U ⊆ hits A w g j, U.card=t ∧ 2*(U ∩ pool f q).card+q ≤ 2*t+2*R := by
  let v := min j (q-R)
  let W := hits A w g v
  have le : v ≤ j := min_le_left _ _
  have sub : W ⊆ hits A w g j := hits_mono A w g le
  have low (x) (h : x ∈ W) : x ∉ pool f q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp h).2
    have lt : i.val < v := (mem_filter.mp hi).2
    have := cap i
    intro mem
    have := (mem_filter.mp mem).2
    unfold v at lt;omega
  by_cases enough : t ≤ W.card
  · obtain ⟨U,ss,eq⟩ := exists_subset_card_eq enough
    have dis : Disjoint U (pool f q) := Finset.disjoint_left.mpr fun x hx => low x (ss hx)
    exact ⟨U,ss.trans sub,eq,by rw [disjoint_iff_inter_eq_empty.mp dis,card_empty];omega⟩
  obtain ⟨U,su,hu,eq⟩ := exists_subsuperset_card_eq sub (le_of_not_ge enough) mass
  have vq : v=q-R := by
    by_cases ge : j ≤ q-R
    · exfalso;exact enough (by simpa only [W,v,min_eq_left ge] using mass)
    exact min_eq_right (le_of_not_ge ge)
  have small : U ∩ pool f q ⊆ U \ W := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨a,fun h => low x h b⟩
  have := card_le_card small
  have := card_sdiff_of_subset su
  have prior : v ≤ 2*W.card+R := early v le
  exact ⟨U,hu,eq,by omega⟩
#print axioms pick

end BurrP1.Twin.Spine.Bridge

namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

-- Remove the reserved vertices only as tails of arcs. The trace is
-- disjoint from them, and the remaining pivot leaves avoid them.


set_option maxHeartbeats 1800000 in
theorem reserveAfter (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (K : Fin n) (g : Fin n → V) (f : V → ℕ)
    (budget : K.val+1+a+(l+t)=m+2)
    (pos : 2 ≤ K.val)
    (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (q : ℕ) (cnt : 2*m+1 ≤ 2*(inc A (pool f q) (g K)).card+q)
    (U : Finset V) (small : 2*(U ∩ pool f q).card+q ≤ 2*t+2*K.val) :
    a+l ≤ (inc (clearOf A U) univ (g K) \ Arm.prefixSet K g).card+(K.val-1) := by
  let S := univ.filter fun i : Fin n => i.val < K.val-1
  let M := inc (clearOf A U) univ (g K) \ Arm.prefixSet K g
  let W := U ∩ pool f q
  have sub : inc A (pool f q) (g K) ⊆ M ∪ (W ∪ S.image g) := by
    intro x hx
    obtain ⟨inP,arc⟩ := mem_filter.mp hx
    by_cases mem : x ∈ U
    · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨mem,inP⟩))
    by_cases pre : x ∈ Arm.prefixSet K g
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp pre
      have ne : i ≠ K := fun e => by subst i;exact ori _ _ arc arc
      have l0 := lt_of_le_of_ne (mem_filter.mp hi).2 (fun e => ne (Fin.ext e))
      have lt : i.val < K.val-1 := by
        by_contra bad
        exact ori _ _ arc (path _ _ (by omega))
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arc,mem⟩,pre⟩)
  have hs : S.image Fin.val ⊆ range (K.val-1) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (mem_filter.mp hi).2
  have bs := card_le_card hs
  rw [card_image_of_injective _ Fin.val_injective,card_range] at bs
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le W (S.image g)
  have := (show (S.image g).card ≤ K.val-1 from card_image_le.trans bs)
  change 2*W.card+q ≤ 2*t+2*K.val at small
  change a+l ≤ M.card+(K.val-1)
  omega
#print axioms reserveAfter

end BurrP1.Twin.Spine.Bridge

/- DualMany -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

set_option maxHeartbeats 2900000 in
theorem plenty (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 3 ≤ r.val) (len : c=r.val+1+a)
    (span : 3*((r.val+1)/2)-3 ≤ a) (fit : l+(r.val-1) ≤ a) (pl : 1≤l)
    (large : r.val ≤ 2*t+2) (long : n=r.val+1+2*a+2*(l+t))
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, n+r.val-1 ≤ f v) : ContainsSubdigraph D (Relay.target r l t) := by
  by_contra miss
  obtain ⟨g,w,R,rr,rank,sep,path,br,wp,wh⟩ := Crook.highSplit D A ori sub r (by omega) len pl
    (by omega) (by unfold Jump.Room;omega) long budget f ok reach miss
  have gi : Function.Injective (f ∘ g) := by
    intro i k h
    change f (g i)=f (g k) at h
    rw [rank,rank] at h
    exact Fin.ext (by omega)
  have mono (i k : Fin n) (lt : i.val<k.val) : f (g i)<f (g k) := by rw [rank,rank];omega
  have cap (i : Fin n) : 0 < f (g i) ∧ f (g i) ≤ i.val+r.val := by rw [rank];omega
  have inj : Function.Injective g := Function.Injective.of_comp gi
  have deg : c+(l+t) ≤ (inc A univ w).card+(r.val+1)/2 := by
    obtain ⟨q,_,lo,hq⟩ := ok.safe w wp
    have := card_le_card (show inc A (pool f q) w ⊆ inc A univ w from
      filter_subset_filter _ (subset_univ _))
    omega
  obtain ⟨K,j,idx,e,paid,mass,prior⟩ := push D A ori sub r pos (by omega) large
    (by omega) budget f ok g w gi sep path cap mono R rr br deg miss
  obtain ⟨q,_,lt,cnt⟩ := ok.safe _ (cap K).1
  obtain ⟨U,us,sz,cheap⟩ := pick A g w f cap (by omega) (by omega) mass prior q (by have := cap K;omega)
  let h := fun i : Fin (n-j) => (⟨j+i.val,by omega⟩ : Fin n)
  let P : Fin (n-j) := ⟨r.val,by omega⟩
  have hp : h P=K := Fin.ext (by dsimp [h,P];omega)
  have pp : P.val=r.val := rfl
  let u := g ∘ h
  have up : u P=g K := by simp [u,hp]
  have hi : Function.Injective h := by
    intro i k a
    have := congrArg Fin.val a
    dsimp [h] at this;exact Fin.ext (by omega)
  have dis (i) : u i ∉ U := by
    intro v
    obtain ⟨z,hz,eq⟩ := mem_image.mp (mem_inter.mp (us v)).2
    have a : z=h i := inj eq
    have b := (mem_filter.mp hz).2
    rw [a] at b;dsimp [h] at b;omega
  have pe (i k) (b : i.val+1=k.val) : clearOf A U (u k) (u i) :=
    ⟨path _ _ (by dsimp [h];omega),dis _⟩
  have raw := reserveAfter A ori P u f (a:=a) (l:=l) (t:=t) (m:=m) (by omega) (by omega)
    (fun _ _ b => path _ _ (by dsimp [h];omega)) q (by rw [up];exact cnt) U cheap
  obtain ⟨b,bi,bp,_,_,arcs,slots⟩ := sectionOf (clearOf A U) r P len (by omega)
    (j:=0) (by omega) fit (by omega) u (inj.comp hi) pe (by rw [pp] at raw;exact raw)
  apply miss
  have pivot : (u ∘ b) r=u P := by simp only [Function.comp_apply,bp]
  refine finish D A ori sub r (u ∘ b) w ((inj.comp hi).comp bi) (fun _ => sep _)
    (fun i k a => (arcs i k a).1) (by rw [pivot,up];exact e) U ?_ sz.ge ?_
  · intro x hx
    refine mem_sdiff.mpr ⟨(mem_inter.mp (us hx)).1,?_⟩
    intro v
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    exact dis (b i) hx
  rw [pivot]
  apply slots.trans
  apply card_le_card
  intro x hx
  obtain ⟨hx,free⟩ := mem_sdiff.mp hx
  obtain ⟨arc,no⟩ := (mem_filter.mp hx).2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arc⟩,fun z =>
    (mem_union.mp z).elim no (fun y => free (mem_union_right _ y))⟩
#print axioms plenty

end BurrP1.Twin.Spine.Bridge
