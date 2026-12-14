import CrookReduction

/- DualGap -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {a l t N b B : ℕ}

def Fails (X Y : Finset V) (l t : ℕ) : Prop :=
  ∀ U ⊆ Y, t ≤ U.card → (X \ U).card < l

theorem full {X Y : Finset V} (h : Fails X Y l t) (big : l+t ≤ X.card) :
    Y.card < t := by
  by_contra! bad
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq bad
  have := h U sub sz.ge
  have := card_sdiff_add_card_inter X U
  have := card_le_card (inter_subset_right (s₁:=X) (s₂:=U))
  omega
#print axioms full

theorem excess {X Y Z : Finset V} (h : Fails X Y l t) (en : t ≤ Y.card)
    (sm : l ≤ X.card) (sub : Z ⊆ Y) (away : Disjoint X Z) :
    X.card + Z.card < l+t := by
  have low : Z.card < t := by
    by_contra! u
    have := h Z sub u
    rw [sdiff_eq_self_of_disjoint away] at this
    omega
  obtain ⟨U,zu,uy,sz⟩ := exists_subsuperset_card_eq sub low.le en
  have inc : X ∩ U ⊆ U \ Z := by
    intro x hx
    obtain ⟨s,j⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨j,disjoint_left.mp away s⟩
  have := h U uy sz.ge
  have := card_sdiff_add_card_inter X U
  have := card_le_card inc
  have := card_sdiff_of_subset zu
  omega
#print axioms excess

noncomputable def W (q : ℕ → V) (a b : ℕ) := (Ico b (b+a)).image q

theorem common (q : ℕ → V) (Y : Finset V)
    (qi : ∀ i j, i<N+a → j<N+a → q i=q j → i=j)
    (le : b≤B) (lim : B≤N) :
    Y.card ≤ (Y \ W q a B).card + ((Y \ W q a b) ∩ W q a B).card + (b+a-B) := by
  have sub : Y ∩ W q a B ⊆ ((Y \ W q a b) ∩ W q a B) ∪ (Ico B (b+a)).image q := by
    intro v hv
    obtain ⟨m,h⟩ := mem_inter.mp hv
    by_cases u : v ∈ W q a b
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp u
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      have := mem_Ico.mp hi
      have := mem_Ico.mp hj
      have := qi j i (by omega) (by omega) eq
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_Ico.mpr (by omega),rfl⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨m,u⟩,h⟩)
  have e := (card_le_card sub).trans (card_union_le _ _)
  have lo := card_image_le (s:=Ico B (b+a)) (f:=q)
  rw [Nat.card_Ico] at lo
  have := card_sdiff_add_card_inter Y (W q a B)
  omega
#print axioms common

-- An upper interval beginning at b cannot consume any of the first b senders.
theorem earlier (q : ℕ → V) (X : Finset V)
    (qi : ∀ i j, i<N+a → j<N+a → q i=q j → i=j)
    (ha : 0<a) (le : b≤N)
    {S : Finset ℕ} (hx : ∀ i ∈ S, q i ∈ X) :
    (S ∩ range b).card ≤ (X \ W q a b).card := by
  apply card_le_card_of_injOn q
  · intro i hi
    obtain ⟨u,v⟩ := mem_inter.mp hi
    have := mem_range.mp v
    refine mem_sdiff.mpr ⟨hx _ u,?_⟩
    intro h
    obtain ⟨j,jm,eq⟩ := mem_image.mp h
    have := mem_Ico.mp jm
    have := qi j i (by omega) (by omega) eq
    omega
  intro i hi j hj eq
  have := mem_range.mp (mem_inter.mp hi).2
  have := mem_range.mp (mem_inter.mp hj).2
  exact qi i j (by omega) (by omega) eq
#print axioms earlier
end BurrP1.Twin.Spine.Bridge

/- DualWindows -/
namespace BurrP1.Twin.Spine.Bridge
open Finset
open scoped Classical
variable {V : Type} {a l t N : ℕ}

set_option maxHeartbeats 2800000 in
theorem windows (q : ℕ → V) (X Y : Finset V)
    (qi : ∀ i j, i<N+a → j<N+a → q i=q j → i=j)
    (ha : 0<a) (lim : a≤N+1) (pl : 1≤l) (pt : 1≤t)
    (zero : q 0 ∈ X) (sy : t ≤ (Y \ W q a 0).card)
    (big : 2*(l+t) ≤ X.card) (many : (2*a-(N+2))+(l+2*t-1) ≤ Y.card ∨
      (l+2*t-1 ≤ Y.card ∧ a+2*l+3*t ≤ X.card+Y.card+1))
    (sum : a+l+2*t ≤ X.card + Y.card)
    (sum' : a+2*l+2*t ≤ X.card + Y.card+1)
    (no : ∀ b ≤ N, q b ∈ X → Fails (X \ W q a b) (Y \ W q a b) l t) : False := by
  let S := (range (N+1)).filter fun i => q i ∈ X
  have start : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),zero⟩
  have good (i) (h : i∈S) : i≤N ∧ q i∈X :=
    ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1),(mem_filter.mp h).2⟩
  obtain ⟨B,hB,last⟩ := S.exists_max_image id ⟨0,start⟩
  have eb := (good B hB).1
  have n0 := no 0 (Nat.zero_le N) zero
  have cap : (X \ W q a 0).card < l+t := by
    by_contra! ge
    exact sy.not_gt (full n0 ge)
  have inside : X.card ≤ (X \ W q a 0).card + S.card := by
    have sub : X ∩ W q a 0 ⊆ S.image q := by
      intro x hx
      obtain ⟨m,h⟩ := mem_inter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := mem_Ico.mp hi
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega),m⟩,rfl⟩
    have := (card_le_card sub).trans card_image_le
    have := card_sdiff_add_card_inter X (W q a 0)
    omega
  have preB : S.erase B ⊆ S ∩ range B := by
    intro i h
    obtain ⟨ne,p⟩ := mem_erase.mp h
    exact mem_inter.mpr ⟨p,mem_range.mpr (lt_of_le_of_ne (last _ p) ne)⟩
  have few : (Y \ W q a B).card < t := by
    have h := (card_le_card preB).trans (earlier q X qi ha eb (S:=S) fun i u => (good i u).2)
    have := card_erase_add_one hB
    exact full (no B eb (good B hB).2) (by omega)
  have squeeze (b : ℕ) (hb : b ∈ S)
      (sx : l ≤ (X \ (W q a b ∪ W q a B)).card) :
      Y.card ≤ 2*t-2+(b+a-B) := by
    have lB : b≤B := last _ hb
    have piece : ((Y \ W q a b) ∩ W q a B).card < t := by
      by_contra! ge
      have e := no b (good b hb).1 (good b hb).2 _ inter_subset_left ge
      apply e.not_ge
      apply sx.trans
      apply card_le_card
      intro x hx
      obtain ⟨h,j⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,fun u => j (mem_union_left _ u)⟩,
        fun u => j (mem_union_right _ (mem_inter.mp u).2)⟩
    have := common q Y qi lB eb
    omega
  have reach (k : ℕ) (hk : k≤l) :
      ∃ b ∈ S, S.card+b ≤ k+B+1 ∧
        k ≤ (X \ (W q a b ∪ W q a B)).card ∧
        (B<a → k ≤ ((X \ (W q a b ∪ W q a B)) ∩ W q a 0).card) := by
    obtain ⟨b,hb,num⟩ := Crook.ordered S (l:=k) (by omega)
    obtain ⟨U,hU,_,sz⟩ := Crook.spread S b hb num
    have uB : U≤B := last _ hU
    have bB : b≤B := last _ hb
    let T := S ∩ range b
    have sub : T.image q ⊆ X \ (W q a b ∪ W q a B) := by
      intro x hx
      obtain ⟨i,h,rfl⟩ := mem_image.mp hx
      have := mem_range.mp (mem_inter.mp h).2
      refine mem_sdiff.mpr ⟨(good _ (mem_inter.mp h).1).2,?_⟩
      intro z
      rcases mem_union.mp z with m|m <;>
        obtain ⟨j,e,eq⟩ := mem_image.mp m <;> have := mem_Ico.mp e <;>
        have := qi j i (by omega) (by omega) eq <;> omega
    have ct : (T.image q).card=k := by
      rw [card_image_of_injOn]
      · exact num
      intro i hi j hj eq
      have := mem_range.mp (mem_inter.mp hi).2
      have := mem_range.mp (mem_inter.mp hj).2
      exact qi i j (by omega) (by omega) eq
    refine ⟨b,hb,by omega,ct ▸ card_le_card sub,?_⟩
    intro small
    rw [← ct]
    apply card_le_card
    intro x hx
    refine mem_inter.mpr ⟨sub hx,?_⟩
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (mem_inter.mp h).2
    exact mem_image.mpr ⟨i,mem_Ico.mpr (by omega),rfl⟩
  have sn := card_le_card (show S ⊆ range (B+1) from fun i h =>
    mem_range.mpr (Nat.lt_succ_of_le (last i h)))
  rw [card_range] at sn
  by_cases enough : l ≤ (X \ W q a 0).card
  · have ex := excess n0 sy enough (inter_subset_left (s₂:=W q a B) (s₁:=Y \ W q a 0))
    have outside : (Y \ W q a 0).card < l+t := by
      have z := excess n0 sy enough (sdiff_subset (s:=Y \ W q a 0) (t:=X \ W q a 0))
        (disjoint_left.mpr fun _ j k => (mem_sdiff.mp k).2 j)
      have := card_le_card (show (Y \ W q a 0) ∩ (X \ W q a 0) ⊆ X \ W q a 0 from inter_subset_right)
      have := card_sdiff_add_card_inter (Y \ W q a 0) (X \ W q a 0)
      omega
    have sz := common q Y qi (b:=0) (Nat.zero_le _) eb
    have := card_le_card (show (Y \ W q a 0) ∩ W q a B ⊆ Y \ W q a 0 from inter_subset_left)
    have near : B<a ∧ B+a≤N+1 := by omega
    have sub : X \ W q a 0 ⊆ X \ (W q a 0 ∪ W q a B) := by
      intro x hx
      obtain ⟨p,u⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨p,fun h => ?_⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ((mem_union.mp h).resolve_left u)
      have := mem_Ico.mp hi
      have v := last i (mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩)
      exact u (mem_image.mpr ⟨i,mem_Ico.mpr (by change i ≤ B at v; omega),rfl⟩)
    have d := ex (disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp (sub hx)).2
      (mem_union_right _ (mem_inter.mp hy).2)))
    have sn := card_le_card (show S ⊆ range (B+1) from fun i h =>
      mem_range.mpr (Nat.lt_succ_of_le (last i h)))
    rw [card_range] at sn
    omega
  by_cases near : B<a ∧ B+a≤N+1
  · let F := X \ W q a 0
    obtain ⟨b,hb,sz,_,hh0⟩ := reach (l-F.card) (by omega)
    have hh := hh0 near.1
    have bB : b≤B := last _ hb
    let M := X \ (W q a b ∪ W q a B)
    have sub : F ⊆ M := by
      intro x hx
      obtain ⟨p,u⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨p,fun h => ?_⟩
      rcases mem_union.mp h with h|h <;>
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h <;> have := mem_Ico.mp hi <;>
        have v := last i (mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩) <;>
        exact u (mem_image.mpr ⟨i,mem_Ico.mpr (by change i ≤ B at v;omega),rfl⟩)
    have fsz := card_le_card (show F ⊆ M \ W q a 0 from
      fun x h => mem_sdiff.mpr ⟨sub h,(mem_sdiff.mp h).2⟩)
    have := card_sdiff_add_card_inter M (W q a 0)
    change l-F.card ≤ (M ∩ W q a 0).card at hh
    have mm : l ≤ M.card := by omega
    have := squeeze b hb mm
    unfold F at *
    omega
  obtain ⟨b,hb,sz,hh,_⟩ := reach l le_rfl
  have := squeeze b hb hh
  omega
#print axioms windows
end BurrP1.Twin.Spine.Bridge

/- DualInterval -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c l t n : ℕ}

-- Use exactly the upper interval [b,b+a), reserving U for the tip.
set_option maxHeartbeats 1700000 in
theorem interval (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (len : c=r.val+1+a) (_arm : 0<a)
    (g : Fin n → V) (gi : Function.Injective g)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i))
    (w : V) (sep : ∀ i, g i ≠ w) (R : Fin n) (idx : R.val=r.val)
    (br : A (g R) w) (q : ℕ → V) (b : ℕ) (fit : r.val+1+a+b≤n)
    (eq : ∀ (i : ℕ) (j : Fin n), j.val=r.val+1+i → q i=g j)
    (hit : A (q b) (g R)) (U : Finset V) (sz : t ≤ U.card)
    (ok : U ⊆ (inc A univ w \ Arm.prefixSet R g) \ W q a b)
    (stock : l ≤ (((inc A univ (g R) \ Arm.prefixSet R g) \ W q a b) \ U).card) :
    ContainsSubdigraph D (Relay.target r l t) := by
  let h (j : Fin c) : Fin n := ⟨if j.val ≤ r.val then j.val else j.val+b,by split <;> omega⟩
  have hr : h r=R := Fin.ext (by dsimp [h];split <;> omega)
  have hi : Function.Injective h := by
    intro i j he
    have e := congrArg Fin.val he
    apply Fin.ext
    dsimp [h] at e
    split_ifs at e <;> omega
  have pe (i j : Fin c) (step : i.val+1=j.val) : A ((g ∘ h) j) ((g ∘ h) i) := by
    by_cases edge : i=r
    · subst i
      rw [Function.comp_apply,Function.comp_apply,hr,← eq b (h j) (by dsimp [h];split <;> omega)]
      exact hit
    have ne : i.val ≠ r.val := fun v => edge (Fin.ext v)
    exact path _ _ (by dsimp [h];split_ifs <;> omega)
  have usePath : univ.image (g ∘ h) ⊆ Arm.prefixSet R g ∪ (Ico b (b+a)).image q := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    by_cases lo : j.val ≤ r.val
    · exact mem_union_left _ (mem_image.mpr ⟨h j,mem_filter.mpr ⟨mem_univ _,
        by dsimp [h];rw [if_pos lo];omega⟩,rfl⟩)
    let i := b+(j.val-(r.val+1))
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_Ico.mpr (by unfold i;omega),
      eq i (h j) (by dsimp [i,h];rw [if_neg lo];omega)⟩)
  refine Drift.finish D A ori sub r (g ∘ h) w (gi.comp hi) (fun _ => sep _) pe
    (by rw [Function.comp_apply,hr];exact br) U ?_ sz ?_
  · intro x hx
    obtain ⟨v,away⟩ := mem_sdiff.mp (ok hx)
    obtain ⟨z,off⟩ := mem_sdiff.mp v
    exact mem_sdiff.mpr ⟨z,fun h' => (mem_union.mp (usePath h')).elim off away⟩
  rw [Function.comp_apply,hr]
  apply stock.trans
  apply card_le_card
  intro x hx
  obtain ⟨j,k⟩ := mem_sdiff.mp hx
  obtain ⟨m,v⟩ := mem_sdiff.mp j
  obtain ⟨s,o⟩ := mem_sdiff.mp m
  exact mem_sdiff.mpr ⟨s,fun h' => (mem_union.mp h').elim k
    (fun z => (mem_union.mp (usePath z)).elim o v)⟩
#print axioms interval

set_option maxHeartbeats 2100000 in
theorem blocked (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (len : c=r.val+1+a) (arm : 0<a)
    (g : Fin n → V) (gi : Function.Injective g)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i))
    (w : V) (sep : ∀ i, g i ≠ w) (R : Fin n) (idx : R.val=r.val)
    (br : A (g R) w) (long : n=r.val+1+2*a+2*(l+t))
    (pl : 1≤l) (pt : 1≤t)
    (ext : t ≤ (inc A univ w \ (univ.filter fun i : Fin n => i.val<c).image g).card)
    (P Q : ℕ) (sx : P ≤ (inc A univ (g R) \ Arm.prefixSet R g).card)
    (sy : r.val+1+Q ≤ (inc A univ w).card)
    (big : 2*(l+t) ≤ P) (many : (a-(2*(l+t)+2))+(l+2*t-1) ≤ Q ∨
      (l+2*t-1 ≤ Q ∧ a+2*l+3*t ≤ P+Q+1))
    (tot : a+l+2*t ≤ P+Q) (tot' : a+2*l+2*t ≤ P+Q+1)
    (miss : ¬ ContainsSubdigraph D (Relay.target r l t)) : False := by
  let B := Arm.prefixSet R g
  let X := inc A univ (g R) \ B
  let Y := inc A univ w \ B
  let N := a+2*(l+t)
  let h (i : ℕ) : Fin n := if e : r.val+1+i<n then ⟨r.val+1+i,e⟩ else R
  let q := g ∘ h
  have hv (i) (v : i<N+a) : (h i).val=r.val+1+i := by
    unfold N at v
    simp [h, show r.val+1+i<n by omega]
  have eq (i) (j : Fin n) (e : j.val=r.val+1+i) : q i=g j := by
    change g (h i)=_
    rw [show h i=j by apply Fin.ext;rw [hv i (by unfold N;omega),e]]
  have qi (i j : ℕ) (x : i<N+a) (y : j<N+a) (e : q i=q j) : i=j := by
    have := congrArg Fin.val (gi (show g (h i)=g (h j) from e))
    rw [hv _ x,hv _ y] at this;omega
  have no : ∀ b ≤ N, q b ∈ X → Fails (X \ W q a b) (Y \ W q a b) l t := by
    intro b le hit U hu sz
    by_contra! good
    exact miss (interval D A ori sub r len arm g gi path w sep R idx br q b
      (by unfold N at le;omega) eq (mem_filter.mp (mem_sdiff.mp hit).1).2 U sz hu good)
  have zero : q 0 ∈ X := by
    have := hv 0 (by unfold N;omega)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,path _ (h 0) (by omega)⟩,?_⟩
    intro m
    obtain ⟨i,u,e⟩ := mem_image.mp m
    have := (mem_filter.mp u).2
    have := congrArg Fin.val (gi (show g i=g (h 0) from e))
    omega
  have outside : t ≤ (Y \ W q a 0).card := by
    apply ext.trans
    apply card_le_card
    intro x hx
    obtain ⟨m,out⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,?_⟩,?_⟩
    · intro u
      obtain ⟨i,t',e⟩ := mem_image.mp u
      have := (mem_filter.mp t').2
      exact out (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,e⟩)
    intro u
    obtain ⟨i,t',e⟩ := mem_image.mp u
    have := mem_Ico.mp t'
    exact out (mem_image.mpr ⟨h i,mem_filter.mpr ⟨mem_univ _,by rw [hv i (by unfold N;omega)];omega⟩,e⟩)
  have sb : B.card ≤ r.val+1 := by
    let S := univ.filter fun i : Fin n => i.val ≤ R.val
    have s : S.image Fin.val ⊆ range (r.val+1) := by
      intro v e
      obtain ⟨i,u,rfl⟩ := mem_image.mp e
      exact mem_range.mpr (by have := (mem_filter.mp u).2;omega)
    have := card_le_card s
    rw [card_image_of_injective _ Fin.val_injective,card_range] at this
    exact card_image_le.trans this
  have lower : (inc A univ w).card ≤ Y.card+r.val+1 := by
    have := card_le_card (show inc A univ w ∩ B ⊆ B from inter_subset_right)
    have := card_sdiff_add_card_inter (inc A univ w) B
    unfold Y;omega
  change P ≤ X.card at sx
  exact windows q X Y qi arm (by unfold N;omega) pl pt zero outside (by omega)
    (by unfold N;omega) (by omega) (by omega) no
#print axioms blocked
end BurrP1.Twin.Spine.Bridge
