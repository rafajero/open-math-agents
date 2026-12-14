import BridgeWindows

/- DualBack -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a s m l t : ℕ}

-- Only ranks through r can contribute from below the selected pivot.
set_option maxHeartbeats 1500000 in
theorem highStock (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (len : c=r.val+1+a) (popular : 1 ≤ l)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (p : Fin c → V) (w : V) (wp : 0 < f w) (wh : f w ≤ 2*r.val+2*a+2*l)
    (cap : ∀ i, f (p i) ≤ 2*r.val+a+2*l-1)
    (positive : ∀ i, 0 < f (p i)) (pi : Function.Injective (f ∘ p))
    (hits : ∀ i, i.val<r.val → A (p i) w → f (p i) ≤ r.val) :
    t ≤ (inc A univ w \ univ.image p).card := by
  obtain ⟨q,_,lt,res⟩ := ok.safe w wp
  let I := inc A (pool f q) w
  let B := univ.image p
  let J := I ∩ B
  let H := univ.filter fun i : Fin c => r.val ≤ i.val
  have all (v) (h : v ∈ J) : ∃ i, p i=v := by
    obtain ⟨i,_,e⟩ := mem_image.mp (mem_inter.mp h).2
    exact ⟨i,e⟩
  have fi : Set.InjOn f J := by
    intro x hx y hy eq
    obtain ⟨i,rfl⟩ := all x hx
    obtain ⟨j,rfl⟩ := all y hy
    exact congrArg p (pi eq)
  have sub : J.image f ⊆ Ioc q r.val ∪ H.image (f ∘ p) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨i,rfl⟩ := all x hx
    by_cases b : i.val<r.val
    · obtain ⟨pool',arc⟩ := mem_filter.mp (mem_inter.mp hx).1
      exact mem_union_left _ (mem_Ioc.mpr ⟨(mem_filter.mp pool').2.resolve_left
        (positive i).ne',hits i b arc⟩)
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩)
  have bound : H.image Fin.val ⊆ Ico r.val c := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_Ico.mpr ⟨(mem_filter.mp hi).2,i.isLt⟩
  have b := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injOn fi,Nat.card_Ioc,card_image_of_injective _ pi] at b
  have hb := card_le_card bound
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at hb
  have out : I \ B ⊆ inc A univ w \ univ.image p :=
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
  have := card_le_card out
  have count : (I \ B).card + J.card = I.card := card_sdiff_add_card_inter I B
  change 2*m+1 ≤ 2*I.card+q at res
  by_cases low : q+1 < 2*r.val+2*l
  · omega
  have sub' : J.image f ⊆ Ioc q (2*r.val+a+2*l-1) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨i,rfl⟩ := all x hx
    obtain ⟨m,_⟩ := mem_filter.mp (mem_inter.mp hx).1
    exact mem_Ioc.mpr ⟨(mem_filter.mp m).2.resolve_left (positive i).ne',cap _⟩
  have sz := card_le_card sub'
  rw [card_image_of_injOn fi,Nat.card_Ioc] at sz
  omega
#print axioms highStock

variable {d j R : ℕ}
set_option maxHeartbeats 1800000 in
theorem exactStock (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (K : Fin n) (idx : K.val=R) (pos : 2 ≤ R)
    (budget : R+1+a+d=m+2)
    (g : Fin n → V) (w : V) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (gi : Function.Injective (f ∘ g))
    (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (ceil : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+j)
    (mono : ∀ i k : Fin n, i.val < k.val → f (g i) < f (g k))
    (edge : A (g K) w) :
    a+d ≤ (inc A univ (g K) \ Arm.prefixSet K g).card+fee j := by
  let h := fun v : Fin (K.val+1) => (⟨v.val,by omega⟩ : Fin n)
  let u := g ∘ h
  have ui : Function.Injective (f ∘ u) := gi.comp (show Function.Injective h from
    fun _ _ e => Fin.ext (congrArg (@Fin.val n) e))
  have fit (v : Fin (K.val+1)) : 0 < f (u v) ∧ f (u v) ≤ K.val+1+j-1 :=
    ⟨(ceil _).1,(ceil (h v)).2.trans (by dsimp [h];omega)⟩
  let i : Fin n := ⟨K.val-1,by omega⟩
  let z : Fin n := ⟨K.val-2,by omega⟩
  have Y : i.val+1=K.val := by dsimp [i];omega
  have Z : z.val+1=i.val := by dsimp [z,i];omega
  have incl (v : Fin n) (b : v.val ≤ K.val) : g v ∈ univ.image u :=
    mem_image.mpr ⟨⟨v.val,by omega⟩,mem_univ _,rfl⟩
  have full := (Jump.inside A ori f ok.safe u ui fit (g K) (g i) (g z) w
    (incl K le_rfl) (incl i (by omega)) (incl z (by omega)) (path _ _ Y)
    (mono z i (by omega)) (mono i K (by omega)) (a:=a+d) (d:=0) (by omega)).2 edge
  have sub : Arm.prefixSet K g ⊆ insert w (univ.image u) := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact mem_insert_of_mem (incl _ (mem_filter.mp hk).2)
  have := card_le_card (sdiff_subset_sdiff (Subset.rfl (s:=inc A univ (g K))) sub)
  unfold fee
  omega
#print axioms exactStock

-- The earliest sender of rank greater than r sees a new tip. Its whole
-- continuation fits under the cutoff, even when several leaves enter the tip.
set_option maxHeartbeats 4800000 in
theorem back (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (pl : 1 ≤ l) (arm : 0<a)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (g : Fin n → V) (rank : ∀ i, f (g i)=r.val+i.val)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i))
    (h K : Fin n) (ph : 1 ≤ h.val) (small : h.val ≤ r.val)
    (fit : fee h.val=0 ∨ l+t+fee h.val ≤ a)
    (room : h.val+a+(if fee h.val=0 then 0 else l+t+fee h.val-1)<K.val)
    (top : K.val ≤ r.val+2*a+2*l)
    (bound : h.val+(if fee h.val=0 then 0 else l+t+fee h.val-1) < r.val+2*l)
    (e : A (g h) (g K)) (mn : ∀ i, A (g i) (g K) → i.val<h.val → i.val=0) :
    ContainsSubdigraph D (Relay.target r l t) := by
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro x _; refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨y,xy,z⟩ := (ok.path x b).1
    exact ⟨y,xy,by omega⟩
  let o : Fin n := ⟨0,by omega⟩
  obtain ⟨q0,qx,qr0,qe0⟩ := traceRank _ _ _ _ valid (r.val-1) (g o) (by rw [rank];dsimp [o];omega)
  let J := fun i : ℕ => (⟨min (i+1-r.val) h.val,by omega⟩ : Fin n)
  let q := fun i : ℕ => if i+1<r.val then q0 i else g (J i)
  have lower (i : ℕ) (le : i+1 ≤ r.val) : q i=q0 i := by
    unfold q;split
    · rfl
    rw [show J i=o by apply Fin.ext;dsimp [J,o];omega,
      show i=r.val-1 by omega,qx]
  have link (y : Fin n) (hy : y.val ≤ h.val) : q (r.val+y.val-1) = g y := by
    unfold q;rw [if_neg (by omega),show J (r.val+y.val-1)=y by apply Fin.ext;dsimp [J];omega]
  have qh : q (h.val-1+r.val)=g h := by rw [show h.val-1+r.val=r.val+h.val-1 by omega,link h le_rfl]
  have qr (i : ℕ) (l : i ≤ h.val-1+r.val) : f (q i)=i+1 := by
    unfold q;split
    · exact qr0 i (by omega)
    rw [rank];dsimp [J];omega
  have qe (i : ℕ) (l : i < h.val-1+r.val) : A (q (i+1)) (q i) := by
    by_cases d : i+2≤r.val
    · rw [lower _ d,lower _ (by omega)];exact qe0 i (by omega)
    unfold q;rw [if_neg (by omega),if_neg (by omega)]
    exact path _ _ (by dsimp [J];omega)
  let N := r.val+(K.val-h.val)
  let L := if fee h.val=0 then 0 else l+t+fee h.val-1
  have nr : r.val+1+a+L ≤ N := by unfold N L;omega
  let R : Fin N := ⟨r.val,by omega⟩
  let u (i : Fin N) : Fin n := ⟨h.val+(i.val-r.val),by unfold N at i; omega⟩
  let p (i : Fin N) := if i.val ≤ r.val then q (h.val-1+i.val) else g (u i)
  have low (i : Fin N) (sm : i.val ≤ r.val) : p i=q (h.val-1+i.val) := if_pos sm
  have pivot : p R=g h := (low R le_rfl).trans qh
  have high (i : Fin N) (big : r.val ≤ i.val) : p i=g (u i) := by
    rcases big.eq_or_lt with eq|lt
    · rw [show i=R by exact Fin.ext eq.symm,pivot]
      rw [show u R=h by apply Fin.ext;dsimp [u,R];omega]
    exact if_neg (not_le.mpr lt)
  have rp (i : Fin N) : f (p i)=h.val+i.val := by
    by_cases sm : i.val ≤ r.val
    · rw [low i sm,qr _ (by omega)]; omega
    rw [high i (by omega),rank]; dsimp [u]; omega
  have pe (i j : Fin N) (eq : i.val+1=j.val) : A (p j) (p i) := by
    by_cases lo : j.val ≤ r.val
    · rw [low j lo,low i (by omega),← eq,← Nat.add_assoc]
      exact qe _ (by omega)
    rw [high i (by omega),high j (by omega)]
    exact path _ _ (by dsimp [u]; omega)
  have pi : Function.Injective (f ∘ p) := by
    intro i j e
    change f (p i)=f (p j) at e
    rw [rp,rp] at e
    exact Fin.ext (by omega)
  have ip := Function.Injective.of_comp pi
  have raw := exactStock A ori R (show R.val=r.val from rfl) pos (a:=a) (d:=l+t)
    (by omega) p (g K) f ok pi pe (j:=h.val) (fun i => by rw [rp];omega)
    (fun i j lt => by rw [rp,rp];omega) (by rw [pivot];exact e)
  obtain ⟨b,hi,hr,span,gaps,arcs,slots⟩ :
      ∃ b : Fin c → Fin N, Function.Injective b ∧ b r=R ∧
      (∀ i, i.val ≤ (b i).val ∧ (b i).val ≤ i.val+L) ∧
      (∀ i k, i.val < k.val → k.val+(b i).val ≤ i.val+(b k).val) ∧
      (∀ i k, i.val+1=k.val → A (p (b k)) (p (b i))) ∧
      l+t ≤ (inc A univ (p R) \ univ.image (p ∘ b)).card := by
    by_cases z : fee h.val=0
    · let b := fun i : Fin c => (⟨i.val,by omega⟩ : Fin N)
      refine ⟨b,fun _ _ a => Fin.ext (congrArg (@Fin.val N) a),rfl,fun i => by dsimp [b];omega,
        fun i k _ => by dsimp [b];omega,fun i k t => pe _ _ t,?_⟩
      let T := univ.filter fun i : Fin c => r.val < i.val
      have ts := card_le_card (show T.image Fin.val ⊆ Ico (r.val+1) c from by
        intro j hj
        obtain ⟨i,h,rfl⟩ := mem_image.mp hj
        exact mem_Ico.mpr ⟨(mem_filter.mp h).2,i.isLt⟩)
      rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at ts
      have sz := card_image_le (s:=T) (f:=p ∘ b)
      have incl : inc A univ (p R) \ Arm.prefixSet R p ⊆
          (inc A univ (p R) \ univ.image (p ∘ b)) ∪ T.image (p ∘ b) := by
        intro x hx
        obtain ⟨m,u'⟩ := mem_sdiff.mp hx
        by_cases v : x ∈ univ.image (p ∘ b)
        · obtain ⟨i,_,rfl⟩ := mem_image.mp v
          refine mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩)
          exact lt_of_not_ge fun y => u' (mem_image.mpr ⟨b i,mem_filter.mpr ⟨mem_univ _,y⟩,rfl⟩)
        exact mem_union_left _ (mem_sdiff.mpr ⟨m,v⟩)
      have := (card_le_card incl).trans (card_union_le _ _)
      omega
    rw [show L=l+t+fee h.val-1 by exact if_neg z] at nr ⊢
    obtain ⟨b,hi,hr,sp,gp,pa,sl⟩ := sectionOf A r R len arm (l:=l+t) (s:=fee h.val)
      (j:=0) rfl (fit.resolve_left z) nr p ip pe raw
    exact ⟨b,hi,hr,by simpa using sp,gp,pa,
      sl.trans (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_right))⟩
  have rank' (i : Fin c) : f ((p ∘ b) i)=h.val+(b i).val := rp _
  have sep (i : Fin c) : (p ∘ b) i ≠ g K := by
    intro eq
    have v := rank' i
    rw [eq,rank] at v
    have := (b i).isLt
    unfold N at this;omega
  refine Drift.ready D A ori sub r (p ∘ b) (g K) (ip.comp hi) sep arcs
    (by rw [Function.comp_apply,hr,pivot];exact e) ?_ (by rw [Function.comp_apply,hr];exact slots)
  apply highStock A r len pl budget f ok (p ∘ b) (g K) (by rw [rank];omega)
    (by rw [rank];omega) (fun i => by rw [rank'];have := span i;unfold L at *;omega)
    (fun i => by rw [rank'];omega) (pi.comp hi)
  intro i il arc
  have bd := gaps i r il
  rw [hr] at bd
  have rv : R.val=r.val := rfl
  change A (p (b i)) (g K) at arc
  rw [rank']
  by_contra! gt
  let j : Fin n := ⟨h.val+(b i).val-r.val,by omega⟩
  have eq : p (b i)=g j := by
    rw [low _ (by omega),← link j (by dsimp [j];omega)]
    congr 1
    dsimp [j];omega
  rw [eq] at arc
  have := mn j arc (by dsimp [j];omega)
  dsimp [j] at this;omega
#print axioms back
end BurrP1.Twin.Spine.Bridge

/- DualStock -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c l t m n s : ℕ}

def jump (h l t : ℕ) := if fee h=0 then 0 else l+t+fee h-1

def Clear (r a l t K lo : ℕ) : Prop :=
  1 ≤ lo ∧ lo+2 ≤ K ∧ K ≤ r+2*a+2*l ∧
    (lo=1 ∨ (lo-1 ≤ r ∧ (fee (lo-1)=0 ∨ l+t+fee (lo-1)≤a) ∧
     lo-1+a+jump (lo-1) l t < K ∧ lo-1+jump (lo-1) l t < r+2*l))

def cost (r K lo : ℕ) := (K-1-lo)+(r+K-2)+(2-lo)

-- Earlier backward arcs would furnish a complete copy by switching the fork.
-- Charge index 0 only if the cutoff is below r. The cost is absorbed when lo ≥ 2.
set_option maxHeartbeats 2800000 in
theorem stockZero (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (pl : 1 ≤ l) (arm : 0<a)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (g : Fin n → V) (rank : ∀ i, f (g i)=r.val+i.val)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i))
    (K : Fin n) (lo : ℕ) (clear : Clear r.val a l t K.val lo)
    (miss : ¬ ContainsSubdigraph D (Relay.target r l t)) :
    2*m+1 ≤ 2*(inc A univ (g K) \ Arm.prefixSet K g).card + cost r.val K.val lo := by
  obtain ⟨start,left,top,reach⟩ := clear
  unfold cost
  obtain ⟨q,_,below,cnt⟩ := ok.safe (g K) (by rw [rank]; omega)
  rw [rank] at below
  let I := inc A (pool f q) (g K)
  let J := I ∩ Arm.prefixSet K g
  let ix := univ.filter fun i : Fin n => i.val ≤ K.val ∧ g i ∈ I
  have size : J.card ≤ ix.card := by
    have incl : J ⊆ ix.image g := by
      intro v hv
      obtain ⟨a,b⟩ := mem_inter.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp b
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,a⟩,rfl⟩
    exact (card_le_card incl).trans card_image_le
  have spec (i : Fin n) (hi : i ∈ ix) :
      i.val+2 ≤ K.val ∧ q<r.val+i.val ∧ (i.val=0 ∨ lo ≤ i.val) := by
    obtain ⟨p,mem⟩ := (mem_filter.mp hi).2
    obtain ⟨poolmem,e⟩ := mem_filter.mp mem
    have ne : i.val ≠ K.val := by
      intro eq
      rw [Fin.ext eq] at e
      exact ori _ _ e e
    have far : i.val+1 ≠ K.val := fun eq => ori _ _ e (path _ _ eq)
    refine ⟨by omega,?_,?_⟩
    · have h := (mem_filter.mp poolmem).2
      rw [rank] at h; omega
    by_contra! bad
    let H := univ.filter fun j : Fin n => 1 ≤ j.val ∧ A (g j) (g K)
    obtain ⟨h,hh,mn⟩ := H.exists_min_image Fin.val ⟨i,mem_filter.mpr ⟨mem_univ _,by omega,e⟩⟩
    obtain ⟨ph,he⟩ := (mem_filter.mp hh).2
    have le := mn i (mem_filter.mpr ⟨mem_univ _,by omega,e⟩)
    obtain ⟨low,fit,room,bound⟩ := reach.resolve_left (by omega)
    have fl : fee h.val ≤ fee (lo-1) := by unfold fee;omega
    have dj : jump h.val l t ≤ jump (lo-1) l t := by unfold jump;split_ifs <;> omega
    apply miss
    apply back D A ori sub r pos len pl arm budget f ok g rank path h K ph
      (by omega) (by omega) (show h.val+a+jump h.val l t < K.val from by omega) top
      (show h.val+jump h.val l t < r.val+2*l from by omega) he
    intro j edge jh
    by_contra! ne
    exact jh.not_ge (mn j (mem_filter.mpr ⟨mem_univ _,by omega,edge⟩))
  have icard : (ix.image Fin.val).card=ix.card := card_image_of_injective _ Fin.val_injective
  have bill : 2*J.card+q ≤ (K.val-1-lo)+(r.val+K.val-2)+(2-lo) := by
    by_cases low : q<r.val
    · have sublo : ix.image Fin.val ⊆ insert 0 (Ico lo (K.val-1)) := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        have h := spec i hi
        exact mem_insert.mpr (h.2.2.imp_right (fun p => mem_Ico.mpr ⟨p,by omega⟩))
      have sz := (card_le_card sublo).trans (card_insert_le _ _)
      rw [icard,Nat.card_Ico] at sz
      omega
    have sublo : ix.image Fin.val ⊆ Ico lo (K.val-1) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have h := spec i hi
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have subq : ix.image Fin.val ⊆ Ico (q+1-r.val) (K.val-1) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have h := spec i hi
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have sz := card_le_card sublo
    have sq := card_le_card subq
    rw [icard,Nat.card_Ico] at sz sq
    omega
  have diff := card_sdiff_add_card_inter I (Arm.prefixSet K g)
  have free := card_le_card (show I \ Arm.prefixSet K g ⊆ inc A univ (g K) \ Arm.prefixSet K g from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change 2*m+1 ≤ 2*I.card+q at cnt
  change _ + J.card = _ at diff
  omega
#print axioms stockZero

end BurrP1.Twin.Spine.Bridge

/- DualBridge -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c l t m n s : ℕ}


def Move (r a l t j : ℕ) :=
  ∃ lo p : ℕ, Clear r a l t (r+j) lo ∧ l+p≤a ∧ j+(l+p-1)≤a+2*(l+t) ∧
    2*(a+l)+cost r (r+j) lo ≤ 2*(r+a+l+t)+2*p

def Bounds (r a l t : ℕ) :=
  let L := t+(r+1)/2-1-l
  0<a ∧ 1≤t ∧ Jump.Room (r-2) a (l+t) ∧ L≤a ∧ (∀ j : ℕ, j≤L → Move r a l t j) ∧
  ∃ lo P Q : ℕ, Clear r a l t r lo ∧ 2*P+cost r r lo ≤ 2*(r+a+l+t) ∧
    Q+(r+1)/2 ≤ a+l+t ∧ 2*(l+t)≤P ∧ ((a-(2*(l+t)+2))+(l+2*t-1) ≤ Q ∨
     (l+2*t-1 ≤ Q ∧ a+2*l+3*t ≤ P+Q+1)) ∧
    a+l+2*t ≤ P+Q ∧ a+2*l+2*t ≤ P+Q+1

-- In the absence of a copy the first c vertices leave at least t free senders.
set_option maxHeartbeats 2400000 in
theorem shifted (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (pl : 1 ≤ l) (arm : 0<a)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (g : Fin n → V) (rank : ∀ i, f (g i)=r.val+i.val)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i))
    (long : n=r.val+1+2*a+2*(l+t))
    (w : V) (sep : ∀ i, g i ≠ w) (R : Fin n) (idx : R.val=r.val)
    (br : A (g R) w) (L : ℕ) (lim : L ≤ a) (deg : c+2*t ≤ (inc A univ w).card+L+1)
    (conds : ∀ j : ℕ, j ≤ L → Move r.val a l t j)
    (miss : ¬ ContainsSubdigraph D (Relay.target r l t)) :
    t ≤ (inc A univ w \ (univ.filter fun i : Fin n => i.val<c).image g).card := by
  by_contra! none
  let u (i : Fin c) : Fin n := ⟨i.val,by omega⟩
  let P := g ∘ u
  have edge : A (P r) w := by
    rw [show P r=g R by change g (u r)=g R; rw [show u r=R by apply Fin.ext; exact idx.symm]]
    exact br
  have full : (inc A univ w \ univ.image P).card < t := by
    apply lt_of_le_of_lt _ none
    apply card_le_card
    apply sdiff_subset_sdiff Subset.rfl
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨⟨i.val,(mem_filter.mp h).2⟩,mem_univ _,rfl⟩
  obtain ⟨i,low,high,hit,cnt⟩ := lastHit A r P w edge L (by omega)
  let j := i.val-r.val
  let K := u i
  have val : K.val=r.val+j := by unfold j K;dsimp [u];omega
  have jl : j ≤ L := by unfold j;omega
  obtain ⟨lo,p,free,good,room,bill⟩ := conds j jl
  have raw := stockZero D A ori sub r pos len pl arm budget f ok g rank path K lo
    (by rw [val];exact free) miss
  rw [val] at raw
  have stock : a+l ≤ (inc A univ (g K) \ Arm.prefixSet K g).card+p := by omega
  let U := inc A univ w ∩ (univ.filter fun z : Fin c => z.val+r.val < i.val).image P
  have big : t ≤ U.card := by
    change (inc A univ w).card + L ≤ c+(inc A univ w \ univ.image P).card+U.card at cnt
    omega
  have gi : Function.Injective g := by
    intro i j eq
    have v := congrArg f eq
    rw [rank,rank] at v
    exact Fin.ext (by omega)
  apply miss
  refine changeFork D A ori sub r K len (by omega) val good (by omega)
    g gi path stock w sep hit U big inter_subset_left ?_
  intro x hx
  obtain ⟨z,hz,eq⟩ := mem_image.mp (mem_inter.mp hx).2
  have small := (mem_filter.mp hz).2
  exact ⟨u z,by dsimp [u,j];omega,eq⟩
#print axioms shifted

set_option maxHeartbeats 2400000 in
theorem atStage (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (pl : 1≤l)
    (fit : Bounds r.val a l t) (long : n=r.val+1+2*a+2*(l+t))
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, n+r.val-1 ≤ f v) : ContainsSubdigraph D (Relay.target r l t) := by
  by_contra miss
  obtain ⟨arm,pt,high,lim,conds,lo,P,Q,start,size,room,big,many,tot,tot2⟩ := fit
  obtain ⟨g,w,R,idx,rank,sep,path,br,wp,wh⟩ :=
    Crook.highSplit D A ori sub r pos len pl arm high long budget f ok reach miss
  have gi : Function.Injective g := by
    intro i j e
    have := congrArg f e
    rw [rank,rank] at this
    exact Fin.ext (by omega)
  have deg : c+l+t ≤ (inc A univ w).card+(r.val+1)/2 := by
    obtain ⟨u,_,lt,sz⟩ := ok.safe w wp
    have := card_le_card (show inc A (pool f u) w ⊆ inc A univ w from
      filter_subset_filter _ (subset_univ _))
    omega
  have ext := shifted D A ori sub r pos len pl arm budget f ok g rank path long
    w sep R idx br _ lim (by omega) conds miss
  have stock := stockZero D A ori sub r pos len pl arm budget f ok g rank path R lo
    (by rw [idx];exact start) miss
  rw [idx] at stock
  exact blocked D A ori sub r len arm g gi path w sep R idx br long pl pt ext P Q
    (by omega) (by omega) big many tot tot2 miss
#print axioms atStage

theorem pair (D : Digraph V) (r : Fin c) (pos : 2≤r.val) (len : c=r.val+1+a)
    (pl : 1≤l) (fit : Bounds r.val a l t)
    (chi : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l t) := by
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+(l+t)-2
  let n := r.val+1+2*a+2*(l+t)
  have budget : c+(l+t)=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2=2*(c+1+(l+t))-2 by omega];exact chi
  obtain ⟨s,f,ok,reach⟩ := Wide.longFork E.Adj ori (c:=n+r.val-1)
    (by unfold n;omega) (by unfold n;omega) ch
  exact atStage D E.Adj ori sub r pos len pl fit (n:=n) rfl budget f ok reach
#print axioms pair
end BurrP1.Twin.Spine.Bridge

/- DualWitness -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c a l t : ℕ}

theorem bound29 : Bounds 14 10 1 2 := by
  unfold Bounds Jump.Room Move Clear jump fee cost
  refine ⟨by decide,by decide,by decide,by decide,?_,4,9,6,by decide⟩
  intro j hj
  by_cases x : j≤5
  · refine ⟨4,2+j,?_⟩
    split_ifs <;> omega
  refine ⟨6,1+j,?_⟩
  split_ifs <;> omega
#print axioms bound29

theorem witness29 (D : Digraph V) (chi : (56 : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target (⟨14,by decide⟩ : Fin 25) 1 2) :=
  pair D _ (by decide) rfl le_rfl bound29 chi
#print axioms witness29
end BurrP1.Twin.Spine.Bridge
