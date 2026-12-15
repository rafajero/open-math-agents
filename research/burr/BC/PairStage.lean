import BBLimit
/- Burr BC, experimento de promoção simultânea no posto 1.
   A prova privada de listColor foi adaptada de MixedPaint.
   O estágio e a promoção adaptam AVStage e AVRank. Ver next.md. -/
namespace BurrP1.Twin.Spine.PairStage
open Finset SimpleGraph Thirteen Wide Ascent
open scoped Classical
set_option maxHeartbeats 4900000

section listColor

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {p : ℕ} (hp : 0 < p) (lists : V → Finset (Fin p))

include hp in
private theorem listColor (S : Finset V)
    (hsmall : ∀ U ⊆ S, U.Nonempty →
        ∃ v ∈ U, (U.filter (G.Adj v)).card < (lists v).card) :
    ∃ c : V → Fin p, (∀ v ∈ S, c v ∈ lists v) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w := by
  revert hsmall
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hsmall
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv, hvsmall⟩ := hsmall S Subset.rfl hS
      let R := S.erase v
      have hRS : R ⊆ S := erase_subset _ _
      obtain ⟨c, hc, hproper⟩ := ih R (erase_ssubset hv)
        (fun U hU hne => hsmall U (hU.trans hRS) hne)
      let used := (R.filter (G.Adj v)).image c
      have hused : used.card < (lists v).card :=
        (card_image_le.trans (card_le_card (filter_subset_filter _ hRS))).trans_lt hvsmall
      obtain ⟨a, ha, haven⟩ := exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun w => if w = v then a else c w, ?_, ?_⟩
      · intro w hw
        by_cases hwv : w = v
        · simp [hwv, ha]
        · simpa [hwv] using hc w (mem_erase.mpr ⟨hwv, hw⟩)
      · intro x hx y hy hxy
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · subst x
          subst y
          exact (G.irrefl hxy).elim
        · subst x
          have hyR : y ∈ R := mem_erase.mpr ⟨hyv, hy⟩
          have hax : a ≠ c y := fun h => haven (mem_image.mpr
            ⟨y, mem_filter.mpr ⟨hyR, hxy⟩, h.symm⟩)
          simpa [hyv] using hax
        · subst y
          have hxR : x ∈ R := mem_erase.mpr ⟨hxv, hx⟩
          have hax : c x ≠ a := fun h => haven (mem_image.mpr
            ⟨x, mem_filter.mpr ⟨hxR, hxy.symm⟩, h⟩)
          simpa [hxv] using hax
        · simpa [hxv, hyv] using hproper x (mem_erase.mpr ⟨hxv, hx⟩)
            y (mem_erase.mpr ⟨hyv, hy⟩) hxy
    · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨fun _ => ⟨0, hp⟩, by simp, by simp⟩

end listColor
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A] {m s c : ℕ}

/- Uma terceira cor só é usada em vértices com sucessor no conjunto. -/
omit [Fintype V] in
theorem three (H : Finset V) (thin : ∀ x∈H, (H.filter (A x)).card ≤ 1) :
    ∃ z : V → Fin 3, Proper A H z ∧ ∀ x∈H, z x=2 → ∃ y∈H,A x y := by
  let L (x : V) : Finset (Fin 3) := if ∃ y∈H,A x y then univ else {0,1}
  obtain ⟨z,fits,proper⟩ := listColor (fromRel A) (by omega) L H (by
    intro U sub ne
    let O (x : V) := U.filter (A x)
    let I (x : V) := U.filter (fun y => A y x)
    have swap : ∑ x∈U,(I x).card = ∑ x∈U,(O x).card := by
      simp only [O,I,card_filter]
      exact sum_comm
    by_contra! bad
    have cmp : ∑ x∈U,(O x).card < ∑ x∈U,(I x).card := by
      apply sum_lt_sum_of_nonempty ne
      intro x hx
      have small : (U.filter ((fromRel A).Adj x)).card ≤ (O x).card+(I x).card := by
        refine le_trans (card_le_card ?_) (card_union_le _ _)
        intro y hy
        obtain ⟨hu,edge⟩ := mem_filter.mp hy
        exact mem_union.mpr (((fromRel_adj _ _ _).mp edge).2.imp
          (fun h => mem_filter.mpr ⟨hu,h⟩) (fun h => mem_filter.mpr ⟨hu,h⟩))
      have b := bad x hx
      have o : (O x).card≤1 := (card_le_card (filter_subset_filter _ sub)).trans (thin x (sub hx))
      by_cases e : ∃ y∈H,A x y
      · rw [show L x=univ from if_pos e,card_univ,Fintype.card_fin] at b
        omega
      have zero : O x=∅ := eq_empty_of_forall_notMem fun y h => e
        ⟨y,sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      have pair : ({0,1} : Finset (Fin 3)).card=2 := by decide
      rw [show L x={0,1} from if_neg e,pair] at b
      rw [zero,card_empty] at *
      omega
    exact cmp.not_ge swap.le)
  refine ⟨z,proper,?_⟩
  intro x hx red
  have a := fits x hx
  by_contra e
  simp [L,e,red] at a
#print axioms three

def Need (f : V → ℕ) (x : V) (j : ℕ) :=
  (∃ y, A x y ∧ f y=j) ∧ (1<j → Extra A j f x)
def Good (f : V → ℕ) := ∀ x, 1 < f x → Need A f x (f x-1)

omit [Fintype V] [DecidableRel A] in
theorem carry {f g : V → ℕ} {x : V} {j : ℕ} (h : Need A f x j)
    (same : ∀ y, A x y → f y=j → g y=j)
    (lo : 1 < j → ∀ y, A x y → 0 < f y → f y ≤ j → 0 < g y ∧ g y ≤ j) : Need A g x j := by
  obtain ⟨⟨y,e,r⟩,a⟩ := h
  refine ⟨⟨y,e,same _ e r⟩,?_⟩
  intro q
  obtain ⟨u,v,w,z,i,k,l,j,n⟩ := a q
  exact ⟨u,v,w,z,(lo q u w i k).1,(lo q u w i k).2,(lo q v z l j).1,(lo q v z l j).2,n⟩

def Bill (m : ℕ) (f : V → ℕ) (x : V) (q δ : ℕ) :=
  Unified.Bill A m f x q δ ∧ 2*m+2 ≤ 2*(inc A (pool f q) x).card+q

theorem transfer {f g : V → ℕ} (up : Wide.Rise s f g) {t : ℕ} (ts : t≤s)
    (x : V) (b a : ℕ) (le : 0<t → b≤a) (old : Bill A m f x t a) :
    Bill A m g x t b := by
  refine ⟨Unified.transfer A up ts x _ _ le old.1,?_⟩
  rw [←(Rich.freeze up ts).2]
  exact old.2

theorem back {f g : V → ℕ} (up : Wide.Rise s f g) {t : ℕ} (ts : t≤s)
    (x : V) (ok : Bill A m g x t (inc A (High g t) x).card) :
    Bill A m f x t (inc A (High f t) x).card := by
  refine ⟨Unified.back A up ts x ok.1,?_⟩
  rw [(Rich.freeze up ts).2]
  exact ok.2

def Reserve (m s : ℕ) (f : V → ℕ) : Prop :=
  ∀ x, 0 < f x → ∃ t ≤ s, t < f x ∧ Bill A m f x t (Terminal.debit A f t x)

structure Stage (m s : ℕ) (f : V → ℕ) : Prop where
  path : Good A f
  safe : Reserve A m s f
  low : ∀ x y, A x y → 1 < f x → f x ≤ s → f x ≠ f y
  first : 0 < s → ∃ z : V → Fin 2, Proper A (univ.filter fun x => f x=1) z
  small : ∀ x, f x = 0 → 0 < s → (inc A univ x).card ≤ m
  fee : ∀ x j, f x = 0 → Need A f x j → 0 < j → j < s →
    ¬ Bill A m f x j (inc A (High f j) x).card

theorem Stage.grow {f g : V → ℕ} (old : Stage A m s f) (up : Wide.Rise s f g)
    (path : Good A g)

    (keep : ∀ v u, A v u → 0<f u → f u<f v → g u<g v)
    (newout : 0<s → ∀ v u, A v u → f v=0 → 0<g v → 0<f u → g u<g v)
    (fresh : ∀ x, f x=0 → 0 < g x → Bill A m f x s (Terminal.debit A g s x)) :
    Stage A m s g := by
  refine ⟨path,?_,?_,?_,?_,?_⟩
  · intro x px
    by_cases h : f x=0
    · exact ⟨s,le_rfl,by have := up x;omega,transfer A up le_rfl x _ _ (fun _ => le_rfl) (fresh x h px)⟩
    obtain ⟨t,ts,lt,cnt⟩ := old.safe x (by omega)
    refine ⟨t,ts,by have := up x;omega,transfer A up ts x _ _ ?_ cnt⟩
    intro pos
    apply card_le_card
    intro v hv
    obtain ⟨e,l⟩ := mem_filter.mp hv
    obtain ⟨hi,arc⟩ := mem_filter.mp e
    have gh := (mem_filter.mp hi).2
    have rise := up v
    have fh : 0<f v := by
      by_contra! z
      exact l.not_gt (newout (by omega) v x arc (by omega) (by omega) (by omega))
    have le : f v≤f x := le_of_not_gt fun hlt => l.not_gt (keep v x arc (by omega) hlt)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,arc⟩,le⟩
  · intro x y e a b eq
    have := up x
    have := up y
    exact old.low _ _ e (by omega) (by omega) (by omega)
  · intro a
    obtain ⟨z,hz⟩ := old.first a
    have sub : univ.filter (fun x => g x=1) ⊆ univ.filter (fun x => f x=1) := by
      intro v hv
      have := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_univ _,by have := up v;omega⟩
    exact ⟨z,fun x hx y hy => hz _ (sub hx) _ (sub hy)⟩
  · intro x z
    exact old.small x (by have := up x;omega)
  intro x y z e a b
  have := up x
  have bill := old.fee x y (by omega) (carry A e (fun v _ h => by have := up v;omega)
    (fun _ v _ _ _ => by have := up v;omega)) a b
  exact fun h => bill (back A up b.le x h)

def Peak (m s : ℕ) (f : V → ℕ) : Prop :=
  Stage A m s f ∧ ∀ g, Stage A m s g → (∑ x, g x) ≤ ∑ x, f x

theorem initial {f : V → ℕ} (st : Unified.Stage A m 0 f) : Stage A m 0 f := by
  refine ⟨?_,?_,by intros;omega,by intros;omega,by intros;omega,by intros;omega⟩
  · intro x h
    have e := st.path x h
    exact ⟨e.1,fun a => e.2.2 (by omega)⟩
  intro x h
  obtain ⟨q,a,b,ok⟩ := st.safe x h
  exact ⟨q,a,b,ok,by have := ok.1.1.1;omega⟩

/-- De um pico inicial de Unified obtemos posto 1 bipartido e duas saídas
positivas abaixo de cada vértice de posto pelo menos 3. -/
theorem seed (ori : ∀ x y,A x y → ¬A y x) {f : V → ℕ}
    (peak : Unified.Peak A m 0 f) : ∃ g, Stage A m 1 g := by
  have p1 := Unified.advance A ori peak
  let H := univ.filter fun x => f x=1
  have thin (x) (hx : x∈H) : (H.filter (A x)).card ≤ 1 := by
    exact Wide.single A f x (p1.first (by omega) x (mem_filter.mp hx).2) _
      (fun u hu => ⟨(mem_filter.mp hu).2,(mem_filter.mp (mem_filter.mp hu).1).2⟩)
  obtain ⟨z,proper,out⟩ := three A H thin
  let edge := fun a b => A b a ∧ 0 < f a ∧ f a + 1 = f b
  let R := fun v => ∃ x∈H, z x=2 ∧ Relation.ReflTransGen edge x v
  have grows (v) (a : R v) : 0<f v ∧ (f v=1 → z v=2) := by
    obtain ⟨x,hx,red,path⟩ := a
    induction path with
    | refl => exact ⟨by have := (mem_filter.mp hx).2;omega,fun _ => red⟩
    | @tail u v _ e _ =>
      have := e.2.1;have := e.2.2;omega
  have next (u v) (a : R u) (e : edge u v) : R v := by
    obtain ⟨x,hx,r,t⟩ := a
    exact ⟨x,hx,r,t.tail e⟩
  let g := fun v => if R v then f v+1 else f v
  have up : Wide.Rise 0 f g := by
    intro v;unfold g
    split
    next h => have := grows v h;omega
    exact .inl rfl
  have base : Stage A m 0 g := by
    apply Stage.grow A (initial A peak.1) up
    · intro v hv
      by_cases h : R v
      · rw [show g v=f v+1 from if_pos h,Nat.add_sub_cancel]
        by_cases low : f v=1
        · have vh : v∈H := mem_filter.mpr ⟨mem_univ _,low⟩
          obtain ⟨u,uh,a⟩ := out v vh ((grows v h).2 low)
          have u1 := (mem_filter.mp uh).2
          have no : ¬R u := by
            intro b
            exact proper v vh u uh ((fromRel_adj _ _ _).mpr
              ⟨by rintro rfl;exact ori _ _ a a,.inl a⟩) (((grows _ h).2 low).trans ((grows _ b).2 u1).symm)
          exact ⟨⟨u,a,(show g u=f u from if_neg no).trans (u1.trans low.symm)⟩,by intros;omega⟩
        have high : 1<f v := by have := (grows v h).1;omega
        obtain ⟨x,hx,red,path⟩ := h
        have ne : v≠x := by rintro rfl;have := (mem_filter.mp hx).2;omega
        obtain ⟨u,p,e⟩ := (Relation.ReflTransGen.cases_tail path).resolve_left ne
        have ru : R u := ⟨x,hx,red,p⟩
        refine ⟨⟨u,e.1,(show g u=f u+1 from if_pos ru).trans e.2.2⟩,?_⟩
        intro _
        obtain ⟨i,j,a,b,c,d,l,r,n⟩ := (peak.1.path v high).2.2 (by omega)
        have lo (z) (e : 0 < f z) (u : f z ≤ f v-1) : 0 < g z ∧ g z ≤ f v := by unfold g;split <;> omega
        exact ⟨i,j,a,b,(lo i c d).1,(lo i c d).2,(lo j l r).1,(lo j l r).2,n⟩
      have val : g v=f v := if_neg h
      rw [val] at hv ⊢
      apply carry A ((initial A peak.1).path v hv)
      · intro w p q
        have nw : ¬R w := fun k => h (next w v k ⟨p,by omega,by omega⟩)
        exact (show g w=f w from if_neg nw).trans q
      intro _ w p q l
      by_cases k : R w
      · have : f w ≠ f v-1 := fun eq => h (next w v k ⟨p,q,by omega⟩)
        rw [show g w=f w+1 from if_pos k];omega
      rw [show g w=f w from if_neg k];omega
    · intro v u e pu lt
      by_cases h : R u
      · have hv : f u+1=f v → R v := fun k => next _ _ h ⟨e,pu,k⟩
        unfold g;rw [if_pos h];split
        · omega
        next no => have : f u+1≠f v := fun z => no (hv z);omega
      unfold g;rw [if_neg h];split <;> omega
    · intros;omega
    intro v zero pos
    have no : ¬R v := by intro h;have := (grows v h).1;omega
    rw [show g v=f v from if_neg no] at pos;omega
  refine ⟨g,base.path,?_,by intros;omega,?_,?_,by intros;omega⟩
  · intro v a
    obtain ⟨t,b,c,d⟩ := base.safe v a
    exact ⟨t,by omega,c,d⟩
  · intro _
    let col (v : V) : Fin 2 := ⟨(z v).val%2,by omega⟩
    have sub (v) (e : g v=1) : v∈H ∧ (z v).val<2 := by
      have no : ¬R v := by
        intro h
        rw [show g v=f v+1 from if_pos h] at e
        have := (grows v h).1;omega
      have old : v∈H := mem_filter.mpr ⟨mem_univ _,(show f v=g v from (if_neg no).symm).trans e⟩
      have ne : z v≠2 := fun hv => no ⟨v,old,hv,.refl⟩
      exact ⟨old,by omega⟩
    refine ⟨col,?_⟩
    intro v hv u hu a eq
    obtain ⟨vv,vb⟩ := sub v (mem_filter.mp hv).2
    obtain ⟨uu,ub⟩ := sub u (mem_filter.mp hu).2
    apply proper _ vv _ uu a
    have := congrArg Fin.val eq
    dsimp only [col] at this
    omega
  intro x hx _
  exact p1.small x (by have := up x;omega) (by omega)
#print axioms seed

#print axioms carry
#print axioms transfer
#print axioms back
#print axioms Stage.grow
#print axioms initial

end BurrP1.Twin.Spine.PairStage

