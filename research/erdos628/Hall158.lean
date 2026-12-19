/- Erdős 628, XG158. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
19 December 2026. List extensions and local obstructions, partial results.
The free-colour argument uses ProvasCurtas (SP06), inspired by M. Zając,
arXiv:1805.11176. See reconstruct, rainbowIff, joinIff, separatedExceptions. -/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.Hall.Finite

namespace ProvasCurtas
open Finset
/-- Failure of a local Hall inequality permits extending every legal
neighbour colouring. The test depends only on the lists and neighbourhood. -/
theorem free_colour {α β : Type*} [DecidableEq β] (N : Finset α)
    (L : α → Finset β) (A : Finset β)
    (h : (N.filter fun u => (L u ∩ A).Nonempty).card < A.card)
    (col : α → β) (hc : ∀ u ∈ N, col u ∈ L u) :
    ∃ a ∈ A, ∀ u ∈ N, col u ≠ a := by
  by_contra! hf
  have hsub : A ⊆ (N.filter fun u => (L u ∩ A).Nonempty).image col := by
    intro a ha
    obtain ⟨u, hu, hca⟩ := hf a ha
    exact mem_image.mpr ⟨u, mem_filter.mpr
      ⟨hu, ⟨a, mem_inter.mpr ⟨hca ▸ hc u hu, ha⟩⟩⟩, hca⟩
  exact (not_le_of_gt h) ((card_le_card hsub).trans card_image_le)


end ProvasCurtas


namespace E628.XG158
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {R S : Finset V} {v : V}

def Good (G : SimpleGraph V) (L : V → Finset C) (R : Finset V) (f : V → C) : Prop :=
  (∀ x ∈ R, f x ∈ L x) ∧ ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → f x ≠ f y

def Sol (G : SimpleGraph V) (L : V → Finset C) (R : Finset V) := ∃ f, Good G L R f

def touch (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (R : Finset V) (v : V) (A : Finset C) :=
  (R.filter (G.Adj v)).filter fun u => (L u ∩ A).Nonempty

def Drop (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (R : Finset V) (v : V) :=
  ∃ A ⊆ L v, (touch G L R v A).card < A.card

omit [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
theorem restrict {f : V → C} (g : Good G L R f) (s : S ⊆ R) : Good G L S f :=
  ⟨fun x h => g.1 x (s h),fun x h y k => g.2 x (s h) y (s k)⟩

theorem putBack {f : V → C} (d : Drop G L R v) (g : Good G L (R.erase v) f) :
    ∃ h, Good G L R h ∧ ∀ t ∈ R.erase v, h t = f t := by
  obtain ⟨A,l,b⟩ := d
  obtain ⟨a,ha,n⟩ := ProvasCurtas.free_colour (R.filter (G.Adj v)) L A b f (by
    intro t m
    obtain ⟨i,j⟩ := mem_filter.mp m
    exact g.1 _ (mem_erase.mpr ⟨j.ne.symm,i⟩))
  let h := Function.update f v a
  have eq (t : V) (e : t ≠ v) : h t = f t := Function.update_of_ne e _ _
  have same : h v = a := Function.update_self _ _ _
  refine ⟨h,⟨?_,?_⟩,fun t k => eq t (mem_erase.mp k).1⟩
  · intro t m
    by_cases e : t = v
    · rw [e,same];exact l ha
    rw [eq _ e];exact g.1 t (mem_erase.mpr ⟨e,m⟩)
  intro t i u j tu
  by_cases e : t = v
  · subst t
    rw [same,eq _ tu.ne.symm]
    exact (n u (mem_filter.mpr ⟨j,tu⟩)).symm
  rw [eq _ e]
  by_cases b : u = v
  · subst u
    rw [same];exact n t (mem_filter.mpr ⟨i,tu.symm⟩)
  rw [eq _ b]
  exact g.2 t (mem_erase.mpr ⟨e,i⟩) u (mem_erase.mpr ⟨b,j⟩) tu

theorem dropIff (d : Drop G L R v) : Sol G L R ↔ Sol G L (R.erase v) := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,restrict h (erase_subset ..)⟩
  rintro ⟨f,h⟩
  obtain ⟨a,b,_⟩ := putBack d h
  exact ⟨a,b⟩

inductive Steps (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) :
    Finset V → Finset V → Prop
  | done (R : Finset V) : Steps G L R R
  | step {R S : Finset V} {v : V} : v ∈ R → Drop G L R v → Steps G L (R.erase v) S → Steps G L R S

theorem reconstruct (s : Steps G L R S) : S ⊆ R ∧
    ∀ f, Good G L S f → ∃ h, Good G L R h ∧ ∀ t ∈ S, h t = f t := by
  induction s with
  | done => exact ⟨Subset.rfl, fun f m => ⟨f,m,fun _ _ => rfl⟩⟩
  | step _ d _ ih =>
    refine ⟨ih.1.trans (erase_subset ..),?_⟩
    intro f m
    obtain ⟨a,b,c⟩ := ih.2 f m
    obtain ⟨h,k,j⟩ := putBack d b
    exact ⟨h,k, fun t i => (j _ (ih.1 i)).trans (c _ i)⟩

theorem stepsIff (s : Steps G L R S) : Sol G L R ↔ Sol G L S := by
  obtain ⟨i,j⟩ := reconstruct s
  exact ⟨fun ⟨f,h⟩ => ⟨f,restrict h i⟩,fun ⟨f,h⟩ => (j f h).imp fun _ k => k.1⟩

omit [DecidableEq V] in
theorem monoDrop (d : Drop G L R v) (i : S ⊆ R) : Drop G L S v := by
  obtain ⟨a,b,c⟩ := d
  exact ⟨a,b, lt_of_le_of_lt (card_le_card (filter_subset_filter _ (filter_subset_filter _ i))) c⟩

def Core (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (R : Finset V) :=
  ∀ v ∈ R, ¬ Drop G L R v

theorem retained {A : Finset V} (s : Steps G L R S) (c : Core G L A) (i : A ⊆ R) :
    A ⊆ S := by
  induction s with
  | done => exact i
  | step _ d _ ih =>
    exact ih fun t j => mem_erase.mpr ⟨by rintro rfl;exact c _ j (monoDrop d i),i j⟩

theorem uniqueCore {A : Finset V} (s : Steps G L R S) (t : Steps G L R A)
    (c : Core G L S) (d : Core G L A) : S = A :=
  Subset.antisymm (retained t c (reconstruct s).1) (retained s d (reconstruct t).1)

theorem minimalCore (bad : ¬ Sol G L R) (small : ∀ v ∈ R, Sol G L (R.erase v)) :
    Core G L R := fun v i d => bad ((dropIff d).mpr (small v i))

theorem localHall (c : Core G L R) (i : v ∈ R) :
    ∃ f : ↥(L v) → V, Function.Injective f ∧
      ∀ a, f a ∈ R ∧ G.Adj v (f a) ∧ a.val ∈ L (f a) := by
  let t : ↥(L v) → Finset V := fun a => (R.filter (G.Adj v)).filter (fun u => a.val ∈ L u)
  have hall (s : Finset ↥(L v)) : s.card ≤ (s.biUnion t).card := by
    let A := s.image Subtype.val
    have b : A ⊆ L v := by
      rintro _ m
      obtain ⟨a,_,rfl⟩ := mem_image.mp m
      exact a.property
    have h : A.card ≤ (touch G L R v A).card :=
      le_of_not_gt (fun q => c _ i ⟨A,b,q⟩)
    have j : touch G L R v A ⊆ s.biUnion t := by
      intro u m
      obtain ⟨k,a,l⟩ := mem_filter.mp m
      obtain ⟨ua,am⟩ := mem_inter.mp l
      obtain ⟨d,dm,rfl⟩ := mem_image.mp am
      exact mem_biUnion.mpr ⟨d,dm,mem_filter.mpr ⟨k,ua⟩⟩
    exact (card_image_of_injective s Subtype.val_injective).symm.le.trans
      (h.trans (card_le_card j))
  obtain ⟨f,k,q⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,k,fun a => by
    obtain ⟨l,m⟩ := mem_filter.mp (q a)
    exact ⟨(mem_filter.mp l).1,(mem_filter.mp l).2,m⟩⟩
end E628.XG158



namespace E628.XG158
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S X T C : Finset V}

def available (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (v : V) :=
  T.filter fun r => ¬ G.Adj v r

def Fixed (G : SimpleGraph V) (R T : Finset V) (f : V → V) :=
  Good G (fun _ => T) R f ∧ ∀ r ∈ T, f r = r

theorem toLists {f : V → V} (sub : T ⊆ R) (m : Fixed G R T f) :
    Good G (available G T) (R \ T) f := by
  refine ⟨?_,(restrict m.1 sdiff_subset).2⟩
  intro t h
  have a := (mem_sdiff.mp h).1
  have b := m.1.1 t a
  exact mem_filter.mpr ⟨b,fun e => m.1.2 t a _ (sub b) e (m.2 _ b).symm⟩

theorem restore {f : V → V} (m : Good G (available G T) (R \ T) f) :
    Fixed G R T (fun v => if v ∈ T then v else f v) := by
  refine ⟨⟨?_,?_⟩,fun r h => if_pos h⟩
  · intro x i
    dsimp only
    by_cases h : x ∈ T
    · rwa [if_pos h]
    rw [if_neg h]
    exact (mem_filter.mp (m.1 x (mem_sdiff.mpr ⟨i,h⟩))).1
  intro x i y j xy
  dsimp only
  by_cases a : x ∈ T
  · rw [if_pos a]
    by_cases b : y ∈ T
    · rw [if_pos b];exact xy.ne
    rw [if_neg b]
    exact fun h => (mem_filter.mp (m.1 y (mem_sdiff.mpr ⟨j,b⟩))).2 (h ▸ xy.symm)
  rw [if_neg a]
  have h := mem_sdiff.mpr ⟨i,a⟩
  by_cases b : y ∈ T
  · rw [if_pos b]
    exact fun e => (mem_filter.mp (m.1 x h)).2 (e.symm ▸ xy)
  rw [if_neg b]
  exact m.2 x h y (mem_sdiff.mpr ⟨j,b⟩) xy

theorem listIff (sub : T ⊆ R) :
    Sol G (available G T) (R \ T) ↔ ∃ f, Fixed G R T f :=
  ⟨fun ⟨_,m⟩ => ⟨_,restore m⟩,fun ⟨_,m⟩ => ⟨_,toLists sub m⟩⟩

def Rainbow (G : SimpleGraph V) (R C : Finset V) : Prop :=
  ∃ f : V → Fin 4, (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → f x ≠ f y) ∧
    ∀ i, ∃ x ∈ C, f x = i

theorem rainbowIff (sub : C ⊆ R) :
    Rainbow G R C ↔ ∃ T ⊆ C, T.card = 4 ∧ Sol G (available G T) (R \ T) := by
  constructor
  · rintro ⟨f,h,q⟩
    choose t a b using q
    have inj : Function.Injective t := Function.LeftInverse.injective (g := f) b
    let P := univ.image t
    have m : P ⊆ C := by
      intro u r
      obtain ⟨i,_,rfl⟩ := mem_image.mp r
      exact a i
    refine ⟨P,m,by simp [P,card_image_of_injective _ inj],(listIff (m.trans sub)).mpr ?_⟩
    refine ⟨t ∘ f,⟨fun x _ => mem_image_of_mem _ (mem_univ (f x)),?_⟩,?_⟩
    · exact fun x i y j e r => h x i y j e (inj r)
    intro x i
    obtain ⟨k,_,rfl⟩ := mem_image.mp i
    exact congrArg t (b k)
  rintro ⟨T,s,h,g⟩
  obtain ⟨f,b,m⟩ := (listIff (s.trans sub)).mp g
  let e := equivFinOfCardEq h
  let c := fun x => if i : x ∈ R then e ⟨f x,b.1 _ i⟩ else 0
  refine ⟨c,?_,?_⟩
  · intro x i y j xy
    simp only [c,dif_pos i,dif_pos j]
    exact fun h' => b.2 x i y j xy (congrArg Subtype.val (e.injective h'))
  intro i
  have k := (e.symm i).property
  refine ⟨_,s k,?_⟩
  simp only [c,dif_pos (sub (s k))]
  exact e.eq_symm_apply.mp (Subtype.ext (m _ k))

theorem exhaust (sub : C ⊆ R)
    (bad : ∀ T ⊆ C, T.card = 4 → ∃ S, Steps G (available G T) (R \ T) S ∧
      ¬ Sol G (available G T) S) : ¬ Rainbow G R C := by
  intro h
  obtain ⟨T,i,t,g⟩ := (rainbowIff sub).mp h
  obtain ⟨S,s,k⟩ := bad T i t
  exact k ((stepsIff s).mp g)

omit [DecidableEq V] in
theorem fullOn (st : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) (s : T ⊆ X)
    {x : V} (i : x ∈ X) : available G T x = T :=
  filter_true_of_mem fun _ m => st x i _ (s m)

theorem frozen (s : T ⊆ X) (st : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (h : ∀ v ∈ R, v ∉ X → (available G T v).card ≤ ((X \ T).filter (G.Adj v)).card)
    (w : ∀ x ∈ X \ T, ∀ r ∈ T,
      T.card ≤ ((R \ X).filter (fun v => G.Adj x v ∧ ¬ G.Adj v r)).card)
    (i : X ⊆ R) : Core G (available G T) (R \ T) := by
  rintro v m ⟨A,b,a⟩
  obtain ⟨j,k⟩ := mem_sdiff.mp m
  obtain ⟨r,l⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt a)
  have z : A ⊆ T := b.trans (filter_subset ..)
  apply (not_le_of_gt a)
  by_cases q : v ∈ X
  · apply (card_le_card z).trans
    apply (w _ (mem_sdiff.mpr ⟨q,k⟩) r (z l)).trans
    apply card_le_card
    intro t u
    obtain ⟨d,f,g⟩ := mem_filter.mp u
    obtain ⟨o,p⟩ := mem_sdiff.mp d
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨o,fun r => p (s r)⟩,f⟩,
      r,mem_inter.mpr ⟨mem_filter.mpr ⟨z l,g⟩,l⟩⟩
  apply (card_le_card b).trans
  apply (h v j q).trans
  apply card_le_card
  intro t u
  obtain ⟨d,f⟩ := mem_filter.mp u
  obtain ⟨o,p⟩ := mem_sdiff.mp d
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨i o,p⟩,f⟩,
    r,mem_inter.mpr ⟨by rw [fullOn st s o];exact z l,l⟩⟩
end E628.XG158


namespace E628.XG158
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B T R X : Finset V}

theorem untouched (s : T ⊆ X) (st : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (h : ∀ v ∈ R, v ∉ X → T.card ≤ (X.filter (G.Adj v)).card)
    (w : ∀ x ∈ X \ T, ∀ r ∈ T,
      T.card ≤ ((R \ X).filter (fun v => G.Adj x v ∧ ¬ G.Adj v r)).card)
    (i : X ⊆ R) : Core G (available G T) (R \ T) := by
  apply frozen s st _ w i
  intro v j k
  have eq : (X \ T).filter (G.Adj v) = (X.filter (G.Adj v)) \ (T.filter (G.Adj v)) := by
    ext x
    simp only [mem_sdiff,mem_filter]
    tauto
  have eq' : available G T v = T \ T.filter (G.Adj v) := by
    ext x
    simp only [available,mem_sdiff,mem_filter]
    tauto
  rw [eq,eq',card_sdiff_of_subset (filter_subset ..),
    card_sdiff_of_subset (filter_subset_filter _ s)]
  exact Nat.sub_le_sub_right (h _ j k) _

theorem capacity {a b : V} (j : A ⊆ B)
    (miss : ∀ t ∈ A, ¬ G.Adj a t ∧ ¬ G.Adj b t)
    (deg : 6 ≤ (B.filter (G.Adj a)).card)
    (gap : 2 ≤ (B.filter (fun t => G.Adj b t ∧ ¬ G.Adj a t)).card) :
    A.card + 8 ≤ B.card := by
  let U := B.filter (G.Adj a)
  let D := B.filter fun t => G.Adj b t ∧ ¬ G.Adj a t
  have dis : Disjoint U D := disjoint_left.mpr fun _ m n =>
    (mem_filter.mp n).2.2 (mem_filter.mp m).2
  have sub : U ∪ D ⊆ B \ A := by
    intro t m
    rcases mem_union.mp m with r|r
    · exact mem_sdiff.mpr ⟨(mem_filter.mp r).1,fun h => (miss _ h).1 (mem_filter.mp r).2⟩
    exact mem_sdiff.mpr ⟨(mem_filter.mp r).1,fun h => (miss _ h).2 (mem_filter.mp r).2.1⟩
  have u := card_le_card sub
  rw [card_union_of_disjoint dis,card_sdiff_of_subset j] at u
  change 6 ≤ U.card at deg
  change 2 ≤ D.card at gap
  omega
end E628.XG158



namespace E628.XG158
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {A B D : Finset V} {P : Finset C} {f : V → C}

noncomputable def room (G : SimpleGraph V) (B : Finset V) (P : Finset C) (f : V → C) (t : V) : Finset C :=
  by classical exact P.filter fun i => ∀ u ∈ B, G.Adj t u → f u ≠ i

omit [DecidableEq V] in
theorem roomMem {t : V} {i : C} :
    i ∈ room G B P f t ↔ i ∈ P ∧ ∀ u ∈ B, G.Adj t u → f u ≠ i := by
  classical
  exact mem_filter

theorem joinIff (fix : Good G (fun _ => P) B f) (d : Disjoint B A) :
    Sol G (room G B P f) A ↔
      ∃ g, Good G (fun _ => P) (B ∪ A) g ∧ ∀ u ∈ B, g u = f u := by
  constructor
  · rintro ⟨c,h⟩
    let g := fun t => if t ∈ B then f t else c t
    have b (u) (i : u ∈ B) : g u = f u := if_pos i
    have a (u) (i : u ∈ A) : g u = c u := if_neg (disjoint_right.mp d i)
    refine ⟨g,⟨?_,?_⟩,b⟩
    · intro u i
      rcases mem_union.mp i with j|j
      · rw [b _ j];exact fix.1 _ j
      rw [a _ j];exact (roomMem.mp (h.1 _ j)).1
    intro u i v j uv
    rcases mem_union.mp i with m|m <;> rcases mem_union.mp j with n|n
    · rw [b _ m,b _ n];exact fix.2 _ m _ n uv
    · rw [b _ m,a _ n];exact (roomMem.mp (h.1 _ n)).2 _ m uv.symm
    · rw [a _ m,b _ n];exact ((roomMem.mp (h.1 _ m)).2 _ n uv).symm
    rw [a _ m,a _ n];exact h.2 _ m _ n uv
  rintro ⟨g,k,e⟩
  refine ⟨g,⟨?_,(restrict k subset_union_right).2⟩⟩
  intro t j
  have r := mem_union_right B j
  refine roomMem.mpr ⟨k.1 _ r,?_⟩
  intro u i l
  rw [← e _ i];exact k.2 _ (mem_union_left A i) _ r l.symm


theorem boundaryMinimal [DecidableRel G.Adj] (fix : Good G (fun _ => P) B f)
    (d : Disjoint B A) (bad : ¬ Sol G (fun _ => P) (B ∪ A)) :
    ∃ S ⊆ A, ¬ Sol G (room G B P f) S ∧ Core G (room G B P f) S := by
  classical
  let L := room G B P f
  have fail : ¬ Sol G L A := by
    intro h
    obtain ⟨g,j,_⟩ := (joinIff fix d).mp h
    exact bad ⟨g,j⟩
  let F := A.powerset.filter fun t => ¬ Sol G L t
  have ne : F.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset_self _,fail⟩⟩
  obtain ⟨S,h,m⟩ := exists_min_image F card ne
  obtain ⟨u,v⟩ := mem_filter.mp h
  have s := mem_powerset.mp u
  refine ⟨S,s,v,minimalCore v ?_⟩
  intro t i
  by_contra e
  exact (not_le_of_gt (card_erase_lt_of_mem i)) (m _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset ..).trans s),e⟩))

end E628.XG158


namespace E628.XG158
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z T : Finset V} {a b c d : V}

/-- A crossing-free pair of exceptional sets suffices to restore
four representatives. The sets X,Y,Z are the residual parts. -/
theorem separatedExceptions (sx : ∀ x ∈ X, ∀ t ∈ T, ¬ G.Adj x t)
    (xx : ∀ x ∈ X, ∀ t ∈ X, ¬ G.Adj x t)
    (yy : ∀ y ∈ Y, ∀ t ∈ Y, ¬ G.Adj y t)
    (zz : ∀ z ∈ Z, ∀ t ∈ Z, ¬ G.Adj z t)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (yfree : ∀ t ∈ Y, G.Adj t b → ¬ G.Adj t d)
    (zfree : ∀ t ∈ Z, G.Adj t c → ¬ G.Adj t d)
    (safe : ∀ y ∈ Y, ∀ z ∈ Z, G.Adj y b → G.Adj z c → ¬ G.Adj y z) :
    Sol G (available G T) (X ∪ Y ∪ Z) := by
  let f := fun v => if v ∈ X then a else if v ∈ Y then
    (if G.Adj v b then d else b) else (if G.Adj v c then d else c)
  have classify (v) (h : v ∈ X ∪ Y ∪ Z) :
      (v ∈ X ∧ f v = a) ∨
      (v ∈ Y ∧ f v = if G.Adj v b then d else b) ∨
      (v ∈ Z ∧ f v = if G.Adj v c then d else c) := by
    by_cases i : v ∈ X
    · exact .inl ⟨i,if_pos i⟩
    by_cases j : v ∈ Y
    · exact .inr (.inl ⟨j,by simp [f,i,j]⟩)
    exact .inr (.inr ⟨by simpa [i,j] using h,by simp [f,i,j]⟩)
  have cross (y) (m : y ∈ Y) (z) (n : z ∈ Z) (e : G.Adj y z) :
      (if G.Adj y b then d else b) ≠ (if G.Adj z c then d else c) := by
    split <;> split
    · rename_i u v;exact (safe y m z n u v e).elim
    · exact cd.symm
    · exact bd
    exact bc
  refine ⟨f,?_,?_⟩
  · intro v m
    rcases classify v m with ⟨i,k⟩|⟨i,k⟩|⟨i,k⟩ <;> rw [k]
    · exact mem_filter.mpr ⟨ha,sx v i a ha⟩
    · split
      · exact mem_filter.mpr ⟨hd,yfree v i (by assumption)⟩
      exact mem_filter.mpr ⟨hb,by assumption⟩
    split
    · exact mem_filter.mpr ⟨hd,zfree v i (by assumption)⟩
    exact mem_filter.mpr ⟨hc,by assumption⟩
  intro u m v n e
  rcases classify u m with ⟨i,k⟩|⟨i,k⟩|⟨i,k⟩ <;>
    rcases classify v n with ⟨j,l⟩|⟨j,l⟩|⟨j,l⟩ <;> rw [k,l]
  · exact (xx u i v j e).elim
  · split <;> assumption
  · split <;> assumption
  · exact Ne.symm (by split <;> assumption)
  · exact (yy u i v j e).elim
  · exact cross u i v j e
  · exact Ne.symm (by split <;> assumption)
  · exact (cross v j u i e.symm).symm
  exact (zz u i v j e).elim
end E628.XG158

