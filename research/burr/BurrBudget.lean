import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite lists with one pooled capacity and a freely movable vacancy

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 2026-12-18.
The finite restriction and largest tight subfamily reuse HallColor (B845)
and the DR35 argument. This direct proof of the binary case of B516
uses a second set of rows for the reserved places. See also our earlier
LKS.Spider.quota70 for a full finite type. The present subset version
adds the largest-block and old-site retention results. The result concerns
a single family of lists. No oriented tree embedding is assumed or proved.
-/

namespace BurrBudget
open Finset
open scoped Classical
variable {V E : Type} {L : E → Finset V} {Y Q : Finset E}
  {N : Finset V} {u : ℕ} {g : E → V} {h : E}
def Assign (L : E → Finset V) (Y : Finset E) (g : E → V) : Prop :=
  Set.InjOn g Y ∧ ∀ i ∈ Y, g i ∈ L i

theorem matchOn [Nonempty V] :
    (∀ R ⊆ Y, R.card ≤ (R.biUnion L).card) ↔ ∃ g, Assign L Y g := by
  constructor
  · intro h
    have room (R : Finset ↥Y) : R.card ≤ (R.biUnion fun i => L i.val).card := by
      have b := h (R.image Subtype.val) (by
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact i.2)
      rwa [card_image_of_injective _ Subtype.val_injective, image_biUnion] at b
    obtain ⟨m,inj,t⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp room
    let z := Classical.arbitrary V
    refine ⟨fun i => if hi : i ∈ Y then m ⟨i,hi⟩ else z,?_,?_⟩
    · intro i hi j hj e
      dsimp only at e
      change i ∈ Y at hi
      change j ∈ Y at hj
      rw [dif_pos hi,dif_pos hj] at e
      exact congrArg Subtype.val (inj e)
    intro i hi
    dsimp only
    rw [dif_pos hi]
    exact t _
  rintro ⟨m,inj,t⟩ R s
  exact card_le_card_of_injOn m (fun i hi => mem_biUnion.mpr ⟨i,hi,t i (s hi)⟩)
    (fun _ h _ j => inj (s h) (s j))
def Spares (L : E → Finset V) (Q : Finset E) (d : V) :=
  ∃ g, Assign L Q g ∧ ∀ t ∈ Q, g t ≠ d
/-- A single obstruction for the entire candidate set, on a finite domain.
    Adapted from Entrance.largest and Entrance.avoidIff (DR35). -/
theorem oneBlock {L : E → Finset V} [Nonempty V] (ass : Assign L Q g) :
    ∃ M ⊆ Q, M.biUnion L = M.image g ∧
      (∀ U ⊆ Q, (U.biUnion L).card = U.card → U ⊆ M) ∧
      ∀ d, Spares L Q d ↔ d ∉ M.image g := by
  have hall := matchOn.mpr (show ∃ h, Assign L Q h from ⟨g,ass⟩)
  let K := Q.powerset.filter fun U => (U.biUnion L).card = U.card
  have he : ∅ ∈ K := by simp [K]
  obtain ⟨M,hm,top⟩ := exists_max_image K card ⟨_,he⟩
  obtain ⟨sub,tight⟩ := mem_filter.mp hm
  have mq := mem_powerset.mp sub
  have largest (U) (hu : U ⊆ Q) (tu : (U.biUnion L).card = U.card) : U ⊆ M := by
    have h := hall (M ∩ U) (inter_subset_left.trans mq)
    have b : (M ∩ U).biUnion L ⊆ M.biUnion L ∩ U.biUnion L :=
      subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
        (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
    have ha := h.trans (card_le_card b)
    have hc := card_union_add_card_inter M U
    have hd := card_union_add_card_inter (M.biUnion L) (U.biUnion L)
    have eq : ((M ∪ U).biUnion L).card = (M ∪ U).card := by
      have hb := hall _ (union_subset mq hu)
      rw [union_biUnion] at hb ⊢
      omega
    exact union_eq_left.mp ((eq_of_subset_of_card_le subset_union_left
      (top _ (mem_filter.mpr ⟨mem_powerset.mpr (union_subset mq hu),eq⟩))).symm)
  have im : M.biUnion L = M.image g := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨t,ht,ass.2 t (mq ht)⟩
    rw [card_image_of_injOn (ass.1.mono (show (M : Set E) ⊆ Q from mq)),tight]
  refine ⟨M,mq,im,largest,fun d => ?_⟩
  rw [←im]
  have eq (U : Finset E) : (U.biUnion fun t => (L t).erase d) = (U.biUnion L).erase d := by
    ext
    simp only [mem_erase,mem_biUnion]
    grind
  constructor
  · rintro ⟨h,⟨inj,mem⟩,av⟩ hd
    have b : Assign (fun t => (L t).erase d) Q h :=
      ⟨inj,fun t ht => mem_erase.mpr ⟨av t ht,mem t ht⟩⟩
    have z := matchOn.mpr ⟨_,b⟩ M mq
    rw [eq] at z
    have := card_erase_add_one hd
    omega
  intro nd
  have good : ∀ U ⊆ Q, U.card ≤ (U.biUnion fun t => (L t).erase d).card := by
    intro U su
    rw [eq]
    have h := hall _ su
    by_cases m : d ∈ U.biUnion L
    · have n : (U.biUnion L).card ≠ U.card := fun e =>
        nd (biUnion_subset_biUnion_of_subset_left L (largest _ su e) m)
      have := card_erase_add_one m
      omega
    rwa [erase_eq_of_notMem m]
  obtain ⟨h,inj,mem⟩ := matchOn.mp good
  exact ⟨h,⟨inj,fun t ht => (mem_erase.mp (mem t ht)).2⟩,fun t ht => (mem_erase.mp (mem t ht)).1⟩

theorem extend_iff [DecidableEq E] (hh : h ∈ Y) :
    (∃ f, Assign L Y f) ↔ ∃ d ∈ L h, Spares L (Y.erase h) d := by
  constructor
  · rintro ⟨f,inj,m⟩
    exact ⟨f h,m h hh,f,⟨inj.mono (erase_subset _ _),fun _ w => m _ (mem_erase.mp w).2⟩,
      fun _ w e => (mem_erase.mp w).1 (inj (mem_erase.mp w).2 hh e)⟩
  rintro ⟨d,hd,f,ass,av⟩
  refine ⟨fun i => if i = h then d else f i,?_,?_⟩
  · intro i hi j hj e
    dsimp only at e
    split_ifs at e with a b b
    · exact a.trans b.symm
    · exact (av j (mem_erase.mpr ⟨b,hj⟩) e.symm).elim
    · exact (av i (mem_erase.mpr ⟨a,hi⟩) e).elim
    exact ass.1 (mem_erase.mpr ⟨a,hi⟩) (mem_erase.mpr ⟨b,hj⟩) e
  intro i hi
  dsimp only
  split
  next a => exact a.symm ▸ hd
  next a => exact ass.2 i (mem_erase.mpr ⟨a,hi⟩)

theorem block [DecidableEq E] (hh : h ∈ Y) (ass : Assign L (Y.erase h) g) :
    ∃ M ⊆ Y.erase h, (M.biUnion L).card = M.card ∧
      (∀ U ⊆ Y.erase h, (U.biUnion L).card = U.card → U ⊆ M) ∧
      (∀ f, Assign L (Y.erase h) f → M.biUnion L = M.image f) ∧
      ((∃ f, Assign L Y f) ↔ (L h \ M.biUnion L).Nonempty) := by
  let _ : Nonempty V := ⟨g h⟩
  obtain ⟨M,sub,eq,large,sp⟩ := oneBlock ass
  have ts : (M.biUnion L).card = M.card := by
    rw [eq,card_image_of_injOn (ass.1.mono (show (M : Set E) ⊆ Y.erase h from sub))]
  refine ⟨M,sub,ts,large,fun f a => ?_,?_⟩
  · symm
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,m,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨i,m,a.2 i (sub m)⟩
    rw [ts,card_image_of_injOn (a.1.mono (show (M : Set E) ⊆ Y.erase h from sub))]
  rw [extend_iff hh,eq]
  exact ⟨fun ⟨d,m,s⟩ => ⟨d,mem_sdiff.mpr ⟨m,(sp d).mp s⟩⟩,fun ⟨d,v⟩ =>
    ⟨d,(mem_sdiff.mp v).1,(sp d).mpr (mem_sdiff.mp v).2⟩⟩

noncomputable def gap (L : E → Finset V) (Y : Finset E) (N : Finset V) :=
  Y.powerset.sup fun X => X.card - (X.biUnion L \ N).card

theorem gap_le : gap L Y N ≤ u ↔
    ∀ X ⊆ Y, X.card ≤ (X.biUnion L \ N).card + u := by
  simp only [gap,Finset.sup_le_iff,mem_powerset]
  constructor <;> intro z X s <;> have := z X s <;> omega

theorem gap_zero : gap L Y ∅ = 0 ↔ ∀ X ⊆ Y, X.card ≤ (X.biUnion L).card := by
  rw [← Nat.le_zero, gap_le]
  simp only [sdiff_empty,add_zero]

theorem Assign.cost (b : Assign L Y g) (N : Finset V) :
    gap L Y N ≤ (N ∩ Y.image g).card := by
  refine gap_le.mpr fun X sub => ?_
  have a : X.image g ⊆ X.biUnion L \ N ∪ (N ∩ Y.image g) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases n : g i ∈ N
    · exact mem_union_right _ (mem_inter.mpr ⟨n,mem_image_of_mem _ (sub hi)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,b.2 _ (sub hi)⟩,n⟩)
  have d := (card_le_card a).trans (card_union_le _ _)
  rwa [card_image_of_injOn (b.1.mono (show (X : Set E) ⊆ Y from sub))] at d

theorem budget [Nonempty V] :
    (∃ f, Assign L Y f ∧ (N ∩ Y.image f).card ≤ u) ↔
      gap L Y ∅ = 0 ∧ gap L Y N ≤ u := by
  constructor
  · rintro ⟨f,b,le⟩
    exact ⟨gap_zero.mpr (matchOn.mpr ⟨f,b⟩),(b.cost N).trans le⟩
  rintro ⟨hall,free⟩
  let R := range (N.card-u)
  let P := Y.disjSum R
  let F : E ⊕ ℕ → Finset V := Sum.elim L (fun _ => N)
  have ok : ∀ X ⊆ P, X.card ≤ (X.biUnion F).card := by
    intro X sub
    obtain ⟨s,t⟩ := subset_disjSum.mp sub
    have c : X.toLeft.card + X.toRight.card = X.card := card_toLeft_add_card_toRight
    have m : X.toLeft.biUnion L ⊆ X.biUnion F := by
      intro w a
      obtain ⟨i,l,v⟩ := mem_biUnion.mp a
      exact mem_biUnion.mpr ⟨Sum.inl i,mem_toLeft.mp l,v⟩
    by_cases b : X.toRight.Nonempty
    · obtain ⟨d,hd⟩ := b
      have := card_pos.mpr (show X.toRight.Nonempty from ⟨d,hd⟩)
      have n : N ⊆ X.biUnion F := fun _ hw => mem_biUnion.mpr ⟨Sum.inr d,mem_toRight.mp hd,hw⟩
      have z := card_le_card (union_subset (show X.toLeft.biUnion L \ N ⊆ X.biUnion F from sdiff_subset.trans m) n)
      rw [card_union_of_disjoint sdiff_disjoint] at z
      have le := gap_le.mp free _ s
      have r := card_le_card t
      rw [show R = range (N.card-u) from rfl,card_range] at r
      omega
    rw [not_nonempty_iff_eq_empty.mp b,card_empty] at c
    have := (gap_zero.mp hall _ s).trans (card_le_card m)
    omega
  obtain ⟨f,inj,a⟩ := matchOn.mp ok
  let q := fun i => f (Sum.inl i)
  have l (i) (hi : i ∈ Y) : Sum.inl i ∈ P := by simp [P,hi]
  have r (i) (hi : i ∈ R) : Sum.inr i ∈ P := by simp [P,hi]
  have use : Assign L Y q :=
    ⟨fun _ hi _ hj e => Sum.inl.inj (inj (l _ hi) (l _ hj) e),fun i hi => a _ (l i hi)⟩
  have room : R.card ≤ (N \ Y.image q).card := by
    apply card_le_card_of_injOn (fun i => f (.inr i))
    · intro i hi
      refine mem_sdiff.mpr ⟨a _ (r _ hi),?_⟩
      intro v
      obtain ⟨j,m,e⟩ := mem_image.mp v
      cases inj (l j m) (r _ hi) e
    exact fun _ hi _ hj e => Sum.inr.inj (inj (r _ hi) (r _ hj) e)
  rw [show R = range (N.card-u) from rfl,card_range] at room
  have := card_sdiff_add_card_inter N (Y.image q)
  exact ⟨q,use,by omega⟩


theorem price_cut : (gap L Y ∅ = 0 ∧ gap L Y N ≤ u) ↔
    ∀ X ⊆ Y, X.card ≤ (X.biUnion L \ N).card + min u (X.biUnion L ∩ N).card := by
  rw [gap_zero,gap_le]
  constructor
  · rintro ⟨a,b⟩ X s
    have := card_sdiff_add_card_inter (X.biUnion L) N
    have := a X s
    have := b X s
    omega
  intro z
  constructor <;> intro X s <;> have := card_sdiff_add_card_inter (X.biUnion L) N <;>
    have := z X s <;> omega

theorem near [DecidableEq E] (b : Assign L (Y.erase h) g) (N : Finset V) :
    gap L Y N ≤ (N ∩ (Y.erase h).image g).card + 1 := by
  refine gap_le.mpr fun X sub => ?_
  have a := gap_le.mp (b.cost N) (X.erase h) (erase_subset_erase h sub)
  have l := card_le_card (sdiff_subset_sdiff
    (biUnion_subset_biUnion_of_subset_left L (erase_subset h X)) (Subset.rfl (s := N)))
  have := card_le_card (show X ⊆ insert h (X.erase h) from by
    intro i m
    by_cases e : i = h
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨e,m⟩)))
  have := card_insert_le h (X.erase h)
  omega

/-- The new matching can be chosen to retain every old site. -/
theorem retain [DecidableEq E] (hh : h ∈ Y) (b : Assign L (Y.erase h) g) (full : ∃ f, Assign L Y f) :
    ∃ f, Assign L Y f ∧ (Y.erase h).image g ⊆ Y.image f ∧
      ∀ N : Finset V, (N ∩ Y.image f).card ≤ (N ∩ (Y.erase h).image g).card + 1 := by
  let _ : Nonempty V := ⟨g h⟩
  let P := (Y.erase h).image g
  let N := Y.biUnion L \ P
  have a : N ∩ P = ∅ := disjoint_iff_inter_eq_empty.mp sdiff_disjoint
  have z := near b N
  change gap L Y N ≤ (N ∩ P).card + 1 at z
  rw [a,card_empty] at z
  obtain ⟨f,d,c⟩ := budget.mpr ⟨gap_zero.mpr (matchOn.mpr full),z⟩
  have t : Y.image f \ P ⊆ N ∩ Y.image f := by
    intro x hx
    obtain ⟨w,no⟩ := mem_sdiff.mp hx
    obtain ⟨i,m,rfl⟩ := mem_image.mp w
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,m,d.2 i m⟩,no⟩,mem_image_of_mem _ m⟩
  have v := (card_le_card t).trans c
  have e := card_sdiff_add_card_inter (Y.image f) P
  have w : P.card + 1 = (Y.image f).card := by
    unfold P
    rw [card_image_of_injOn b.1,card_image_of_injOn d.1,card_erase_add_one hh]
  have s := eq_of_subset_of_card_le (show Y.image f ∩ P ⊆ P from inter_subset_right) (by omega)
  refine ⟨f,d,fun _ m => (mem_inter.mp (s.symm ▸ (show _ ∈ P from m))).1,fun U => ?_⟩
  have le : U ∩ Y.image f ⊆ (U ∩ P) ∪ (Y.image f \ P) := by
    intro x hx
    obtain ⟨a1,a2⟩ := mem_inter.mp hx
    by_cases px : x ∈ P
    · exact mem_union_left _ (mem_inter.mpr ⟨a1,px⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨a2,px⟩)
  exact (card_le_card le).trans ((card_union_le _ _).trans (Nat.add_le_add_left v _))
end BurrBudget
