import More
/-!
# Allocating rows in disjoint stars

Research by @rafajero. The host graph is used only via a row-column
incidence relation. All cardinalities are finite.
-/
open Finset SimpleGraph
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Patch LKS.Growing
namespace LKS.Orchard
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

/-- Extend a partially prescribed injection with no change on K. -/
lemma complete {K A : Finset W} {U : Finset V} {f : W → V}
    (v : V) (ks : K ⊆ A) (fi : Set.InjOn f ↑K) (fu : K.image f ⊆ U)
    (eq : U.card = A.card) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ ∀ t ∈ K, g t = f t := by
  obtain ⟨h,hi,hu,_⟩ := place_block v (Subset.refl (A \ K)) (Subset.refl (U \ K.image f))
    (by rw [card_sdiff_of_subset ks,card_sdiff_of_subset fu,card_image_of_injOn fi,eq])
    (by rw [card_sdiff_of_subset ks,card_sdiff_of_subset fu,card_image_of_injOn fi,eq])
  let g (x : W) := if x ∈ K then f x else h x
  have nh (t) (ht : t ∈ A) (nt : t ∉ K) : h t ∈ U \ K.image f :=
    hu ▸ mem_image_of_mem h (mem_sdiff.mpr ⟨ht,nt⟩)
  have gi : Set.InjOn g ↑A := by
    intro x hx y hy e
    unfold g at e
    split_ifs at e with a b b
    · exact fi a b e
    · exact ((mem_sdiff.mp (nh y hy b)).2 (e ▸ mem_image_of_mem f a)).elim
    · exact ((mem_sdiff.mp (nh x hx a)).2 (e.symm ▸ mem_image_of_mem f b)).elim
    exact hi (mem_sdiff.mpr ⟨hx,a⟩) (mem_sdiff.mpr ⟨hy,b⟩) e
  refine ⟨g,gi,eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn gi,eq]),fun t ht => if_pos ht⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  unfold g
  split
  next a => exact fu (mem_image_of_mem f a)
  next a => exact (mem_sdiff.mp (nh x hx a)).1

/-- A directed cut keeps at least one quarter of the pairs. -/
lemma cut {P A : Finset W} (l c : W → W)
    (sub : ∀ t ∈ P, l t ∈ A ∧ c t ∈ A ∧ l t ≠ c t) (sz : 2 ≤ A.card) :
    ∃ Q ⊆ P, P.card ≤ Q.card*4 ∧ ∀ x ∈ Q, ∀ y ∈ Q, l x ≠ c y := by
  let R (t : W) (X : Finset W) := l t ∈ X ∧ c t ∉ X
  obtain ⟨S,_,mx⟩ := exists_max_image A.powerset
    (fun X => (P.filter fun t => R t X).card) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  let Q := P.filter fun t => R t S
  refine ⟨Q,filter_subset _ _,?_,?_⟩
  · have cnt : P.card*2^(A.card-2) ≤ A.powerset.card*Q.card := by
      apply card_mul_le_card_mul R
      · intro t ht
        obtain ⟨a,b,e⟩ := sub t ht
        let L := (A.erase (l t)).erase (c t)
        have cl : L.card = A.card-2 := by
          unfold L
          rw [card_erase_of_mem (mem_erase.mpr ⟨e.symm,b⟩),card_erase_of_mem a]
          omega
        have ll : L ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
        have free (X) (hx : X ∈ L.powerset) : l t ∉ X ∧ c t ∉ X := by
          have u := mem_powerset.mp hx
          exact ⟨fun h => (mem_erase.mp (mem_erase.mp (u h)).2).1 rfl,
            fun h => (mem_erase.mp (u h)).1 rfl⟩
        let f := fun X : Finset W => insert (l t) X
        have fi : Set.InjOn f ↑L.powerset := by
          intro X hx Y hy eq
          have := congrArg (fun Z : Finset W => Z.erase (l t)) eq
          simpa [f,free _ hx,free _ hy] using this
        have inc : L.powerset.image f ⊆ bipartiteAbove R A.powerset t := by
          intro X hx
          obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
          rw [mem_bipartiteAbove]
          exact ⟨mem_powerset.mpr (insert_subset_iff.mpr
            ⟨a,(mem_powerset.mp hy).trans ll⟩),mem_insert_self _ _,
            fun h => (free Y hy).2 ((mem_insert.mp h).resolve_left e.symm)⟩
        have := card_le_card inc
        rwa [card_image_of_injOn fi,card_powerset,cl] at this
      exact mx
    rw [card_powerset,show 2^A.card = 2^(A.card-2)*4 by
      calc
        2^A.card = 2^(A.card-2+2) := by rw [Nat.sub_add_cancel sz]
        _ = _ := by rw [pow_add]; rfl] at cnt
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(A.card-2) by exact Nat.pow_pos (by decide))
    rw [Nat.mul_comm _ Q.card,← Nat.mul_assoc Q.card] at cnt
    simpa only [Nat.mul_comm 4 _,Nat.mul_assoc] using cnt
  intro x hx y hy eq
  exact (mem_filter.mp hy).2.2 (eq ▸ (mem_filter.mp hx).2.1)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Remove a subfamily of maximum Hall deficiency with multiplicity r.
The discarded columns have no neighbours in the residual row set. -/
lemma clear (G : SimpleGraph V) [DecidableRel G.Adj] (Y C : Finset V) (r : ℕ)
    (space : C.card*r < Y.card) :
    ∃ i ∈ Y, ∀ J ⊆ C, (∀ w ∈ J, G.Adj i w) →
      J.card*r ≤ (J.biUnion fun w => Y.filter fun u => G.Adj u w).card := by
  let F (w) := Y.filter fun u => G.Adj u w
  obtain ⟨Z,hz,m⟩ := exists_max_image C.powerset
    (fun J => J.card*r+(Y.card-(J.biUnion F).card)) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have sub (J : Finset V) : J.biUnion F ⊆ Y := by
    intro x hx
    obtain ⟨t,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have zc := mem_powerset.mp hz
  have cy := card_le_card (sub Z)
  have b := m ∅ (mem_powerset.mpr (empty_subset _))
  simp only [biUnion_empty,card_empty,zero_mul,zero_add,Nat.sub_zero] at b
  have mc := Nat.mul_le_mul_right r (card_le_card zc)
  obtain ⟨i,hi,no⟩ := not_subset.mp (show ¬Y ⊆ Z.biUnion F from fun h => by
    have := card_le_card h; omega)
  refine ⟨i,hi,?_⟩
  intro J jc adj
  have dis : Disjoint Z J := Finset.disjoint_left.mpr fun t h j =>
    no (mem_biUnion.mpr ⟨t,h,mem_filter.mpr ⟨hi,adj t j⟩⟩)
  have q := m (Z ∪ J) (mem_powerset.mpr (union_subset zc jc))
  rw [card_union_of_disjoint dis,Nat.add_mul,union_biUnion] at q
  have := card_union_le (Z.biUnion F) (J.biUnion F)
  change _ ≤ (J.biUnion F).card
  omega

end LKS.Orchard

/-!
# Disjoint reservations for a star
Research by @rafajero.
-/
open Finset SimpleGraph
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Orchard
namespace LKS.Supply
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

/-- Extend a placement on K by a list of distinct fresh prescribed images. -/
lemma install {A K : Finset W} {U : Finset V} {f : W → V}
    {ι : Type*} [Fintype ι] {x : ι → W} {y : ι → V}
    (v : V) (ks : K ⊆ A) (fi : Set.InjOn f ↑A) (fu : A.image f = U)
    (xi : Function.Injective x) (yi : Function.Injective y)
    (xa : ∀ j, x j ∈ A \ K) (yu : ∀ j, y j ∈ U \ K.image f) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      (∀ t ∈ K, g t = f t) ∧ ∀ j, g (x j) = y j := by
  classical
  let L := K ∪ univ.image x
  let h : W → V := Function.extend x y f
  have fixed (t) (tk : t ∈ K) : h t = f t := by
    have n : ¬∃ j, x j = t := by
      rintro ⟨j,rfl⟩
      exact (mem_sdiff.mp (xa j)).2 tk
    simp [h,n]
  have add (j) : h (x j) = y j := xi.extend_apply _ _ _
  have cases' (t) (tL : t ∈ L) : t ∈ K ∨ ∃ j, x j = t :=
    (mem_union.mp tL).imp_right fun h => by obtain ⟨j,_,e⟩ := mem_image.mp h; exact ⟨j,e⟩
  have la : L ⊆ A := by
    intro t ht
    rcases cases' _ ht with k|⟨j,rfl⟩
    · exact ks k
    exact (mem_sdiff.mp (xa j)).1
  have hi : Set.InjOn h ↑L := by
    intro t ht s hs eq
    rcases cases' _ ht with k|⟨j,rfl⟩ <;> rcases cases' _ hs with m|⟨r,rfl⟩
    · exact fi (ks k) (ks m) (by rwa [fixed _ k,fixed _ m] at eq)
    · rw [fixed _ k,add] at eq
      exact ((mem_sdiff.mp (yu r)).2 (mem_image.mpr ⟨_,k,eq⟩)).elim
    · rw [add,fixed _ m] at eq
      exact ((mem_sdiff.mp (yu j)).2 (mem_image.mpr ⟨_,m,eq.symm⟩)).elim
    rw [add,add] at eq
    exact congrArg x (yi eq)
  have hu : L.image h ⊆ U := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    rcases cases' _ ht with k|⟨j,rfl⟩
    · rw [fixed _ k,← fu]
      exact mem_image_of_mem f (ks k)
    rw [add]
    exact (mem_sdiff.mp (yu j)).1
  obtain ⟨g,gi,gu,gh⟩ := complete v la hi hu (fu ▸ card_image_of_injOn fi)
  exact ⟨g,gi,gu,fun t k => (gh _ (mem_union_left _ k)).trans (fixed _ k),
    fun j => (gh _ (mem_union_right _ (mem_image_of_mem x (mem_univ j)))).trans (add j)⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Distinct reserves for d copies of each selected column, excluding the centre. -/
lemma slots {D Y : Finset V} {d : ℕ} {i : V}
    (many : ∀ J ⊆ D, J.card*(d+1) ≤ (J.biUnion fun w => Y.filter fun u => G.Adj u w).card) :
    ∃ y : ↥D × Fin d → V, Function.Injective y ∧
      ∀ j, y j ∈ Y.erase i ∧ G.Adj (y j) j.1.val := by
  classical
  let F (j : ↥D × Fin d) := (Y.erase i).filter fun u => G.Adj u j.1.val
  suffices ∃ y, Function.Injective y ∧ ∀ j, y j ∈ F j by
    obtain ⟨y,a,b⟩ := this
    exact ⟨y,a,fun j => mem_filter.mp (b j)⟩
  apply (all_card_le_biUnion_card_iff_existsInjective' F).mp
  intro S
  by_cases z : S = ∅
  · simp [z]
  let J := S.image (fun j => j.1.val)
  have jd : J ⊆ D := by
    intro w hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact j.1.property
  have sz : S.card ≤ J.card*d := by
    let p := fun j : ↥D × Fin d => (j.1.val,j.2)
    have inj : Function.Injective p := fun a b h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd V (Fin d)) h)
    have inc : S.image p ⊆ J ×ˢ (univ : Finset (Fin d)) := by
      intro u h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨mem_image_of_mem _ hj,mem_univ _⟩
    simpa only [card_image_of_injective S inj,card_product,card_univ,Fintype.card_fin]
      using card_le_card inc
  have inc : (J.biUnion fun w => Y.filter fun u => G.Adj u w) ⊆ insert i (S.biUnion F) := by
    intro u hu
    obtain ⟨w,hw,h⟩ := mem_biUnion.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    obtain ⟨uy,adj⟩ := mem_filter.mp h
    by_cases e : u = i
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_erase.mpr ⟨e,uy⟩,adj⟩⟩)
  have a := (many J jd).trans ((card_le_card inc).trans (card_insert_le _ _))
  rw [Nat.mul_add,mul_one] at a
  have : 0 < J.card := card_pos.mpr ((nonempty_iff_ne_empty.mpr z).image _)
  omega

def Hit (G : SimpleGraph V) (N : W → Finset W) (P : Finset W) (d : ℕ) (f : W → V) (w : V) :=
  ∃ I ⊆ P, d ≤ I.card ∧ ∀ t ∈ I, ∀ x ∈ N t, G.Adj (f x) w

/-- A star can serve all active neighbours of its centre or exhaust
the available groups of d leaves. The leaf rows may be preassigned elsewhere. -/
theorem star {A K S : Finset W} {C U : Finset V} {f : W → V} {d q : ℕ}
    (N : W → Finset W) (l : W → W) (x : W)
    (ks : K ⊆ A) (fi : Set.InjOn f ↑A) (fu : A.image f = U)
    (space : C.card*(d+1) < (U \ K.image f).card)
    (xc : x ∈ A \ K) (ls : ∀ t ∈ S, l t ∈ A \ K ∧ l t ≠ x ∧ N t = {x,l t})
    (li : Set.InjOn l ↑S) (en : q*d ≤ S.card) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ (∀ t ∈ K, g t = f t) ∧
      ∃ D ⊆ C, (∀ w ∈ D, Hit G N S d g w) ∧
        (q ≤ D.card ∨ ∀ w ∈ C, G.Adj (g x) w → w ∈ D) := by
  let Y := U \ K.image f
  obtain ⟨i,iy,good⟩ := clear G Y C (d+1) space
  let Z := C.filter (fun w => G.Adj i w)
  obtain ⟨D,dz,cd⟩ := exists_subset_card_eq (min_le_right q Z.card)
  have dc : D ⊆ C := dz.trans (filter_subset _ _)
  obtain ⟨y,yi,yh⟩ := slots (G := G) (i := i) (d := d) (D := D) (Y := Y)
    (fun J jd => good J (jd.trans dc) (fun w hw => (mem_filter.mp (dz (jd hw))).2))
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := ↥D × Fin d) (β := ↥S)
    (by rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_fin,cd]
        exact (Nat.mul_le_mul_right d (min_le_left _ _)).trans en)
  let X (a : ↥D × Fin d) := l (j a).val
  have xi : Function.Injective X := fun _ _ eq =>
    j.injective (Subtype.ext (li (j _).property (j _).property eq))
  have ys : {i} ⊆ (A \ K).image f := by
    apply singleton_subset_iff.mpr
    obtain ⟨u,m⟩ := mem_sdiff.mp iy
    rw [← fu] at u
    obtain ⟨t,ht,rfl⟩ := mem_image.mp u
    exact mem_image_of_mem f (mem_sdiff.mpr ⟨ht,fun k => m (mem_image_of_mem f k)⟩)
  obtain ⟨h,hi,hu,hk,hx⟩ := refit i ks (singleton_subset_iff.mpr (mem_sdiff.mp xc).1)
    fi fu ys (by have := card_le_card (sdiff_subset (s := {x}) (t := K)); simpa using this)
  have ix : h x = i := mem_singleton.mp (hx x (mem_sdiff.mpr ⟨mem_singleton_self _,(mem_sdiff.mp xc).2⟩))
  obtain ⟨g,gi,gu,gk,gj⟩ := install i (insert_subset_iff.mpr ⟨(mem_sdiff.mp xc).1,ks⟩)
    hi hu xi yi (by
      intro a
      obtain ⟨p,n,_⟩ := ls _ (j a).property
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,fun r =>
        (mem_sdiff.mp p).2 ((mem_insert.mp r).resolve_left n)⟩) (by
      intro a
      obtain ⟨o,r⟩ := mem_erase.mp (yh a).1
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp r).1,?_⟩
      intro bad
      obtain ⟨u,mem,e⟩ := mem_image.mp bad
      rcases mem_insert.mp mem with rfl|m
      · exact o (e.symm.trans ix)
      exact (mem_sdiff.mp r).2 (mem_image.mpr ⟨u,m,(hk _ m).symm.trans e⟩))
  have gx := (gk _ (mem_insert_self _ _)).trans ix
  refine ⟨g,gi,gu,fun t h => (gk _ (mem_insert_of_mem h)).trans (hk t h),D,dc,?_,?_⟩
  · intro w hw
    let t (r : Fin d) := (j (⟨w,hw⟩,r)).val
    have ti : Function.Injective t := fun _ _ e =>
      congrArg Prod.snd (j.injective (Subtype.ext e))
    refine ⟨univ.image t,?_,by rw [card_image_of_injective _ ti,card_univ,Fintype.card_fin],?_⟩
    · intro z hz
      obtain ⟨r,_,rfl⟩ := mem_image.mp hz
      exact (j _).property
    intro z hz u uh
    obtain ⟨r,_,rfl⟩ := mem_image.mp hz
    rw [(ls _ (j (⟨w,hw⟩,r)).property).2.2] at uh
    rcases mem_insert.mp uh with rfl|b
    · rw [gx]; exact (mem_filter.mp (dz hw)).2
    rw [mem_singleton.mp b]
    change G.Adj (g (X (⟨w,hw⟩,r))) w
    rw [gj]
    exact (yh _).2
  by_cases a : q ≤ D.card
  · exact .inl a
  have eq : D = Z := eq_of_subset_of_card_le dz (by omega)
  right
  intro w hw h
  rw [gx] at h
  exact eq.symm ▸ mem_filter.mpr ⟨hw,h⟩

end LKS.Supply

/-!
# Serving all but d exceptional columns
Research by @rafajero.
-/
open Finset SimpleGraph
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Orchard LKS.Supply
namespace LKS.Groups
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

/-- Take a whole fibre of size at least m, or a union of smaller fibres
of total size at least m and less than 2m. -/
lemma group {P : Finset W} (c : W → W) {m : ℕ} (p : 0 < m) (en : m ≤ P.card) :
    ∃ S ⊆ P, m ≤ S.card ∧ (∀ t ∈ S, ∀ u ∈ P \ S, c t ≠ c u) ∧
      (S.card < 2*m ∨ ∃ x, ∀ t ∈ S, c t = x) := by
  let F (x) := P.filter fun t => c t = x
  by_cases q : ∃ x, m ≤ (F x).card
  · obtain ⟨x,h⟩ := q
    refine ⟨_,filter_subset _ _,h,?_,.inr ⟨x,fun _ ht => (mem_filter.mp ht).2⟩⟩
    intro t ht u hu e
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,e.symm.trans (mem_filter.mp ht).2⟩)
  push Not at q
  let family := P.powerset.filter fun S =>
    S.card < m ∧ ∀ t ∈ S, ∀ u ∈ P \ S, c t ≠ c u
  have z : (∅ : Finset W) ∈ family := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simpa using p,by simp⟩
  obtain ⟨I,h,mx⟩ := exists_max_image family card ⟨_,z⟩
  obtain ⟨ii,sm,iso⟩ := mem_filter.mp h
  have ip := mem_powerset.mp ii
  obtain ⟨x,hx,xn⟩ := not_subset.mp (show ¬P ⊆ I from fun s => by have := card_le_card s; omega)
  let S := I ∪ F (c x)
  have sp : S ⊆ P := union_subset ip (filter_subset _ _)
  have sep (t) (ht : t ∈ S) (u) (hu : u ∈ P \ S) (e : c t = c u) : False := by
    obtain ⟨up,no⟩ := mem_sdiff.mp hu
    rcases mem_union.mp ht with a|a
    · exact iso t a u (mem_sdiff.mpr ⟨up,fun i => no (mem_union_left _ i)⟩) e
    exact no (mem_union_right _ (mem_filter.mpr ⟨up,e.symm.trans (mem_filter.mp a).2⟩))
  have lt : I.card < S.card := card_lt_card
    ⟨subset_union_left,fun b => xn (b (mem_union_right _ (mem_filter.mpr ⟨hx,rfl⟩)))⟩
  refine ⟨S,sp,?_,sep,.inl ?_⟩
  · by_contra! bad
    exact lt.not_ge (mx S (mem_filter.mpr ⟨mem_powerset.mpr sp,bad,sep⟩))
  exact (card_union_le _ _).trans_lt (by have := q (c x); omega)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq W] [DecidableEq V] [DecidableRel G.Adj] in
lemma transport {N : W → Finset W} {S P : Finset W} {f g : W → V} {d : ℕ} {w : V}
    (h : Hit G N S d f w) (sp : S ⊆ P) (eq : ∀ t ∈ S, ∀ x ∈ N t, g x = f x) :
    Hit G N P d g w := by
  obtain ⟨I,a,b,c⟩ := h
  exact ⟨I,a.trans sp,b,fun t ht x hx => by rw [eq t (a ht) x hx]; exact c _ ht _ hx⟩

variable [Fintype V]
theorem serve (N : W → Finset W) (l c : W → W) {A K P : Finset W} {C U : Finset V}
    {f : W → V} {d : ℕ} (pos : 0 < d)
    (ks : K ⊆ A) (fi : Set.InjOn f ↑A) (fu : A.image f = U)
    (pairs : ∀ t ∈ P, N t = {c t,l t} ∧ N t ⊆ A \ K)
    (sep : ∀ t ∈ P, ∀ u ∈ P, l t ≠ c u) (li : Set.InjOn l ↑P)
    (out : C ⊆ Uᶜ) (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d)
    (many : C.card*(2*d) < P.card) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ (∀ t ∈ K, g t = f t) ∧
      ∃ D ⊆ C, C.card ≤ D.card+d ∧ ∀ w ∈ D, Hit G N P d g w := by
  classical
  by_cases done : C.card ≤ d
  · exact ⟨f,fi,fu,fun _ _ => rfl,∅,empty_subset _,by simpa using done,by simp⟩
  have ca (t) (ht : t ∈ P) : c t ∈ A \ K ∧ l t ∈ A \ K := by
    have a := (pairs _ ht).2
    rw [(pairs _ ht).1,insert_subset_iff,singleton_subset_iff] at a
    exact a
  let Y := U \ K.image f
  have space : C.card*(2*d) < Y.card := by
    have p : P.image l ⊆ A \ K := by
      intro x h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact (ca t ht).2
    have r := card_le_card p
    rw [card_image_of_injOn li,card_sdiff_of_subset ks] at r
    have sub : K.image f ⊆ U := fu ▸ image_mono f ks
    have eq : U.card = A.card := fu ▸ card_image_of_injOn fi
    unfold Y
    rw [card_sdiff_of_subset sub,card_image_of_injOn (fi.mono (show (↑K : Set W) ⊆ ↑A from ks)),eq]
    omega
  have enough : d ≤ P.card := by
    have := Nat.mul_le_mul_right (2*d) (show 1 ≤ C.card by omega)
    omega
  obtain ⟨S,sp,ds,dis,block⟩ := group c pos enough
  have missed (i) (iu : i ∈ U) : C.card ≤ (C.filter fun w => G.Adj i w).card+d := by
    have a : C \ (C.filter fun w => G.Adj i w) ⊆ Uᶜ \ G.neighborFinset i := by
      intro w hw
      obtain ⟨wc,n⟩ := mem_sdiff.mp hw
      exact mem_sdiff.mpr ⟨out wc,fun h => n (mem_filter.mpr ⟨wc,(G.mem_neighborFinset _ _).mp h⟩)⟩
    have := (card_le_card a).trans (cap i iu)
    have := card_sdiff_add_card_eq_card (filter_subset (fun w => G.Adj i w) C)
    omega
  have step : ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ (∀ t ∈ K, g t = f t) ∧
      ∃ D ⊆ C, (∀ w ∈ D, Hit G N S d g w) ∧
        (C.card ≤ D.card+d ∨ S.card ≤ D.card*(2*d)) := by
    rcases block with small|⟨x,same⟩
    · obtain ⟨i,iy,ok⟩ := clear G Y C (2*d) space
      have := missed i (mem_sdiff.mp iy).1
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (C.filter fun w => G.Adj i w).card by omega)
      obtain ⟨wc,iw⟩ := mem_filter.mp hw
      have num := ok {w} (singleton_subset_iff.mpr wc) (by simpa using iw)
      rw [card_singleton,one_mul,singleton_biUnion] at num
      obtain ⟨I,ss,di⟩ := exists_subset_card_eq ds
      let L := Y.filter fun u => G.Adj u w
      let X := I.biUnion N
      have sub : X ⊆ A \ K := by
        intro t h
        obtain ⟨y,hy,a⟩ := mem_biUnion.mp h
        exact (pairs _ (sp (ss hy))).2 a
      have sz : X.card ≤ I.card*2 := by
        apply card_biUnion_le_card_mul
        intro t ht
        rw [(pairs t (sp (ss ht))).1]
        exact (card_insert_le _ _).trans (by rw [card_singleton])
      have ls : L ⊆ (A \ K).image f := by
        intro t ht
        obtain ⟨u,n⟩ := mem_sdiff.mp (mem_filter.mp ht).1
        rw [← fu] at u
        obtain ⟨x,hx,rfl⟩ := mem_image.mp u
        exact mem_image_of_mem f (mem_sdiff.mpr ⟨hx,fun k => n (mem_image_of_mem f k)⟩)
      obtain ⟨g,gi,gu,gk,hg⟩ := refit i ks (sub.trans sdiff_subset) fi fu ls
        ((card_le_card sdiff_subset).trans (sz.trans (by rw [di,Nat.mul_comm]; exact num)))
      refine ⟨g,gi,gu,gk,{w},singleton_subset_iff.mpr wc,?_,.inr (by rw [card_singleton,one_mul]; omega)⟩
      intro u hu
      rw [mem_singleton.mp hu]
      refine ⟨I,ss,di.ge,?_⟩
      intro t ht x hx
      have a : x ∈ X := mem_biUnion.mpr ⟨t,ht,hx⟩
      exact (mem_filter.mp (hg x (mem_sdiff.mpr ⟨a,(mem_sdiff.mp (sub a)).2⟩))).2
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by omega)
    have xc := (ca y (sp hy)).1
    rw [same _ hy] at xc
    let q := S.card/d
    obtain ⟨g,gi,gu,gk,D,dc,hd,hq⟩ := star (G := G) N l x ks fi fu
      ((Nat.mul_le_mul_left _ (show d+1 ≤ 2*d by omega)).trans_lt space)
      xc (S := S) (fun t ht => by
        rw [← same _ ht]
        exact ⟨(ca _ (sp ht)).2,sep _ (sp ht) _ (sp ht),(pairs _ (sp ht)).1⟩)
      (li.mono (show (↑S : Set W) ⊆ ↑P from sp)) (Nat.div_mul_le_self S.card d)
    refine ⟨g,gi,gu,gk,D,dc,hd,?_⟩
    rcases hq with hq|hq
    · right
      have a := Nat.mod_lt S.card pos
      have b := Nat.mod_add_div S.card d
      have u := Nat.mul_le_mul_left d hq
      have v := Nat.mul_le_mul_left d (show 1 ≤ S.card / d by exact Nat.div_pos ds pos)
      rw [Nat.mul_left_comm D.card, Nat.mul_comm D.card]
      omega
    left
    have h := missed (g x) (gu ▸ mem_image_of_mem g (mem_sdiff.mp xc).1)
    exact h.trans (Nat.add_le_add_right (card_le_card (show (C.filter fun w => G.Adj (g x) w) ⊆ D from
      fun w hw => hq _ (mem_filter.mp hw).1 (mem_filter.mp hw).2)) _)
  obtain ⟨g,gi,gu,gk,D,dc,hd,hq⟩ := step
  rcases hq with easy|paid
  · exact ⟨g,gi,gu,gk,D,dc,easy,fun w hw => transport (hd w hw) sp (fun _ _ _ _ => rfl)⟩
  let H := K ∪ S.biUnion N
  have ha : H ⊆ A := by
    refine union_subset ks ?_
    intro x hx
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp ((pairs _ (sp ht)).2 h)).1
  have free (u) (hu : u ∈ P \ S) : N u = {c u,l u} ∧ N u ⊆ A \ H := by
    obtain ⟨up,un⟩ := mem_sdiff.mp hu
    refine ⟨(pairs u up).1,?_⟩
    intro x hx
    obtain ⟨xa,nk⟩ := mem_sdiff.mp ((pairs _ up).2 hx)
    refine mem_sdiff.mpr ⟨xa,?_⟩
    intro mem
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp ((mem_union.mp mem).resolve_left nk)
    rw [(pairs u up).1,mem_insert,mem_singleton] at hx
    rw [(pairs t (sp ht)).1,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> rcases hx with e|e
    · exact dis _ ht _ hu e
    · exact sep _ up _ (sp ht) e.symm
    · exact sep _ (sp ht) _ up e
    exact un ((li (sp ht) up e) ▸ ht)
  have num : (C \ D).card*(2*d) < (P \ S).card := by
    have e := congrArg (· * (2*d)) (card_sdiff_add_card_eq_card dc)
    rw [Nat.add_mul] at e
    have := card_sdiff_add_card_eq_card sp
    omega
  have shr : (C \ D).card < C.card := by
    have := card_sdiff_add_card_eq_card dc
    by_contra! n
    rw [show D.card = 0 by omega,zero_mul] at paid
    omega
  obtain ⟨h,hi,hu,hg,L,ld,cl,hl⟩ := serve N l c pos ha gi gu free
    (fun _ a _ b => sep _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1)
    (li.mono (fun _ a => (mem_sdiff.mp a).1)) (sdiff_subset.trans out) cap num
  have dl : Disjoint D L := Finset.disjoint_left.mpr fun _ a b => (mem_sdiff.mp (ld b)).2 a
  refine ⟨h,hi,hu,fun t ht => (hg _ (mem_union_left _ ht)).trans (gk _ ht),D ∪ L,
    union_subset dc (ld.trans sdiff_subset),?_,?_⟩
  · rw [card_union_of_disjoint dl]
    have := card_sdiff_add_card_eq_card dc
    omega
  intro w hw
  rcases mem_union.mp hw with a|a
  · exact transport (hd w a) sp (fun t ht x hx =>
      hg _ (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,hx⟩)))
  exact transport (hl w a) sdiff_subset (fun _ _ _ _ => rfl)
termination_by C.card

end LKS.Groups

/-!
# Covering large Hall witnesses with a quadratic number of subdivisions
Research by @rafajero.
-/
open Finset SimpleGraph
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Growing LKS.Orchard LKS.Supply LKS.Groups
namespace LKS.Forest
variable {W V : Type*} [DecidableEq W] [DecidableEq V]
variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

omit [Fintype W] in
/-- Sampling 2d sets of one or two rows leaves at most 4d exceptions. -/
lemma sample {I A : Finset W} {d : ℕ} {U : Finset V} {f : W → V}
    (N : W → Finset W) (pos : 0 < d) (eq : I.card = 2*d)
    (sub : ∀ t ∈ I, N t ⊆ A) (small : ∀ t ∈ I, (N t).card ≤ 2)
    (fu : A.image f = U) (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d) :
    ∃ C ⊆ Uᶜ, C.card ≤ 4*d ∧ ∀ w ∈ Uᶜ \ C, Hit G N I d f w := by
  let F (t) := (N t).biUnion fun x => Uᶜ \ G.neighborFinset (f x)
  let C := Uᶜ.filter fun w => d ≤ (I.filter fun t => w ∈ F t).card
  have cnt : C.card*d ≤ I.card*(2*d) := by
    apply card_mul_le_card_mul (fun w t => w ∈ F t)
    · exact fun w h => (mem_filter.mp h).2
    intro t ht
    have b : (F t).card ≤ (N t).card*d := card_biUnion_le_card_mul _ _ _
      (fun x hx => cap _ (fu ▸ mem_image_of_mem f (sub t ht hx)))
    exact (card_le_card (show (C.filter fun w => w ∈ F t) ⊆ F t from
      fun _ h => (mem_filter.mp h).2)).trans (b.trans (Nat.mul_le_mul_right d (small _ ht)))
  rw [eq,← Nat.mul_assoc,Nat.mul_right_comm 2 d 2] at cnt
  refine ⟨C,filter_subset _ _,Nat.le_of_mul_le_mul_right cnt pos,?_⟩
  intro w hw
  obtain ⟨o,n⟩ := mem_sdiff.mp hw
  let D := I.filter fun t => w ∈ F t
  have low : ¬ d ≤ D.card := fun h => n (mem_filter.mpr ⟨o,h⟩)
  have := card_sdiff_add_card_eq_card (show D ⊆ I from filter_subset _ _)
  refine ⟨I \ D,sdiff_subset,by omega,?_⟩
  intro t ht x hx
  obtain ⟨ti,no⟩ := mem_sdiff.mp ht
  by_contra bad
  exact no (mem_filter.mpr ⟨ti,mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr
    ⟨o,fun h => bad ((G.mem_neighborFinset _ _).mp h)⟩⟩⟩)

omit [Fintype W] in
/-- A centre and the other, distinct, endpoints of a collection of stars.
Every outside column but at most d has d distinct witnessing edges. -/
theorem cover {P A : Finset W} {d : ℕ} {U : Finset V} {f : W → V}
    (N : W → Finset W) (l c : W → W) (pos : 0 < d)
    (fi : Set.InjOn f ↑A) (fu : A.image f = U)
    (pairs : ∀ t ∈ P, N t = {c t,l t} ∧ N t ⊆ A)
    (sep : ∀ t ∈ P, ∀ u ∈ P, l t ≠ c u) (li : Set.InjOn l ↑P)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d)
    (many : 12*(d*d)+3*d ≤ P.card) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      ∀ R : Finset V, (∀ w ∈ Uᶜ, Hit G N P d g w → w ∈ R) → Uᶜ.card ≤ R.card+d := by
  have ca (t) (ht : t ∈ P) : c t ∈ A ∧ l t ∈ A := by
    have a := (pairs _ ht).2
    rw [(pairs _ ht).1,insert_subset_iff,singleton_subset_iff] at a
    exact a
  obtain ⟨S,sp,sz,dis,block⟩ := group c (by omega : 0 < 2*d) (by omega : 2*d ≤ P.card)
  obtain ⟨I,is,ci⟩ := exists_subset_card_eq sz
  have ip := is.trans sp
  have dd := Nat.mul_le_mul_right d (show 1 ≤ d from pos)
  rw [one_mul] at dd
  by_cases giant : 4*(d*d)+3*d ≤ S.card
  · obtain ⟨x,same⟩ := block.resolve_left (by omega)
    let M := fun t => ({l t} : Finset W)
    have sub (t) (ht : t ∈ I) : M t ⊆ A := singleton_subset_iff.mpr (ca _ (ip ht)).2
    obtain ⟨C,out,cc,ok⟩ := sample M pos ci sub (by intro t _; simp [M]) fu cap
    let K := I.image l
    have ka : K ⊆ A := by
      intro u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      exact (ca _ (ip ht)).2
    have ck : K.card = 2*d := (card_image_of_injOn (li.mono
      (show (↑I : Set W) ⊆ ↑P from ip))).trans ci
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < S.card by omega)
    have xc : x ∈ A \ K := by
      rw [← same _ ht]
      refine mem_sdiff.mpr ⟨(ca _ (sp ht)).1,?_⟩
      intro h
      obtain ⟨u,hu,e⟩ := mem_image.mp h
      exact sep _ (ip hu) _ (sp ht) e
    have pa : P.card ≤ A.card := by
      have ps : P.image l ⊆ A := by
        intro u hu
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
        exact (ca _ ht).2
      simpa only [card_image_of_injOn li] using card_le_card ps
    have space : C.card*(d+1) < (U \ K.image f).card := by
      have eq : U.card = A.card := fu ▸ card_image_of_injOn fi
      rw [card_sdiff_of_subset (show K.image f ⊆ U from fu ▸ image_mono f ka),
        card_image_of_injOn (fi.mono (show (↑K : Set W) ⊆ ↑A from ka))]
      have b := Nat.mul_le_mul_right (d+1) cc
      rw [Nat.mul_assoc 4, Nat.mul_add d, mul_one] at b
      omega
    have enough : (C.card+1)*d ≤ (S \ I).card := by
      have b := Nat.mul_le_mul_right d cc
      rw [Nat.mul_assoc 4] at b
      rw [Nat.add_mul,one_mul,card_sdiff_of_subset is]
      omega
    have fresh (u) (hu : u ∈ S \ I) : l u ∈ A \ K ∧ l u ≠ x ∧ N u = {x,l u} := by
      obtain ⟨us,no⟩ := mem_sdiff.mp hu
      have up := sp us
      rw [← same _ us]
      refine ⟨mem_sdiff.mpr ⟨(ca _ up).2,?_⟩,sep _ up _ up,(pairs _ up).1⟩
      intro h
      obtain ⟨z,hz,e⟩ := mem_image.mp h
      exact no ((li (ip hz) up e) ▸ hz)
    obtain ⟨g,gi,gu,gk,D,dc,hd,hq⟩ := star (G := G) N l x ka fi fu space xc fresh
      (li.mono (fun _ a => sp (mem_sdiff.mp a).1)) enough
    have full := hq.resolve_left (by have := card_le_card dc; omega)
    refine ⟨g,gi,gu,?_⟩
    intro R hr
    have sub' : Uᶜ ∩ G.neighborFinset (g x) ⊆ R := by
      intro w hw
      obtain ⟨o,adj⟩ := mem_inter.mp hw
      have iw := (G.mem_neighborFinset _ _).mp adj
      apply hr w o
      by_cases wc : w ∈ C
      · exact transport (hd _ (full _ wc iw)) (sdiff_subset.trans sp) (fun _ _ _ _ => rfl)
      obtain ⟨J,ji,dj,hit⟩ := ok w (mem_sdiff.mpr ⟨o,wc⟩)
      refine ⟨J,ji.trans ip,dj,?_⟩
      intro u hu y hy
      rw [(pairs _ (ip (ji hu))).1,same _ (is (ji hu)),mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact iw
      rw [gk _ (mem_image_of_mem l (ji hu))]
      exact hit _ hu _ (mem_singleton_self _)
    have := cap (g x) (gu ▸ mem_image_of_mem g (mem_sdiff.mp xc).1)
    have := card_sdiff_add_card_inter Uᶜ (G.neighborFinset (g x))
    have := card_le_card sub'
    omega
  have sub (t) (ht : t ∈ I) : N t ⊆ A := (pairs _ (ip ht)).2
  obtain ⟨C,out,cc,ok⟩ := sample N pos ci sub (by
    intro t ht; rw [(pairs t (ip ht)).1]; exact (card_insert_le _ _).trans (by rw [card_singleton])) fu cap
  let K := I.biUnion N
  have ks : K ⊆ A := by
    intro u hu
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp hu
    exact sub _ ht h
  have free (u) (hu : u ∈ P \ S) : N u = {c u,l u} ∧ N u ⊆ A \ K := by
    obtain ⟨up,un⟩ := mem_sdiff.mp hu
    refine ⟨(pairs u up).1,?_⟩
    intro x hx
    refine mem_sdiff.mpr ⟨(pairs u up).2 hx,?_⟩
    intro mem
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp mem
    rw [(pairs u up).1,mem_insert,mem_singleton] at hx
    rw [(pairs t (ip ht)).1,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> rcases hx with e|e
    · exact dis _ (is ht) _ hu e
    · exact sep _ up _ (ip ht) e.symm
    · exact sep _ (ip ht) _ up e
    exact un ((li (ip ht) up e) ▸ is ht)
  have budget : C.card*(2*d) < (P \ S).card := by
    have b := Nat.mul_le_mul_right (2*d) cc
    rw [Nat.mul_assoc 4, Nat.mul_left_comm d 2] at b
    have := card_sdiff_add_card_eq_card sp
    omega
  obtain ⟨g,gi,gu,gk,D,dc,good,hd⟩ := serve N l c pos ks fi fu free
    (fun _ a _ b => sep _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1)
    (li.mono (fun _ a => (mem_sdiff.mp a).1)) out cap budget
  refine ⟨g,gi,gu,?_⟩
  intro R hr
  have rem : Uᶜ \ R ⊆ C \ D := by
    intro w hw
    obtain ⟨o,no⟩ := mem_sdiff.mp hw
    have n : ¬Hit G N P d g w := fun h => no (hr w o h)
    refine mem_sdiff.mpr ⟨?_,fun h => n (transport (hd _ h) sdiff_subset (fun _ _ _ _ => rfl))⟩
    by_contra a
    exact n (transport (ok w (mem_sdiff.mpr ⟨o,a⟩)) ip (fun t ht x hx =>
      gk _ (mem_biUnion.mpr ⟨t,ht,hx⟩)))
  have := card_le_card rem
  have := card_sdiff_add_card_eq_card dc
  have := card_le_card_sdiff_add_card (s := Uᶜ) (t := R)
  omega

end LKS.Forest

/-!
# A quadratic near-spanning range for the Loebl–Komlós–Sós conjecture
Research by @rafajero. No bounded-diameter or maximum-degree condition.
-/
open Finset SimpleGraph
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Growing LKS.Orchard LKS.Supply LKS.Groups LKS.Forest LKS.Five
namespace LKS.Square
variable {W V : Type*} [DecidableEq W] [DecidableEq V]
variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Use a rooted tree to orient the subdivided edges with distinct child
endpoints, then take a directed cut to keep the two kinds of endpoint apart. -/
theorem stars (ht : T.IsTree) {E A : Finset W}
    (big : 2 ≤ A.card) (sub : ∀ t ∈ E, T.neighborFinset t ⊆ A)
    (deg : ∀ t ∈ E, T.degree t = 2) :
    ∃ P ⊆ E, E.card ≤ P.card*4 ∧ ∃ l c : W → W,
      (∀ t ∈ P, T.neighborFinset t = {c t,l t}) ∧
      (∀ t ∈ P, ∀ u ∈ P, l t ≠ c u) ∧ Set.InjOn l ↑P := by
  obtain ⟨r,_⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨p,_,par⟩ := parents ht r
  have orient (t) : ∃ x y : W, t ∈ E →
      T.neighborFinset t = {y,x} ∧ x ≠ y ∧ p x = t := by
    by_cases h : t ∈ E
    · obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp (show (T.neighborFinset t).card = 2 by
        rw [card_neighborFinset_eq_degree,deg _ h])
      have a := par t x ((T.mem_neighborFinset _ _).mp (by rw [eq]; simp))
      have b := par t y ((T.mem_neighborFinset _ _).mp (by rw [eq]; simp))
      rcases a with a|a
      · exact ⟨y,x,fun _ => ⟨eq,xy.symm,b.resolve_left (fun z => xy (a.symm.trans z))⟩⟩
      exact ⟨x,y,fun _ => ⟨eq.trans (pair_comm _ _),xy,a⟩⟩
    exact ⟨r,r,fun m => (h m).elim⟩
  choose l c info using orient
  have ok (t) (h : t ∈ E) : l t ∈ A ∧ c t ∈ A ∧ l t ≠ c t := by
    have z := sub _ h
    rw [(info t h).1,insert_subset_iff,singleton_subset_iff] at z
    exact ⟨z.2,z.1,(info _ h).2.1⟩
  obtain ⟨P,pe,sz,sep⟩ := cut l c ok big
  refine ⟨P,pe,sz,l,c,fun t h => (info _ (pe h)).1,sep,?_⟩
  intro t ht y hy e
  exact (info _ (pe ht)).2.2.symm.trans ((congrArg p e).trans (info _ (pe hy)).2.2)

/-- The large class only needs a quadratic bound. -/
theorem square_side (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card)
    {d : ℕ} (pos : 1 ≤ d) (large : 48*(d*d)+14*d ≤ Aᶜ.card)
    (hs : Fintype.card V = Fintype.card W+d)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  let B := Aᶜ
  let e (t : W) := T.degree t-1
  let E := B.filter fun y => T.degree y = 2
  have eb : E ⊆ B := filter_subset _ _
  have deg (t) (h : t ∈ E) : T.degree t = 2 := (mem_filter.mp h).2
  have one (t) (h : t ∈ E) : 1 ≤ e t := by unfold e; rw [deg _ h]
  change 48*(d*d)+14*d ≤ B.card at large
  change A.card ≤ B.card at small
  by_cases few : E.card+2*d < B.card+3
  · exact LKS.Bands.quadratic_side ht part small pos (by omega : d*d < B.card)
      (.inr (.inl few)) hs med
  by_contra fail
  obtain ⟨sub,tot,U,f,v,fi,fu,cv,cap,common⟩ := setup ht part small (by omega : 2 ≤ B.card) hs med
  change Uᶜ.card = B.card+d at cv
  change (∑ y ∈ B, e y)+1 = A.card at tot
  have cnt := bound eb one
  rw [mul_one] at cnt
  have low (t) (tb : t ∈ B) : e t ≤ 2*d := by
    by_cases z : 0 < e t
    swap
    · omega
    have u := charge eb (singleton_subset_iff.mpr tb) one (r := e t-1) (by
      intro y hy
      rw [mem_singleton.mp hy]
      omega)
    rw [card_singleton,one_mul,mul_one] at u
    omega
  obtain ⟨P,pe,sP,l,c,edges,sep,li⟩ := stars ht (by omega : 2 ≤ A.card)
    (fun t h => sub t (eb h)) deg
  obtain ⟨g,gi,gu,hits⟩ := cover (fun t => T.neighborFinset t) l c pos fi fu
    (fun t h => ⟨edges _ h,sub _ (eb (pe h))⟩) sep li cap (by omega)
  obtain ⟨J,jb,R,tj,lo,le,cost,_⟩ := obstruction part fail sub cv cap common gi gu
  change J ⊆ B at jb
  change ∀ t ∈ J, B.card+1 ≤ e t*d+J.card at cost
  have near : B.card < J.card+d := by
    have big : d*(d+1) < B.card := by rw [Nat.mul_add,mul_one]; omega
    rcases ends (e := e) jb big (by omega) (fun t h => by have := cost t h; omega) with a|a
    · obtain ⟨t,h⟩ := card_pos.mp (show 0 < J.card by omega)
      have := cost _ h
      have u := Nat.mul_le_mul_right d (low _ (jb h))
      rw [Nat.mul_assoc] at u
      omega
    exact a
  have full := hits R (by
    intro w hw hit
    obtain ⟨I,ip,ic,adj⟩ := hit
    by_contra no
    have ijs : I ⊆ B \ J := fun t h => mem_sdiff.mpr ⟨eb (pe (ip h)),
      fun j => no (le t j (opt_iff.mpr ⟨mem_compl.mp hw,adj _ h⟩))⟩
    have := card_le_card ijs
    have := card_sdiff_add_card_eq_card jb
    omega)
  have := card_le_card jb
  omega

/-- Original target for any number d of spare vertices once the order
of the tree is at least 96d²+28d-1. -/
theorem square_slack (n k d : ℕ) (pos : 1 ≤ d) (eq : n = k+1+d)
    (size : 96*(d*d)+28*d ≤ k+2)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  obtain ⟨A,sm,part⟩ := small_side ht
  apply square_side ht part sm pos
  · have h := card_add_card_compl A
    rw [Fintype.card_fin] at h
    omega
  · simpa only [Fintype.card_fin] using eq
  · simpa only [Fintype.card_fin,Nat.succ_le_succ_iff] using med

end LKS.Square
