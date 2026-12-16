import Contact
import Fold

/- Erdős 628 P23. Rafael Jerônimo (@rafajero) with Codex.
   The low-rank transfer uses the colour interfaces of @rautej1 in R3.H1
   and R3.H2 and the collapse graph from Fold. -/
namespace E628.Merge
open Finset E628.Block E628.Partners E628.UniformCut E628.Fold
open TihanySeparator (paint)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W X Y S B C : Finset V} {k : ℕ} {h : V}

/-- Merge a repeated boundary colour with one other colour on the
boundary, recolouring the full two classes in Y. -/
theorem mergePair (unif : Uniform G X S) (sy : S ⊆ Y) (yx : Y ⊆ X)
    {f : V → Fin k} (hf : TihanySeparator.Proper G Y f)
    {x y z : V} (xs : x ∈ S) (ys : y ∈ S) (zs : z ∈ S)
    (ne : x ≠ y) (eq : f x = f y) (diff : f z ≠ f x) :
    ∃ g : V → Fin k, TihanySeparator.Proper G Y g ∧ (S.image g).card < (S.image f).card := by
  let K := Y.filter fun u => f u = f x ∨ f u = f z
  have ky : K ⊆ Y := filter_subset _ _
  have sub : K.image f ⊆ {f x,f z} := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    simp only [mem_insert,mem_singleton]
    exact (mem_filter.mp hu).2
  have low : rk G K ≤ 2 := by
    have size := card_le_card sub
    rw [card_pair diff.symm] at size
    exact (TihanyCompression.lower G (TihanySeparator.restrict G hf ky)).trans size
  have many : 3 ≤ (S ∩ K).card := by
    have a : x ∈ S ∩ K := mem_inter.mpr ⟨xs,mem_filter.mpr ⟨sy xs,Or.inl rfl⟩⟩
    have b : y ∈ S ∩ K := mem_inter.mpr ⟨ys,mem_filter.mpr ⟨sy ys,Or.inl eq.symm⟩⟩
    have c : z ∈ S ∩ K := mem_inter.mpr ⟨zs,mem_filter.mpr ⟨sy zs,Or.inr rfl⟩⟩
    have inc : ({z,x,y} : Finset V) ⊆ S ∩ K :=
      insert_subset c (insert_subset a (singleton_subset_iff.mpr b))
    have no : z ∉ ({x,y} : Finset V) := by
      simp only [mem_insert,mem_singleton]
      exact fun u => u.elim (fun e => diff (congrArg f e))
        (fun e => diff ((congrArg f e).trans eq.symm))
    have sz := card_le_card inc
    rw [card_insert_of_notMem no,card_pair ne] at sz
    exact sz
  obtain ⟨q,hq,zero⟩ := unif K (ky.trans yx) low many
  let r := fun u => if q u = 0 then f x else f z
  let g := fun u => if u ∈ K then r u else f u
  have outside {u : V} (uy : u ∈ Y) (no : u ∉ K) : f u ≠ f x ∧ f u ≠ f z :=
    ⟨fun e => no (mem_filter.mpr ⟨uy,Or.inl e⟩),fun e => no (mem_filter.mpr ⟨uy,Or.inr e⟩)⟩
  have cross {u v : V} (vy : v ∈ Y) (no : v ∉ K) : r u ≠ f v := by
    unfold r
    split
    · exact (outside vy no).1.symm
    · exact (outside vy no).2.symm
  have pg : TihanySeparator.Proper G Y g := by
    intro u hu v hv e
    by_cases uk : u ∈ K <;> by_cases vk : v ∈ K
    · have d := hq u uk v vk e
      simp only [g,if_pos uk,if_pos vk,r]
      split_ifs <;> omega
    · simpa only [g,if_pos uk,if_neg vk] using (cross (u:=u) hv vk)
    · simpa only [g,if_neg uk,if_pos vk] using (cross (u:=v) hu uk).symm
    · simpa only [g,if_neg uk,if_neg vk] using hf _ hu _ hv e
  have inc : S.image g ⊆ (S.image f).erase (f z) := by
    intro i hi
    obtain ⟨u,us,rfl⟩ := mem_image.mp hi
    by_cases uk : u ∈ K
    · simp only [g,if_pos uk,r,if_pos (zero u (mem_inter.mpr ⟨us,uk⟩))]
      exact mem_erase.mpr ⟨diff.symm,mem_image_of_mem f xs⟩
    · simp only [g,if_neg uk]
      exact mem_erase.mpr ⟨(outside (sy us) uk).2,mem_image_of_mem f us⟩
  exact ⟨g,pg,(card_le_card inc).trans_lt (card_erase_lt_of_mem (mem_image_of_mem f zs))⟩

/-- Minimize the number of boundary colours. With fewer colours than
points, one colour repeats and any second colour could be merged into it. -/
theorem uniformize (unif : Uniform G X S) (sy : S ⊆ Y) (yx : Y ⊆ X)
    (few : k < S.card) (low : rk G Y ≤ k) :
    ∃ f : V → Fin k, TihanySeparator.Proper G Y f ∧ ∃ c, ∀ x ∈ S, f x = c := by
  classical
  have pos : 0 < k :=
    lt_of_lt_of_le (TihanySeparator.rank_pos G
      ((card_pos.mp (lt_of_le_of_lt (Nat.zero_le k) few)).mono sy)) low
  obtain ⟨f,hf,_,_⟩ := paint G pos univ (S:=Y) (by simpa [rk] using low)
  let F := (univ : Finset (V → Fin k)).filter (TihanySeparator.Proper G Y)
  have used : f ∈ F := mem_filter.mpr ⟨mem_univ _,hf⟩
  obtain ⟨g,hg,minimal⟩ := exists_min_image F (fun g => (S.image g).card) ⟨f,used⟩
  have pg := (mem_filter.mp hg).2
  have fail : ¬ Set.InjOn g (S : Set V) := by
    intro inj
    have b := card_le_univ (S.image g)
    rw [card_image_of_injOn inj,Fintype.card_fin] at b
    omega
  unfold Set.InjOn at fail
  push Not at fail
  obtain ⟨x,xs,y,ys,eq,ne⟩ := fail
  refine ⟨g,pg,g x,?_⟩
  intro z zs
  by_contra diff
  obtain ⟨r,pr,less⟩ := mergePair G unif sy yx pg xs ys zs ne eq diff
  exact less.not_ge (minimal r (mem_filter.mpr ⟨mem_univ _,pr⟩))

#print axioms mergePair
#print axioms uniformize

/-- The transfer needs this property only at the two specified thresholds. -/
def Ready (X S : Finset V) (k : ℕ) : Prop :=
  ∀ Y, S ⊆ Y → Y ⊆ X → rk G Y ≤ k →
    ∃ f : V → Fin k, TihanySeparator.Proper G Y f ∧ ∃ c, ∀ x ∈ S, f x = c

/-- Away from the merged vertex the old colouring remains proper. -/
theorem offRank (S : Finset V) (hc : h ∉ C) :
    rk (collapse G S h) C ≤ rk G C := by
  obtain ⟨f,hf,eq⟩ := TihanyCompression.best G C
  have ne {x : V} (hx : x ∈ C) : x ≠ h := fun e => hc (e ▸ hx)
  have old : TihanyCompression.Good (collapse G S h) C f :=
    fun x hx y hy e => hf x hx y hy ((off G (ne hx) (ne hy)).mp e)
  exact (TihanyCompression.lower _ old).trans eq.le

/-- Extend a colouring of the complementary side by putting the common
boundary colour on h. -/
theorem foldRest (h : V) (ready : Ready G X S k) (bs : B ∪ S ⊆ X)
    (xw : X ⊆ W) (dis : Disjoint B S) (cb : C ⊆ B) (low : rk G (W \ C) ≤ k) :
    rk (collapse G S h) (insert h B \ C) ≤ k := by
  let Y := (B \ C) ∪ S
  have yx : Y ⊆ X := (union_subset_union sdiff_subset (Subset.refl S)).trans bs
  have yw : Y ⊆ W \ C := by
    intro z hz
    refine mem_sdiff.mpr ⟨xw (yx hz),?_⟩
    intro zc
    rcases mem_union.mp hz with zd|zs
    · exact (mem_sdiff.mp zd).2 zc
    · exact disjoint_left.mp dis (cb zc) zs
  obtain ⟨f,hf,c,mono⟩ := ready Y subset_union_right yx ((rmono G yw).trans low)
  have inside {u : V} (hu : u ∈ insert h B \ C) (ne : u ≠ h) : u ∈ Y :=
    mem_union_left _ (mem_sdiff.mpr
      ⟨(mem_insert.mp (mem_sdiff.mp hu).1).resolve_left ne,(mem_sdiff.mp hu).2⟩)
  have diff {u : V} (hu : u ∈ insert h B \ C) (ne : u ≠ h)
      (hit : ∃ s ∈ S, G.Adj u s) : f u ≠ c := by
    obtain ⟨s,ss,e⟩ := hit
    rw [← mono s ss]
    exact hf u (inside hu ne) s (mem_union_right _ ss) e
  apply TihanySeparator.lower _ (f:=fun u => if u = h then c else f u)
  intro u hu v hv e
  rcases e with ⟨a,b,uv⟩|⟨a,b,hit⟩|⟨a,b,hit⟩
  · simpa only [if_neg a,if_neg b] using hf u (inside hu a) v (inside hv b) uv
  · simpa only [if_pos a,if_neg b] using (diff hv b hit).symm
  · simpa only [if_neg b,if_pos a] using diff hu b hit

/-- Neither orientation of a split survives in the collapsed graph.
The side avoiding h has unchanged edges. Only the other side requires
a monochromatic boundary colouring. -/
theorem transfer (m2 : Ready G X S 2) (m5 : Ready G X S 5)
    (bs : B ∪ S ⊆ X) (xw : X ⊆ W) (hb : h ∉ B)
    (dis : Disjoint B S) (ns : ¬ Split G W 6 3) :
    ¬ Split (collapse G S h) (insert h B) 6 3 := by
  have bw : B ⊆ W := (subset_union_left.trans bs).trans xw
  rintro ⟨D,du,big,rest⟩
  by_cases hd : h ∈ D
  · let C := insert h B \ D
    have cb : C ⊆ B := by
      intro z hz
      exact (mem_insert.mp (mem_sdiff.mp hz).1).resolve_left
        (fun e => (mem_sdiff.mp hz).2 (e.symm ▸ hd))
    have old : 3 ≤ rk G C := rest.trans (offRank G S (fun m => hb (cb m)))
    have low := lowOutside G ns (cb.trans bw) old
    have compact := foldRest G h m5 bs xw dis cb (Nat.le_of_lt_succ low)
    have eq : insert h B \ C = D := Finset.sdiff_sdiff_eq_self du
    rw [eq] at compact
    omega
  · have db : D ⊆ B := fun _ hz =>
      (mem_insert.mp (du hz)).resolve_left (fun e => hd (e ▸ hz))
    have old := big.trans (offRank G S hd)
    have low : rk G (W \ D) ≤ 2 := by
      by_contra! bad
      exact ns ⟨D,db.trans bw,old,bad⟩
    have compact := foldRest G h m2 bs xw dis db low
    omega

theorem noSplit (unif : Uniform G X S) (sz : S.card = 7)
    (bs : B ∪ S ⊆ X) (xw : X ⊆ W) (hb : h ∉ B)
    (dis : Disjoint B S) (ns : ¬ Split G W 6 3) :
    ¬ Split (collapse G S h) (insert h B) 6 3 :=
  transfer G (fun _ sy yx => uniformize G unif sy yx (by omega))
    (fun _ sy yx => uniformize G unif sy yx (by omega)) bs xw hb dis ns

#print axioms Ready
#print axioms offRank
#print axioms foldRest
#print axioms transfer
#print axioms noSplit
end E628.Merge
