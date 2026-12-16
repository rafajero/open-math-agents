import Flexible

/- Erdős 628 P29. Rafael Jerônimo (@rafajero) with Codex.
   A variable threshold for the two-class merge of P23. The choice
   of the two largest classes adapts P25. Uses the R3 interfaces
   TihanyCompression.lower and TihanySeparator.paint of @rautej1. -/
namespace E628.Palette
open Finset E628.Block E628.Wide
variable {V : Type} [DecidableEq V] {S T X Y : Finset V} {k : ℕ}
variable {f : V → Fin k} {p q : Fin k}

/-- Uncovered part of a trace after choosing two distinct labels. -/
def rest (S : Finset V) (f : V → Fin k) (p q : Fin k) :=
  (S.filter fun x => f x ≠ p).filter fun x => f x ≠ q

omit [DecidableEq V] in
theorem two (many : 1 < (S.image f).card) :
    ∃ p ∈ S.image f, ∃ q ∈ S.image f, p ≠ q ∧
      ((rest S f p q).image f).card + 2 ≤ (S.image f).card ∧
      ∀ c, (rest S f p q).card + 2 * ((rest S f p q).filter fun x => f x = c).card ≤ S.card := by
  let count := fun (L : Finset V) (c : Fin k) => (L.filter fun x => f x = c).card
  obtain ⟨p,ps,mp⟩ := exists_max_image (S.image f) (count S) (card_pos.mp (by omega))
  let R := S.filter fun x => f x ≠ p
  have pos : 0 < ((S.image f).erase p).card := by rw [card_erase_of_mem ps]; omega
  obtain ⟨q,qr,mq⟩ := exists_max_image _ (count R) (card_pos.mp pos)
  obtain ⟨ne,qs⟩ := mem_erase.mp qr
  let U := rest S f p q
  have ur : U ⊆ R := filter_subset _ _
  have us : U ⊆ S := ur.trans (filter_subset _ _)
  have inc : U.image f ⊆ ((S.image f).erase p).erase q := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_erase.mpr
      ⟨(mem_filter.mp (ur hx)).2,mem_image_of_mem f (us hx)⟩⟩
  refine ⟨p,ps,q,qs,ne.symm,?_,?_⟩
  · have h := card_le_card inc
    rw [card_erase_of_mem qr,card_erase_of_mem ps] at h
    change (U.image f).card + 2 ≤ _
    omega
  · intro c
    have h : count S p + R.card = S.card := card_filter_add_card_filter_not _
    have j : count R q + U.card = R.card := card_filter_add_card_filter_not _
    change U.card + 2 * count U c ≤ S.card
    by_cases hit : c ∈ U.image f
    · have mem := (mem_erase.mp (inc hit)).2
      have cp : count U c ≤ count S p :=
        (card_le_card (filter_subset_filter (fun x => f x = c) us)).trans
          (mp c (mem_erase.mp mem).2)
      have cq : count U c ≤ count R q :=
        (card_le_card (filter_subset_filter (fun x => f x = c) ur)).trans (mq c mem)
      omega
    · have empty : (U.filter fun x => f x = c) = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun x hx => hit (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩))
      have zero : count U c = 0 := by unfold count; rw [empty,card_empty]
      omega

omit [DecidableEq V] in
theorem leaveFive (many : 1 < (S.image f).card) (sz : S.card ≤ 9)
    (cols : (S.image f).card ≤ 5) :
    ∃ p ∈ S.image f, ∃ q ∈ S.image f, p ≠ q ∧ (rest S f p q).card ≤ 5 := by
  obtain ⟨p,ps,q,qs,ne,used,all⟩ := two many
  refine ⟨p,ps,q,qs,ne,?_⟩
  by_contra! bad
  have h := card_le_mul_card_image (f:=f) (rest S f p q) 1
    (fun c _ => by have b := all c; omega)
  omega

omit [DecidableEq V] in
theorem leaveFour (many : 1 < (S.image f).card)
    (range : S.card ≤ 8 ∧ (S.image f).card ≤ 5 ∨ S.card ≤ 10 ∧ (S.image f).card ≤ 4) :
    ∃ p ∈ S.image f, ∃ q ∈ S.image f, p ≠ q ∧ (rest S f p q).card ≤ 4 := by
  obtain ⟨p,ps,q,qs,ne,used,all⟩ := two many
  refine ⟨p,ps,q,qs,ne,?_⟩
  by_contra! bad
  rcases range with a|b
  · have h := card_le_mul_card_image (f:=f) (rest S f p q) 1
      (fun c _ => by have z := all c; omega)
    omega
  · have h := card_le_mul_card_image (f:=f) (rest S f p q) 2
      (fun c _ => by have z := all c; omega)
    omega

#print axioms rest
#print axioms two
#print axioms leaveFive
#print axioms leaveFour

variable [Fintype V] (G : SimpleGraph V)

/-- Recolouring the two full classes eliminates the second label
on the boundary even if some vertices outside it keep that label. -/
theorem mergePair (flex : Flex G X S) (sy : S ⊆ Y) (yx : Y ⊆ X)
    (hf : TihanySeparator.Proper G Y f) (ps : p ∈ S.image f) (qs : q ∈ S.image f)
    (ne : p ≠ q) (few : (rest S f p q).card ≤ 4) :
    ∃ g : V → Fin k, TihanySeparator.Proper G Y g ∧ (S.image g).card < (S.image f).card := by
  let K := Y.filter fun u => f u = p ∨ f u = q
  have ky : K ⊆ Y := filter_subset _ _
  have sub : K.image f ⊆ {p,q} := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    simp only [mem_insert,mem_singleton]
    exact (mem_filter.mp hu).2
  have low : rk G K ≤ 2 := by
    have size := card_le_card sub
    rw [card_pair ne] at size
    exact (TihanyCompression.lower G (TihanySeparator.restrict G hf ky)).trans size
  have outside {u : V} (uy : u ∈ Y) (no : u ∉ K) : f u ≠ p ∧ f u ≠ q :=
    ⟨fun e => no (mem_filter.mpr ⟨uy,Or.inl e⟩),fun e => no (mem_filter.mpr ⟨uy,Or.inr e⟩)⟩
  have small : (S \ K).card ≤ 4 := by
    refine (card_le_card ?_).trans few
    intro u hu
    obtain ⟨us,uk⟩ := mem_sdiff.mp hu
    obtain ⟨a,b⟩ := outside (sy us) uk
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨us,a⟩,b⟩
  obtain ⟨h,ph,zero⟩ := flex K (ky.trans yx) low small
  let r := fun u => if h u = 0 then p else q
  let g := fun u => if u ∈ K then r u else f u
  have cross {u v : V} (vy : v ∈ Y) (no : v ∉ K) : r u ≠ f v := by
    unfold r
    split
    · exact (outside vy no).1.symm
    · exact (outside vy no).2.symm
  have pg : TihanySeparator.Proper G Y g := by
    intro u hu v hv e
    by_cases uk : u ∈ K <;> by_cases vk : v ∈ K
    · have d := ph u uk v vk e
      simp only [g,if_pos uk,if_pos vk,r]
      split_ifs <;> omega
    · simpa only [g,if_pos uk,if_neg vk] using (cross (u:=u) hv vk)
    · simpa only [g,if_neg uk,if_pos vk] using (cross (u:=v) hu uk).symm
    · simpa only [g,if_neg uk,if_neg vk] using hf _ hu _ hv e
  have inc : S.image g ⊆ (S.image f).erase q := by
    intro i hi
    obtain ⟨u,us,rfl⟩ := mem_image.mp hi
    by_cases uk : u ∈ K
    · simp only [g,if_pos uk,r,if_pos (zero u (mem_inter.mpr ⟨us,uk⟩))]
      exact mem_erase.mpr ⟨ne,ps⟩
    · simp only [g,if_neg uk]
      exact mem_erase.mpr ⟨(outside (sy us) uk).2,mem_image_of_mem f us⟩
  exact ⟨g,pg,(card_le_card inc).trans_lt (card_erase_lt_of_mem qs)⟩

/-- A single initial colouring within either range suffices, even
when the full palette has more than five labels. -/
theorem uniformize [NeZero k] (flex : Flex G X S) (sy : S ⊆ Y) (yx : Y ⊆ X)
    (range : S.card ≤ 8 ∧ (S.image f).card ≤ 5 ∨ S.card ≤ 10 ∧ (S.image f).card ≤ 4)
    (hf : TihanySeparator.Proper G Y f) :
    ∃ g : V → Fin k, TihanySeparator.Proper G Y g ∧ ∃ c, ∀ u ∈ S, g u = c := by
  classical
  let F := (univ : Finset (V → Fin k)).filter (TihanySeparator.Proper G Y)
  have used : f ∈ F := mem_filter.mpr ⟨mem_univ _,hf⟩
  obtain ⟨g,hg,minimal⟩ := exists_min_image F (fun g => (S.image g).card) ⟨f,used⟩
  have pg := (mem_filter.mp hg).2
  have bound : (S.image g).card ≤ (S.image f).card := minimal f used
  have one : (S.image g).card ≤ 1 := by
    by_contra! many
    obtain ⟨p,ps,q,qs,ne,few⟩ := leaveFour many (by omega)
    obtain ⟨r,pr,less⟩ := mergePair G flex sy yx pg ps qs ne few
    exact less.not_ge (minimal r (mem_filter.mpr ⟨mem_univ _,pr⟩))
  refine ⟨g,pg,?_⟩
  by_cases non : S.Nonempty
  · obtain ⟨x,hx⟩ := non
    exact ⟨g x,fun y hy => card_le_one.mp one _ (mem_image_of_mem g hy) _ (mem_image_of_mem g hx)⟩
  · exact ⟨0,fun y hy => False.elim (non ⟨y,hy⟩)⟩

/-- The two thresholds used by Merge.transfer for a (6,3) partition. -/
theorem ready (flex : Flex G X S) (small : S.card ≤ 8) (hk : k = 2 ∨ k = 5) :
    Merge.Ready G X S k := by
  intro Y sy yx low
  have pos : 0 < k := by omega
  let : NeZero k := ⟨by omega⟩
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G pos univ (S:=Y) (by simpa [rk] using low)
  have used := card_le_univ (S.image f)
  rw [Fintype.card_fin] at used
  exact uniformize G flex sy yx (Or.inl ⟨small,by omega⟩) hf

#print axioms mergePair
#print axioms uniformize
#print axioms ready
end E628.Palette
