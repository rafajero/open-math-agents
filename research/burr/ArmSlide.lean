import ArmRank
namespace BurrP1.Twin.Spine.Arm
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {a c n d h m s L : ℕ}

/- If there are two external predecessors, one can be kept as a leaf.
The nearest a positions and the next a-1 suffice. -/
set_option maxHeartbeats 1200000 in
theorem spare (A : V → V → Prop) [DecidableRel A] (B : Finset V) (x : V) (q : ℕ → V)
    (start : A (q 0) x) (_pos : 0 < a) (big : a ≤ L)
    (free : q 0 ∉ B)
    (inj : ∀ j < L, q j = q 0 → j=0)
    (size : a+d ≤ (inc A univ x \ B).card ∨
      (d ≤ 1 ∧ 2*a ≤ L+1 ∧ 2 ≤ (inc A univ x \ B).card)) :
    ∃ b, b+a ≤ L ∧ A (q b) x ∧ d ≤ (inc A univ x \ (B ∪ (Ico b (b+a)).image q)).card := by
  let U := inc A univ x \ B
  let W := (Ico 0 (0+a)).image q
  by_cases done : d ≤ (U \ W).card
  · refine ⟨0,by omega,start,?_⟩
    rw [show inc A univ x \ (B ∪ (Ico 0 (0+a)).image q) = U \ W by ext;simp [U,W];tauto]
    exact done
  have rem := card_sdiff_add_card_inter U W
  have cnt : W.card ≤ a := card_image_le.trans (by simp)
  have sub := card_le_card (show U ∩ W ⊆ W from inter_subset_right)
  change a+d ≤ U.card ∨ (d ≤ 1 ∧ 2*a ≤ L+1 ∧ 2 ≤ U.card) at size
  obtain ⟨j,hj,ne⟩ : ∃ y ∈ U ∩ W, y ≠ q 0 := by
    by_contra! no
    have le := card_le_card (show U ∩ W ⊆ {q 0} from fun y hy => mem_singleton.mpr (no y hy))
    rw [card_singleton] at le;omega
  obtain ⟨hu,hw⟩ := mem_inter.mp hj
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  have := mem_Ico.mp hb
  have bne : b ≠ 0 := by rintro rfl;contradiction
  refine ⟨b,by omega,(mem_filter.mp (mem_sdiff.mp hu).1).2,?_⟩
  have keep : q 0 ∈ inc A univ x \ (B ∪ (Ico b (b+a)).image q) := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,start⟩,?_⟩
    intro bad
    obtain ⟨k,hk,eq⟩ := mem_image.mp ((mem_union.mp bad).resolve_left free)
    have := mem_Ico.mp hk
    have := inj k (by omega) eq
    omega
  exact (show d ≤ 1 by omega).trans (card_pos.mpr ⟨_,keep⟩)
#print axioms spare

set_option maxHeartbeats 1900000 in
theorem trim (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (R : Fin n) (same : R.val=r.val)
    (len : c=r.val+1+a) (long : n=R.val+1+L)
    (pos : 0 < a) (big : a ≤ L)
    (g : Fin n → V) (w : V) (gi : Function.Injective g) (sep : ∀ j, g j ≠ w)
    (path : ∀ i j, i.val+1=j.val → A (g j) (g i)) (branch : A (g R) w)
    (size : a+d ≤ (inc A univ (g R) \ core R g w).card ∨
      (d ≤ 1 ∧ 2*a ≤ L+1 ∧ 2 ≤ (inc A univ (g R) \ core R g w).card)) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ j, p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      d ≤ (inc A univ (p r) \ insert w (univ.image p)).card := by
  let Q (v : ℕ) : Fin n := if k : R.val+1+v<n then ⟨R.val+1+v,k⟩ else R
  let q := g ∘ Q
  have qv (v) (l : v < L) : (Q v).val=R.val+1+v := by
    have b : R.val+1+v<n := by omega
    simp [Q,b]
  have free : q 0 ∉ core R g w := by
    intro hit
    rcases mem_insert.mp hit with e|e
    · exact sep _ e
    obtain ⟨j,hj,e⟩ := mem_image.mp e
    have := (mem_filter.mp hj).2
    have b : j.val=(Q 0).val := congrArg Fin.val (gi e)
    rw [qv _ (by omega)] at b;omega
  have inj (v) (l : v<L) (e : q v=q 0) : v=0 := by
    have : (Q v).val=(Q 0).val := congrArg Fin.val (gi e)
    rw [qv v l,qv _ (by omega)] at this;omega
  obtain ⟨b,cap,link,kept⟩ := spare A (core R g w) (g R) q
    (path R (Q 0) (by rw [qv _ (by omega)])) pos big free inj size
  let jmp (j : Fin c) : Fin n := ⟨if j.val ≤ r.val then j.val else j.val+b,by split <;> omega⟩
  have sm (j : Fin c) (v : j.val ≤ r.val) : (jmp j).val=j.val := if_pos v
  have lg (j : Fin c) (v : r.val < j.val) : (jmp j).val=j.val+b := if_neg (by omega)
  have jt : jmp r=R := Fin.ext ((sm r le_rfl).trans same.symm)
  refine ⟨g ∘ jmp,w,gi.comp ?_,fun j => sep _,?_,?_,?_⟩
  · intro j k e
    have eq := congrArg Fin.val e
    simp only [jmp] at eq
    apply Fin.ext;split_ifs at eq <;> omega
  · intro j k e
    by_cases v : j=r
    · subst j
      have eq : jmp k=Q b := Fin.ext (by rw [lg k (by omega),qv _ (by omega)];omega)
      simp only [Function.comp_apply,jt,eq]
      exact link
    apply path
    have ne : j.val ≠ r.val := fun h' => v (Fin.ext h')
    simp only [jmp];split_ifs <;> omega
  · simpa only [Function.comp_apply,jt] using branch
  have sub : insert w (univ.image (g ∘ jmp)) ⊆ core R g w ∪ (Ico b (b+a)).image q := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · subst x;exact mem_union_left _ (mem_insert_self _ _)
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    by_cases l : j.val ≤ r.val
    · exact mem_union_left _ (mem_insert_of_mem (mem_image.mpr ⟨jmp j,
        mem_filter.mpr ⟨mem_univ _,by rw [sm j l];omega⟩,rfl⟩))
    let v := j.val+b-(R.val+1)
    have eq : Q v=jmp j := Fin.ext (by rw [qv _ (by unfold v;omega),lg j (by omega)];unfold v;omega)
    exact mem_union_right _ (mem_image.mpr ⟨v,mem_Ico.mpr (by unfold v;omega),congrArg g eq⟩)
  rw [Function.comp_apply,jt]
  exact kept.trans (card_le_card (sdiff_subset_sdiff Subset.rfl sub))
#print axioms trim
end BurrP1.Twin.Spine.Arm
