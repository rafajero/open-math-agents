import DeepPair
namespace BurrP1.Twin.Deep
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {r s m l : ℕ}

theorem tariff {F : Finset V} {x : V} (d : Thirteen.Thin (Thirteen.flip A) (l+1) (r+s) F x)
    (limit : (inc A F x).card < r+s) (pos : 0 < r) (sz : m=r+s+l)
    (c : V → Fin (2*m+1)) (hc : ((Heavy A F (r+s)).image c).card ≤ 1) :
    2*(Local (Thirteen.flip A) F x).card + (Near (Thirteen.flip A) F x).card +
      ((if (inc A F x).card < s then Heavy A F (r+s) else ∅).image c).card ≤ 2*m := by
  obtain ⟨a,b⟩ := d
  have e : inc (Thirteen.flip A) F x = inc (Thirteen.flip A) univ x ∩ F := by ext v;simp [inc,and_comm]
  have y : out (Thirteen.flip A) F x = inc A F x := rfl
  have z := card_union_le (inc (Thirteen.flip A) F x) (out (Thirteen.flip A) F x)
  have w := card_sdiff_add_card_inter (inc (Thirteen.flip A) univ x) F
  unfold Local Near
  rw [e,y] at z ⊢
  split
  · omega
  simp only [image_empty,card_empty];omega

set_option maxHeartbeats 1000000 in
theorem forcePair (F : Finset V) (thin : ∀ x ∉ F, Thirteen.Thin (Thirteen.flip A) (l+1) (r+s) F x)
    (pr : 0 < r) (large : r ≤ l) (sz : m=r+s+l)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Pair A F r s := by
  by_contra no
  let H := Heavy A F (r+s)
  let L := H ∪ F
  let B := univ \ L
  obtain ⟨c,pc,hc⟩ := shade A F no pr (m:=m) (by omega)
  have free {x} (h : x ∈ B) : x ∉ F ∧ (inc A F x).card < r+s := by
    obtain ⟨u,v⟩ := mem_sdiff.mp h
    have nf : x ∉ F := fun t => v (mem_union_right _ t)
    exact ⟨nf,lt_of_not_ge (fun e => v (mem_union_left _
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨u,nf⟩,e⟩)))⟩
  let bill := Local (Thirteen.flip A) F
  let spill := Near (Thirteen.flip A) F
  let extra := fun x => if (inc A F x).card < s then H else ∅
  refine (biPaint (fromRel A) (m:=m) (B:=B) (F:=L)
    (Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2))
      bill spill extra c ?_ ?_ ?_ pc).elim ?_
  · intro x h
    exact tariff A (thin x (free h).1) (free h).2 pr sz c hc
  · intro x h y k edge
    rcases ((fromRel_adj _ _ _).mp edge).2 with a|a
    · exact .inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,(free k).1⟩)
    exact .inr (.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,(free h).1⟩))
  · intro x h y k edge
    by_cases yf : y ∈ F
    · obtain ⟨a,b⟩ := (fromRel_adj _ _ _).mp edge
      exact .inr (.inl (close (Thirteen.flip A) yf ((fromRel_adj _ _ _).mpr ⟨a,b.symm⟩)))
    have yy : y ∈ H := (mem_union.mp k).resolve_right yf
    rcases ((fromRel_adj _ _ _).mp edge).2 with a|a
    · exact .inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,yf⟩)
    have small : (inc A F x).card < s :=
      lt_of_not_ge (fun large => no (second A a yf (mem_filter.mp yy).2 large))
    exact .inr (.inr (by unfold extra;rw [if_pos small];exact yy))
  intro g h
  obtain ⟨_,pg⟩ := h
  have all (z : V) : z ∈ B ∪ L := by by_cases t : z ∈ L <;> simp [B,t]
  have col : (fromRel A).Colorable (2*m+1) :=
    ⟨Coloring.mk g (fun {x y} a => pg _ (all x) _ (all y) a)⟩
  have lt : 2*m+2 ≤ 2*m+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega

include ori in
theorem plan (pr : 0 < r) (large : r ≤ l) (sz : m=r+s+l)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ F, Pair A F r s ∧ Expand (Thirteen.flip A) (l+1) (r+s) F := by
  obtain ⟨F,exp,_,thin⟩ := pool (Thirteen.flip A) (fun u v => ori v u) (l+1) (r+s) ∅
  exact ⟨F,forcePair A F (fun x => thin x (notMem_empty _)) pr large sz chi,exp⟩

#print axioms tariff
#print axioms forcePair
#print axioms plan
end BurrP1.Twin.Deep
