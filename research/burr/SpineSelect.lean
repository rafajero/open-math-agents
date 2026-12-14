import SpinePaint
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c t l m : ℕ}

/-- Either place the spine outside the pool, or place it inside
    with an extra d+c-1 in-neighbours for the direct leaves and the other spine vertices. -/
def Route (Z F : Finset V) (c t d : ℕ) :=
  SpinePath A (Z \ F) (load A F) t c ∨ SpinePath A F (load A F) (t+d+c-1) c

set_option maxHeartbeats 1200000 in
include ori in
theorem forceRoute (Z F : Finset V) (d : ℕ)
    (thin : ∀ x ∉ F, Thirteen.Thin (Thirteen.flip A) (l+c-1) t F x)
    (hc : 0 < c) (ht : 0 < t) (room : c+d ≤ l+1) (sz : m+2=c+t+l)
    (bad : ¬ Density.colours A Z (2*m+1)) :
    Route A Z F c t d := by
  by_contra no
  obtain ⟨f,p,hf,pp,eq⟩ := palettes A Z F d hc ht (m:=m) (by unfold dim;omega)
    (fun a => no (.inl a)) (fun a => no (.inr a))
  let L := Mark f ∪ F
  let B := Z \ L
  have rest {x} (b : x ∈ B) : x ∈ Z \ F ∧ f x=0 := by
    obtain ⟨u,v⟩ := mem_sdiff.mp b
    have nz : ¬0 < f x := fun a => v (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩))
    exact ⟨mem_sdiff.mpr ⟨u,fun a => v (mem_union_right _ a)⟩,by omega⟩
  let bill := Local (Thirteen.flip A) F
  let spill := Near (Thirteen.flip A) F
  let extra := fun x => (Mark f).filter (fun y => A y x)
  refine (biPaint (fromRel A) (m:=m) (B:=B) (F:=L)
    (Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2))
      bill spill extra p ?_ ?_ ?_ pp).elim ?_
  · intro x b
    obtain ⟨u,zero⟩ := rest b
    have low := start A _ _ _ hf u zero
    have fee : ((extra x).image p).card ≤ t-1-load A F x := by
      apply smallImage
      intro y hy
      obtain ⟨v,a⟩ := mem_filter.mp hy
      have high := (mem_filter.mp v).2
      have ne : y ≠ x := by intro e;subst x;omega
      have := promote A _ _ _ hf a ne high u (.inl zero)
      have := eq y v
      omega
    obtain ⟨d,z⟩ := thin x (mem_sdiff.mp u).2
    have e : inc (Thirteen.flip A) F x = inc (Thirteen.flip A) univ x ∩ F := by
      ext v;simp [inc,and_comm]
    have y : out (Thirteen.flip A) F x = inc A F x := rfl
    have w := card_union_le (inc (Thirteen.flip A) F x) (out (Thirteen.flip A) F x)
    have q := card_sdiff_add_card_inter (inc (Thirteen.flip A) univ x) F
    unfold bill spill Local Near
    rw [e,y] at w ⊢
    unfold load at fee low
    omega
  · intro x b y k edge
    rcases ((fromRel_adj _ _ _).mp edge).2 with a|a
    · exact .inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,(mem_sdiff.mp (rest k).1).2⟩)
    exact .inr (.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,(mem_sdiff.mp (rest b).1).2⟩))
  · intro x h y k edge
    by_cases yf : y ∈ F
    · obtain ⟨a,b⟩ := (fromRel_adj _ _ _).mp edge
      exact .inr (.inl (close (Thirteen.flip A) yf ((fromRel_adj _ _ _).mpr ⟨a,b.symm⟩)))
    have yy : y ∈ Mark f := (mem_union.mp k).resolve_right yf
    rcases ((fromRel_adj _ _ _).mp edge).2 with a|a
    · exact .inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,yf⟩)
    exact .inr (.inr (mem_filter.mpr ⟨yy,a⟩))
  intro g h
  obtain ⟨_,pg⟩ := h
  have all (z : V) (hz : z ∈ Z) : z ∈ B ∪ L := by by_cases u : z ∈ L <;> simp [B,u,hz]
  apply bad
  exact ⟨g,fun x hx y hy e => pg _ (all x hx) _ (all y hy)
    ((fromRel_adj _ _ _).mpr ⟨fun eq => by subst y;exact ori _ _ e e,.inl e⟩)⟩

include ori in
theorem plan (d : ℕ) (hc : 0 < c) (ht : 0 < t) (room : c+d ≤ l+1) (sz : m+2=c+t+l)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ Z F, Route A Z F c t d ∧ (∀ x ∈ Z \ F, m < (inc A univ x).card) ∧
      Expand (Thirteen.flip A) (l+c-1) t F := by
  obtain ⟨F,exp,_,thin⟩ := pool (Thirteen.flip A) (fun u v => ori v u) (l+c-1) t ∅
  obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=2*m+1) (by omega) chi
  refine ⟨Z,F,forceRoute A ori Z F d (fun x => thin x (notMem_empty _)) hc ht room sz bad,?_,exp⟩
  intro x hx
  obtain ⟨u,v⟩ := mem_sdiff.mp hx
  have lo : (out A univ x).card < l+c-1+t := (thin x (notMem_empty _) v).2
  have tot : 2*m+1 ≤ (inc A Z x).card+(out A Z x).card := deg x u
  have := liftOut A x Z
  have z : (inc A Z x).card ≤ (inc A univ x).card := liftOut (Thirteen.flip A) x Z
  omega

#print axioms forceRoute
#print axioms plan
end BurrP1.Twin.Spine
