import BOEReserve
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c t b d m n j : ℕ}

omit [DecidableRel A] in
theorem combine (Z F : Finset V) (h : V → ℕ)
    (hc : 0<c) (room : c-1+n ≤ 2*m+1)
    (pal : Density.colours A F n) (no : ¬ SpinePath A (Z \ F) h j c) :
    ∃ f : V → ℕ, ∃ p : V → Fin (2*m+1),
      Maximal A (Z \ F) h j f ∧ Proper A (Mark f ∪ F) p ∧
      ∀ x ∈ Mark f, (p x).val+1=f x := by
  obtain ⟨g,good⟩ := pal
  obtain ⟨f,opt⟩ := best A _ _ _ hc no
  have bd (x) := bounded A _ _ _ hc no opt.1 x
  let p (x : V) : Fin (2*m+1) :=
    ⟨if 0 < f x then f x-1 else c-1+(g x).val,by
       have := bd x;have := (g x).isLt;split <;> omega⟩
  have ini (x) (a : x ∈ Mark f ∪ F) (zero : ¬0<f x) : x ∈ F :=
    (mem_union.mp a).resolve_left (fun u => zero (mem_filter.mp u).2)
  refine ⟨f,p,opt,?_,?_⟩
  · intro x hx y hy e eq
    have z := congrArg Fin.val eq
    have := bd x;have := bd y
    dsimp only [p] at z
    split_ifs at z with xp yp yp
    · exact apart A opt xp yp e (by omega)
    · omega
    · omega
    have xf := ini _ hx xp
    have yf := ini _ hy yp
    rcases ((fromRel_adj _ _ _).mp e).2 with a|a
    · exact good x xf y yf a (Fin.ext (by omega))
    exact good y yf x xf a (Fin.ext (by omega))
  intro x u
  have v := (mem_filter.mp u).2
  dsimp only [p];rw [if_pos v];omega

/-- Number of colours available for all incoming neighbours of a zero-rank
vertex after charging the edges leaving that vertex. -/
def allowance (t : ℕ) := 2*t-1-(t-1)/2

set_option maxHeartbeats 1200000 in
include ori in
theorem route (Z F : Finset V) (hc : 0<c) (ht : 0<t)
    (sz : m+2=c+t+d+b)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ b+d+c-1 ∧
      (out A univ x).card ≤ b+d+c-1 + (t-1)/2)
    (bad : ¬ Density.colours A Z (2*m+1))
    (pal : Density.colours A F n) (short : c-1+n≤2*m+1) :
    SpinePath A (Z \ F) (load A F) (allowance t) c := by
  by_contra no
  obtain ⟨f,p,hf,pp,eq⟩ := combine A Z F (load A F) hc (m:=m) short pal no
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
  · intro x bx
    obtain ⟨u,zero⟩ := rest bx
    have low := start A _ _ _ hf u zero
    have fee : ((extra x).image p).card ≤ allowance t-1-load A F x := by
      apply smallImage
      intro y hy
      obtain ⟨v,a⟩ := mem_filter.mp hy
      have high := (mem_filter.mp v).2
      have ne : y ≠ x := by intro e;subst x;omega
      have := promote A _ _ _ hf a ne high u (.inl zero)
      have := eq y v
      omega
    obtain ⟨d1,z⟩ := thin x (mem_sdiff.mp u).2
    have e : inc (Thirteen.flip A) F x = inc (Thirteen.flip A) univ x ∩ F := by
      ext v;simp [inc,and_comm]
    have y : out (Thirteen.flip A) F x = inc A F x := rfl
    have w := card_union_le (inc (Thirteen.flip A) F x) (out (Thirteen.flip A) F x)
    have q := card_sdiff_add_card_inter (inc (Thirteen.flip A) univ x) F
    unfold bill spill Local Near
    rw [e,y] at w ⊢
    change (inc (Thirteen.flip A) univ x \ F).card ≤ b+d+c-1 at d1
    change (inc (Thirteen.flip A) univ x).card ≤ b+d+c-1+(t-1)/2 at z
    unfold load allowance at fee low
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
#print axioms combine
#print axioms route
end BurrP1.Twin.Spine.Multi
