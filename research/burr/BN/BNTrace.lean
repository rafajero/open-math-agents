import BNOrder
namespace BurrP1.Twin.Spine.Fresh
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A]
  {c m a r s j : ℕ} {K f L G : V → ℕ} {H : V → Prop}
set_option maxHeartbeats 4800000
theorem trace (st : Layers A K H f c m s L) (a : ℕ) (x : V) (p : a<L x) :
    ∃ b : ℕ → V, (∀ i,i≤a → L (b i)=i+1) ∧ (∀ i,i<a → A (b (i+1)) (b i)) ∧
      (L x=a+1 → b a=x) := by
  have prev (v) (h : 1<L v) : ∃ y,A v y ∧ L y+1=L v := by
    rcases st.link v (by omega) with h|⟨_,y,e,l⟩
    · have := h.1;omega
    exact ⟨y,e,by omega⟩
  have hit : ∀ k,∀ v, L v=a+1+k → ∃ u,L u=a+1 := by
    intro k
    induction k with
    | zero => intro v h;exact ⟨v,h⟩
    | succ k ih =>
      intro v h
      obtain ⟨y,_,hy⟩ := prev v (by omega)
      exact ih y (by omega)
  suffices ∀ v,L v=a+1 → ∃ b : ℕ → V, (∀ i,i≤a → L (b i)=i+1) ∧
      (∀ i,i<a → A (b (i+1)) (b i)) ∧ b a=v by
    by_cases h : L x=a+1
    · obtain ⟨b,be,ba,bx⟩ := this x h
      exact ⟨b,be,ba,fun _ => bx⟩
    obtain ⟨v,hv⟩ := hit (L x-(a+1)) x (by omega)
    obtain ⟨b,be,ba,_⟩ := this v hv
    exact ⟨b,be,ba,fun u => False.elim (h u)⟩
  clear hit p
  induction a with
  | zero => intro v h;exact ⟨fun _ => v,fun _ a => by dsimp;omega,fun _ a => by omega,rfl⟩
  | succ a ih =>
    intro v h
    obtain ⟨y,e,hy⟩ := prev v (by omega)
    obtain ⟨b,hb,be,by'⟩ := ih y (by omega)
    refine ⟨fun i => if i=a+1 then v else b i,?_,?_,if_pos rfl⟩
    · intro i hi;dsimp only;split
      · omega
      exact hb i (by omega)
    intro i hi
    dsimp only;rw [if_neg (show i≠a+1 by omega)]
    split
    · rw [show i=a by omega,by'];exact e
    exact be i (by omega)
#print axioms trace

theorem exitPair (st : Layers A (P A f r) (C A f r) f c m s L) {x : V} (hx : L x=1)
    :
    ∃ y w,A x y ∧ A x w ∧ y≠w ∧ r≤f y ∧ f y≤f w ∧ L y=0 ∧ L w=0 ∧
    ∀ v,A x v → v≠w → L v=0 → r≤f v → f y≤f v := by
  let S := univ.filter fun v => A x v ∧ L v=0 ∧ r≤f v
  have z := st.link x (by omega)
  obtain ⟨u,v,e,g,uv,cu,cv⟩ := ((Or.resolve_right z (by rintro ⟨k,_⟩;omega))).2
  have hu : u∈S := mem_filter.mpr ⟨mem_univ _,e,st.freeze _ cu,cu.1.le⟩
  have hv : v∈S := mem_filter.mpr ⟨mem_univ _,g,st.freeze _ cv,cv.1.le⟩
  obtain ⟨y,hy,mn⟩ := S.exists_min_image f ⟨u,hu⟩
  obtain ⟨ey,zy,ry⟩ := (mem_filter.mp hy).2
  have other : ∃ w∈S,y≠w := by
    by_cases k : y=u
    · exact ⟨v,hv,k.symm ▸ uv⟩
    exact ⟨u,hu,k⟩
  obtain ⟨w,hw,n⟩ := other
  exact ⟨y,w,ey,(mem_filter.mp hw).2.1,n,ry,mn _ hw,zy,(mem_filter.mp hw).2.2.1,
    fun a b _ c d => mn _ (mem_filter.mpr ⟨mem_univ _,b,c,d⟩)⟩
#print axioms exitPair
end BurrP1.Twin.Spine.Fresh
