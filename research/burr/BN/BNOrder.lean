import BNMove
import BNSeed
namespace BurrP1.Twin.Spine.Fresh
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A]
  {c m a r s j : ℕ} {K f L G : V → ℕ} {H : V → Prop}
set_option maxHeartbeats 4800000
noncomputable def lift (f L : V → ℕ) (v : V) :=
  if L v=0 then f v else univ.sup f+L v

theorem lifted (f L : V → ℕ) (v : V) : f v ≤ lift f L v := by
  have : f v ≤ univ.sup f := le_sup (mem_univ v)
  unfold lift;split <;> omega
#print axioms lifted

theorem transfer (peak : DownCut.Peak A r a m (r-1) f) (hr : 4≤r)
    (st : Layers A (P A f r) (C A f r) f c m s L) (x : V) (pos : 0<f x) :
    Fund A m r (lift f L) x := by
  obtain ⟨q,qs,lt,cert⟩ := bill A peak hr x pos
  have lb (v) (fv : 0<f v) (lv : 0<L v) : r<f v := high A ((st.base _ fv).mp lv)
  have up (v) : f v ≤ lift f L v := lifted _ _ _
  have into : inc A (pool f q) x ⊆ inc A (pool (lift f L) q) x := by
    apply filter_subset_filter
    intro v hv
    have t := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have top : f x ≤ univ.sup f := le_sup (mem_univ x)
    have := up v
    unfold lift;split <;> omega
  have less : Terminal.debit A (lift f L) q x ≤ Terminal.debit A f q x := by
    apply card_le_card
    intro v hv
    obtain ⟨h,le⟩ := mem_filter.mp hv
    obtain ⟨hi,e⟩ := mem_filter.mp h
    have p := (mem_filter.mp hi).2
    have cap : f x≤univ.sup f := le_sup (mem_univ x)
    have sep (l : L x<L v) : False := by unfold lift at le;split_ifs at le <;> omega
    have fv : 0<f v := by
      by_contra! z
      by_cases k : L v=0
      · simp only [lift,if_pos k] at p;omega
      exact sep (st.fresh v x e (by omega) (by omega) pos)
    have le' : f v≤f x := by
      by_contra! gt
      by_cases k : L x=0
      · rw [show lift f L x=f x from if_pos k] at le
        have := up v;omega
      exact sep (st.descent _ _ e pos gt (by omega))
    have low : q<f v := by
      by_cases k : L v=0
      · rwa [show lift f L v=f v from if_pos k] at p
      have := lb _ fv (by omega);omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,low⟩,e⟩,le'⟩
  have := card_le_card into
  exact ⟨q,by omega,lt.trans_le (up x),by omega⟩
#print axioms transfer
end BurrP1.Twin.Spine.Fresh
