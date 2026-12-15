import BNBalance
namespace BurrP1.Twin.Spine.Fresh
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A]
  {c m a r s j : ℕ} {K f L G : V → ℕ} {H : V → Prop}
set_option maxHeartbeats 4800000

noncomputable def zone (f L : V → ℕ) (j : ℕ) :=
  univ.filter fun x => (f x=0 ∧ L x=0) ∨ j<L x

def Eligible (H : V → Prop) (L : V → ℕ) (j : ℕ) (x : V) :=
  (j=0 ∧ ∃ y w, A x y ∧ A x w ∧ y≠w ∧ H y ∧ H w) ∨ (0<j ∧ ∃ y, A x y ∧ L y=j)

structure Layers (K : V → ℕ) (H : V → Prop) (f : V → ℕ) (c m s : ℕ) (L : V → ℕ) : Prop where
  base : ∀ x,0<f x → (0<L x ↔ 0<K x)
  freeze : ∀ x,H x → L x=0
  descent : ∀ x y, A x y → 0<f y → f y<f x → 0<L y → L y<L x
  fresh : ∀ x y, A x y → f x=0 → 0<L x → 0<f y → L y<L x
  link : ∀ x, 0<L x → Eligible A H L (L x-1) x
  bill : ∀ x, f x=0 → 0<L x → ∃ j, j≤s ∧ j<L x ∧
    2*(m+1)+1+Terminal.debit A L j x ≤ 2*(inc A (zone f L j) x).card+c+j
  sep : ∀ x y,A x y → 0<L x → L x≤s → L x≠L y
  fee : ∀ x,f x=0 → L x=0 → ∀ j,j<s → Eligible A H L j x →
    2*(inc A (zone f L j) x).card+c+j ≤ 2*(m+1)+(inc A (High L j) x).card

def Maximal (K : V → ℕ) (H : V → Prop) (f : V → ℕ) (c m s : ℕ) (L : V → ℕ) :=
  Layers A K H f c m s L ∧ ∀ G, Layers A K H f c m s G → (∑ x,G x) ≤ ∑ x,L x

omit [Fintype V] [DecidableRel A] in
theorem backLink {x : V} (up : Wide.Rise s L G) (b : j≤s)
    (e : Eligible A H G j x) : Eligible A H L j x := by
  rcases e with h|⟨h,y,z,eq⟩
  · exact .inl h
  exact .inr ⟨h,y,z,by have := up y;omega⟩
#print axioms backLink

theorem freezeZone (up : Wide.Rise s L G) (fixed : ∀ v,0<f v → L v=0 → G v=0)
    (b : j≤s) : zone f L j=zone f G j := by
  ext v
  simp only [zone,mem_filter,mem_univ,true_and]
  have := up v;have := fixed v;omega
#print axioms freezeZone

theorem grow (st : Layers A K H f c m s L) (up : Wide.Rise s L G)
    (frozen : ∀ x,H x → G x=0)
    (fixed : ∀ x,0<f x → L x=0 → G x=0)
    (keep : ∀ x y,A x y → 0<L y → L y<L x → G y<G x)
    (new : ∀ x y,A x y → L x=0 → 0<G x → (0<f y ∨ 0<L y) → G y<G x)
    (link : ∀ x, 0<G x → Eligible A H G (G x-1) x)
    (bill : ∀ x,L x=0 → 0<G x →
      2*(m+1)+1+Terminal.debit A G s x ≤ 2*(inc A (zone f L s) x).card+c+s) :
    Layers A K H f c m s G := by
  refine ⟨?_,frozen,?_,?_,link,?_,?_,?_⟩
  · intro x h;have := st.base x h;have := up x;have := fixed x h;omega
  · intro x y e fy lt gy
    have py : 0<L y := by have := fixed y fy;omega
    exact keep x y e py (st.descent x y e fy lt py)
  · intro x y e z px fy
    by_cases eq : L x=0
    · exact new x y e eq px (.inl fy)
    by_cases ly : L y=0
    · rw [fixed _ fy ly];exact px
    exact keep x y e (by omega) (st.fresh _ _ e z (by omega) fy)
  · intro x fx gx
    by_cases zero : L x=0
    · exact ⟨s,le_rfl,by have := up x;omega,by rw [←freezeZone up fixed le_rfl]; exact bill x zero gx⟩
    obtain ⟨j,js,l,cost⟩ := st.bill _ fx (by omega)
    have less : Terminal.debit A G j x ≤ Terminal.debit A L j x := by
      apply card_le_card
      intro v hv
      obtain ⟨h,le⟩ := mem_filter.mp hv
      obtain ⟨hi,e⟩ := mem_filter.mp h
      have k := (mem_filter.mp hi).2
      have := up v
      have a : 0<L v := by
        by_contra! z
        exact le.not_gt (new v x e (by omega) (by omega) (.inr (by omega)))
      have h : L v≤L x := by
        by_contra! z
        exact le.not_gt (keep _ _ e (by omega) z)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,e⟩,h⟩
    refine ⟨j,js,by have := up x;omega,?_⟩
    rw [←freezeZone up fixed js]
    omega
  · intro x y e p b
    have := up x;have := up y
    have := st.sep x y e (by omega) (by omega)
    omega
  intro x fx gx j js e
  have := up x
  have v := st.fee x fx (by omega) j js (backLink A up js.le e)
  have sub : inc A (High L j) x ⊆ inc A (High G j) x := by
    apply filter_subset_filter
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,by have := (mem_filter.mp hy).2;have := up y;omega⟩
  rw [←freezeZone up fixed js.le]
  exact v.trans (Nat.add_le_add_left (card_le_card sub) _)
#print axioms grow
end BurrP1.Twin.Spine.Fresh
