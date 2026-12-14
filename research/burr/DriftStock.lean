import DriftTip
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {a c n d l t s m j R : ℕ}

def fee (r : ℕ) := (r-2)/2

set_option maxHeartbeats 1800000 in
theorem stock (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (K : Fin n) (idx : K.val=R+j) (pos : 2 ≤ R)
    (budget : R+1+a+d=m+2) (cost : j ≤ a+d)
    (g : Fin n → V) (w : V) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (gi : Function.Injective (f ∘ g))
    (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (ceil : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+R)
    (mono : ∀ i k : Fin n, i.val < k.val → f (g i) < f (g k))
    (edge : A (g K) w) :
    a+d ≤ (inc A univ (g K) \ Arm.prefixSet K g).card+fee R+j := by
  let h := fun v : Fin (K.val+1) => (⟨v.val,by omega⟩ : Fin n)
  let u := g ∘ h
  have ui : Function.Injective (f ∘ u) := gi.comp (show Function.Injective h from
    fun _ _ e => Fin.ext (congrArg (@Fin.val n) e))
  have fit (v : Fin (K.val+1)) : 0 < f (u v) ∧ f (u v) ≤ K.val+1+R-1 :=
    ⟨(ceil _).1,(ceil (h v)).2.trans (by dsimp [h];omega)⟩
  let i : Fin n := ⟨K.val-1,by omega⟩
  let z : Fin n := ⟨K.val-2,by omega⟩
  have Y : i.val+1=K.val := by dsimp [i];omega
  have Z : z.val+1=i.val := by dsimp [z,i];omega
  have incl (v : Fin n) (b : v.val ≤ K.val) : g v ∈ univ.image u :=
    mem_image.mpr ⟨⟨v.val,by omega⟩,mem_univ _,rfl⟩
  have full := (Jump.inside A ori f ok.safe u ui fit (g K) (g i) (g z) w
    (incl K le_rfl) (incl i (by omega)) (incl z (by omega)) (path _ _ Y)
    (mono z i (by omega)) (mono i K (by omega)) (a:=a+d-j) (d:=0) (by omega)).2 edge
  have sub : Arm.prefixSet K g ⊆ insert w (univ.image u) := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact mem_insert_of_mem (incl _ (mem_filter.mp hk).2)
  have := card_le_card (sdiff_subset_sdiff (Subset.rfl (s:=inc A univ (g K))) sub)
  unfold fee
  omega
#print axioms stock
end BurrP1.Twin.Spine.Drift
