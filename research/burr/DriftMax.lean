import DriftSlide
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

set_option maxHeartbeats 3200000 in
theorem advance (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (span : r.val+(3*r.val-3)<c)
    (large : r.val ≤ t) (room : c+2*t+r.val-2 ≤ n)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (g : Fin n → V) (w : V) (gi : Function.Injective (f ∘ g))
    (sep : ∀ i, g i ≠ w) (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (cap : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+r.val)
    (mono : ∀ i k : Fin n, i.val < k.val → f (g i)<f (g k))
    (base : Fin n) (start : base.val=r.val) (edge : A (g base) w)
    (deg : c+(l+t) ≤ (inc A univ w).card+r.val)
    (absent : ¬ ContainsSubdigraph D (Relay.target r l t)) :
    ∃ (K : Fin n) (j : ℕ), K.val=r.val+j ∧ A (g K) w ∧ j ≤ 2*t+r.val-2 ∧
      t ≤ (hits A w g j).card ∧ ∀ v ≤ j, v ≤ 2*(hits A w g v).card+3*r.val-3 := by
  let H := fun v => (hits A w g v).card
  let valid := fun k : Fin n =>
    r.val ≤ k.val ∧ A (g k) w ∧ k.val-r.val ≤ 2*t+r.val-2 ∧
      (k.val=r.val ∨ r.val+(k.val-r.val) ≤ 2*H (k.val-r.val)+2) ∧
      ∀ v ≤ k.val-r.val, v ≤ 2*H v+3*r.val-3
  let S := univ.filter valid
  have b : base ∈ S := mem_filter.mpr ⟨mem_univ _,start.ge,edge,by omega,.inl start,by intros;omega⟩
  obtain ⟨K,hK,mx⟩ := S.exists_max_image Fin.val ⟨base,b⟩
  obtain ⟨lo,br,paid,ratio,prior⟩ := (mem_filter.mp hK).2
  let j := K.val-r.val
  change K.val=r.val ∨ r.val+j ≤ 2*H j+2 at ratio
  change j ≤ 2*t+r.val-2 at paid
  have eqK : K.val=r.val+j := by unfold j;omega
  refine ⟨K,j,eqK,br,paid,?_,prior⟩
  change t ≤ H j
  by_contra poor
  let h := fun i : Fin c => (⟨j+i.val,by omega⟩ : Fin n)
  have idx (i) : (h i).val=j+i.val := rfl
  have hr : h r=K := Fin.ext (by rw [idx];omega)
  have hi : Function.Injective h := by
    intro i k a
    have := congrArg Fin.val a
    rw [idx,idx] at this;exact Fin.ext (by omega)
  let p := g ∘ h
  have fit (i) : 0 < f (p i) ∧ f (p i) ≤ c+(r.val+j)-1 :=
    ⟨(cap _).1,(cap (h i)).2.trans (by rw [idx];omega)⟩
  let L := if j=0 then 3*r.val-3 else 2*r.val-2
  have lim : r.val ≤ L ∧ L ≤ 3*r.val-3 := by unfold L;split <;> omega
  obtain ⟨i,lt,le,tip,units⟩ := next D A ori sub r pos L lim.1 (by omega) budget f ok p w (gi.comp hi)
    (fun _ => sep _) (fun _ _ e => path _ _ (by rw [idx,idx];omega)) fit
    (fun _ _ e => mono _ _ (by rw [idx,idx];omega))
    (by simp only [p,Function.comp_apply,hr];exact br) (by omega) deg absent
  let e := i.val-r.val
  have extra : H j+(hits A w p e).card ≤ H (j+e) := grow A w g (Function.Injective.of_comp gi) h idx e
  have up : (h i).val-r.val=j+e := by rw [idx];unfold e;omega
  change L+1 ≤ (hits A w p e).card+r.val at units
  have maxL : j+L ≤ 2*t+r.val-2 := by unfold L;split <;> omega
  have ne : (h i).val ≤ K.val := by
    apply mx
    refine mem_filter.mpr ⟨mem_univ _,by rw [idx];omega,tip,?_,?_,?_⟩
    · rw [idx];omega
    · rw [up];right
      have : e ≤ L := by unfold e;omega
      unfold L at *
      split_ifs at * <;> omega
    intro v hv
    by_cases small : v ≤ j
    · exact prior v small
    have hh : H j ≤ H v := card_le_card (hits_mono A w g (by omega))
    rw [idx] at hv;omega
  rw [idx] at ne;omega
#print axioms advance

end BurrP1.Twin.Spine.Drift
