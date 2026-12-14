import DriftStock
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a s m l t j : ℕ}

set_option maxHeartbeats 2200000 in
theorem sectionOf (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (K : Fin n) (len : c=r.val+1+a) (arm : 0<a)
    (idx : K.val=r.val+j) (fit : l+s ≤ a) (room : K.val+1+a+(l+s-1) ≤ n)
    (g : Fin n → V) (gi : Function.Injective g)
    (path : ∀ v w, v.val+1=w.val → A (g w) (g v))
    (stock : a+l ≤ (inc A univ (g K) \ Arm.prefixSet K g).card+s) :
    ∃ h : Fin c → Fin n, Function.Injective h ∧ h r=K ∧
      (∀ i, j+i.val ≤ (h i).val ∧ (h i).val ≤ j+i.val+(l+s-1)) ∧
      (∀ i k, i.val < k.val → k.val+(h i).val ≤ i.val+(h k).val) ∧
      (∀ i k, i.val+1=k.val → A (g (h k)) (g (h i))) ∧
      l ≤ (inc A univ (g K) \ (Arm.prefixSet K g ∪ univ.image (g ∘ h))).card := by
  let Q (v : ℕ) : Fin n := if k : K.val+1+v<n then ⟨K.val+1+v,k⟩ else K
  let q := g ∘ Q
  have qv (v) (h : v < a+(l+s-1)) : (Q v).val=K.val+1+v := by
    have b : K.val+1+v<n := by omega
    simp [Q,b]
  let B := Arm.prefixSet K g
  have free (v) (h : v < a+(l+s-1)) : q v ∉ B := by
    intro hx
    obtain ⟨i,hi,eq⟩ := mem_image.mp hx
    have b := (mem_filter.mp hi).2
    have c' : i.val=(Q v).val := congrArg Fin.val (gi eq)
    have := qv v h
    omega
  have qi (v z) (h : v < a+(l+s-1)) (k : z < a+(l+s-1)) (eq : q v=q z) : v=z := by
    have e' : (Q v).val=(Q z).val := congrArg Fin.val (gi eq)
    rw [qv v h,qv z k] at e';omega
  obtain ⟨b,cap,link,slots⟩ := choose A B (g K) q (r:=s) (a:=a) (d:=l) arm fit
    (path K (Q 0) (by rw [qv _ (by omega)])) free qi stock
  let h (i : Fin c) : Fin n := ⟨if i.val ≤ r.val then j+i.val else j+i.val+b,by split <;> omega⟩
  have hr : h r=K := Fin.ext (by dsimp [h];split <;> omega)
  have hi : Function.Injective h := by
    intro i k eq
    have := congrArg Fin.val eq
    apply Fin.ext
    simp only [h] at this;split_ifs at this <;> omega
  let p := g ∘ h
  have pe (i k : Fin c) (d : i.val+1=k.val) : A (p k) (p i) := by
    by_cases piv : i=r
    · subst i
      have eq : h k=Q b := Fin.ext (by rw [qv _ (by omega)];dsimp [h];split <;> omega)
      simpa only [p,q,Function.comp_apply,hr,eq] using link
    have ne : i.val ≠ r.val := fun eq => piv (Fin.ext eq)
    apply path
    simp only [h];split_ifs <;> omega
  let S := B ∪ (Ico b (b+a)).image q
  have incl (v : Fin n) (le : v.val ≤ K.val) : g v ∈ S :=
    mem_union_left _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,le⟩,rfl⟩)
  have mem (i) : p i ∈ S := by
    by_cases lo : i.val ≤ r.val
    · exact incl _ (by dsimp [h];split <;> omega)
    let v := b+(i.val-(r.val+1))
    have eq : Q v=h i := Fin.ext (by rw [qv _ (by unfold v;omega)];dsimp [h,v];split <;> omega)
    exact mem_union_right _ (mem_image.mpr ⟨v,mem_Ico.mpr (by unfold v;omega),congrArg g eq⟩)
  refine ⟨h,hi,hr,?_,?_,pe,slots.trans (card_le_card (sdiff_subset_sdiff Subset.rfl ?_))⟩
  · intro i
    simp only [h]
    split <;> omega
  · intro i k lt
    simp only [h];split_ifs <;> omega
  apply union_subset (show Arm.prefixSet K g ⊆ S from subset_union_left)
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact mem i
#print axioms sectionOf
end BurrP1.Twin.Spine.Drift
