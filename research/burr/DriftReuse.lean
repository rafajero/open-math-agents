import DriftMany
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n d l t s m j R : ℕ}



set_option maxHeartbeats 1800000 in
theorem localStock (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (K : Fin n) (idx : K.val=R) (pos : 2 ≤ R)
    (budget : R+1+a+d=m+2)
    (g : Fin n → V) (w : V) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (gi : Function.Injective (f ∘ g))
    (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (ceil : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+(R+j))
    (mono : ∀ i k : Fin n, i.val < k.val → f (g i) < f (g k))
    (edge : A (g K) w) :
    a+d ≤ (inc A univ (g K) \ Arm.prefixSet K g).card+fee (R+j) := by
  let h := fun v : Fin (K.val+1) => (⟨v.val,by omega⟩ : Fin n)
  let u := g ∘ h
  have ui : Function.Injective (f ∘ u) := gi.comp (show Function.Injective h from
    fun _ _ e => Fin.ext (congrArg (@Fin.val n) e))
  have fit (v : Fin (K.val+1)) : 0 < f (u v) ∧ f (u v) ≤ K.val+1+(R+j)-1 :=
    ⟨(ceil _).1,(ceil (h v)).2.trans (by dsimp [h];omega)⟩
  let i : Fin n := ⟨K.val-1,by omega⟩
  let z : Fin n := ⟨K.val-2,by omega⟩
  have Y : i.val+1=K.val := by dsimp [i];omega
  have Z : z.val+1=i.val := by dsimp [z,i];omega
  have incl (v : Fin n) (b : v.val ≤ K.val) : g v ∈ univ.image u :=
    mem_image.mpr ⟨⟨v.val,by omega⟩,mem_univ _,rfl⟩
  have full := (Jump.inside A ori f ok.safe u ui fit (g K) (g i) (g z) w
    (incl K le_rfl) (incl i (by omega)) (incl z (by omega)) (path _ _ Y)
    (mono z i (by omega)) (mono i K (by omega)) (a:=a+d) (d:=0) (by omega)).2 edge
  have sub : Arm.prefixSet K g ⊆ insert w (univ.image u) := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact mem_insert_of_mem (incl _ (mem_filter.mp hk).2)
  have := card_le_card (sdiff_subset_sdiff (Subset.rfl (s:=inc A univ (g K))) sub)
  unfold fee
  omega
#print axioms localStock

set_option maxHeartbeats 2400000 in
theorem reuse (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (arm : 0<a)
    (fit : l+fee (r.val+j) ≤ a) (extra : c+j+(l+fee (r.val+j)-1) ≤ n)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (g : Fin n → V) (w : V) (gi : Function.Injective (f ∘ g))
    (sep : ∀ i, g i ≠ w) (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (cap : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+r.val)
    (mono : ∀ i k : Fin n, i.val < k.val → f (g i) < f (g k))
    (K : Fin n) (idx : K.val=r.val+j) (e : A (g K) w)
    (mass : t ≤ (hits A w g j).card) : ContainsSubdigraph D (Relay.target r l t) := by
  obtain ⟨U,us,sz⟩ := exists_subset_card_eq mass
  have inj : Function.Injective g := Function.Injective.of_comp gi
  let h := fun i : Fin (n-j) => (⟨j+i.val,by omega⟩ : Fin n)
  let P : Fin (n-j) := ⟨r.val,by omega⟩
  have hp : h P=K := Fin.ext (by dsimp [h,P];omega)
  have pp : P.val=r.val := rfl
  let u := g ∘ h
  have up : u P=g K := by simp [u,hp]
  have hi : Function.Injective h := by
    intro i k a
    have := congrArg Fin.val a
    dsimp [h] at this;exact Fin.ext (by omega)
  have dis (i) : u i ∉ U := by
    intro v
    obtain ⟨z,hz,eq⟩ := mem_image.mp (mem_inter.mp (us v)).2
    have a : z=h i := inj eq
    have b := (mem_filter.mp hz).2
    rw [a] at b;dsimp [h] at b;omega
  have pe (i k) (b : i.val+1=k.val) : clearOf A U (u k) (u i) :=
    ⟨path _ _ (by dsimp [h];omega),dis _⟩
  have label (v) : 0 < f (u v) ∧ f (u v) ≤ v.val+(r.val+j) :=
    ⟨(cap _).1,(cap (h v)).2.trans (by dsimp [h];omega)⟩
  have bound := localStock A ori P pp pos (a:=a) (d:=l+t) (by omega) u w f ok
    (gi.comp hi) (fun _ _ l => path _ _ (by dsimp [h];omega)) label
    (fun _ _ l => mono _ _ (by dsimp [h];omega)) (by rw [up];exact e)
  have incl : inc A univ (u P) \ Arm.prefixSet P u ⊆
      (inc (clearOf A U) univ (u P) \ Arm.prefixSet P u) ∪ U := by
    intro x hx
    obtain ⟨inI,free⟩ := mem_sdiff.mp hx
    by_cases hu : x ∈ U
    · exact mem_union_right _ hu
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp inI).2,hu⟩,free⟩)
  have := (card_le_card incl).trans (card_union_le _ _)
  obtain ⟨b,bi,bp,_,_,arcs,slots⟩ := sectionOf (clearOf A U) r P len (by omega)
    (j:=0) (by omega) fit (by omega) u (inj.comp hi) pe (by omega)
  have pivot : (u ∘ b) r=u P := by simp only [Function.comp_apply,bp]
  refine finish D A ori sub r (u ∘ b) w ((inj.comp hi).comp bi) (fun _ => sep _)
    (fun i k a => (arcs i k a).1) (by rw [pivot,up];exact e) U ?_ sz.ge ?_
  · intro x hx
    refine mem_sdiff.mpr ⟨(mem_inter.mp (us hx)).1,?_⟩
    intro v
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    exact dis (b i) hx
  rw [pivot]
  apply slots.trans
  apply card_le_card
  intro x hx
  obtain ⟨hx,free⟩ := mem_sdiff.mp hx
  obtain ⟨arc,no⟩ := (mem_filter.mp hx).2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arc⟩,fun z =>
    (mem_union.mp z).elim no (fun y => free (mem_union_right _ y))⟩
#print axioms reuse

end BurrP1.Twin.Spine.Drift
