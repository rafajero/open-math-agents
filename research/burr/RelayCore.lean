import RelayRank
namespace BurrP1.Twin.Spine.Relay
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k c d a m n : ℕ}

-- Keep the same vertex type. Isolate the vertices outside the critical set.
def Active (A : V → V → Prop) [DecidableRel A] (k : ℕ) :=
  ∀ x y, A x y → 2*k-3 ≤ (inc A univ x).card + (out A univ x).card

theorem critical (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ E : Digraph V, (∀ x y, E.Adj x y → ¬ E.Adj y x) ∧
      (∀ x y, E.Adj x y → D.Adj x y) ∧
      ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber ∧ Active E.Adj k := by
  obtain ⟨G,ori,sub,eq⟩ := Density.pruneHost D
  let u := 2*k-3
  have num : 2*k-2=u+1 := by unfold u;omega
  rw [← eq,num] at chi
  obtain ⟨S,_,bad,deg⟩ := Density.core G.Adj ori (p:=u) (by unfold u;omega) chi
  let E : Digraph V := ⟨fun x y => x ∈ S ∧ y ∈ S ∧ G.Adj x y⟩
  let : DecidableRel E.Adj := fun _ _ => Classical.propDecidable _
  refine ⟨E,fun x y h g => ori x y h.2.2 g.2.2,fun x y h => sub _ _ h.2.2,?_,?_⟩
  · rw [num,Nat.cast_add,Nat.cast_one]
    by_contra! lt
    obtain ⟨f⟩ := chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one lt)
    refine bad ⟨f,fun x hx y hy e => f.valid ?_⟩
    exact (fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact ori _ _ e e,.inl ⟨hx,hy,e⟩⟩
  intro x y e
  have hx : x ∈ S := e.1
  have i : inc E.Adj univ x = Density.inc G.Adj S x := by
    ext z
    simp [inc,Density.inc,E,hx]
  have o : out E.Adj univ x = Density.out G.Adj S x := by
    ext z
    simp [out,Density.out,E,hx]
  rw [i,o]
  exact deg _ hx
#print axioms critical

theorem spare (A : V → V → Prop) [DecidableRel A]
    (criticality : Active A (c+1+d)) (r : Fin c)
    (p : Fin c → V) (w : V) (br : A (p r) w)
    (low : (inc A univ (p r) \ univ.image p).card < d) (P : Fin c → V) :
    ∃ y, A (p r) y ∧ (∀ j, P j ≠ y) := by
  have bd (g : Fin c → V) : (univ.image g).card ≤ c := card_image_le.trans (by simp)
  have cnt := criticality _ _ br
  have size := card_sdiff_add_card_inter (inc A univ (p r)) (univ.image p)
  have u := (card_le_card (show inc A univ (p r) ∩ univ.image p ⊆ univ.image p from
    inter_subset_right)).trans (bd p)
  have t := bd P
  obtain ⟨y,hy,h⟩ := exists_mem_notMem_of_card_lt_card
    (s:=univ.image P) (t:=out A univ (p r)) (by omega)
  exact ⟨y,(mem_filter.mp hy).2,fun j e => h (mem_image.mpr ⟨j,mem_univ _,e⟩)⟩
#print axioms spare

-- A ranked spine of the required length, plus a much longer continuation.
set_option maxHeartbeats 2100000 in
theorem track (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (pos : 0 < r.val) (len : c=r.val+1+a) (long : n=r.val+1+(2*a+2*d))
    {s : ℕ} (f : V → ℕ) (ok : Wide.Stage A m s f) (reach : ∃ v, n+r.val-1 ≤ f v) :
    ∃ (p : Fin c → V) (w : V) (q : ℕ → V),
      Function.Injective p ∧ (∀ j, p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      (∀ i, f (p i) ≤ r.val+i.val) ∧ (∀ i, 0 < f (p i)) ∧
      (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
      Function.Injective (f ∘ p) ∧
      (∀ j K, j.val+a<K.val → A (p j) (p K) → f (p j) ≤ r.val) ∧
      (0 < a → A (q 0) (p r)) ∧
      (∀ i, i+1 < 2*a+2*d → A (q (i+1)) (q i)) ∧
      (∀ i < 2*a+2*d, q i ∉ Arm.prefixSet r p) ∧
      (∀ i j, i < 2*a+2*d → j < 2*a+2*d → q i=q j → i=j) := by
  let R : Fin n := ⟨r.val,by omega⟩
  obtain ⟨g,w,gi,sep,path,br,_,_,ceil,positive,mono,pi,back⟩ :=
    ranked A R long pos a f ok reach
  let h := fun i : Fin c => (⟨i.val,by omega⟩ : Fin n)
  let Q (v : ℕ) : Fin n := if k : r.val+1+v<n then ⟨r.val+1+v,k⟩ else R
  have qv (v : ℕ) (l : v < 2*a+2*d) : (Q v).val=r.val+1+v := by
    have b : r.val+1+v<n := by omega
    simp [Q,b]
  have hi : Function.Injective h := fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
  refine ⟨g ∘ h,w,g ∘ Q,gi.comp hi,fun j => sep _ (by change j.val ≤ r.val+a;omega),
    fun i j t => path _ _ t,br,fun i => ceil (h i),fun i => positive (h i),
    fun i j e => mono (h i) (h j) e,pi.comp hi,?_,?_,?_,?_,?_⟩
  · intro j K far e
    exact back (h j) (h K) (by change j.val<r.val;omega) far e
  · intro e
    exact path R (Q 0) (by rw [qv _ (by omega)])
  · intro i l
    exact path _ _ (by rw [qv _ (by omega),qv _ l];omega)
  · intro i l hit
    obtain ⟨j,hj,eq⟩ := mem_image.mp hit
    have t := (mem_filter.mp hj).2
    have b : j.val=(Q i).val := congrArg Fin.val (gi eq)
    rw [qv i l] at b;omega
  intro i j l v eq
  have b := congrArg Fin.val (gi eq)
  rw [qv i l,qv j v] at b
  omega
#print axioms track
end BurrP1.Twin.Spine.Relay
