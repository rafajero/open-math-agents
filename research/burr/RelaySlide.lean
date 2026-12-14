import RelayCore
namespace BurrP1.Twin.Spine.Relay
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d a : ℕ}

set_option maxHeartbeats 1800000 in
theorem shift (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (len : c=r.val+1+a) (pos : 0<a)
    (p : Fin c → V) (q : ℕ → V) (injp : Function.Injective p)
    (path : ∀ j k, j.val+1=k.val → A (p k) (p j))
    (start : 0 < a → A (q 0) (p r))
    (chain : ∀ i, i+1 < 2*a+2*d → A (q (i+1)) (q i))
    (free : ∀ i < 2*a+2*d, q i ∉ Arm.prefixSet r p)
    (injq : ∀ i j, i < 2*a+2*d → j < 2*a+2*d → q i=q j → i=j)
    (supply : 2*d+a+1 ≤ 2*(inc A univ (p r) \ Arm.prefixSet r p).card) :
    ∃ P : Fin c → V, Function.Injective P ∧
      (∀ j k, j.val+1=k.val → A (P k) (P j)) ∧
      (∀ j, j.val ≤ r.val → P j=p j) ∧ d ≤ (inc A univ (p r) \ univ.image P).card := by
  obtain ⟨b,cap,link,room⟩ := Jump.choose A (Arm.prefixSet r p) (p r) q
    (r:=a-1) (a:=a) (d:=d) (by unfold Jump.Room;omega) start free injq (by omega)
  let t (j : Fin c) := b+(j.val-(r.val+1))
  let P (j : Fin c) := if j.val ≤ r.val then p j else q (t j)
  have mem (j : Fin c) (hj : j.val ≤ r.val) : p j ∈ Arm.prefixSet r p :=
    mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  have sm (j : Fin c) (hj : j.val ≤ r.val) : P j=p j := if_pos hj
  have lg (j : Fin c) (hj : r.val < j.val) : P j=q (t j) := if_neg (by omega)
  have lim (j) : t j < 2*a+2*d := by unfold t;omega
  refine ⟨P,?_,?_,sm,room.trans (card_le_card (sdiff_subset_sdiff Subset.rfl ?_))⟩
  · intro j k e
    by_cases lo : j.val ≤ r.val
    · rw [sm j lo] at e
      by_cases l : k.val ≤ r.val
      · rw [sm k l] at e;exact injp e
      rw [lg k (by omega)] at e
      exact False.elim (free _ (lim k) (e ▸ mem j lo))
    rw [lg j (by omega)] at e
    by_cases l : k.val ≤ r.val
    · rw [sm k l] at e
      exact False.elim (free _ (lim j) (e.symm ▸ mem k l))
    rw [lg k (by omega)] at e
    have eq := injq _ _ (lim j) (lim k) e
    apply Fin.ext
    unfold t at eq;omega
  · intro j k e
    by_cases l : k.val ≤ r.val
    · rw [sm k l,sm j (by omega)]
      exact path _ _ e
    rw [lg k (by omega)]
    by_cases low : j.val ≤ r.val
    · rw [sm j low,show t k=b by unfold t;omega,show j=r by apply Fin.ext;omega]
      exact link pos
    have eq : t k=t j+1 := by unfold t;omega
    rw [lg j (by omega),eq]
    exact chain _ (eq ▸ lim k)
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  by_cases l : j.val ≤ r.val
  · rw [sm j l];exact mem_union_left _ (mem j l)
  rw [lg j (by omega)]
  exact mem_union_right _ (mem_image.mpr ⟨t j,mem_Ico.mpr (by unfold t;omega),rfl⟩)
#print axioms shift

theorem move (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Active A (c+1+d)) (r : Fin c) (len : c=r.val+1+a) (pos : 0<a)
    (p : Fin c → V) (q : ℕ → V) (w : V) (injp : Function.Injective p)
    (sep : ∀ j, p j ≠ w) (br : A (p r) w)
    (path : ∀ j k, j.val+1=k.val → A (p k) (p j))
    (start : 0 < a → A (q 0) (p r))
    (chain : ∀ i, i+1 < 2*a+2*d → A (q (i+1)) (q i))
    (free : ∀ i < 2*a+2*d, q i ∉ Arm.prefixSet r p)
    (injq : ∀ i j, i < 2*a+2*d → j < 2*a+2*d → q i=q j → i=j)
    (supply : 2*d+a+1 ≤ 2*(inc A univ (p r) \ Arm.prefixSet r p).card) :
    ∃ (P : Fin c → V) (y : V), Function.Injective P ∧ (∀ j, P j ≠ y) ∧
      (∀ j k, j.val+1=k.val → A (P k) (P j)) ∧ A (P r) y ∧
      (∀ j, j.val ≤ r.val → P j=p j) ∧ d ≤ (inc A univ (P r) \ insert y (univ.image P)).card := by
  have keep (P : Fin c → V) (y : V) (e : A (p r) y) (ok : d ≤ (inc A univ (p r) \ univ.image P).card) :
      d ≤ (inc A univ (p r) \ insert y (univ.image P)).card := by
    apply ok.trans;apply card_le_card
    intro z hz
    obtain ⟨h,g⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨h,fun u => ?_⟩
    have := (mem_insert.mp u).resolve_right g
    subst z;exact ori _ _ e (mem_filter.mp h).2
  by_cases done : d ≤ (inc A univ (p r) \ univ.image p).card
  · exact ⟨p,w,injp,sep,path,br,fun _ _ => rfl,keep p w br done⟩
  obtain ⟨P,i,h,l,t⟩ := shift A r len pos p q injp path start chain free injq supply
  obtain ⟨y,e,g⟩ := spare A act r p w br (by omega) P
  refine ⟨P,y,i,g,h,?_,l,?_⟩ <;> rw [l r le_rfl]
  · exact e
  exact keep P y e t
#print axioms move
end BurrP1.Twin.Spine.Relay
