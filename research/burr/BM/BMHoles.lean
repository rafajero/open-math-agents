import BMPath
namespace BurrP1.Twin.Spine.Rigid
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


omit [Fintype V] in
theorem holes {L s : ℕ} (P : Fin n → V) (inj : Function.Injective P)
    (path : ∀ i j : Fin n,i.val+1=j.val → A (P j) (P i))
    (x : V) (bound : c+s≤n) (ban : NoFan A L)
    (Y : Finset (Fin n))
    (site : ∀ j ∈ Y, c≤j.val ∧ j.val<c+s ∧ A (P j) x) : Y.card+s/L≤s := by
  have room : (s/L)*L≤s := Nat.div_mul_le_self s L
  have miss (i : Fin (s/L)) : ∃ j : Fin n, c+i.val*L≤j.val ∧
      j.val<c+(i.val+1)*L ∧ ¬ A (P j) x := by
    have hi := Nat.mul_le_mul_right L (show i.val+1≤s/L by omega)
    rw [Nat.succ_mul] at hi
    let h (v : Fin L) : Fin n := ⟨c+i.val*L+v.val,by omega⟩
    have hv (v) : (h v).val=c+i.val*L+v.val := rfl
    by_contra! none
    apply ban x (P ∘ h)
    · apply inj.comp
      intro v w e
      have g := congrArg Fin.val e
      rw [hv,hv] at g;exact Fin.ext (by omega)
    · intro v w e;apply path;rw [hv,hv];omega
    intro v;apply none;rw [hv];omega
    rw [hv,Nat.succ_mul];omega
  choose h hh using miss
  have disj (i j : Fin (s/L)) (lt : i.val<j.val) : (h i).val<(h j).val := by
    have k := Nat.mul_le_mul_right L (show i.val+1≤j.val from lt)
    exact (hh i).2.1.trans_le ((Nat.add_le_add_left k _).trans (hh j).1)
  have hi : Function.Injective h := by
    intro i j e
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact (ne_of_lt (disj i j lt) (congrArg Fin.val e)).elim
    · exact Fin.ext eq
    exact (ne_of_lt (disj j i gt) (congrArg Fin.val e.symm)).elim
  have dis : Disjoint Y (univ.image h) := by
    apply Finset.disjoint_left.mpr
    intro j jy jm
    obtain ⟨i,_,rfl⟩ := mem_image.mp jm
    exact (hh i).2.2 (site _ jy).2.2
  have span := Ascent.width (Y ∪ univ.image h) c (c+s) (by
    intro j hj
    rcases mem_union.mp hj with jy|jm
    · exact ⟨(site j jy).1,(site j jy).2.1⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp jm
    have hi := Nat.mul_le_mul_right L (show i.val+1≤s/L by omega)
    have := hh i;omega)
  rw [card_union_of_disjoint dis,card_image_of_injective _ hi,card_univ,Fintype.card_fin] at span
  omega
#print axioms holes
end BurrP1.Twin.Spine.Rigid
