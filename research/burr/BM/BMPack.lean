import BMHoles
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
/-- Variante de Packing.packed. A ausência de um leque de comprimento
    l poupa ⌊N/l⌋ posições em cada intervalo usado na indução. -/
theorem packedHoles {l : ℕ} (P : Fin n → V) (inj : Function.Injective P)
    (path : ∀ i j : Fin n,i.val+1=j.val → A (P j) (P i))
    (x : V) (ban : NoFan A l) (N L m : ℕ)
    (E : Finset V) (Y : Finset (Fin n))
    (site : ∀ y∈Y, y.val+N≤n ∧ A (P y) x)
    (many : (m-1)*(N-N/l)<Y.card)
    (hit : ∀ y∈Y, ∃ T : Finset V, L≤(E ∩ T).card ∧
      ∀ v∈T, ∃ j : Fin n,y.val≤j.val ∧ j.val<y.val+N ∧ P j=v) :
    m*L≤E.card := by
  induction m generalizing E Y with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_sub_cancel] at many
    obtain ⟨y,hy,mn⟩ := Y.exists_min_image Fin.val (card_pos.mp (by omega))
    obtain ⟨T,loss,cover⟩ := hit y hy
    let H := Y.filter fun j => j.val<y.val+N
    have count := holes P inj path x (site y hy).1 ban H (by
      intro j hj
      obtain ⟨jy,hi⟩ := mem_filter.mp hj
      exact ⟨mn _ jy,hi,(site _ jy).2⟩)
    have total : m*L≤(E \ T).card := by
      by_cases zero : m=0
      · simp [zero]
      apply ih _ (Y \ H)
      · intro z hz
        exact site z (mem_sdiff.mp hz).1
      · have := card_sdiff_add_card_eq_card (show H⊆Y from filter_subset _ _)
        have eq : m*(N-N/l)=(m-1)*(N-N/l)+(N-N/l) := by
          rw [← Nat.succ_mul,show (m-1).succ=m by omega]
        omega
      intro z hz
      obtain ⟨zy,out⟩ := mem_sdiff.mp hz
      have gap : y.val+N≤z.val := le_of_not_gt (fun h => out (mem_filter.mpr ⟨zy,h⟩))
      obtain ⟨U,paid,mem⟩ := hit z zy
      refine ⟨U,paid.trans (card_le_card ?_),mem⟩
      intro v hv
      obtain ⟨ve,vu⟩ := mem_inter.mp hv
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨ve,fun vt => ?_⟩,vu⟩
      obtain ⟨j,_,hi,ej⟩ := cover _ vt
      obtain ⟨k,lo,_,ek⟩ := mem _ vu
      have := congrArg Fin.val (inj (ej.trans ek.symm))
      omega
    rw [Nat.succ_mul]
    exact (Nat.add_le_add total loss).trans (card_sdiff_add_card_inter E T).le
#print axioms packedHoles


end BurrP1.Twin.Spine.Rigid
