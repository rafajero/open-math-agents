import GridAttack
/- Erdős 628 P56. Rafael Jerônimo (@rafajero) with Codex.
   Rigidity under a change of the deleted extension. -/
namespace E628.SameRow
open Finset E628.Block E628.Partners E628.Second E628.Escape E628.SwapGrid
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W T F D : Finset V} {b c z u v : V} {f g h : V → ℕ}

def trace (D : Finset V) (f : V → ℕ) : Set (V × V) :=
  {p | p.1 ∈ D ∧ p.2 ∈ D ∧ f p.1 = f p.2}

omit [Fintype V] [DecidableEq V] in
theorem transport (tr : trace D f = trace D g) (du : u ∈ D) (dv : v ∈ D)
    (e : f u = f v) : g u = g v := by
  have t : (u,v) ∈ trace D f := ⟨du,dv,e⟩
  rw [tr] at t
  exact t.2.2

omit [DecidableEq V] in
theorem anchor (five : rk G D = 5) (df : D ⊆ F) (hf : Proper G F f)
    (sz : (F.image f).card ≤ 5) (zf : z ∈ F) : ∃ v ∈ D, f v = f z := by
  have ge : rk G D ≤ (D.image f).card := (color_minimum G D).2
    ⟨f,fun _ i _ j => hf _ (df i) _ (df j),rfl⟩
  have e := eq_of_subset_of_card_le (image_subset_image (f:=f) df) (by omega)
  exact mem_image.mp (e.symm ▸ (mem_image_of_mem f zf) : f z ∈ D.image f)

theorem change (rank : rk G W = 8) (tw : T ⊆ W) (cl : G.IsClique (T : Set V))
    (three : T.card = 3) (st : Stable G (common G W T)) (five : rk G (rest G W T) = 5)
    (zt : z ∈ T) (hb : b ∈ common G W T) (hc : c ∈ common G W T) (ne : b ≠ c)
    (hf : Proper G (W \ face T z b) f) (sf : ((W \ face T z b).image f).card ≤ 5)
    (hg : Proper G (W \ face T z c) g) (sg : ((W \ face T z c).image g).card ≤ 5)
    (tr : trace (rest G W T) f = trace (rest G W T) g)
    (du : u ∈ rest G W T) (eu : f u = f z) : g u ≠ g z := by
  intro eg
  have bz := ((commonMem G).mp hb).2 z zt
  have bg := pivotIn G (x:=z) hb ne
  obtain ⟨y,dy,ey⟩ := anchor G five (keep G hc) hg sg bg
  have n : f z ≠ f y := by
    intro e
    have j := transport tr du dy (eu.trans e)
    exact hg b bg z (cornerIn G tw zt hc) bz (ey.symm.trans (j.symm.trans eg))
  have ck : G.IsClique (↑(T.erase z) : Set V) :=
    fun _ i _ j => cl ((erase_subset _ _) i) ((erase_subset _ _) j)
  obtain ⟨m,hm,sm⟩ := (color_minimum G (T.erase z)).1
  change ((T.erase z).image m).card = rk G (T.erase z) at sm
  rw [clRank G ck,card_erase_of_mem zt,three] at sm
  obtain ⟨p,hp,bp,ep⟩ := forcedColors G (a:=6) (b:=3) (x:=b) (K:=T.erase z)
    (W:=W) (by omega) hf (show ((W \ face T z b).image f).card < 6 by omega)
    hm (by omega) (mem_image_of_mem f (keep G (z:=z) hb dy))
  have w := mem_sdiff.mp ((sigMem G).mp hp).1
  have pn : p ≠ z := fun eq => n (eq ▸ ep)
  have dp : p ∈ rest G W T := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨w.1,fun i =>
    w.2 (mem_erase.mpr ⟨pn,i⟩)⟩,fun i => st b hb p i bp⟩
  exact hg b bg p (keep G hc dp) bp (ey.symm.trans (transport tr dp dy ep).symm)
#print axioms transport
#print axioms anchor
#print axioms change
end E628.SameRow
