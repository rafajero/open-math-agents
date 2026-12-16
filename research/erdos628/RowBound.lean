import SameRow
/- Erdős 628 P56. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.RowBound
open Finset E628.Block E628.Partners E628.Second E628.Escape E628.SwapGrid E628.SameRow E628.GridAttack
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W T Q B : Finset V} {z b : V} {h : V → ℕ}

theorem outside (rank : rk G W = 8) (blocked : Blocked G W T)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (sz : Q.card = 3)
    (three : T.card = 3) (zt : z ∈ T) (hb : b ∈ common G W T) (zq : z ∈ Q) (bq : b ∈ Q) :
    ∃ u ∈ common G W Q, u ∉ T := by
  have low := blocked z zt b hb Q qw cq sz zq bq
  have big := faceDegree G (a:=6) (by omega) (by decide) qw cq sz low
  by_contra! bad
  have sub : common G W Q ⊆ T := bad
  have l := card_le_card sub
  omega

theorem edge (rank : rk G W = 8) (blocked : Blocked G W T)
    (tw : T ⊆ W) (cl : G.IsClique (T : Set V)) (three : T.card = 3)
    (st : Stable G (common G W T)) (zt : z ∈ T) (hb : b ∈ common G W T) :
    ∃ u ∈ rest G W T, ∃ v ∈ rest G W T, G.Adj z u ∧ G.Adj z v ∧ G.Adj u v := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T.erase z).card by rw [card_erase_of_mem zt,three]; decide)
  obtain ⟨nx,xt⟩ := mem_erase.mp hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((T.erase z).erase x).card by
    rw [card_erase_of_mem hx,card_erase_of_mem zt,three]; decide)
  obtain ⟨ny,hy'⟩ := mem_erase.mp hy
  obtain ⟨nz,yt⟩ := mem_erase.mp hy'
  have zb := (mem_sdiff.mp ((commonMem G).mp hb).1).2
  have yb : y ≠ b := fun e => zb (e ▸ yt)
  have zq : z ∈ face T x b := mem_insert_of_mem (mem_erase.mpr ⟨nx.symm,zt⟩)
  have bq : b ∈ face T x b := mem_insert_self _ _
  have yq : y ∈ face T x b := mem_insert_of_mem (mem_erase.mpr ⟨ny,yt⟩)
  obtain ⟨qw,cq,sz⟩ := data G tw cl three xt hb
  obtain ⟨u,hu,ut⟩ := outside G rank blocked qw cq sz three zt hb zq bq
  obtain ⟨rw',cr,sr⟩ := data G qw cq sz yq hu
  have br : b ∈ face (face T x b) y u := mem_insert_of_mem (mem_erase.mpr ⟨yb.symm,bq⟩)
  have zr : z ∈ face (face T x b) y u := mem_insert_of_mem (mem_erase.mpr ⟨nz.symm,zq⟩)
  obtain ⟨v,hv,vt⟩ := outside G rank blocked rw' cr sr three zt hb zr br
  have p := (commonMem G).mp hu
  have q := (commonMem G).mp hv
  exact ⟨u,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp p.1).1,ut⟩,
      fun i => st u i b hb (p.2 b bq)⟩,
    v,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp q.1).1,vt⟩,
      fun i => st v i b hb (q.2 b br)⟩,
    (p.2 z zq).symm,(q.2 z zr).symm,(q.2 u (mem_insert_self _ _)).symm⟩

theorem capacity (rank : rk G W = 8) (blocked : Blocked G W T)
    (tw : T ⊆ W) (cl : G.IsClique (T : Set V)) (three : T.card = 3)
    (st : Stable G (common G W T)) (five : rk G (rest G W T) = 5)
    (zt : z ∈ T) (sub : B ⊆ common G W T)
    (ph : Proper G (rest G W T) h) (sh : ((rest G W T).image h).card ≤ 5)
    (same : ∀ b ∈ B, ∃ f : V → ℕ, Proper G (W \ face T z b) f ∧
       ((W \ face T z b).image f).card ≤ 5 ∧ trace (rest G W T) f = trace (rest G W T) h) :
    B.card ≤ 3 := by
  classical
  by_cases e : B.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp e]
  obtain ⟨b,hb⟩ := e
  obtain ⟨x,dx,y,dy,zx,zy,xy⟩ := edge G rank blocked tw cl three st zt (sub hb)
  choose! f pf sf tf using same
  have anc := fun c (hc : c ∈ B) =>
    anchor G five (keep G (sub hc)) (pf c hc) (sf c hc) (cornerIn G tw zt (sub hc))
  let _ : Nonempty V := ⟨z⟩
  choose! a da ea using anc
  let k := fun c => h (a c)
  have inj : Set.InjOn k (B : Set V) := by
    intro c hc d hd eq
    by_contra ne
    have away := SameRow.change G rank tw cl three st five zt (sub hc) (sub hd) ne
      (pf c hc) (sf c hc) (pf d hd) (sf d hd) ((tf c hc).trans (tf d hd).symm)
      (da c hc) (ea c hc)
    exact away ((transport (tf d hd).symm (da c hc) (da d hd) eq).trans (ea d hd))
  have avoid : ∀ u ∈ rest G W T, G.Adj z u → ∀ c ∈ B, k c ≠ h u := by
    intro u du zu c hc eq
    have off := transport (tf c hc).symm (da c hc) du eq
    exact pf c hc z (cornerIn G tw zt (sub hc)) u (keep G (sub hc) du) zu
      ((ea c hc).symm.trans off)
  have inc : B.image k ⊆ (((rest G W T).image h).erase (h x)).erase (h y) := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨avoid y dy zy c hc,mem_erase.mpr
      ⟨avoid x dx zx c hc,mem_image_of_mem h (da c hc)⟩⟩
  have le := card_le_card inc
  rw [card_image_iff.mpr inj,card_erase_of_mem
      (mem_erase.mpr ⟨ph y dy x dx xy.symm,mem_image_of_mem h dy⟩),
      card_erase_of_mem (mem_image_of_mem h dx)] at le
  omega
#print axioms outside
#print axioms edge
#print axioms capacity
end E628.RowBound
