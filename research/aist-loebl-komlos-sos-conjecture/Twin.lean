import DeficitSix

/-!
# Reserving several tips of the nonleaf core

LKS-07 by @rafajero with Codex. The growth step generalizes LKS.Reserve.except_tip.
-/

open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Blend

namespace LKS.Reserve

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Grow a partial embedding to the nonleaf core with the reserved vertices
omitted. Every core neighbor of a reserved vertex must already be in the
starting block. -/
theorem except_tips (ht : T.IsTree)
    {p : Fin (k+1) → Fin (k+1)} (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {K S D V : Finset (Fin (k+1))} (kn : K.Nonempty) (sk : S ⊆ K) (kd : K ⊆ D \ V)
    (vd : V ⊆ D) (closed : ∀ x ∈ K, p x ∈ K)
    (settled : ∀ x ∈ S, T.neighborFinset x ⊆ K)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (tips : ∀ v ∈ V, ∀ i ∈ D, T.Adj v i → i ∈ K)
    {X : Finset (Fin n)}
    (cap : ∀ x ∈ X, D.card ≤ degIn G X x + S.card + 1 + V.card)
    (f : PartEmb T G K)
    (placed : ∀ i ∈ K, f.toFun i ∈ X ↔ i ∉ S) :
    ∃ g : PartEmb T G (D \ V),
      (∀ i ∈ D \ V, p i ∈ D \ V) ∧
      (∀ i ∈ D \ V, g.toFun i ∈ X ↔ i ∉ S) ∧
      (∀ i ∈ K, g.toFun i = f.toFun i) := by
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    K ⊆ U ∧ U ⊆ D \ V ∧ (∀ i ∈ U, p i ∈ U) ∧
      (∀ i ∈ U, g.toFun i ∈ X ↔ i ∉ S) ∧ ∀ i ∈ K, g.toFun i = f.toFun i
  obtain ⟨U,g,⟨ku,ud,up,ok,fixed⟩,mx⟩ :=
    best P f ⟨Subset.refl _,kd,closed,placed,fun _ _ => rfl⟩
  have same : U = D \ V := by
    by_contra notFull
    have small := card_lt_card (show U ⊂ D \ V from
      ⟨ud, fun subset => notFull (ud.antisymm subset)⟩)
    have total := card_sdiff_add_card_eq_card vd
    have core (i) (h : 2 ≤ T.degree i) : i ∈ D := by
      rw [defd]
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    have boundary : ∃ i ∈ U ∪ V, ∃ j, j ∉ U ∪ V ∧ T.Adj i j ∧ 2 ≤ T.degree j := by
      by_contra! no
      have full : D \ V ⊆ U := by
        intro j hj
        obtain ⟨jd,jv⟩ := mem_sdiff.mp hj
        by_contra ju
        have outside : j ∉ U ∪ V := fun h => (mem_union.mp h).elim ju jv
        obtain ⟨i,hi,ji⟩ := LKS.GrowCut.stop ht ((kn.mono ku).mono subset_union_left)
          (fun i g j a e => by have := no i g j a e; omega) j outside
        rw [defd] at jd
        exact (no i hi j outside ji.symm).not_ge (mem_filter.mp jd).2
      exact notFull (ud.antisymm full)
    obtain ⟨u,hu,w,hw,uw,dw⟩ := boundary
    have wu : w ∉ U := fun h => hw (mem_union_left _ h)
    have wv : w ∉ V := fun h => hw (mem_union_right _ h)
    have wd := core _ dw
    have hu : u ∈ U := (mem_union.mp hu).resolve_right fun h => wu (ku (tips _ h _ wd uw))
    have ux : g.toFun u ∈ X :=
      (ok u hu).mpr fun h => wu (ku (settled u h ((T.mem_neighborFinset _ _).mpr uw)))
    have su := sk.trans ku
    have num : (U ∩ Sᶜ).card ≤ degIn G X (g.toFun u) := by
      have e : U ∩ Sᶜ = U \ S := by ext; simp
      rw [e]
      have := card_sdiff_add_card_eq_card su
      have := cap _ ux
      omega
    obtain ⟨z,zx,zu,az⟩ := internal g (fun i h a => mem_compl.mpr ((ok i h).mp a)) hu ux num
    obtain ⟨l,lp,lw,lu⟩ := attach par up g hu wu uw zu az
    have next : P (insert w U) l := by
      refine ⟨ku.trans (subset_insert _ _),insert_subset (mem_sdiff.mpr ⟨wd,wv⟩) ud,lp,?_,
        fun i h => (lu _ (ku h)).trans (fixed i h)⟩
      intro i h
      rcases mem_insert.mp h with e|a
      · rw [e,lw]
        exact iff_of_true zx (fun h => wu (su h))
      rw [lu _ a]
      exact ok _ a
    have h := mx _ l next
    rw [card_insert_of_notMem wu] at h
    omega
  subst U
  exact ⟨g,up,ok,fixed⟩

end LKS.Reserve

namespace LKS.Twin

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- High neighbors available at an anchor after a partial embedding. -/
def freeHigh (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Finset (Fin n))
    (occupied : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (G.neighborFinset x ∩ X) \ occupied

/-- Two distinct free high neighbors complete the nonleaf core, after
which the degree bound supplies all remaining leaves. The two tips may
have the same anchor. -/
theorem finish_pair (ht : T.IsTree)
    {p : Fin (k+1) → Fin (k+1)} (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {U D S : Finset (Fin (k+1))}
    (closed : ∀ i ∈ U, p i ∈ U) (settled : ∀ i ∈ S, T.neighborFinset i ⊆ U)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {v w a b : Fin (k+1)} (au : a ∈ U) (bu : b ∈ U)
    (vu : v ∉ U) (wu : w ∉ U) (vw : v ≠ w)
    (va : T.Adj v a) (wb : T.Adj w b) (full : D ⊆ insert w (insert v U))
    {X : Finset (Fin n)} (high : ∀ x ∈ X, k ≤ G.degree x)
    (g : PartEmb T G U) (placed : ∀ i ∈ U, g.toFun i ∈ X ↔ i ∉ S)
    {y z : Fin n} (yz : y ≠ z)
    (yl : y ∈ freeHigh G X (U.image g.toFun) (g.toFun a))
    (zl : z ∈ freeHigh G X (U.image g.toFun) (g.toFun b)) :
    Nonempty (T.Copy G) := by
  obtain ⟨hy,yu⟩ := mem_sdiff.mp yl
  obtain ⟨hz,zu⟩ := mem_sdiff.mp zl
  obtain ⟨ya,yx⟩ := mem_inter.mp hy
  obtain ⟨zb,zx⟩ := mem_inter.mp hz
  obtain ⟨h,hp,hv,hu⟩ := attach par closed g au vu va.symm yu
    ((G.mem_neighborFinset _ _).mp ya).symm
  have fresh : z ∉ (insert v U).image h.toFun := by
    intro used
    obtain ⟨i,hi,eq⟩ := mem_image.mp used
    rcases mem_insert.mp hi with rfl | hi
    · exact yz (hv.symm.trans eq)
    exact zu (mem_image.mpr ⟨i,hi,(hu i hi).symm.trans eq⟩)
  have missing : w ∉ insert v U := by
    intro mem
    exact (mem_insert.mp mem).elim (fun eq => vw eq.symm) wu
  obtain ⟨l,_,lw,lh⟩ := attach par hp h (mem_insert_of_mem bu) missing wb.symm fresh
    (by rw [hu b bu]; exact ((G.mem_neighborFinset _ _).mp zb).symm)
  by_contra fail
  obtain ⟨_,_,j,jout,_,dj⟩ :=
    barrier ht fail (insert_nonempty _ _) l (by
      intro i hi j hj ij
      apply high
      rcases mem_insert.mp hi with rfl | hi
      · rwa [lw]
      rw [lh i hi]
      rcases mem_insert.mp hi with rfl | hi
      · rwa [hv]
      rw [hu i hi]
      exact (placed i hi).mpr fun is =>
        hj (mem_insert_of_mem (mem_insert_of_mem (settled i is ((T.mem_neighborFinset _ _).mpr ij)))))
  apply jout
  apply full
  rw [defd]
  exact mem_filter.mpr ⟨mem_univ _,dj⟩

/-- Under failure the two lists of available high images satisfy the
two-set obstruction to distinct representatives. -/
theorem pair_obstruction (ht : T.IsTree)
    {p : Fin (k+1) → Fin (k+1)} (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {U D S : Finset (Fin (k+1))}
    (closed : ∀ i ∈ U, p i ∈ U) (settled : ∀ i ∈ S, T.neighborFinset i ⊆ U)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {v w a b : Fin (k+1)} (au : a ∈ U) (bu : b ∈ U)
    (vu : v ∉ U) (wu : w ∉ U) (vw : v ≠ w)
    (va : T.Adj v a) (wb : T.Adj w b) (full : D ⊆ insert w (insert v U))
    {X : Finset (Fin n)} (high : ∀ x ∈ X, k ≤ G.degree x)
    (g : PartEmb T G U) (placed : ∀ i ∈ U, g.toFun i ∈ X ↔ i ∉ S)
    (fail : ¬ Nonempty (T.Copy G)) :
    let A := freeHigh G X (U.image g.toFun) (g.toFun a)
    let B := freeHigh G X (U.image g.toFun) (g.toFun b)
    A = ∅ ∨ B = ∅ ∨ ∃ z, A = {z} ∧ B = {z} := by
  dsimp only
  set A := freeHigh G X (U.image g.toFun) (g.toFun a)
  set B := freeHigh G X (U.image g.toFun) (g.toFun b)
  by_cases ae : A = ∅
  · exact Or.inl ae
  by_cases be : B = ∅
  · exact Or.inr (Or.inl be)
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr ae
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr be
  have eq {s t : Fin n} (hs : s ∈ A) (ht' : t ∈ B) : s = t := by
    by_contra ne
    exact fail (finish_pair ht par closed settled defd au bu vu wu vw va wb full
      high g placed ne hs ht')
  exact Or.inr (Or.inr ⟨y,
    eq_singleton_iff_unique_mem.mpr ⟨hy,fun s hs => (eq hs hz).trans (eq hy hz).symm⟩,
    eq_singleton_iff_unique_mem.mpr ⟨(eq hy hz).symm ▸ hz,fun t ht' => (eq hy ht').symm⟩⟩)

/-- Reserve two specified tips while fixing the starting block. If
there is no copy, the lists at their anchors in the resulting partial
embedding are empty on at least one side or equal singletons. -/
theorem reserve_pair (ht : T.IsTree)
    {p : Fin (k+1) → Fin (k+1)} (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {K S D : Finset (Fin (k+1))} (sk : S ⊆ K) (kd : K ⊆ D)
    (closed : ∀ i ∈ K, p i ∈ K) (settled : ∀ i ∈ S, T.neighborFinset i ⊆ K)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {v w a b : Fin (k+1)} (ak : a ∈ K) (bk : b ∈ K)
    (vd : v ∈ D) (wd : w ∈ D) (vk : v ∉ K) (wk : w ∉ K) (vw : v ≠ w)
    (va : T.Adj v a) (wb : T.Adj w b)
    (tipv : ∀ i ∈ D, T.Adj v i → i = a) (tipw : ∀ i ∈ D, T.Adj w i → i = b)
    {X : Finset (Fin n)} (high : ∀ x ∈ X, k ≤ G.degree x)
    (cap : ∀ x ∈ X, D.card ≤ degIn G X x + S.card + 3)
    (f : PartEmb T G K) (placed : ∀ i ∈ K, f.toFun i ∈ X ↔ i ∉ S)
    (fail : ¬ Nonempty (T.Copy G)) :
    ∃ g : PartEmb T G (D \ {v,w}),
      (∀ i ∈ D \ {v,w}, p i ∈ D \ {v,w}) ∧
      (∀ i ∈ D \ {v,w}, g.toFun i ∈ X ↔ i ∉ S) ∧
      (∀ i ∈ K, g.toFun i = f.toFun i) ∧
      (let U := D \ {v,w}
       let A := freeHigh G X (U.image g.toFun) (f.toFun a)
       let B := freeHigh G X (U.image g.toFun) (f.toFun b)
       A = ∅ ∨ B = ∅ ∨ ∃ z, A = {z} ∧ B = {z}) := by
  let V : Finset (Fin (k+1)) := {v,w}
  have vV : v ∈ V := mem_insert_self _ _
  have wV : w ∈ V := mem_insert_of_mem (mem_singleton_self _)
  have kU : K ⊆ D \ V := by
    intro i hi
    refine mem_sdiff.mpr ⟨kd hi,?_⟩
    intro h
    rcases mem_insert.mp h with rfl | h
    · exact vk hi
    exact wk ((mem_singleton.mp h) ▸ hi)
  have vD : V ⊆ D := insert_subset vd (singleton_subset_iff.mpr wd)
  have tips (t) (h : t ∈ V) (i) (id : i ∈ D) (e : T.Adj t i) : i ∈ K := by
    rcases mem_insert.mp h with rfl | h
    · rwa [tipv i id e]
    rw [mem_singleton.mp h] at e
    rwa [tipw i id e]
  have cv : V.card = 2 := by simp [V, vw]
  obtain ⟨g,gp,gok,fixed⟩ := LKS.Reserve.except_tips ht par ⟨a,ak⟩ sk kU vD closed settled
    defd tips (fun x hx => by rw [cv]; exact cap x hx) f placed
  have full : D ⊆ insert w (insert v (D \ V)) := by
    intro i hi
    by_cases h : i ∈ V
    · rcases mem_insert.mp h with rfl | h
      · exact mem_insert_of_mem (mem_insert_self _ _)
      exact mem_insert.mpr (.inl (mem_singleton.mp h))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨hi,h⟩))
  have obstruction := pair_obstruction ht par gp (fun i hi => (settled i hi).trans kU)
    defd (kU ak) (kU bk) (fun h => (mem_sdiff.mp h).2 vV) (fun h => (mem_sdiff.mp h).2 wV)
    vw va wb full high g gok fail
  rw [fixed a ak, fixed b bk] at obstruction
  exact ⟨g,gp,gok,fixed,obstruction⟩

end LKS.Twin
