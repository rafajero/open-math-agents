import BLPivot
namespace BurrP1.Twin.Spine.Packing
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

/-- Com uma ponta de posto um ou dois, um doador externo no pivô
permite escolher as folhas na ordem pivô, ponta, origem. -/
theorem noExternal {v : V} (ori : ∀ x y,A x y → ¬ A y x)
    (rich : PairStage.Full A m f) (bd : c+d=m+2)
    (fr : Loose A f s r p w) (cost : r.val+s<c) (room : r.val+1<c)
    (hr : 4≤r.val) (tt : (tips u).card=t) (one : Cross.Single r u)
    (mc : ArcBand.copies u r=1) (unit : d=t+2) (no : ¬Trio.FitsHere A r u)
    (br : A (p r) v) (vp : 0<f v) (vl : f v≤2) (high : ∀ i, 2<f (p i)) :
    ∀ y, A y (p r) → ∃ i, p i=y := by
  intro y edge
  by_contra outside
  have sep (i : Fin c) : p i≠v := by
    intro eq
    have := high i
    rw [eq] at this
    omega
  have alt : Loose A f s r p v := ⟨vp,by omega,fr.cap,fr.pos,fr.mono,sep,fr.path,br⟩
  let U := insert v (univ.image p)
  let Z : Finset V := {y}
  have zc : Z.card=1 := card_singleton _
  have zr : Z ⊆ inc A univ (p r) \ U := by
    intro h hh
    rw [show h=y from mem_singleton.mp hh]
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,fun hit => ?_⟩
    rcases mem_insert.mp hit with eq|hp
    · subst y
      exact ori _ _ edge br
    obtain ⟨i,_,e⟩ := mem_image.mp hp
    exact outside ⟨i,e⟩
  let W := inc A univ v \ U
  have wc : d≤W.card+1 := lowList ori rich bd vp vl p
  have : W.card≤(W \ Z).card+Z.card := card_le_card_sdiff_add_card
  obtain ⟨Q,qs,qc⟩ := exists_subset_card_eq (s:=W \ Z) (n:=t) (by omega)
  have dis : Disjoint Q Z := disjoint_left.mpr fun _ hq => (mem_sdiff.mp (qs hq)).2
  apply no
  apply splitStock alt tt one mc room Z qc zc dis (fun _ hq => (mem_sdiff.mp (qs hq)).1) zr
  intro i last
  let j : Fin c := ⟨i.val-1,by omega⟩
  have ji : j.val+1=i.val := by dsimp only [j];omega
  have pay : d≤(inc A univ (p i) \ U).card := by
    have h := topPrev (Q:=∅) (t:=0) ori rich bd alt i last j ji
      card_empty (by simp) (by simp) (by simp) (by simp) (by omega)
    simpa only [union_empty,Nat.add_zero] using h
  have side : (Q ∪ Z).card=t+1 := by rw [card_union_of_disjoint dis,qc,zc]
  have sub : (inc A univ (p i) \ U).card ≤
      ((inc A univ (p i) \ U) \ (Q ∪ Z)).card+(Q ∪ Z).card := card_le_card_sdiff_add_card
  rw [Finset.sdiff_sdiff_left',← Finset.sdiff_union_distrib,side] at sub
  exact pay.trans sub

#print axioms noExternal

end BurrP1.Twin.Spine.Packing
