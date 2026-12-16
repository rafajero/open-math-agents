import LinkPressure
import ActiveLayer
/- Erdős 628 P59. Rafael Jerônimo (@rafajero) with Codex. Auxiliary. -/
namespace E628.Link
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A B H : Finset V} {u v z x y : V}

open E628.ActiveLayer (active)
variable [Fintype V]
variable {W K : Finset V} {r : V}

theorem atEdge (xh : x ∈ active G W r) :
    nb G (active G W r) x = common G W {r,x} := by
  obtain ⟨xw,rx,_⟩ := (ActiveLayer.mem G).mp xh
  ext t
  rw [nbMem,ActiveLayer.mem,commonMem]
  constructor
  · rintro ⟨⟨tw,rt,_⟩,xt⟩
    exact ⟨mem_sdiff.mpr ⟨tw,by simp [rt.ne.symm,xt.ne.symm]⟩,by
      simp only [mem_insert,mem_singleton]; rintro q (rfl|rfl)
      · exact rt.symm
      · exact xt.symm⟩
  rintro ⟨a,b⟩
  have xt := (b x (by simp)).symm
  exact ⟨⟨(mem_sdiff.mp a).1,(b r (by simp)).symm,x,xw,rx,xt⟩,xt⟩

theorem atFace (xh : x ∈ active G W r) :
    nb G (nb G (active G W r) x) y = common G W (insert y {r,x}) := by
  rw [atEdge G xh]
  ext t
  rw [nbMem,commonMem,commonMem]
  constructor
  · rintro ⟨⟨a,b⟩,yt⟩
    obtain ⟨tw,tk⟩ := mem_sdiff.mp a
    exact ⟨mem_sdiff.mpr ⟨tw,fun i => (mem_insert.mp i).elim yt.ne.symm tk⟩,
      fun u i => (mem_insert.mp i).elim (fun e => e.symm ▸ yt.symm) (b u)⟩
  rintro ⟨a,b⟩
  obtain ⟨tw,tk⟩ := mem_sdiff.mp a
  exact ⟨⟨mem_sdiff.mpr ⟨tw,fun i => tk (mem_insert_of_mem i)⟩,
    fun u i => b u (mem_insert_of_mem i)⟩,(b y (mem_insert_self _ _)).symm⟩


theorem edgeInfo (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (rw' : r ∈ W) (xh : x ∈ active G W r) :
    14 ≤ (nb G (active G W r) x).card ∧ Rich G (nb G (active G W r) x) 6 ∧
    Thin G (nb G (active G W r) x) ∧ Paint G (nb G (active G W r) x) := by
  obtain ⟨xw,rx,y,yw,ry,yx⟩ := (ActiveLayer.mem G).mp xh
  have hy : y ∈ active G W r := (ActiveLayer.mem G).mpr ⟨yw,ry,x,xw,rx,yx.symm⟩
  have ne : (nb G (active G W r) x).Nonempty := ⟨y,(nbMem G).mpr ⟨hy,yx.symm⟩⟩
  rw [atEdge G xh] at ne ⊢
  have kw := insert_subset rw' (singleton_subset_iff.mpr xw)
  have ck := EdgeHull.pair G rx
  have two := card_pair rx.ne
  have bad : ∀ z ∈ common G W {r,x}, rk G (W \ insert z {r,x}) < 6 := by
    intro t ht
    obtain ⟨tw,tk⟩ := mem_sdiff.mp ((commonMem G).mp ht).1
    exact lowOutside G ns (insert_subset tw kw)
      (by rw [clRank G (cliqueAdd G ck ht),card_insert_of_notMem tk,two])
  refine ⟨Fourteen.bound G rank cap kw ck two ne bad,
    commonRich G (a:=6) (b:=3) (by omega) kw ck (by omega) bad,
    noTriangle G (b:=3) kw ck (by omega) cap,?_⟩
  intro z zr
  have low := bad z zr
  rw [← PinnedEdge.remove] at low
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G (k:=5) (by decide) univ (S:=(W \ {r,x}).erase z)
    (by rw [card_univ,Fintype.card_fin];change rk G _ ≤ 5;omega)
  have sub : (common G W {r,x}).erase z ⊆ (W \ {r,x}).erase z :=
    fun _ i => mem_erase.mpr ⟨(mem_erase.mp i).1,((commonMem G).mp (mem_erase.mp i).2).1⟩
  exact ⟨f,fun _ i _ j => hf _ (sub i) _ (sub j),AllCores.force G rank kw ck two zr hf⟩

#print axioms atEdge
#print axioms atFace
#print axioms edgeInfo
end E628.Link
