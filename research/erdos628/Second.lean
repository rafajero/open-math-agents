import Upper
/- Erdős 628 P36. Rafael Jerônimo (@rafajero) with Codex.
   Local double criticality and the residual seven-chromatic graph.
   Uses E628-124 (Twelve), E628-118 (Quiet), E628-113 (Eight)
   and the colour interface from R2 of @aptimass. -/
namespace E628.Second
open Finset E628.Block E628.Partners E628.Eight
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
open OMA.R_Erdos628_erdos_628_R2_H2_R1 (rankSmall)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W S H J C : Finset V} {v x y : V}

noncomputable def layer (S H : Finset V) : Finset V := by
  classical
  exact H.filter fun z => ∃ s ∈ S, G.Adj s z

omit [Fintype V] [DecidableEq V] in
theorem mem : x ∈ layer G S H ↔ x ∈ H ∧ ∃ s ∈ S, G.Adj s x := by
  classical
  unfold layer
  exact mem_filter

/-- The graph beyond the closed neighbourhood has rank exactly seven. -/
theorem outside (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (vw : v ∈ W) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) : rk G H = 7 := by
  have sub : H ⊆ W.erase v := by
    rw [he]
    intro z hz
    simp only [mem_sdiff,mem_insert,mem_erase] at hz ⊢
    tauto
  have hi := (rmono G sub).trans_lt (smallerCritical G rank ns cap mn v vw)
  by_contra bad
  have small : rk G H ≤ 6 := by omega
  have one : Stable G {v} := fun _ a _ b e =>
    e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
  have c : rk G (H ∪ {v}) ≤ 6 := Quiet.spare G small one (J:=∅) (by
    intro t ht z hz e
    rw [mem_singleton.mp ht] at e
    rw [he] at hz
    exact False.elim ((mem_sdiff.mp hz).2 (mem_insert_of_mem (hs.symm ▸
      ((nbMem G).mpr ⟨(mem_sdiff.mp hz).1,e⟩))))) (by simp)
  have cov : W ⊆ (H ∪ {v}) ∪ S := by
    rw [he]
    intro z hz
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton]
    tauto
  have b := (rmono G cov).trans (runion G _ _)
  have s := stableLow G st
  omega

/-- Every second-layer edge is covered by a triangle through the first layer. -/
theorem shared (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (vw : v ∈ W) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S)
    (xl : x ∈ layer G S H) (yl : y ∈ layer G S H) (xy : G.Adj x y) :
    ∃ s ∈ S, G.Adj s x ∧ G.Adj s y := by
  classical
  obtain ⟨xh,p,ps,px⟩ := (mem G).mp xl
  obtain ⟨yh,q,qs,qy⟩ := (mem G).mp yl
  rw [he] at xh yh
  rw [hs] at ps qs
  obtain ⟨pw,vp⟩ := (nbMem G).mp ps
  obtain ⟨qw,vq⟩ := (nbMem G).mp qs
  by_contra! no
  rw [hs] at no st
  have b := Upper.pentagon G (a:=6) rank ns vw pw qw (mem_sdiff.mp xh).1
    (mem_sdiff.mp yh).1 vp vq px qy (no p ps px) (fun e => no q qs e qy) xy
    (T:=∅) (by
      intro z zw vz l r
      have zs := (nbMem G).mpr ⟨zw,vz⟩
      exact False.elim (no z zs (r.resolve_right (st _ zs _ qs))
        (l.resolve_left (st _ zs _ ps))))
  simp at b

theorem double (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (vw : v ∈ W) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (rh : rk G H = 7)
    (xl : x ∈ layer G S H) (yl : y ∈ layer G S H) (xy : G.Adj x y) :
    rk G (H \ {x,y}) = 5 := by
  obtain ⟨s,ss,sx,sy⟩ := shared G rank ns vw hs st he xl yl xy
  let D : Finset V := {s,x,y}
  have cl : G.IsClique (↑D : Set V) := by
    intro r hr t ht ne
    simp only [D,mem_coe,mem_insert,mem_singleton] at hr ht
    rcases hr with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;>
      first | assumption | exact False.elim (ne rfl) | exact sx.symm | exact sy.symm | exact xy.symm
  have hw : H ⊆ W := he ▸ sdiff_subset
  have sw := ((nbMem G).mp (hs ▸ ss)).1
  have dw : D ⊆ W := insert_subset sw (insert_subset (hw ((mem G).mp xl).1)
    (singleton_subset_iff.mpr (hw ((mem G).mp yl).1)))
  have big : 3 ≤ rk G D := by rw [clRank G cl]; simp [D,sx.ne,sy.ne,xy.ne]
  have sub : H \ {x,y} ⊆ W \ D := by
    rw [he]
    intro z hz
    simp only [D,mem_sdiff,mem_insert,mem_singleton] at hz ⊢
    exact ⟨hz.1.1,fun h => h.elim (fun eq => hz.1.2 (Or.inr (eq.symm ▸ ss))) hz.2⟩
  have b := (rmono G sub).trans_lt (lowOutside G ns dw big)
  have c : H ⊆ (H \ {x,y}) ∪ {x,y} := by
    intro z hz
    simp only [mem_union,mem_sdiff]
    tauto
  have d := (rmono G c).trans (runion G _ _)
  have e := rankSmall G (rk G) (color_minimum G) {x,y}
  rw [card_pair xy.ne] at e
  omega

/-- No rank-seven subset can miss either end of such an edge. -/
theorem locked (ch : C ⊆ H) (rc : 7 ≤ rk G C) (low : rk G (H \ {x,y}) = 5) :
    x ∈ C ∧ y ∈ C := by
  have cov : C ⊆ (H \ {x,y}) ∪ (C ∩ {x,y}) := by
    intro z hz
    have h := ch hz
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have d := (rmono G cov).trans (runion G _ _)
  by_contra! bad
  have small : Stable G (C ∩ {x,y}) := by
    intro r hr t ht e
    simp only [mem_inter,mem_insert,mem_singleton] at hr ht
    have ne := e.ne
    grind
  have u := stableLow G small
  omega

/-- In clique number at most four, the non-isolated second-layer vertices
induce a graph with minimum degree at least twelve. -/
theorem dense (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (vw : v ∈ W) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S)
    (xl : x ∈ layer G S H) (yl : y ∈ layer G S H) (xy : G.Adj x y) :
    12 ≤ (nb G (layer G S H) x).card := by
  obtain ⟨s,ss,sx,sy⟩ := shared G rank ns vw hs st he xl yl xy
  have hw : H ⊆ W := he ▸ sdiff_subset
  have xh := (mem G).mp xl |>.1
  have xw := hw xh
  have yw := hw ((mem G).mp yl).1
  have sw := ((nbMem G).mp (hs ▸ ss)).1
  apply Twelve.pairTriangle G rank ns cap xw sw yw sx.symm xy sy
  intro z zw xz sz
  have zh : z ∈ H := by
    rw [he] at xh ⊢
    refine mem_sdiff.mpr ⟨zw,fun h => ?_⟩
    rcases mem_insert.mp h with eq|zs
    · rw [eq] at xz
      exact (mem_sdiff.mp xh).2 (mem_insert_of_mem (hs.symm ▸ ((nbMem G).mpr ⟨xw,xz.symm⟩)))
    · exact st s ss z zs sz
  exact (nbMem G).mpr ⟨(mem G).mpr ⟨zh,s,ss,sz⟩,xz⟩

#print axioms mem
#print axioms outside
#print axioms shared
#print axioms double
#print axioms locked
#print axioms dense

/-- A converse for *every* pair of vertices, including those beyond the
second layer. A loss of two colours forces a common first-layer neighbour. -/
theorem converse (rank : rk G W = 8)
    (hs : S = nb G W v) (st : Stable G S) (he : H = W \ insert v S)
    (low : rk G (H \ {x,y}) ≤ 5) : ∃ s ∈ S, G.Adj s x ∧ G.Adj s y := by
  by_contra! miss
  have easy := Quiet.pairLow G st miss
  have one : Stable G {v} := fun _ a _ b e =>
    e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
  have small : rk G ((H \ {x,y}) ∪ {v}) ≤ 5 := Quiet.spare G low one (J:=∅) (by
    intro t ht z hz e
    rw [mem_singleton.mp ht] at e
    have zh := (mem_sdiff.mp hz).1
    rw [he] at zh
    exact False.elim ((mem_sdiff.mp zh).2 (mem_insert_of_mem (hs.symm ▸
      ((nbMem G).mpr ⟨(mem_sdiff.mp zh).1,e⟩))))) (by simp)
  have cov : W ⊆ ((H \ {x,y}) ∪ {v}) ∪ (S ∪ {x,y}) := by
    rw [he]
    intro z hz
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton]
    tauto
  have h := (rmono G cov).trans (runion G _ _)
  omega

/-- Exact localization of double-critical edges beyond a stable open neighbourhood. -/
theorem classify (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (vw : v ∈ W) (hs : S = nb G W v) (st : Stable G S) (he : H = W \ insert v S)
    (xh : x ∈ H) (yh : y ∈ H) (xy : G.Adj x y) :
    rk G (H \ {x,y}) = 5 ↔ x ∈ layer G S H ∧ y ∈ layer G S H := by
  constructor
  · intro h
    obtain ⟨s,ss,sx,sy⟩ := converse G rank hs st he h.le
    exact ⟨(mem G).mpr ⟨xh,s,ss,sx⟩,(mem G).mpr ⟨yh,s,ss,sy⟩⟩
  · rintro ⟨xl,yl⟩
    exact double G rank ns vw hs st he (outside G rank ns cap mn vw hs st he) xl yl xy
#print axioms converse
#print axioms classify
end E628.Second
