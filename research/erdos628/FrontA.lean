import Escape
import OMAReductions.R_Erdos628_erdos_628_R3

/- Erdős 628, Rafael Jerônimo (@rafajero) with Codex. Conditional on smaller
graphs only. Uses the rank interface of R3 by @yuka30240 and R2 by @aptimass. -/
namespace E628.Covered
open Finset OMA.R_Erdos628_erdos_628_R3
variable {V : Type} [Fintype V] [DecidableEq V]
noncomputable abbrev r (G : SimpleGraph V) (U : Finset V) :=
  (G.induce (U : Set V)).chromaticNumber.toNat

def Below (W : Finset V) :=
  ∀ U ⊂ W, ∀ J : SimpleGraph V, ∀ d : ℕ, 2 ≤ d → r J U = d+1 →
    (∀ Q ⊆ U, J.IsClique (Q : Set V) → Q.card < r J U) →
    ∃ x ∈ U, ∃ y ∈ U, J.Adj x y ∧ d ≤ r J (U \ {x,y})

def covered (G : SimpleGraph V) (I : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∃ p ∈ I, G.Adj p x ∧ G.Adj p y
  symm := by
    constructor
    rintro x y ⟨e,p,h,u,v⟩
    exact ⟨e.symm,p,h,v,u⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

variable (G : SimpleGraph V) {W U I : Finset V} {a : ℕ}
omit [DecidableEq V] in
theorem monoEdges (J : SimpleGraph V) (sub : ∀ x y, J.Adj x y → G.Adj x y)
    (D : Finset V) : r J D ≤ r G D := by
  obtain ⟨f,h,e⟩ := (color_minimum G D).1
  exact (color_minimum J D).2 ⟨f,fun x hx y hy l => h x hx y hy (sub x y l),e⟩

def Wins (W : Finset V) (a : ℕ) :=
  ∃ x ∈ W, ∃ y ∈ W, ∃ p ∈ W, G.Adj x y ∧ G.Adj p x ∧ G.Adj p y ∧
    a ≤ r G (W \ {p,x,y})

theorem coveredWin (ih : Below W) (ha : 2 ≤ a) (uw : U ⊂ W)
    (cap : ∀ Q ⊆ U, G.IsClique (Q : Set V) → Q.card ≤ a)
    (big : a < r (covered G (W \ U)) U) : Wins G W a := by
  let J := covered G (W \ U)
  let d := r J U - 1
  change a < r J U at big
  have ad : a ≤ d := by unfold d; omega
  obtain ⟨x,hx,y,hy,e,high⟩ := ih U uw J d (by omega) (by unfold d; omega)
    (fun Q qu cl => lt_of_le_of_lt (cap Q qu (fun _ h _ g ne => (cl h g ne).1)) big)
  obtain ⟨xy,p,hp,px,py⟩ := e
  obtain ⟨pw,pu⟩ := mem_sdiff.mp hp
  obtain ⟨mono,_⟩ := join_facts G (r G) (color_minimum G)
  refine ⟨x,uw.1 hx,y,uw.1 hy,p,pw,xy,px,py,
    ad.trans (high.trans ((monoEdges G J (fun _ _ h => h.1) _).trans (mono ?_)))⟩
  intro v hv
  obtain ⟨vu,n⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨uw.1 vu,fun h => (mem_insert.mp h).elim
    (fun eq => pu (eq ▸ vu)) n⟩

theorem split (win : Wins G W a) :
    ∃ S ⊆ W, a ≤ r G S ∧ 3 ≤ r G (W \ S) := by
  obtain ⟨x,hx,y,hy,p,hp,xy,px,py,h⟩ := win
  have sub : ({p,x,y} : Finset V) ⊆ W := by simp [insert_subset_iff,hp,hx,hy]
  refine ⟨_,sdiff_subset,h,?_⟩
  rw [Finset.sdiff_sdiff_eq_self sub]
  obtain ⟨f,hf,e⟩ := (color_minimum G {p,x,y}).1
  have u := hf p (by simp) x (by simp) px
  have v := hf p (by simp) y (by simp) py
  have w := hf x (by simp) y (by simp) xy
  unfold r
  rw [← e]
  simp [u,v,w]
#print axioms monoEdges
#print axioms coveredWin
#print axioms split
/-- Retain precisely the edges whose endpoints and the reserve need three colours. -/
def useful (G : SimpleGraph V) (I : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ 3 ≤ r G (insert x (insert y I))
  symm := by
    constructor
    rintro x y ⟨e,h⟩
    exact ⟨e.symm,by rwa [insert_comm]⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

theorem usefulSplit (ih : Below W) (ha : 2 ≤ a) (uw : U ⊂ W)
    (cap : ∀ Q ⊆ U, G.IsClique (Q : Set V) → Q.card ≤ a)
    (big : a < r (useful G (W \ U)) U) :
    ∃ S ⊆ W, a ≤ r G S ∧ 3 ≤ r G (W \ S) := by
  let J := useful G (W \ U)
  let d := r J U - 1
  change a < r J U at big
  have ad : a ≤ d := by unfold d; omega
  obtain ⟨x,hx,y,hy,e,high⟩ := ih U uw J d (by omega) (by unfold d; omega)
    (fun Q qu cl => lt_of_le_of_lt (cap Q qu (fun _ h _ g ne => (cl h g ne).1)) big)
  obtain ⟨mono,_⟩ := join_facts G (r G) (color_minimum G)
  refine ⟨U \ {x,y},sdiff_subset.trans uw.1,
    ad.trans (high.trans (monoEdges G J (fun _ _ h => h.1) _)), e.2.trans (mono ?_)⟩
  intro v hv
  simp only [mem_insert] at hv
  rcases hv with rfl|rfl|h
  · exact mem_sdiff.mpr ⟨uw.1 hx, by simp⟩
  · exact mem_sdiff.mpr ⟨uw.1 hy, by simp⟩
  · exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun t => (mem_sdiff.mp h).2 (mem_sdiff.mp t).1⟩

/-- A walk of length four through the reserve closes an odd walk. -/
theorem five {x y u v w : V} (hu : u ∈ I) (hv : v ∈ I) (hw : w ∈ I)
    (xy : G.Adj x y) (xu : G.Adj x u) (uv : G.Adj u v) (vw : G.Adj v w) (wy : G.Adj w y) :
    (useful G I).Adj x y := by
  refine ⟨xy,?_⟩
  let D := insert x (insert y I)
  obtain ⟨f,h,eq⟩ := (color_minimum G D).1
  have hx : x ∈ D := by simp [D]
  have hy : y ∈ D := by simp [D]
  have hu' : u ∈ D := by simp [D,hu]
  have hv' : v ∈ D := by simp [D,hv]
  have hw' : w ∈ D := by simp [D,hw]
  have ne := h x hx y hy xy
  by_contra! low
  change r G D < 3 at low
  have pair : ({f x,f y} : Finset ℕ) ⊆ D.image f := by
    exact insert_subset (mem_image_of_mem f hx) (singleton_subset_iff.mpr (mem_image_of_mem f hy))
  have same := eq_of_subset_of_card_le pair (by
    rw [card_pair ne,eq]
    unfold r at low
    omega)
  have two (z : V) (hz : z ∈ D) : f z = f x ∨ f z = f y := by
    have t := mem_image_of_mem f hz
    rw [← same] at t
    simpa using t
  have eu := (two u hu').resolve_left (h x hx u hu' xu).symm
  have ev := (two v hv').resolve_right (by rw [← eu]; exact (h u hu' v hv' uv).symm)
  have ew := (two w hw').resolve_right (h w hw' y hy wy)
  exact h v hv' w hw' vw (ev.trans ew.symm)

theorem starSplit (ih : Below W) (ha : 2 ≤ a) (uw : U ⊂ W)
    (cap : ∀ Q ⊆ U, G.IsClique (Q : Set V) → Q.card ≤ a)
    (big : a < r G U) {v : V} (hv : v ∈ W \ U)
    (hub : ∀ x ∈ U, ∃ u ∈ W \ U, G.Adj x u ∧ G.Adj u v) :
    ∃ S ⊆ W, a ≤ r G S ∧ 3 ≤ r G (W \ S) := by
  let d := r G U - 1
  obtain ⟨x,hx,y,hy,e,high⟩ := ih U uw G d (by unfold d;omega) (by unfold d;omega)
    (fun Q qu cl => (cap Q qu cl).trans_lt big)
  obtain ⟨u,hu,xu,uv⟩ := hub x hx
  obtain ⟨w,hw,yw,wv⟩ := hub y hy
  have ok := five G hu hv hw e xu uv wv.symm yw.symm
  obtain ⟨mono,_⟩ := join_facts G (r G) (color_minimum G)
  refine ⟨U \ {x,y},sdiff_subset.trans uw.1, (show a ≤ d by unfold d; omega).trans high,
    ok.2.trans (mono ?_)⟩
  intro z hz
  simp only [mem_insert] at hz
  rcases hz with rfl|rfl|h
  · exact mem_sdiff.mpr ⟨uw.1 hx, by simp⟩
  · exact mem_sdiff.mpr ⟨uw.1 hy, by simp⟩
  · exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun t => (mem_sdiff.mp h).2 (mem_sdiff.mp t).1⟩
#print axioms usefulSplit
#print axioms five
#print axioms starSplit
end E628.Covered

/- Erdős 628. Unconditional sufficient test, based on E628-32 (Stiebitz). -/
namespace E628.Covered
open Finset E628.Partners E628.Escape OMA.R_Erdos628_erdos_628_R3
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W U : Finset V} {x y u v w : V} {a : ℕ}

theorem sparseSplit (J : SimpleGraph V) (uw : U ⊆ W)
    (sub : ∀ z t, J.Adj z t → G.Adj z t)
    (big : a < r J U) (hx : x ∈ U) (hy : y ∈ U) (e : J.Adj x y)
    (few : (common J U {x,y}).card < a-1)
    (ok : (useful G (W \ U)).Adj x y) :
    ∃ S ⊆ W, a ≤ r G S ∧ 3 ≤ r G (W \ S) := by
  have high : a ≤ r J (U \ {x,y}) := by
    by_contra! low
    have cl : J.IsClique (({x,y} : Finset V) : Set V) := by
      rw [Finset.coe_pair, SimpleGraph.isClique_pair]
      exact fun _ => e
    change a < E628.Block.rk J U at big
    change E628.Block.rk J (U \ {x,y}) < a at low
    change (common J U {x,y}).card < a-1 at few
    let m := E628.Block.rk J U - 1
    have s := faceDegree J (a:=m) (b:=2) (W:=U) (B:={x,y})
      (by unfold m; omega) (by omega) (by simp [insert_subset_iff,hx,hy]) cl
      (card_pair e.ne) (by unfold m; omega)
    unfold m at s
    omega
  obtain ⟨mono,_⟩ := join_facts G (r G) (color_minimum G)
  refine ⟨U \ {x,y},sdiff_subset.trans uw, high.trans (monoEdges G J sub _),
    ok.2.trans (mono ?_)⟩
  intro z hz
  simp only [mem_insert] at hz
  rcases hz with rfl|rfl|h
  · exact mem_sdiff.mpr ⟨uw hx, by simp⟩
  · exact mem_sdiff.mpr ⟨uw hy, by simp⟩
  · exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun t => (mem_sdiff.mp h).2 (mem_sdiff.mp t).1⟩

theorem frontA (uw : U ⊆ W) (big : 7 ≤ r G U)
    (hx : x ∈ U) (hy : y ∈ U) (few : (common G U {x,y}).card ≤ 4)
    (hu : u ∈ W \ U) (hv : v ∈ W \ U) (hw : w ∈ W \ U)
    (xy : G.Adj x y) (xu : G.Adj x u) (uv : G.Adj u v) (vw : G.Adj v w) (wy : G.Adj w y) :
    ∃ S ⊆ W, 6 ≤ r G S ∧ 3 ≤ r G (W \ S) :=
  sparseSplit G G uw (fun _ _ h => h) big hx hy xy (by omega) (five G hu hv hw xy xu uv vw wy)
#print axioms sparseSplit
#print axioms frontA
end E628.Covered
