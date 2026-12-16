import NoTri
/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Twelve
open Finset E628.Block E628.Partners E628.Escape
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B R T : Finset V} {r u v : V}

omit [Fintype V] in
theorem thinCost (h : Rich G R 6) (tr : Thin G R) (ne : R.Nonempty) :
    12 ≤ R.card := by
  obtain ⟨x,xr⟩ := ne
  have dx := (h x xr).1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nb G R x).card by omega)
  obtain ⟨yr,e⟩ := (nbMem G).mp hy
  have dy := (h y yr).1
  have ds : Disjoint (nb G R x) (nb G R y) := by
    refine disjoint_left.mpr ?_
    intro z zx zy
    exact tr x xr y yr z ((nbMem G).mp zx).1 e ((nbMem G).mp zx).2 ((nbMem G).mp zy).2
  have sub : nb G R x ∪ nb G R y ⊆ R :=
    union_subset (fun _ z => ((nbMem G).mp z).1) (fun _ z => ((nbMem G).mp z).1)
  have b := pairCost G (by decide : 3 ≤ 6) h tr xr yr e
    (T:=R \ (nb G R x ∪ nb G R y)) (by
      intro z zr nx ny
      exact mem_sdiff.mpr ⟨zr,fun m => (mem_union.mp m).elim
        (fun a => nx ((nbMem G).mp a).2) (fun a => ny ((nbMem G).mp a).2)⟩)
  rw [card_sdiff_of_subset sub,card_union_of_disjoint ds] at b
  change 2 ≤ _ at b
  omega

theorem pairTriangle (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (rw' : r ∈ W) (uw : u ∈ W) (vw : v ∈ W)
    (ru : G.Adj r u) (rv : G.Adj r v) (uv : G.Adj u v)
    (bound : ∀ x ∈ W, G.Adj r x → G.Adj u x → x ∈ T) : 12 ≤ T.card := by
  let K : Finset V := {r,u}
  have kw : K ⊆ W := insert_subset rw' (singleton_subset_iff.mpr uw)
  have cl : G.IsClique (↑K : Set V) := by
    intro a ha b hb ne
    simp only [K,mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | assumption | exact False.elim (ne rfl) | exact ru.symm
  have sz : K.card + 1 = 3 := by rw [show K.card = 2 from card_pair ru.ne]
  have h := commonRich G (a:=6) (by omega) kw cl sz (by
    intro z hz
    obtain ⟨zw,zk⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
    apply lowOutside G ns (insert_subset zw kw)
    rw [clRank G (cliqueAdd G cl hz),card_insert_of_notMem zk,sz])
  have tr := noTriangle G kw cl sz cap
  have ne : (common G W K).Nonempty := by
    refine ⟨v,(commonMem G).mpr ⟨mem_sdiff.mpr ⟨vw,?_⟩,?_⟩⟩
    · simp [K,rv.ne.symm,uv.ne.symm]
    · intro y hy
      rcases mem_insert.mp hy with e|e
      · rw [e]
        exact rv.symm
      · rw [mem_singleton.mp e]
        exact uv.symm
  apply (thinCost G h tr ne).trans
  apply card_le_card
  intro z hz
  obtain ⟨m,adj⟩ := (commonMem G).mp hz
  exact bound _ (mem_sdiff.mp m).1 (adj _ (by simp [K])).symm (adj _ (by simp [K])).symm
#print axioms thinCost
#print axioms pairTriangle
theorem noTri (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (aw : A ⊆ W) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card ≤ 11) (lo : rk G A ≤ 2) :
    ∀ r ∈ A, ∀ u ∈ W, ∀ v ∈ W, G.Adj r u → G.Adj r v → ¬ G.Adj u v := by
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 2) univ (S:=A)
    (by simpa [rk] using lo)
  intro r ra u uw v vw ru rv uv
  have cut {x : V} (xw : x ∈ W) (xa : x ∉ A) (rx : G.Adj r x) :
      x ∈ W \ (A ∪ B) :=
    mem_sdiff.mpr ⟨xw,fun t => (mem_union.mp t).elim xa (fun b => anti r ra x b rx)⟩
  have pair {x : V} (xa : x ∈ A) (rx : G.Adj r x) (ux : G.Adj u x) : False := by
    have bound := pairTriangle G rank ns cap (aw ra) (aw xa) uw rx ru ux.symm
      (T:=W \ (A ∪ B)) (by
        intro y yw ry xy
        refine cut yw (fun ya => ?_) ry
        have d := hf _ ra _ xa rx
        have e := hf _ ra _ ya ry
        have g := hf _ xa _ ya xy
        omega)
    omega
  have bound := pairTriangle G rank ns cap (aw ra) uw vw ru rv uv
    (T:=W \ (A ∪ B)) (fun _ xw rx ux => cut xw (fun xa => pair xa rx ux) rx)
  omega

#print axioms noTri
end E628.Twelve
