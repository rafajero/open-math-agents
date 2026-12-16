import Rain

/- Erdős 628 P20. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary restrictions on the low side of a seven-vertex separation.
   Uses the R3.H2 colouring interface of @rautej1 via P17 and P19. -/
namespace E628.StableCut
open Finset E628.Block E628.Partners E628.Border E628.Rain
open TihanySeparator (paint)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B S T I : Finset V} {p q v : V} {k : ℕ}

/-- In a failed split, adding any stable set from a rank-seven side
to its complement leaves that complement bipartite. -/
theorem lowAdd (ns : ¬ Split G W 6 3) (tw : T ⊆ W) (high : 7 ≤ rk G T)
    (st : Stable G I) : rk G (W \ (T \ I)) ≤ 2 := by
  have cover : T ⊆ (T \ I) ∪ I := by
    intro x hx
    simp only [mem_union,mem_sdiff]
    tauto
  have top := (rmono G cover).trans (runion G _ _)
  have one := stableLow G st
  by_contra! bad
  exact ns ⟨T \ I,sdiff_subset.trans tw,by omega,bad⟩

/-- A nonedge of a forced rainbow separator survives as two deletable
points. Together with any third point they may be added to the low side. -/
theorem tripleLow (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (rain : ∀ f : V → Fin 7, TihanySeparator.Proper G (W \ A) f →
      TihanySeparator.Rainbow S f)
    (sw : S ⊆ W) (ps : p ∈ S) (qs : q ∈ S) (ne : p ≠ q) (miss : ¬ G.Adj p q) :
    7 ≤ rk G ((W \ A) \ {p,q}) ∧
      ∀ v ∈ W, rk G (A ∪ {p,q,v}) ≤ 2 := by
  have high : 7 ≤ rk G ((W \ A) \ {p,q}) :=
    forcedPair G (by decide) miss (fun f hf e => ne (rain f hf ps qs e))
  refine ⟨high,?_⟩
  intro z zw
  have st : Stable G {z} := fun _ hu _ hv e =>
    e.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)
  have small := lowAdd G ns (sdiff_subset.trans sdiff_subset) high st
  have sub : A ∪ {p,q,z} ⊆ W \ (((W \ A) \ {p,q}) \ {z}) := by
    intro x hx
    have xw : x ∈ W := (union_subset aw
      (insert_subset (sw ps) (insert_subset (sw qs) (singleton_subset_iff.mpr zw)))) hx
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton] at hx ⊢
    tauto
  exact (rmono G sub).trans small

/-- If a nonedge starts at p then p is isolated on the separator.
An edge at p would pin a rank-three block inside a low triple. -/
theorem isolated (rank : rk G W = 8) (drop : rk G (W \ A) < 8)
    (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card = 7)
    (rain : ∀ f : V → Fin 7, TihanySeparator.Proper G (W \ A) f →
      TihanySeparator.Rainbow (W \ (A ∪ B)) f)
    (ps : p ∈ W \ (A ∪ B)) (qs : q ∈ W \ (A ∪ B))
    (ne : p ≠ q) (miss : ¬ G.Adj p q) :
    ∀ v ∈ W \ (A ∪ B), ¬ G.Adj p v := by
  intro z zs e
  have low := (tripleLow G ns aw rain sdiff_subset ps qs ne miss).2 z (mem_sdiff.mp zs).1
  have fit : rk G (W \ A) ≤ 7 := by omega
  obtain ⟨f,hf,_,_⟩ := paint G (by decide : 0 < 7) univ
    (S:=W \ A) (by simpa [rk] using fit)
  have cl : G.IsClique (↑({p,z} : Finset V) : Set V) := by
    rw [coe_insert,coe_singleton,SimpleGraph.isClique_pair]
    exact fun _ => e
  have sub : ({p,z} : Finset V) ⊆ W \ (A ∪ B) :=
    insert_subset ps (singleton_subset_iff.mpr zs)
  have few : (((W \ (A ∪ B)) \ {p,z}).image f).card ≤ 5 := by
    apply card_image_le.trans
    rw [card_sdiff_of_subset sub,card_pair e.ne,sz]
  have high := pinBlock G rank dis anti hf cl few
  have inc : A ∪ {p,z} ⊆ A ∪ {p,q,z} := by
    intro x hx
    simp only [mem_union,mem_insert,mem_singleton] at hx ⊢
    tauto
  exact (not_le.mpr (Nat.lt_succ_of_le low)) (high.trans (rmono G inc))

#print axioms lowAdd
#print axioms tripleLow
#print axioms isolated

omit [Fintype V] [DecidableEq V] in
/-- The presence of one isolated point makes every other point an
endpoint of a nonedge. -/
theorem stableFromIsolation (nc : ¬ G.IsClique (S : Set V))
    (iso : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ G.Adj p q → ∀ v ∈ S, ¬ G.Adj p v) :
    Stable G S := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,ne,miss⟩ := (SimpleGraph.not_isClique_iff G).mp nc
  have base := iso u hu v hv (fun e => ne (Subtype.ext e)) miss
  intro x hx
  by_cases same : x = u
  · exact same.symm ▸ base
  · exact iso x hx u hu same (fun e => base x hx e.symm)

/-- A forced distinction inside a stable set keeps the entire rank
lower bound after deleting that stable set. -/
theorem forcedStable (hk : 0 < k) (st : Stable G S) (ps : p ∈ S) (qs : q ∈ S)
    (forced : ∀ f : V → Fin k, TihanySeparator.Proper G T f → f p ≠ f q) :
    k ≤ rk G (T \ S) := by
  by_contra! low
  let c : Fin k := ⟨0,hk⟩
  have room : rk G (T \ S) ≤ ((univ : Finset (Fin k)).erase c).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨g,hg,used,_⟩ := paint G hk _ room
  have other {u : V} (hu : u ∈ T) (no : u ∉ S) : g u ≠ c :=
    (mem_erase.mp (used (mem_image_of_mem g (mem_sdiff.mpr ⟨hu,no⟩)))).1
  let f := fun u => if u ∈ S then c else g u
  have hf : TihanySeparator.Proper G T f := by
    intro u hu v hv e
    by_cases us : u ∈ S <;> by_cases vs : v ∈ S
    · exact False.elim (st u us v vs e)
    · simpa only [f,if_pos us,if_neg vs] using (other hv vs).symm
    · simpa only [f,if_neg us,if_pos vs] using other hu us
    · simpa only [f,if_neg us,if_neg vs] using
        hg _ (mem_sdiff.mpr ⟨hu,us⟩) _ (mem_sdiff.mpr ⟨hv,vs⟩) e
  exact forced f hf (by simp [f,ps,qs])

/-- At a seven-vertex cut with a low side, its boundary is independent,
the other side has rank seven, and the low side with its boundary is bipartite. -/
theorem lowSide (rank : rk G W = 8) (drop : rk G (W \ A) < 8)
    (ns : ¬ Split G W 6 3) (aw : A ⊆ W) (bw : B ⊆ W)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card = 7) (lo : rk G A ≤ 2)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) :
    Stable G (W \ (A ∪ B)) ∧ rk G B = 7 ∧ rk G (A ∪ (W \ (A ∪ B))) ≤ 2 := by
  let S := W \ (A ∪ B)
  obtain ⟨full,rain⟩ := lowRainbow G rank drop ns aw dis anti sz lo cap
  have nc : ¬ G.IsClique (S : Set V) := by
    intro cl
    have z := cap S sdiff_subset cl
    change S.card = 7 at sz
    omega
  have st : Stable G S := stableFromIsolation G nc
    (fun _ hp _ hq ne miss => isolated G rank drop ns aw dis anti sz rain hp hq ne miss)
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < S.card by rw [show S.card = 7 from sz]; decide)
  have up : B ⊆ W \ A := fun _ h => mem_sdiff.mpr ⟨bw h,disjoint_left.mp dis.symm h⟩
  have rest : (W \ A) \ S ⊆ B := by
    intro z hz
    simp only [S,mem_sdiff,mem_union] at hz
    tauto
  have high : 7 ≤ rk G B :=
    (forcedStable G (by decide : 0 < 7) st hp hq (T:=W \ A)
      (fun f hf e => ne (rain f hf hp hq e))).trans (rmono G rest)
  have small : rk G (W \ B) ≤ 2 := by
    by_contra! bad
    exact ns ⟨B,bw,by omega,bad⟩
  have sub : A ∪ S ⊆ W \ B := by
    apply union_subset
    · exact fun _ h => mem_sdiff.mpr ⟨aw h,disjoint_left.mp dis h⟩
    · intro z hz
      simp only [S,mem_sdiff,mem_union] at hz ⊢
      tauto
  exact ⟨st,((rmono G up).trans full.le).antisymm high,(rmono G sub).trans small⟩

#print axioms stableFromIsolation
#print axioms forcedStable
#print axioms lowSide
end E628.StableCut
