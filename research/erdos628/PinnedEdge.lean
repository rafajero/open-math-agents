import ExchangeRoute
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   Exact common core for an arbitrary edge. -/
namespace E628.PinnedEdge
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull
open TihanySeparator (paint lower)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K I D : Finset V} {x u v : V} {a : ℕ}

theorem triple (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) : insert u K ⊆ W ∧ rk G (insert u K) = 3 := by
  obtain ⟨w,n⟩ := mem_sdiff.mp ((commonMem G).mp ur).1
  exact ⟨insert_subset w kw,by
    rw [clRank G (cliqueAdd G ck ur),card_insert_of_notMem n,two]⟩

omit [Fintype V] in
theorem remove (W K : Finset V) (x : V) :
    (W \ K).erase x = W \ insert x K := by
  ext y
  simp only [mem_sdiff,mem_erase,mem_insert]
  tauto

theorem ranks (rank : rk G W = a + 2) (ns : ¬ Split G W a 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    rk G (W \ K) = a ∧ rk G ((W \ K).erase u) + 1 = a := by
  obtain ⟨s,t⟩ := triple G kw ck two ur
  have low := lowOutside G ns s t.ge
  have up := runion G (insert u K) (W \ insert u K)
  rw [union_sdiff_of_subset s,t] at up
  exact ⟨complementRank G (b:=3) (by omega) kw (by rw [clRank G ck,two])
    ((commonMem G).mp ur).1 low,by rw [remove]; omega⟩

theorem shield (rank : rk G W = a + 2) (two : K.card = 2)
    (iy : I ⊆ far G W K) (si : Stable G I) : a ≤ rk G ((W \ K) \ I) := by
  have low : rk G (I ∪ K) ≤ 2 := by
    obtain ⟨p,q,_,rfl⟩ := card_eq_two.mp two
    apply Quiet.pairLow G si
    intro r ri rp rq
    obtain ⟨m,n⟩ := mem_sdiff.mp (iy ri)
    apply n
    apply (commonMem G).mpr
    refine ⟨m,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|h
    · exact rp
    · rwa [mem_singleton.mp h]
  have cov : W ⊆ ((W \ K) \ I) ∪ (I ∪ K) := by
    intro t tw
    simp only [mem_union,mem_sdiff]
    tauto
  have up := (rmono G cov).trans (runion G _ _)
  omega

theorem pinned (ns : ¬ Split G W a 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (dj : D ⊆ W \ K) (high : a ≤ rk G D) : common G W K ⊆ D := by
  intro u ur
  by_contra miss
  obtain ⟨s,t⟩ := triple G kw ck two ur
  have sub : D ⊆ W \ insert u K := by
    rw [← remove]
    exact fun x hx => mem_erase.mpr ⟨fun e => miss (e ▸ hx),dj hx⟩
  exact (lowOutside G ns s t.ge).not_ge (high.trans (rmono G sub))

theorem exactCore (rank : rk G W = a + 2) (ns : ¬ Split G W a 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (xj : x ∈ W \ K) :
    x ∈ common G W K ↔ ∀ C ⊆ W \ K, Critical G C a → x ∈ C := by
  constructor
  · exact fun h _ c r => pinned G ns kw ck two c r.1.ge h
  intro all
  by_contra no
  have sub : ({x} : Finset V) ⊆ far G W K :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨xj,no⟩)
  obtain ⟨C,c,r,d⟩ := CoreIntersection.extract G
    (shield G rank two sub (by simp [Stable]))
  exact disjoint_left.mp d (all C c r) (mem_singleton_self _)

theorem prepare (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2) :
    ∃ f : V → V → Fin 5, ∀ u ∈ common G W K,
      TihanySeparator.Proper G ((W \ K).erase u) (f u) := by
  classical
  have per : ∀ u ∈ common G W K, ∃ h : V → Fin 5,
      TihanySeparator.Proper G ((W \ K).erase u) h := by
    intro u ur
    have low := (ranks G (a:=6) rank ns kw ck two ur).2
    obtain ⟨h,hf,_,_⟩ := paint G (k:=5) (by decide) univ (S:=(W \ K).erase u)
      (by rw [card_univ,Fintype.card_fin];change rk G _ ≤ 5;omega)
    exact ⟨h,hf⟩
  choose! f hf using per
  exact ⟨f,hf⟩
#print axioms triple
#print axioms remove
#print axioms ranks
#print axioms shield
#print axioms pinned
#print axioms exactCore
#print axioms prepare
end E628.PinnedEdge
