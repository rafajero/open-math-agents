import FourTraces
/- Erdős 628 P56. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.CoveredFaces
open Finset E628.Block E628.Partners E628.Second E628.Escape E628.Corner E628.FourTraces
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B X Q T U : Finset V} {z t : V} {a : ℕ}

def Three (X T : Finset V) (a : ℕ) : Prop :=
  ∃ (f : V → V → ℕ) (U : V → Finset V),
    (∀ z ∈ T, Stamp G X T (U z) z a (f z)) ∧
    ∀ z ∈ T, ∀ t ∈ T, z ≠ t → Separates (U z) (f z) (f t)

omit [Fintype V] in
theorem assemble (h : ∀ z ∈ T, ∃ f : V → ℕ, ∃ U, Stamp G X T U z a f) :
    Three G X T a := by
  classical
  choose! f U st using h
  refine ⟨f,U,st,?_⟩
  intro z zt t tt ne
  have p := st z zt
  have q := st t tt
  apply distinguish (p.2.2.1.trans p.2.1.symm)
  rw [p.2.1]
  exact Ink.fewer G q.2.2.2.1 q.2.2.2.2.1 p.1 (p.2.2.2.2.2 t tt ne.symm)

theorem allFaces (rank : rk G W = a + 2) (ha : 2 ≤ a) (ns : ¬ Split G W a 3)
    (bw : B ⊆ W) (sb : Stable G B) (he : X = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (qx : Q ⊆ X) (cq : G.IsClique (Q : Set V)) (four : Q.card = 4)
    (cov : ∀ z ∈ Q, ∃ s ∈ B, ∀ t ∈ Q.erase z, G.Adj s t)
    (tq : T ⊆ Q) (three : T.card = 3) : Three G X T a := by
  apply assemble G
  intro z zt
  obtain ⟨s,ss,all⟩ := cov z (tq zt)
  have hw : X ⊆ W := he ▸ sdiff_subset
  have sq : s ∉ Q := by
    intro h
    have q := qx h
    rw [he] at q
    exact (mem_sdiff.mp q).2 (mem_union_right _ ss)
  have miss : ¬ G.Adj s z := by
    intro e
    have c : s ∈ common G W Q := by
      refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨bw ss,sq⟩,fun y hy => ?_⟩
      by_cases j : y = z
      · exact j ▸ e
      exact all _ (mem_erase.mpr ⟨j,hy⟩)
    have lim := cap _ (insert_subset (bw ss) (qx.trans hw)) (cliqueAdd G cq c)
    rw [card_insert_of_notMem sq,four] at lim
    omega
  have cl : G.IsClique (T : Set V) := fun _ h _ j d => cq (tq h) (tq j) d
  obtain ⟨f,U,h,_⟩ := marked G rank ha ns bw sb he anti (tq.trans qx) cl three zt ss miss
    (fun u hu => all _ (mem_erase.mpr ⟨(mem_erase.mp hu).1,tq (mem_erase.mp hu).2⟩))
  exact ⟨f,U,h⟩

/-- A 4-clique on the boundary forces either four traces on one face
or three traces on every face. -/
theorem alternative (rank : rk G W = a + 2) (ha : 2 ≤ a) (ns : ¬ Split G W a 3)
    (aw : A ⊆ W) (bw : B ⊆ W) (sa : Stable G A) (sb : Stable G B)
    (he : X = W \ (A ∪ B)) (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t)
    (sync : Aligned.Sync G A B X)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (ql : Q ⊆ layer G B X) (cq : G.IsClique (Q : Set V)) (four : Q.card = 4) :
    (∃ T ⊆ Q, T.card = 3 ∧ Profiles G X T a) ∨
    (∀ T ⊆ Q, T.card = 3 → Three G X T a) := by
  classical
  by_cases h : ∀ z ∈ Q, ∃ s ∈ B, ∀ t ∈ Q.erase z, G.Adj s t
  · have qx : Q ⊆ X := fun _ p => ((Second.mem G).mp (ql p)).1
    exact Or.inr fun _ sub n => allFaces G rank ha ns bw sb he anti cap qx cq four h sub n
  push Not at h
  obtain ⟨z,zq,miss⟩ := h
  have sub := erase_subset z Q
  have n : (Q.erase z).card = 3 := by rw [card_erase_of_mem zq,four]
  have cl : G.IsClique (↑(Q.erase z) : Set V) :=
    fun _ p _ q d => cq (sub p) (sub q) d
  refine Or.inl ⟨_,sub,n,profiles G rank ha ns aw bw sa sb he anti sync (sub.trans ql) cl n ?_⟩
  intro s ss c
  obtain ⟨u,hu,bad⟩ := miss s ss
  exact bad (c u hu)
#print axioms Three
#print axioms assemble
#print axioms allFaces
#print axioms alternative
end E628.CoveredFaces
