import Mark
import PinFour

/- Erdős 628 P48. Rafael Jerônimo (@rafajero) with Codex.
   Apply the marked palettes of P47 to an edge of a four-clique
   in the second layer. -/
namespace E628.OuterFive
open Finset E628.Block E628.Partners E628.Second E628.UniformCut
variable {V : Type} [DecidableEq V] {P Q T C : Finset V}

/-- At most four outside points would force each set to consist of all
outside points and one point of the remaining pair. The point missed in
that pair would then identify its index uniquely. -/
theorem outside {N : V → Finset V} (tq : T ⊆ Q) (two : T.card = 2)
    (four : Q.card = 4) (many : 3 ≤ C.card)
    (sub : ∀ s ∈ C, N s ⊆ P \ T)
    (size : ∀ s ∈ C, 5 ≤ (N s).card)
    (miss : ∀ s ∈ C, ∃ x ∈ Q \ T, x ∉ N s)
    (diff : ∀ s ∈ C, ∀ t ∈ C, N s ⊆ N t → t = s) : 5 ≤ (P \ Q).card := by
  classical
  by_contra! bad
  have pair : (Q \ T).card = 2 := by rw [card_sdiff_of_subset tq,four,two]
  obtain ⟨s₀,_⟩ := card_pos.mp (show 0 < C.card by omega)
  let _ : Nonempty V := ⟨s₀⟩
  choose! p hp hn using miss
  have eq (s) (sc : s ∈ C) : N s = (P \ Q) ∪ ((Q \ T).erase (p s)) := by
    apply eq_of_subset_of_card_le
    · intro z zs
      obtain ⟨zp,zt⟩ := mem_sdiff.mp (sub s sc zs)
      by_cases zq : z ∈ Q
      · exact mem_union_right _ (mem_erase.mpr
          ⟨fun e => hn s sc (e ▸ zs),mem_sdiff.mpr ⟨zq,zt⟩⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨zp,zq⟩)
    apply (card_union_le _ _).trans
    rw [card_erase_of_mem (hp s sc),pair]
    have h := size s sc
    omega
  have inj : Set.InjOn p (C : Set V) := by
    intro s sc t tc e
    exact diff t tc s sc (by rw [eq s sc,eq t tc,e])
  have b : C.card ≤ (Q \ T).card := card_le_card_of_injOn p (fun _ h => hp _ h) inj
  omega

variable [Fintype V] (G : SimpleGraph V) {W S H : Finset V} {v : V}

theorem contacts (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (vw : v ∈ W) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (ql : Q ⊆ layer G S H)
    (cl : G.IsClique (Q : Set V)) (four : Q.card = 4)
    (tq : T ⊆ Q) (two : T.card = 2) (cs : C ⊆ S) (many : 3 ≤ C.card)
    (touch : ∀ s ∈ C, ∀ x ∈ T, G.Adj s x) :
    5 ≤ (common G (layer G S H) T \ Q).card := by
  let P := common G (layer G S H) T
  have tc : G.IsClique (T : Set V) := fun _ h _ k => cl (tq h) (tq k)
  have marked (s) (sc : s ∈ C) :
      5 ≤ (nb G P s).card ∧ ∀ t ∈ C, nb G P s ⊆ nb G P t → t = s := by
    obtain ⟨f,R,a,b,_,c,d⟩ := Mark.marked G rank ns vw hs st he (tq.trans ql) tc two
      (cs sc) (touch s sc)
    obtain ⟨lo,U,un,_,_,pin⟩ := PinFour.representatives G a b c d
    exact ⟨lo,fun t h sub => pin t (cs h) (un.trans sub)⟩
  have qs : Q ⊆ W \ S := by
    intro x xq
    have xh := ((Second.mem G).mp (ql xq)).1
    rw [he] at xh
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp xh).1,fun h => (mem_sdiff.mp xh).2 (mem_insert_of_mem h)⟩
  have sw : S ⊆ W := fun _ h => ((nbMem G).mp (hs ▸ h)).1
  have cov := Blocks.cover G cap sw qs cl four
  apply outside (N:=nb G P) tq two four many _ (fun s sc => (marked s sc).1) _
    (fun s sc => (marked s sc).2)
  · intro s _ z hz
    have zp := ((nbMem G).mp hz).1
    exact mem_sdiff.mpr ⟨zp,(mem_sdiff.mp ((commonMem G).mp zp).1).2⟩
  · intro s sc
    obtain ⟨x,xq,hx⟩ := mem_biUnion.mp (cov (cs sc))
    have no := ((holeMem G).mp hx).2
    exact ⟨x,mem_sdiff.mpr ⟨xq,fun xt => no (touch s sc x xt).symm⟩,
      fun h => no ((nbMem G).mp h).2.symm⟩

/-- Every edge of a four-clique in L has at least five common neighbours
in L outside the clique. No minimum-order hypothesis is needed. -/
theorem profile (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (vw : v ∈ W) (hs : S = nb G W v) (small : S.card ≤ 14)
    (he : H = W \ insert v S) (ql : Q ⊆ layer G S H)
    (cl : G.IsClique (Q : Set V)) (four : Q.card = 4)
    (tq : T ⊆ Q) (two : T.card = 2) :
    5 ≤ (common G (layer G S H) T \ Q).card := by
  have sub : Q ⊆ (W \ {v}) \ S := by
    intro x xq
    have xh := ((Second.mem G).mp (ql xq)).1
    rw [he] at xh
    simp only [mem_sdiff,mem_singleton,mem_insert] at xh ⊢
    tauto
  have meet : ∀ x ∈ Q, ∃ s ∈ S, G.Adj x s := by
    intro x xq
    obtain ⟨s,ss,sx⟩ := ((Second.mem G).mp (ql xq)).2
    exact ⟨s,ss,sx.symm⟩
  obtain ⟨_,_,pairs⟩ := Blocks.bounds G rank ns cap vw hs small sub cl four meet
  obtain ⟨x,y,_,e⟩ := card_eq_two.mp two
  have b := pairs x (tq (by rw [e];simp)) y (tq (by rw [e];simp))
  let C := S \ (holes G S x ∪ holes G S y)
  have cs : C ⊆ S := sdiff_subset
  have many : 3 ≤ C.card := by
    have h := card_sdiff_add_card_inter S (holes G S x ∪ holes G S y)
    have u := card_le_card (inter_subset_right (s₁:=S) (s₂:=holes G S x ∪ holes G S y))
    unfold C
    omega
  have st := Degree.stableBelow G rank ns cap vw (by rw [← hs]; omega)
  rw [← hs] at st
  apply contacts G rank ns cap vw hs st he ql cl four tq two cs many
  intro s sc z zt
  obtain ⟨ss,no⟩ := mem_sdiff.mp sc
  by_contra bad
  have miss := (holeMem G).mpr ⟨ss,fun h : G.Adj z s => bad h.symm⟩
  rw [e] at zt
  rcases mem_insert.mp zt with rfl|a
  · exact no (mem_union_left _ miss)
  rw [mem_singleton.mp a] at miss
  exact no (mem_union_right _ miss)

#print axioms outside
#print axioms contacts
#print axioms profile
end E628.OuterFive
