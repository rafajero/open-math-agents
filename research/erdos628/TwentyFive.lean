import CornerCount
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   Strengthening of TwentyTwo using the new count. The final avoidance
   is the P51 argument. -/
namespace E628.TwentyFive
open Finset E628.Block E628.Escape E628.Partners E628.Eight
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W T : Finset V} {r u v b : V}
theorem face (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    {P : Finset V} (pw : P ⊆ W) (cl : G.IsClique (P : Set V)) (sz : P.card = 3)
    (rp : r ∈ P)
    (bound : ∀ x ∈ W, G.Adj r x → (∃ y ∈ W, G.Adj r y ∧ G.Adj y x) → x ∈ T) :
    25 ≤ T.card := by
  obtain ⟨t,tw,rt,wit,miss⟩ := ExtraPoint.extra G rank ns cap pw cl sz rp
  have tt := bound t tw rt wit
  have tp : t ∉ P := by
    intro h
    have ne := rt.ne.symm
    have n := card_erase_of_mem rp
    have a := card_erase_of_mem (show t ∈ P.erase r from mem_erase.mpr ⟨ne,h⟩)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((P.erase r).erase t).card by omega)
    exact miss y (mem_erase.mp hy).2
      (cl h (mem_erase.mp (mem_erase.mp hy).2).2 (mem_erase.mp hy).1.symm)
  have lo := lowOutside G ns pw (show 3 ≤ rk G P by rw [clRank G cl,sz])
  obtain ⟨z,hz,tz⟩ := FaceEscape.evade G (a:=6) (by omega) (by decide) pw cl sz lo
    (mem_sdiff.mpr ⟨tw,tp⟩)
  obtain ⟨zw,zp⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
  have q := insert_subset zw pw
  have c := cliqueAdd G cl hz
  have rq : r ∈ insert z P := mem_insert_of_mem rp
  have big : 24 ≤ (T.erase t).card := by
    apply CornerCount.incident G rank ns cap q c
      (by rw [card_insert_of_notMem zp,sz]) rq
    intro x xw rx h
    obtain ⟨y,hy,e⟩ := h
    obtain ⟨ne,yq⟩ := mem_erase.mp hy
    refine mem_erase.mpr ⟨?_,bound x xw rx ⟨y,q yq,c rq yq ne.symm,e⟩⟩
    rintro rfl
    rcases mem_insert.mp yq with rfl|yp
    · exact tz e.symm
    exact miss y (mem_erase.mpr ⟨ne,yp⟩) e.symm
  have := card_erase_of_mem tt
  omega
#print axioms face

theorem triangle (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (rw' : r ∈ W) (uw : u ∈ W) (vw : v ∈ W)
    (ru : G.Adj r u) (rv : G.Adj r v) (uv : G.Adj u v)
    (bound : ∀ x ∈ W, G.Adj r x → (∃ y ∈ W, G.Adj r y ∧ G.Adj y x) → x ∈ T) :
    25 ≤ T.card := by
  let P : Finset V := {r,u,v}
  have pw : P ⊆ W := insert_subset rw' (insert_subset uw (singleton_subset_iff.mpr vw))
  have cl : G.IsClique (↑P : Set V) := by
    intro a ha b hb ne
    simp only [P,mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | assumption | exact False.elim (ne rfl) | exact ru.symm | exact rv.symm | exact uv.symm
  have sz : P.card = 3 := by simp [P,ru.ne,rv.ne,uv.ne]
  exact face G rank ns cap pw cl sz (by simp [P]) bound

theorem stableBelow (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (bw : b ∈ W) (small : (nb G W b).card < 25) : Stable G (nb G W b) := by
  intro u hu v hv uv
  obtain ⟨uw,bu⟩ := (nbMem G).mp hu
  obtain ⟨vw,bv⟩ := (nbMem G).mp hv
  exact small.not_ge (triangle G rank ns cap bw uw vw bu bv uv
    (fun _ xw bx _ => (nbMem G).mpr ⟨xw,bx⟩))

#print axioms triangle
#print axioms stableBelow
end E628.TwentyFive
