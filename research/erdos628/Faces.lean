import Eight
import Escape

/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex.
   Local form of the face bound E628-32 for a small separator. -/
namespace E628.Faces
open Finset E628.Block E628.Escape E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W T Q : Finset V} {r u v : V}

theorem incident (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (sz : Q.card = 4)
    (rq : r ∈ Q) (uq : u ∈ Q) (vq : v ∈ Q) (uv : u ≠ v)
    (bound : ∀ x ∈ W, G.Adj r x → (G.Adj u x ∨ G.Adj v x) → x ∈ T) :
    15 ≤ T.card := by
  let F := fun y => W.filter fun x => missing G Q x = {y}
  have per : ∀ y ∈ Q.erase r, 5 ≤ (F y).card := by
    intro y hy
    have yq := (mem_erase.mp hy).2
    have sub := erase_subset y Q
    have cl : G.IsClique (↑(Q.erase y) : Set V) :=
      fun _ i _ j ne => cq (sub i) (sub j) ne
    have lo := lowOutside G ns (sub.trans qw)
      (show 3 ≤ rk G (Q.erase y) by rw [clRank G cl,card_erase_of_mem yq,sz])
    exact singleCost G (a:=6) (b:=3) (by decide) (by omega) qw cq sz cap yq lo
  have ds : ∀ i ∈ Q.erase r, ∀ j ∈ Q.erase r, i ≠ j → Disjoint (F i) (F j) := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun x xi xj => ne ?_
    exact singleton_inj.mp ((mem_filter.mp xi).2.symm.trans (mem_filter.mp xj).2)
  have inc : (Q.erase r).biUnion F ⊆ T := by
    intro x hx
    obtain ⟨y,hy,xf⟩ := mem_biUnion.mp hx
    obtain ⟨xw,m⟩ := mem_filter.mp xf
    have adj {a : V} (aq : a ∈ Q) (ay : a ≠ y) : G.Adj a x := by
      by_contra bad
      have h := (missMem G (x:=x)).mpr ⟨aq,fun e => bad e.symm⟩
      rw [m] at h
      exact ay (mem_singleton.mp h)
    apply bound x xw (adj rq (mem_erase.mp hy).1.symm)
    by_cases e : u = y
    · exact Or.inr (adj vq (fun d => uv (e.trans d.symm)))
    · exact Or.inl (adj uq e)
  have count := card_le_card inc
  rw [card_biUnion (fun i hi j hj n => ds i hi j hj n)] at count
  have h := (sum_le_sum per).trans count
  simpa [card_erase_of_mem rq,sz] using h
#print axioms incident

theorem triangle (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (rw' : r ∈ W) (uw : u ∈ W) (vw : v ∈ W)
    (ru : G.Adj r u) (rv : G.Adj r v) (uv : G.Adj u v)
    (bound : ∀ x ∈ W, G.Adj r x → (G.Adj u x ∨ G.Adj v x) → x ∈ T) :
    15 ≤ T.card := by
  let P : Finset V := {r,u,v}
  have pw : P ⊆ W := insert_subset rw' (insert_subset uw (singleton_subset_iff.mpr vw))
  have cl : G.IsClique (↑P : Set V) := by
    intro a ha b hb ne
    simp only [P,mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | assumption | exact False.elim (ne rfl) | exact ru.symm | exact rv.symm | exact uv.symm
  have sz : P.card = 3 := by simp [P,ru.ne,rv.ne,uv.ne]
  have lo := lowOutside G ns pw (show 3 ≤ rk G P by rw [clRank G cl,sz])
  have h := faceDegree G (a:=6) (by omega) (by decide) pw cl sz lo
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (common G W P).card by omega)
  obtain ⟨zw,zp⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
  exact incident G rank ns cap (insert_subset zw pw) (cliqueAdd G cl hz)
    (by rw [card_insert_of_notMem zp,sz]) (by simp [P]) (by simp [P]) (by simp [P]) uv.ne bound
#print axioms triangle
theorem pairIncident (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (sz : Q.card = 4)
    (rq : r ∈ Q) (uq : u ∈ Q) (ru : G.Adj r u)
    (bound : ∀ x ∈ W, G.Adj r x → G.Adj u x → x ∈ T) :
    10 ≤ T.card := by
  let F := fun y => W.filter fun x => missing G Q x = {y}
  have per : ∀ y ∈ (Q.erase r).erase u, 5 ≤ (F y).card := by
    intro y hy
    have yq := (mem_erase.mp (mem_erase.mp hy).2).2
    have sub := erase_subset y Q
    have cl : G.IsClique (↑(Q.erase y) : Set V) :=
      fun _ i _ j ne => cq (sub i) (sub j) ne
    have lo := lowOutside G ns (sub.trans qw)
      (show 3 ≤ rk G (Q.erase y) by rw [clRank G cl,card_erase_of_mem yq,sz])
    exact singleCost G (a:=6) (b:=3) (by decide) (by omega) qw cq sz cap yq lo
  have ds : ∀ i ∈ (Q.erase r).erase u, ∀ j ∈ (Q.erase r).erase u, i ≠ j → Disjoint (F i) (F j) := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun x xi xj => ne ?_
    exact singleton_inj.mp ((mem_filter.mp xi).2.symm.trans (mem_filter.mp xj).2)
  have inc : ((Q.erase r).erase u).biUnion F ⊆ T := by
    intro x hx
    obtain ⟨y,hy,xf⟩ := mem_biUnion.mp hx
    obtain ⟨xw,m⟩ := mem_filter.mp xf
    have adj {a : V} (aq : a ∈ Q) (ay : a ≠ y) : G.Adj a x := by
      by_contra bad
      have h := (missMem G (x:=x)).mpr ⟨aq,fun e => bad e.symm⟩
      rw [m] at h
      exact ay (mem_singleton.mp h)
    exact bound x xw (adj rq (mem_erase.mp (mem_erase.mp hy).2).1.symm)
      (adj uq (mem_erase.mp hy).1.symm)
  have count := card_le_card inc
  rw [card_biUnion (fun i hi j hj n => ds i hi j hj n)] at count
  have h := (sum_le_sum per).trans count
  simpa [card_erase_of_mem (mem_erase.mpr ⟨ru.ne.symm,uq⟩),card_erase_of_mem rq,sz] using h
#print axioms pairIncident

theorem pairTriangle (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (rw' : r ∈ W) (uw : u ∈ W) (vw : v ∈ W)
    (ru : G.Adj r u) (rv : G.Adj r v) (uv : G.Adj u v)
    (bound : ∀ x ∈ W, G.Adj r x → G.Adj u x → x ∈ T) :
    10 ≤ T.card := by
  let P : Finset V := {r,u,v}
  have pw : P ⊆ W := insert_subset rw' (insert_subset uw (singleton_subset_iff.mpr vw))
  have cl : G.IsClique (↑P : Set V) := by
    intro a ha b hb ne
    simp only [P,mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | assumption | exact False.elim (ne rfl) | exact ru.symm | exact rv.symm | exact uv.symm
  have sz : P.card = 3 := by simp [P,ru.ne,rv.ne,uv.ne]
  have lo := lowOutside G ns pw (show 3 ≤ rk G P by rw [clRank G cl,sz])
  have h := faceDegree G (a:=6) (by omega) (by decide) pw cl sz lo
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (common G W P).card by omega)
  obtain ⟨zw,zp⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
  exact pairIncident G rank ns cap (insert_subset zw pw) (cliqueAdd G cl hz)
    (by rw [card_insert_of_notMem zp,sz]) (by simp [P]) (by simp [P]) ru bound
#print axioms pairTriangle
end E628.Faces
