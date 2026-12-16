import ThirtyFour
import Faces

/- Erdős 628 P49. Rafael Jerônimo (@rafajero) with Codex.
   Apply the disjoint face count in Faces.incident to all four faces.
   The bound SixPairs.contacts places the surplus outside layer two. -/
namespace E628.FarFive
open Finset E628.Block E628.Partners E628.Second E628.NoThird E628.Escape
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W H S Q B : Finset V} {v : V}

/-- A set that contains all vertices with at least three neighbours in Q
must contain at least twenty vertices, counting Q itself. -/
theorem faces (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (four : Q.card = 4)
    (bound : ∀ x ∈ W, 3 ≤ (nb G Q x).card → x ∈ B) : 20 ≤ B.card := by
  let F := fun y => W.filter fun x => missing G Q x = {y}
  have per : ∀ y ∈ Q, 5 ≤ (F y).card := by
    intro y yq
    have sub := erase_subset y Q
    have cl : G.IsClique (↑(Q.erase y) : Set V) :=
      fun _ i _ j ne => cq (sub i) (sub j) ne
    have lo := lowOutside G ns (sub.trans qw)
      (show 3 ≤ rk G (Q.erase y) by rw [clRank G cl,card_erase_of_mem yq,four])
    exact singleCost G (a:=6) (b:=3) (by decide) (by omega) qw cq four cap yq lo
  have ds : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → Disjoint (F i) (F j) := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun x xi xj => ne ?_
    exact singleton_inj.mp ((mem_filter.mp xi).2.symm.trans (mem_filter.mp xj).2)
  have inc : Q.biUnion F ⊆ B := by
    intro x hx
    obtain ⟨y,yq,xf⟩ := mem_biUnion.mp hx
    obtain ⟨xw,m⟩ := mem_filter.mp xf
    have hit : Q.erase y ⊆ nb G Q x := by
      intro z hz
      obtain ⟨zy,zq⟩ := mem_erase.mp hz
      apply (nbMem G).mpr
      refine ⟨zq,?_⟩
      by_contra h
      have e := (missMem G (x:=x)).mpr ⟨zq,h⟩
      rw [m] at e
      exact zy (mem_singleton.mp e)
    apply bound x xw
    have b := card_le_card hit
    rw [card_erase_of_mem yq,four] at b
    exact b
  have count := card_le_card inc
  rw [card_biUnion (fun i hi j hj n => ds i hi j hj n)] at count
  have h := (sum_le_sum per).trans count
  simpa [four] using h

/-- The bound counts only the distant vertices that see a face of Q. -/
theorem farContacts (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (hs : S = nb G W v) (he : H = W \ insert v S) (lin : Linear G (layer G S H))
    (ql : Q ⊆ layer G S H) (cq : G.IsClique (Q : Set V)) (four : Q.card = 4) :
    16 ≤ S.card + ((H \ layer G S H).filter fun x => 3 ≤ (nb G Q x).card).card := by
  let L := layer G S H
  let R := (H \ L).filter fun x => 3 ≤ (nb G Q x).card
  have qh : Q ⊆ H := fun _ h => ((Second.mem G).mp (ql h)).1
  have qw : Q ⊆ W := qh.trans (he ▸ sdiff_subset)
  have no : nb G Q v = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    obtain ⟨xq,vx⟩ := (nbMem G).mp hx
    have xh := qh xq
    rw [he] at xh
    have xs : x ∈ S := hs ▸ (nbMem G).mpr ⟨qw xq,vx⟩
    exact (mem_sdiff.mp xh).2 (mem_insert_of_mem xs)
  have b : 20 ≤ (Q ∪ (S ∪ R)).card := by
    apply faces G rank ns cap qw cq four
    intro x xw high
    by_cases xq : x ∈ Q
    · exact mem_union_left _ xq
    by_cases xs : x ∈ S
    · exact mem_union_right _ (mem_union_left _ xs)
    have xv : x ≠ v := by
      intro eq
      rw [eq,no,card_empty] at high
      omega
    have xh : x ∈ H := he ▸ mem_sdiff.mpr ⟨xw,fun h => (mem_insert.mp h).elim xv xs⟩
    have xl : x ∉ L := by
      intro h
      have low := SixPairs.contacts G lin ql cq four h xq
      omega
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xh,xl⟩,high⟩))
  have u := card_union_le Q (S ∪ R)
  have w := card_union_le S R
  change 16 ≤ S.card + R.card
  omega

theorem far (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (vw : v ∈ W) (hs : S = nb G W v) (n : S.card = 11) (he : H = W \ insert v S)
    (ql : Q ⊆ layer G S H) (cq : G.IsClique (Q : Set V)) (four : Q.card = 4) :
    5 ≤ (H \ layer G S H).card := by
  have b := farContacts G rank ns cap hs he (eleven G rank ns cap vw hs n he) ql cq four
  have up := card_filter_le (H \ layer G S H) (fun x => 3 ≤ (nb G Q x).card)
  omega

#print axioms faces
#print axioms farContacts
#print axioms far
end E628.FarFive
