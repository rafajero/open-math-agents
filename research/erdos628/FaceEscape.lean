import TriangleDegree
/- Erdős 628 P51. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.FaceEscape
open Finset E628.Block E628.Escape E628.Partners OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W B : Finset V} {a b : ℕ} {x : V}
theorem evade (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bw : B ⊆ W) (cb : G.IsClique (B : Set V)) (size : B.card = b)
    (low : rk G (W \ B) < a) (h : x ∈ W \ B) :
    ∃ v ∈ common G W B, ¬ G.Adj x v := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < B.card by omega)
  let K := B.erase t
  have ksub : K ⊆ B := erase_subset _ _
  have ck : G.IsClique (K : Set V) := fun _ hu _ hv e => cb (ksub hu) (ksub hv) e
  have kt : insert t K = B := insert_erase ht
  have sz' : K.card + 1 = b := by
    have eq := card_insert_of_notMem (notMem_erase t B)
    change (insert t K).card = K.card + 1 at eq
    rw [kt,size] at eq
    exact eq.symm
  have tr : t ∈ common G W K := (commonMem G).mpr
    ⟨mem_sdiff.mpr ⟨bw ht,notMem_erase _ _⟩,fun y hy => cb ht (ksub hy) (mem_erase.mp hy).1.symm⟩
  obtain ⟨g,hg,eq⟩ := (color_minimum G K).1
  change (K.image g).card = rk G K at eq
  rw [clRank G ck] at eq
  have p : Proper G K g := hg
  obtain ⟨er,sub⟩ := cliquePalette G (W := W) ck sz' p
  have l : rk G (W \ insert t K) < a := by rw [kt]; exact low
  have dn := (visibleNeighbors G bal (ksub.trans bw) (sub tr) p (by omega) l).2
  rw [er,kt] at dn
  obtain ⟨v,hv,e⟩ := dn x h
  obtain ⟨vr,tv⟩ := (nbMem G).mp hv
  obtain ⟨vw,vk⟩ := mem_sdiff.mp ((commonMem G).mp vr).1
  have vb : v ∉ B := fun h => (mem_insert.mp (kt.symm ▸ h : v ∈ insert t K)).elim tv.ne.symm vk
  have d : v ∈ common G W B := by
    apply (commonMem G).mpr
    refine ⟨mem_sdiff.mpr ⟨vw,vb⟩,fun y hy => ?_⟩
    rw [← kt] at hy
    rcases mem_insert.mp hy with rfl|yk
    · exact tv.symm
    exact ((commonMem G).mp vr).2 y yk
  exact ⟨v,d,e⟩
#print axioms evade
end E628.FaceEscape
