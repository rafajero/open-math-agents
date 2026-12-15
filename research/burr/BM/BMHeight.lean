import BLGroup

/- BM. A igualdade no orçamento da ponta força os postos das reservas
   acima de um corte alto. Contar seus postos distintos dá uma margem
   comum a todo o caminho. Adaptação de B184 (sendersHigh, twoRanks). -/
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
open Nine Reach Rebook Cross
variable {s : ℕ} {Q : Finset V}
set_option maxHeartbeats 2600000

/-- O estoque inteiro cabe estritamente entre o corte de w e
    cada posto do caminho. Funciona para ambas as paridades de r. -/
theorem stockHeight (rich : PairStage.Full A m f) (bd : c+d=m+2)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (prior : ∀ i, ∀ x∈Q, f x<f (p i)) (tp : 1≤t)
    (few : (inc A univ w).card+r.val/2≤c+d) :
    ∀ i, r.val+t≤f (p i)+2 := by
  obtain ⟨j,cut,cert⟩ := rich _ fr.wp
  have paid := cert.2
  have low := fr.wh
  have sub : inc A (pool f j) w ⊆ inc A univ w := filter_subset_filter _ (subset_univ _)
  have size := card_le_card sub
  have eq : inc A (pool f j) w = inc A univ w := eq_of_subset_of_card_le sub (by omega)
  intro i
  have above : Q.image f ⊆ Ioo j (f (p i)) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have h : x∈inc A (pool f j) w := by
      rw [eq]
      exact mem_filter.mpr ⟨mem_univ _,st.send x hx⟩
    have high := (mem_filter.mp (mem_filter.mp h).1).2.resolve_left (st.pos x hx).ne'
    exact mem_Ioo.mpr ⟨high,prior i x hx⟩
  have width := card_le_card above
  rw [card_image_of_injOn st.inj,st.size,Nat.card_Ioo] at width
  omega

#print axioms stockHeight

/-- Se no máximo um posto baixo falta entre os vizinhos e dois postos
    estão livres de entradas, uma saída alcança um dos dois. -/
theorem twoFreeRanks {x : V} {a b : ℕ}
    (adj : q≤((both A f q x).image f).card+1)
    (ha : 1≤a) (ab : a<b) (hq : b≤q)
    (free : ∀ y, A y x → f y ≠ a ∧ f y ≠ b) :
    ∃ z, A x z ∧ (f z=a ∨ f z=b) := by
  let S := (both A f q x).image f
  by_contra! no
  have away {j : ℕ} (alt : j=a ∨ j=b) : j∉S := by
    intro mem
    obtain ⟨y,hy,rfl⟩ := mem_image.mp mem
    rcases mem_union.mp hy with ho|hi
    · have ex := no y (mem_filter.mp ho).2
      exact alt.elim ex.1 ex.2
    have ex := free _ (mem_filter.mp hi).2
    exact alt.elim ex.1 ex.2
  have sub : S ⊆ Icc 1 q := by
    intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    have hy' : y∈Rich.Low f q := by
      rcases mem_union.mp hy with h|h <;> exact (mem_filter.mp h).1
    exact mem_Icc.mpr (mem_filter.mp hy').2
  have pair : insert a (insert b S) ⊆ Icc 1 q :=
    insert_subset (mem_Icc.mpr ⟨ha,by omega⟩)
      (insert_subset (mem_Icc.mpr ⟨by omega,hq⟩) sub)
  have absent : a∉insert b S :=
    fun h => (mem_insert.mp h).elim ab.ne (away (.inl rfl))
  have len := card_le_card pair
  rw [card_insert_of_notMem absent,card_insert_of_notMem (away (.inr rfl)),Nat.card_Icc] at len
  change q≤S.card+1 at adj
  omega

#print axioms twoFreeRanks

end BurrP1.Twin.Spine.Packing
