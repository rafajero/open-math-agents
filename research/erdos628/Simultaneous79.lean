import Load79
namespace E628.Six79
open Finset E628.Block
variable {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (G : SimpleGraph V)
variable {J : Finset α} {F : α → Finset V} {b h : V}
variable {W A B C Z I : Finset V} {name : V → α → V}

omit [Fintype V] in
theorem allAnchor (n : J.card ≤ 11) (row : ∀ i ∈ J, (F i).card = 4)
    (special : (support J F b).card = 5)
    (degree : ∀ z ∈ J.biUnion F, 3 ≤ (support J F z).card)
    {s : α → V} (own : ∀ i ∈ J, s i = h ∨ s i ∈ F i)
    (sync : ∀ i ∈ J, ∀ j ∈ J, s i = h → s j = h)
    (good : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ fault F s i j) :
    ∀ i ∈ J, s i = h := by
  intro i m
  by_contra miss
  have a : ∀ j ∈ J, s j ∈ F j := fun j l =>
    (own j l).resolve_left (fun e => miss (sync j l i m e))
  obtain ⟨u,k,v,t,d,f⟩ := conflict n row special degree a
  exact good u k v t d f

theorem simultaneous (n : J.card ≤ 11) (row : ∀ i ∈ J, (F i).card = 4)
    (special : (support J F b).card = 5)
    (degree : ∀ z ∈ J.biUnion F, 3 ≤ (support J F z).card)
    (r : rk G W = 8) (sb : Stable G B) (sc : Stable G C) (sz : Stable G Z)
    (sa : Stable G (A ∪ {v ∈ W | v ∉ A ∪ B ∪ C ∪ Z ∪ I ∧ ∀ i ∈ J, name v i = h}))
    (own : ∀ v ∈ W, v ∉ A ∪ B ∪ C ∪ Z ∪ I → ∀ i ∈ J, name v i = h ∨ name v i ∈ F i)
    (sync : ∀ v ∈ W, v ∉ A ∪ B ∪ C ∪ Z ∪ I →
      ∀ i ∈ J, ∀ j ∈ J, name v i = h → name v j = h)
    (good : ∀ v ∈ W, v ∉ A ∪ B ∪ C ∪ Z ∪ I →
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ fault F (name v) i j) :
    4 ≤ rk G I := by
  apply loadFloor G r sa sb sc sz
  intro v hv
  by_cases e : v ∈ A ∪ B ∪ C ∪ Z ∪ I
  · simp only [mem_union] at e ⊢
    tauto
  have a := allAnchor n row special degree (own v hv e) (sync v hv e) (good v hv e)
  apply mem_union_left
  apply mem_union_left
  apply mem_union_left
  apply mem_union_right
  apply mem_union_right
  exact mem_filter.mpr ⟨hv,e,a⟩

#print axioms allAnchor
#print axioms simultaneous
end E628.Six79
