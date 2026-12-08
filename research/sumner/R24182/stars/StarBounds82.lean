import Mixed77
open Finset Sumner68 Pack71
namespace Star82
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (T : Tour R)
theorem star_5_0 : BoundN R 6 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] 10 := by
  intro S cap
  obtain ⟨A,sub,sz⟩ := Finset.le_card_iff_exists_subset_card.mp cap
  obtain ⟨v,hv,degree⟩ := Sumner70.high R A T 5 sz (by decide)
  have copy : CopyN R A 6 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] := root R T A v hv (fun A h => emptyEdges R A 5 h) (fun A h => emptyEdges R A 0 h) (by omega) (by omega) (fun k => match k.val with | 0 => none | 1 => some (.inl 0) | 2 => some (.inl 1) | 3 => some (.inl 2) | 4 => some (.inl 3) | _ => some (.inl 4)) (by decide) (by decide)
  obtain ⟨f,fi,fs,fe⟩ := copy
  exact ⟨f,fi,fun i => sub (fs i),fe⟩
#print axioms star_5_0
theorem star_0_5 : BoundN R 6 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)] 10 := by
  intro S cap
  obtain ⟨A,sub,sz⟩ := Finset.le_card_iff_exists_subset_card.mp cap
  obtain ⟨v,hv,degree⟩ := Sumner70.highOut R A T 5 sz (by decide)
  have copy : CopyN R A 6 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)] := root R T A v hv (fun A h => emptyEdges R A 0 h) (fun A h => emptyEdges R A 5 h) (by omega) (by omega) (fun k => match k.val with | 0 => none | 1 => some (.inr 0) | 2 => some (.inr 1) | 3 => some (.inr 2) | 4 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
  obtain ⟨f,fi,fs,fe⟩ := copy
  exact ⟨f,fi,fun i => sub (fs i),fe⟩
#print axioms star_0_5
theorem star_4_1 : BoundN R 6 [(0, 5), (1, 0), (2, 0), (3, 0), (4, 0)] 9 := by
  intro S cap
  obtain ⟨v,hv,li,lo⟩ := Mixed77.center R T S 4 1 (by decide) (by decide) cap
  exact root R T S v hv (fun A h => emptyEdges R A 4 h) (fun A h => emptyEdges R A 1 h) li lo (fun k => match k.val with | 0 => none | 1 => some (.inl 0) | 2 => some (.inl 1) | 3 => some (.inl 2) | 4 => some (.inl 3) | _ => some (.inr 0)) (by decide) (by decide)
#print axioms star_4_1
theorem star_3_2 : BoundN R 6 [(0, 4), (0, 5), (1, 0), (2, 0), (3, 0)] 9 := by
  intro S cap
  obtain ⟨v,hv,li,lo⟩ := Mixed77.center R T S 3 2 (by decide) (by decide) cap
  exact root R T S v hv (fun A h => emptyEdges R A 3 h) (fun A h => emptyEdges R A 2 h) li lo (fun k => match k.val with | 0 => none | 1 => some (.inl 0) | 2 => some (.inl 1) | 3 => some (.inl 2) | 4 => some (.inr 0) | _ => some (.inr 1)) (by decide) (by decide)
#print axioms star_3_2
theorem star_4_0 : BoundN R 5 [(1, 0), (2, 0), (3, 0), (4, 0)] 8 := by
  intro S cap
  obtain ⟨A,sub,sz⟩ := Finset.le_card_iff_exists_subset_card.mp cap
  obtain ⟨v,hv,degree⟩ := Sumner70.high R A T 4 sz (by decide)
  have copy : CopyN R A 5 [(1, 0), (2, 0), (3, 0), (4, 0)] := root R T A v hv (fun A h => emptyEdges R A 4 h) (fun A h => emptyEdges R A 0 h) (by omega) (by omega) (fun k => match k.val with | 0 => none | 1 => some (.inl 0) | 2 => some (.inl 1) | 3 => some (.inl 2) | _ => some (.inl 3)) (by decide) (by decide)
  obtain ⟨f,fi,fs,fe⟩ := copy
  exact ⟨f,fi,fun i => sub (fs i),fe⟩
#print axioms star_4_0
end Star82
