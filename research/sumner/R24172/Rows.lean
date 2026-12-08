import Small
open Finset Sumner68 Pack71
namespace Rows72
deriving instance DecidableEq for Node
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (T : Tour R)
theorem f2x1x1 : BoundN R 4 [(0,1),(0,3),(2,1)] 5 := by
  intro S cap
  obtain ⟨f,fi,fs,fe⟩ := embedDoubleStar R T S 1 1 (by decide) (by decide) cap
  let c : Fin 4 → Node 1 1 := (fun i => match i.val with | 0 => .tail | 1 => .head | 2 => .incoming 0 | _ => .outgoing 0)
  have ci : ∀ i j,c i=c j → i=j := by decide
  refine ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun i => fs _,?_⟩
  intro i j e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with e|e|e <;> obtain ⟨rfl,rfl⟩ := e
  · exact fe _ _ Arc.central
  · exact fe _ _ (Arc.right 0)
  · exact fe _ _ (Arc.left 0)
theorem f3 : BoundN R 3 [(0,1),(1,2)] 3 := Small72.path R T
theorem f1 : BoundN R 2 [(0,1)] 2 := edge R T
theorem f0_0 : BoundN R 2 [] 2 := fun S cap => emptyEdges R S 2 cap
theorem f1_0_0 : BoundN R 4 [(0,1)] 4 := pack R (f1 R T) (f0_0 R) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr 0 | _ => .inr 1) (by decide) (by decide)
theorem f3_1_0_0 : BoundN R 7 [(0,1),(1,2),(3,4)] 7 := pack R (f3 R T) (f1_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inr 0 | 4 => .inr 1 | 5 => .inr 2 | _ => .inr 3) (by decide) (by decide)
theorem f2x1x1_3_1_0_0 : BoundN R 11 [(0,1),(0,3),(2,1),(4,5),(5,6),(7,8)] 11 := pack R (f2x1x1 R T) (f3_1_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1 | 6 => .inr 2 | 7 => .inr 3 | 8 => .inr 4 | 9 => .inr 5 | _ => .inr 6) (by decide) (by decide)
theorem f : BoundN R 0 [] 0 := fun S cap => emptyEdges R S 0 cap
theorem row1841 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(0,6),(1,4),(1,7),(2,9),(8,2),(10,3),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x1_3_1_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 0) | 2 => some (.inr 5) | 3 => some (.inr 8) | 4 => some (.inr 1) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 6) | 10 => some (.inr 7) | _ => some (.inr 2)) (by decide) (by decide)
#print axioms row1841
theorem row1843 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(0,6),(1,4),(1,7),(2,9),(3,10),(8,2),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x1_3_1_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 0) | 2 => some (.inr 5) | 3 => some (.inr 7) | 4 => some (.inr 1) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 6) | 10 => some (.inr 8) | _ => some (.inr 2)) (by decide) (by decide)
#print axioms row1843
theorem row3769 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(0,6),(2,9),(4,1),(4,11),(7,1),(8,2),(10,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x1_3_1_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 5) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 4) | 9 => some (.inr 6) | 10 => some (.inr 7) | _ => some (.inr 3)) (by decide) (by decide)
#print axioms row3769
theorem row3771 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(0,6),(2,9),(3,10),(4,1),(4,11),(7,1),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x1_3_1_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 5) | 3 => some (.inr 7) | 4 => some (.inr 0) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 4) | 9 => some (.inr 6) | 10 => some (.inr 8) | _ => some (.inr 3)) (by decide) (by decide)
#print axioms row3771
theorem f0_0_0_0 : BoundN R 4 [] 4 := fun S cap => emptyEdges R S 4 cap
theorem f3_0_0_0_0 : BoundN R 7 [(0,1),(1,2)] 7 := pack R (f3 R T) (f0_0_0_0 R) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inr 0 | 4 => .inr 1 | 5 => .inr 2 | _ => .inr 3) (by decide) (by decide)
theorem f2x1x1_3_0_0_0_0 : BoundN R 11 [(0,1),(0,3),(2,1),(4,5),(5,6)] 11 := pack R (f2x1x1 R T) (f3_0_0_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1 | 6 => .inr 2 | 7 => .inr 3 | 8 => .inr 4 | 9 => .inr 5 | _ => .inr 6) (by decide) (by decide)
theorem row16737 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(0,8),(1,3),(1,9),(2,4),(4,11),(10,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x1_3_0_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 0) | 2 => some (.inr 4) | 3 => some (.inr 1) | 4 => some (.inr 5) | 5 => some (.inr 7) | 6 => some (.inr 8) | 7 => some (.inr 9) | 8 => some (.inr 10) | 9 => some (.inr 3) | 10 => some (.inr 2) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row16737
theorem row20451 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(0,8),(1,3),(1,9),(4,2),(10,3),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x1_3_0_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 0) | 2 => some (.inr 6) | 3 => some (.inr 1) | 4 => some (.inr 5) | 5 => some (.inr 7) | 6 => some (.inr 8) | 7 => some (.inr 9) | 8 => some (.inr 10) | 9 => some (.inr 3) | 10 => some (.inr 2) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row20451
theorem row20458 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(0,8),(1,3),(3,10),(4,2),(4,11),(9,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x1_3_0_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 4) | 2 => some (.inr 1) | 3 => some (.inr 5) | 4 => some (.inr 0) | 5 => some (.inr 7) | 6 => some (.inr 8) | 7 => some (.inr 9) | 8 => some (.inr 10) | 9 => some (.inr 2) | 10 => some (.inr 6) | _ => some (.inr 3)) (by decide) (by decide)
#print axioms row20458
theorem row24822 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(0,8),(3,1),(3,10),(4,2),(9,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x1_3_0_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 0) | 4 => some (.inr 5) | 5 => some (.inr 7) | 6 => some (.inr 8) | 7 => some (.inr 9) | 8 => some (.inr 10) | 9 => some (.inr 2) | 10 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row24822
theorem f4 : BoundN R 4 [(0,1),(1,2),(1,3)] 5 := Small72.mixed R T
theorem f0_0_0 : BoundN R 3 [] 3 := fun S cap => emptyEdges R S 3 cap
theorem f2x1x1_0_0_0 : BoundN R 7 [(0,1),(0,3),(2,1)] 7 := pack R (f2x1x1 R T) (f0_0_0 R) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1 | _ => .inr 2) (by decide) (by decide)
theorem f4_2x1x1_0_0_0 : BoundN R 11 [(0,1),(1,2),(1,3),(4,5),(4,7),(6,5)] 11 := pack R (f4 R T) (f2x1x1_0_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1 | 6 => .inr 2 | 7 => .inr 3 | 8 => .inr 4 | 9 => .inr 5 | _ => .inr 6) (by decide) (by decide)
theorem row16786 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(1,3),(1,8),(2,4),(4,10),(4,11),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f4_2x1x1_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 4) | 2 => some (.inr 0) | 3 => some (.inr 5) | 4 => some (.inr 1) | 5 => some (.inr 8) | 6 => some (.inr 9) | 7 => some (.inr 10) | 8 => some (.inr 7) | 9 => some (.inr 6) | 10 => some (.inr 2) | _ => some (.inr 3)) (by decide) (by decide)
#print axioms row16786
theorem row20520 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(1,3),(1,8),(4,2),(4,11),(9,3),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f4_2x1x1_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 4) | 2 => some (.inr 2) | 3 => some (.inr 5) | 4 => some (.inr 1) | 5 => some (.inr 8) | 6 => some (.inr 9) | 7 => some (.inr 10) | 8 => some (.inr 7) | 9 => some (.inr 6) | 10 => some (.inr 0) | _ => some (.inr 3)) (by decide) (by decide)
#print axioms row20520
theorem row20543 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(1,3),(3,9),(3,10),(4,2),(4,11),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f4_2x1x1_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 0) | 2 => some (.inr 5) | 3 => some (.inr 1) | 4 => some (.inr 4) | 5 => some (.inr 8) | 6 => some (.inr 9) | 7 => some (.inr 10) | 8 => some (.inr 6) | 9 => some (.inr 2) | 10 => some (.inr 3) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row20543
theorem row24859 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(3,1),(3,9),(4,2),(4,11),(8,1),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f4_2x1x1_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 5) | 2 => some (.inr 2) | 3 => some (.inr 4) | 4 => some (.inr 1) | 5 => some (.inr 8) | 6 => some (.inr 9) | 7 => some (.inr 10) | 8 => some (.inr 6) | 9 => some (.inr 7) | 10 => some (.inr 0) | _ => some (.inr 3)) (by decide) (by decide)
#print axioms row24859
theorem f2x1x2 : BoundN R 5 [(0,1),(0,3),(0,4),(2,1)] 7 := by
  intro S cap
  obtain ⟨f,fi,fs,fe⟩ := embedDoubleStar R T S 1 2 (by decide) (by decide) cap
  let c : Fin 5 → Node 1 2 := (fun i => match i.val with | 0 => .tail | 1 => .head | 2 => .incoming 0 | 3 => .outgoing 0 | _ => .outgoing 1)
  have ci : ∀ i j,c i=c j → i=j := by decide
  refine ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun i => fs _,?_⟩
  intro i j e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with e|e|e|e <;> obtain ⟨rfl,rfl⟩ := e
  · exact fe _ _ Arc.central
  · exact fe _ _ (Arc.right 0)
  · exact fe _ _ (Arc.right 1)
  · exact fe _ _ (Arc.left 0)
theorem f3_0_0_0 : BoundN R 6 [(0,1),(1,2)] 6 := pack R (f3 R T) (f0_0_0 R) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inr 0 | 4 => .inr 1 | _ => .inr 2) (by decide) (by decide)
theorem f2x1x2_3_0_0_0 : BoundN R 11 [(0,1),(0,3),(0,4),(2,1),(5,6),(6,7)] 11 := pack R (f2x1x2 R T) (f3_0_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row20503 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(1,3),(1,8),(1,9),(4,2),(10,3),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_3_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 0) | 2 => some (.inr 7) | 3 => some (.inr 1) | 4 => some (.inr 6) | 5 => some (.inr 8) | 6 => some (.inr 9) | 7 => some (.inr 10) | 8 => some (.inr 3) | 9 => some (.inr 4) | 10 => some (.inr 2) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row20503
theorem row20546 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(1,3),(3,9),(4,2),(4,10),(4,11),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_3_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 5) | 2 => some (.inr 1) | 3 => some (.inr 6) | 4 => some (.inr 0) | 5 => some (.inr 8) | 6 => some (.inr 9) | 7 => some (.inr 10) | 8 => some (.inr 2) | 9 => some (.inr 7) | 10 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row20546
theorem row24856 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(3,1),(3,9),(3,10),(4,2),(8,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_3_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 7) | 3 => some (.inr 0) | 4 => some (.inr 6) | 5 => some (.inr 8) | 6 => some (.inr 9) | 7 => some (.inr 10) | 8 => some (.inr 2) | 9 => some (.inr 3) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row24856
theorem f2x2x1 : BoundN R 5 [(0,1),(0,4),(2,1),(3,1)] 7 := by
  intro S cap
  obtain ⟨f,fi,fs,fe⟩ := embedDoubleStar R T S 2 1 (by decide) (by decide) cap
  let c : Fin 5 → Node 2 1 := (fun i => match i.val with | 0 => .tail | 1 => .head | 2 => .incoming 0 | 3 => .incoming 1 | _ => .outgoing 0)
  have ci : ∀ i j,c i=c j → i=j := by decide
  refine ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun i => fs _,?_⟩
  intro i j e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with e|e|e|e <;> obtain ⟨rfl,rfl⟩ := e
  · exact fe _ _ Arc.central
  · exact fe _ _ (Arc.right 0)
  · exact fe _ _ (Arc.left 0)
  · exact fe _ _ (Arc.left 1)
theorem f2x2x1_3_0_0_0 : BoundN R 11 [(0,1),(0,4),(2,1),(3,1),(5,6),(6,7)] 11 := pack R (f2x2x1 R T) (f3_0_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row20515 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(1,3),(1,8),(4,2),(9,3),(10,3),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_3_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 0) | 2 => some (.inr 7) | 3 => some (.inr 1) | 4 => some (.inr 6) | 5 => some (.inr 8) | 6 => some (.inr 9) | 7 => some (.inr 10) | 8 => some (.inr 4) | 9 => some (.inr 2) | 10 => some (.inr 3) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row20515
theorem row20530 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(1,3),(3,10),(4,2),(4,11),(8,2),(9,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_3_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 5) | 2 => some (.inr 1) | 3 => some (.inr 6) | 4 => some (.inr 0) | 5 => some (.inr 8) | 6 => some (.inr 9) | 7 => some (.inr 10) | 8 => some (.inr 2) | 9 => some (.inr 3) | 10 => some (.inr 7) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row20530
theorem row24836 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(0,7),(3,1),(3,10),(4,2),(8,1),(9,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_3_0_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 7) | 3 => some (.inr 0) | 4 => some (.inr 6) | 5 => some (.inr 8) | 6 => some (.inr 9) | 7 => some (.inr 10) | 8 => some (.inr 2) | 9 => some (.inr 3) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row24836
theorem f0 : BoundN R 1 [] 1 := fun S cap => emptyEdges R S 1 cap
theorem f3_0 : BoundN R 4 [(0,1),(1,2)] 4 := pack R (f3 R T) (f0 R) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | _ => .inr 0) (by decide) (by decide)
theorem f3_3_0 : BoundN R 7 [(0,1),(1,2),(3,4),(4,5)] 7 := pack R (f3 R T) (f3_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inr 0 | 4 => .inr 1 | 5 => .inr 2 | _ => .inr 3) (by decide) (by decide)
theorem f2x1x1_3_3_0 : BoundN R 11 [(0,1),(0,3),(2,1),(4,5),(5,6),(7,8),(8,9)] 11 := pack R (f2x1x1 R T) (f3_3_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1 | 6 => .inr 2 | 7 => .inr 3 | 8 => .inr 4 | 9 => .inr 5 | _ => .inr 6) (by decide) (by decide)
theorem row2085 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(1,4),(1,6),(2,8),(3,10),(7,2),(9,3),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x1_3_3_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 0) | 2 => some (.inr 5) | 3 => some (.inr 8) | 4 => some (.inr 1) | 5 => some (.inr 10) | 6 => some (.inr 3) | 7 => some (.inr 4) | 8 => some (.inr 6) | 9 => some (.inr 7) | 10 => some (.inr 9) | _ => some (.inr 2)) (by decide) (by decide)
#print axioms row2085
theorem row3955 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(2,8),(3,10),(4,1),(4,11),(6,1),(7,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x1_3_3_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 5) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 4) | 8 => some (.inr 6) | 9 => some (.inr 7) | 10 => some (.inr 9) | _ => some (.inr 3)) (by decide) (by decide)
#print axioms row3955
theorem f5 : BoundN R 4 [(1,0),(2,1),(3,1)] 5 := Small72.mixedRev R T
theorem f2x1x1_3 : BoundN R 7 [(0,1),(0,3),(2,1),(4,5),(5,6)] 7 := pack R (f2x1x1 R T) (f3 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1 | _ => .inr 2) (by decide) (by decide)
theorem f5_2x1x1_3 : BoundN R 11 [(1,0),(2,1),(3,1),(4,5),(4,7),(6,5),(8,9),(9,10)] 11 := pack R (f5 R T) (f2x1x1_3 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1 | 6 => .inr 2 | 7 => .inr 3 | 8 => .inr 4 | 9 => .inr 5 | _ => .inr 6) (by decide) (by decide)
theorem row2683 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(1,4),(1,5),(2,8),(3,10),(6,2),(7,2),(9,3),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f5_2x1x1_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 4) | 2 => some (.inr 1) | 3 => some (.inr 9) | 4 => some (.inr 5) | 5 => some (.inr 7) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 0) | 9 => some (.inr 8) | 10 => some (.inr 10) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row2683
theorem row4428 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,8),(3,10),(4,1),(4,11),(5,1),(6,2),(7,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f5_2x1x1_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 5) | 2 => some (.inr 1) | 3 => some (.inr 9) | 4 => some (.inr 4) | 5 => some (.inr 6) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 0) | 9 => some (.inr 8) | 10 => some (.inr 10) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row4428
theorem f1_0 : BoundN R 3 [(0,1)] 3 := pack R (f1 R T) (f0 R) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | _ => .inr 0) (by decide) (by decide)
theorem f3_1_0 : BoundN R 6 [(0,1),(1,2),(3,4)] 6 := pack R (f3 R T) (f1_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inr 0 | 4 => .inr 1 | _ => .inr 2) (by decide) (by decide)
theorem f2x2x1_3_1_0 : BoundN R 11 [(0,1),(0,4),(2,1),(3,1),(5,6),(6,7),(8,9)] 11 := pack R (f2x2x1 R T) (f3_1_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row3887 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(2,9),(4,1),(4,11),(6,1),(7,1),(8,2),(10,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_3_1_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 9) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 5) | 9 => some (.inr 7) | 10 => some (.inr 8) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row3887
theorem row3889 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(2,9),(3,10),(4,1),(4,11),(6,1),(7,1),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_3_1_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 5) | 9 => some (.inr 7) | 10 => some (.inr 9) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row3889
theorem f2x1x1_1_0 : BoundN R 7 [(0,1),(0,3),(2,1),(4,5)] 7 := pack R (f2x1x1 R T) (f1_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1 | _ => .inr 2) (by decide) (by decide)
theorem f5_2x1x1_1_0 : BoundN R 11 [(1,0),(2,1),(3,1),(4,5),(4,7),(6,5),(8,9)] 11 := pack R (f5 R T) (f2x1x1_1_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1 | 6 => .inr 2 | 7 => .inr 3 | 8 => .inr 4 | 9 => .inr 5 | _ => .inr 6) (by decide) (by decide)
theorem row3935 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(2,9),(4,1),(4,11),(6,1),(7,2),(8,2),(10,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f5_2x1x1_1_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 5) | 2 => some (.inr 1) | 3 => some (.inr 9) | 4 => some (.inr 4) | 5 => some (.inr 10) | 6 => some (.inr 6) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 0) | 10 => some (.inr 8) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row3935
theorem row3937 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(2,9),(3,10),(4,1),(4,11),(6,1),(7,2),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f5_2x1x1_1_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 5) | 2 => some (.inr 1) | 3 => some (.inr 8) | 4 => some (.inr 4) | 5 => some (.inr 10) | 6 => some (.inr 6) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 0) | 10 => some (.inr 9) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row3937
theorem f4_2x1x1_1_0 : BoundN R 11 [(0,1),(1,2),(1,3),(4,5),(4,7),(6,5),(8,9)] 11 := pack R (f4 R T) (f2x1x1_1_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1 | 6 => .inr 2 | 7 => .inr 3 | 8 => .inr 4 | 9 => .inr 5 | _ => .inr 6) (by decide) (by decide)
theorem row3951 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(2,8),(2,9),(4,1),(4,11),(6,1),(7,2),(10,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f4_2x1x1_1_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 5) | 2 => some (.inr 1) | 3 => some (.inr 9) | 4 => some (.inr 4) | 5 => some (.inr 10) | 6 => some (.inr 6) | 7 => some (.inr 0) | 8 => some (.inr 2) | 9 => some (.inr 3) | 10 => some (.inr 8) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row3951
theorem row3953 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(2,8),(2,9),(3,10),(4,1),(4,11),(6,1),(7,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f4_2x1x1_1_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 5) | 2 => some (.inr 1) | 3 => some (.inr 8) | 4 => some (.inr 4) | 5 => some (.inr 10) | 6 => some (.inr 6) | 7 => some (.inr 0) | 8 => some (.inr 2) | 9 => some (.inr 3) | 10 => some (.inr 9) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row3953
theorem f2x1x2_3_1_0 : BoundN R 11 [(0,1),(0,3),(0,4),(2,1),(5,6),(6,7),(8,9)] 11 := pack R (f2x1x2 R T) (f3_1_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row3958 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(2,8),(4,1),(4,10),(4,11),(6,1),(7,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_3_1_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 9) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 5) | 8 => some (.inr 7) | 9 => some (.inr 8) | 10 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row3958
theorem row3963 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(0,5),(2,8),(3,9),(4,1),(4,10),(4,11),(6,1),(7,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_3_1_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 5) | 8 => some (.inr 7) | 9 => some (.inr 9) | 10 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row3963
theorem f2x3x1 : BoundN R 6 [(0,1),(0,5),(2,1),(3,1),(4,1)] 9 := by
  intro S cap
  obtain ⟨f,fi,fs,fe⟩ := embedDoubleStar R T S 3 1 (by decide) (by decide) cap
  let c : Fin 6 → Node 3 1 := (fun i => match i.val with | 0 => .tail | 1 => .head | 2 => .incoming 0 | 3 => .incoming 1 | 4 => .incoming 2 | _ => .outgoing 0)
  have ci : ∀ i j,c i=c j → i=j := by decide
  refine ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun i => fs _,?_⟩
  intro i j e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with e|e|e|e|e <;> obtain ⟨rfl,rfl⟩ := e
  · exact fe _ _ Arc.central
  · exact fe _ _ (Arc.right 0)
  · exact fe _ _ (Arc.left 0)
  · exact fe _ _ (Arc.left 1)
  · exact fe _ _ (Arc.left 2)
theorem f3_1 : BoundN R 5 [(0,1),(1,2),(3,4)] 5 := pack R (f3 R T) (f1 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inr 0 | _ => .inr 1) (by decide) (by decide)
theorem f2x3x1_3_1 : BoundN R 11 [(0,1),(0,5),(2,1),(3,1),(4,1),(6,7),(7,8),(9,10)] 11 := pack R (f2x3x1 R T) (f3_1 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row4215 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,9),(4,1),(4,11),(5,1),(6,1),(7,1),(8,2),(10,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x3x1_3_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 7) | 3 => some (.inr 10) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 3) | 7 => some (.inr 4) | 8 => some (.inr 6) | 9 => some (.inr 8) | 10 => some (.inr 9) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row4215
theorem row4217 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,9),(3,10),(4,1),(4,11),(5,1),(6,1),(7,1),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x3x1_3_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 7) | 3 => some (.inr 9) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 3) | 7 => some (.inr 4) | 8 => some (.inr 6) | 9 => some (.inr 8) | 10 => some (.inr 10) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row4217
theorem f5_1 : BoundN R 6 [(1,0),(2,1),(3,1),(4,5)] 6 := pack R (f5 R T) (f1 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | _ => .inr 1) (by decide) (by decide)
theorem f2x2x1_5_1 : BoundN R 11 [(0,1),(0,4),(2,1),(3,1),(6,5),(7,6),(8,6),(9,10)] 11 := pack R (f2x2x1 R T) (f5_1 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row4263 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,9),(4,1),(4,11),(5,1),(6,1),(7,2),(8,2),(10,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_5_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 10) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 3) | 7 => some (.inr 7) | 8 => some (.inr 8) | 9 => some (.inr 5) | 10 => some (.inr 9) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row4263
theorem row4265 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,9),(3,10),(4,1),(4,11),(5,1),(6,1),(7,2),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_5_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 9) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 3) | 7 => some (.inr 7) | 8 => some (.inr 8) | 9 => some (.inr 5) | 10 => some (.inr 10) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row4265
theorem f4_1 : BoundN R 6 [(0,1),(1,2),(1,3),(4,5)] 6 := pack R (f4 R T) (f1 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | _ => .inr 1) (by decide) (by decide)
theorem f2x2x1_4_1 : BoundN R 11 [(0,1),(0,4),(2,1),(3,1),(5,6),(6,7),(6,8),(9,10)] 11 := pack R (f2x2x1 R T) (f4_1 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row4279 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,8),(2,9),(4,1),(4,11),(5,1),(6,1),(7,2),(10,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_4_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 10) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 3) | 7 => some (.inr 5) | 8 => some (.inr 7) | 9 => some (.inr 8) | 10 => some (.inr 9) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row4279
theorem row4281 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,8),(2,9),(3,10),(4,1),(4,11),(5,1),(6,1),(7,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_4_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 9) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 3) | 7 => some (.inr 5) | 8 => some (.inr 7) | 9 => some (.inr 8) | 10 => some (.inr 10) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row4281
theorem f2x2x2 : BoundN R 6 [(0,1),(0,4),(0,5),(2,1),(3,1)] 9 := by
  intro S cap
  obtain ⟨f,fi,fs,fe⟩ := embedDoubleStar R T S 2 2 (by decide) (by decide) cap
  let c : Fin 6 → Node 2 2 := (fun i => match i.val with | 0 => .tail | 1 => .head | 2 => .incoming 0 | 3 => .incoming 1 | 4 => .outgoing 0 | _ => .outgoing 1)
  have ci : ∀ i j,c i=c j → i=j := by decide
  refine ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun i => fs _,?_⟩
  intro i j e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with e|e|e|e|e <;> obtain ⟨rfl,rfl⟩ := e
  · exact fe _ _ Arc.central
  · exact fe _ _ (Arc.right 0)
  · exact fe _ _ (Arc.right 1)
  · exact fe _ _ (Arc.left 0)
  · exact fe _ _ (Arc.left 1)
theorem f2x2x2_3_1 : BoundN R 11 [(0,1),(0,4),(0,5),(2,1),(3,1),(6,7),(7,8),(9,10)] 11 := pack R (f2x2x2 R T) (f3_1 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row4286 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,8),(4,1),(4,10),(4,11),(5,1),(6,1),(7,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x2_3_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 7) | 3 => some (.inr 10) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 3) | 7 => some (.inr 6) | 8 => some (.inr 8) | 9 => some (.inr 9) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row4286
theorem row4291 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,8),(3,9),(4,1),(4,10),(4,11),(5,1),(6,1),(7,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x2_3_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 7) | 3 => some (.inr 9) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 3) | 7 => some (.inr 6) | 8 => some (.inr 8) | 9 => some (.inr 10) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row4291
theorem f2x1x2_5_1 : BoundN R 11 [(0,1),(0,3),(0,4),(2,1),(6,5),(7,6),(8,6),(9,10)] 11 := pack R (f2x1x2 R T) (f5_1 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row4431 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,8),(4,1),(4,10),(4,11),(5,1),(6,2),(7,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_5_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 10) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 7) | 7 => some (.inr 8) | 8 => some (.inr 5) | 9 => some (.inr 9) | 10 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row4431
theorem row4436 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,8),(3,9),(4,1),(4,10),(4,11),(5,1),(6,2),(7,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_5_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 9) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 7) | 7 => some (.inr 8) | 8 => some (.inr 5) | 9 => some (.inr 10) | 10 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row4436
theorem f2x1x2_4_1 : BoundN R 11 [(0,1),(0,3),(0,4),(2,1),(5,6),(6,7),(6,8),(9,10)] 11 := pack R (f2x1x2 R T) (f4_1 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row4466 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,7),(2,8),(4,1),(4,10),(4,11),(5,1),(6,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_4_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 10) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 5) | 7 => some (.inr 7) | 8 => some (.inr 8) | 9 => some (.inr 9) | 10 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row4466
theorem row4471 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,7),(2,8),(3,9),(4,1),(4,10),(4,11),(5,1),(6,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_4_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 9) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 5) | 7 => some (.inr 7) | 8 => some (.inr 8) | 9 => some (.inr 10) | 10 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row4471
theorem f2x1x3 : BoundN R 6 [(0,1),(0,3),(0,4),(0,5),(2,1)] 9 := by
  intro S cap
  obtain ⟨f,fi,fs,fe⟩ := embedDoubleStar R T S 1 3 (by decide) (by decide) cap
  let c : Fin 6 → Node 1 3 := (fun i => match i.val with | 0 => .tail | 1 => .head | 2 => .incoming 0 | 3 => .outgoing 0 | 4 => .outgoing 1 | _ => .outgoing 2)
  have ci : ∀ i j,c i=c j → i=j := by decide
  refine ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun i => fs _,?_⟩
  intro i j e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with e|e|e|e|e <;> obtain ⟨rfl,rfl⟩ := e
  · exact fe _ _ Arc.central
  · exact fe _ _ (Arc.right 0)
  · exact fe _ _ (Arc.right 1)
  · exact fe _ _ (Arc.right 2)
  · exact fe _ _ (Arc.left 0)
theorem f2x1x3_3_1 : BoundN R 11 [(0,1),(0,3),(0,4),(0,5),(2,1),(6,7),(7,8),(9,10)] 11 := pack R (f2x1x3 R T) (f3_1 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row4478 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,7),(4,1),(4,9),(4,10),(4,11),(5,1),(6,2),(8,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x3_3_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 7) | 3 => some (.inr 10) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 6) | 7 => some (.inr 8) | 8 => some (.inr 9) | 9 => some (.inr 3) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row4478
theorem row4487 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,7),(3,8),(4,1),(4,9),(4,10),(4,11),(5,1),(6,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x3_3_1 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 7) | 3 => some (.inr 9) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 6) | 7 => some (.inr 8) | 8 => some (.inr 10) | 9 => some (.inr 3) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row4487
theorem f2x4x1 : BoundN R 7 [(0,1),(0,6),(2,1),(3,1),(4,1),(5,1)] 11 := by
  intro S cap
  obtain ⟨f,fi,fs,fe⟩ := embedDoubleStar R T S 4 1 (by decide) (by decide) cap
  let c : Fin 7 → Node 4 1 := (fun i => match i.val with | 0 => .tail | 1 => .head | 2 => .incoming 0 | 3 => .incoming 1 | 4 => .incoming 2 | 5 => .incoming 3 | _ => .outgoing 0)
  have ci : ∀ i j,c i=c j → i=j := by decide
  refine ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun i => fs _,?_⟩
  intro i j e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with e|e|e|e|e|e <;> obtain ⟨rfl,rfl⟩ := e
  · exact fe _ _ Arc.central
  · exact fe _ _ (Arc.right 0)
  · exact fe _ _ (Arc.left 0)
  · exact fe _ _ (Arc.left 1)
  · exact fe _ _ (Arc.left 2)
  · exact fe _ _ (Arc.left 3)
theorem f2x4x1_3 : BoundN R 10 [(0,1),(0,6),(2,1),(3,1),(4,1),(5,1),(7,8),(8,9)] 11 := pack R (f2x4x1 R T) (f3 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inl 6 | 7 => .inr 0 | 8 => .inr 1 | _ => .inr 2) (by decide) (by decide)
theorem row20145 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(1,3),(3,10),(4,2),(4,11),(5,0),(6,2),(7,2),(8,2),(9,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f0 R) (f2x4x1_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 7) | 2 => some (.inr 1) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inl 0) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 9) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row20145
theorem row24373 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,10),(4,2),(5,0),(6,1),(7,1),(8,1),(9,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f0 R) (f2x4x1_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 9) | 3 => some (.inr 0) | 4 => some (.inr 8) | 5 => some (.inl 0) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 6) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row24373
theorem f2x3x2 : BoundN R 7 [(0,1),(0,5),(0,6),(2,1),(3,1),(4,1)] 11 := by
  intro S cap
  obtain ⟨f,fi,fs,fe⟩ := embedDoubleStar R T S 3 2 (by decide) (by decide) cap
  let c : Fin 7 → Node 3 2 := (fun i => match i.val with | 0 => .tail | 1 => .head | 2 => .incoming 0 | 3 => .incoming 1 | 4 => .incoming 2 | 5 => .outgoing 0 | _ => .outgoing 1)
  have ci : ∀ i j,c i=c j → i=j := by decide
  refine ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun i => fs _,?_⟩
  intro i j e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with e|e|e|e|e|e <;> obtain ⟨rfl,rfl⟩ := e
  · exact fe _ _ Arc.central
  · exact fe _ _ (Arc.right 0)
  · exact fe _ _ (Arc.right 1)
  · exact fe _ _ (Arc.left 0)
  · exact fe _ _ (Arc.left 1)
  · exact fe _ _ (Arc.left 2)
theorem f2x3x2_3 : BoundN R 10 [(0,1),(0,5),(0,6),(2,1),(3,1),(4,1),(7,8),(8,9)] 11 := pack R (f2x3x2 R T) (f3 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inl 6 | 7 => .inr 0 | 8 => .inr 1 | _ => .inr 2) (by decide) (by decide)
theorem row20161 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(1,3),(3,9),(4,2),(4,10),(4,11),(5,0),(6,2),(7,2),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f0 R) (f2x3x2_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 7) | 2 => some (.inr 1) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inl 0) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 9) | 10 => some (.inr 5) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row20161
theorem row24394 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,9),(3,10),(4,2),(5,0),(6,1),(7,1),(8,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f0 R) (f2x3x2_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 9) | 3 => some (.inr 0) | 4 => some (.inr 8) | 5 => some (.inl 0) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 6) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row24394
theorem f2x2x3 : BoundN R 7 [(0,1),(0,4),(0,5),(0,6),(2,1),(3,1)] 11 := by
  intro S cap
  obtain ⟨f,fi,fs,fe⟩ := embedDoubleStar R T S 2 3 (by decide) (by decide) cap
  let c : Fin 7 → Node 2 3 := (fun i => match i.val with | 0 => .tail | 1 => .head | 2 => .incoming 0 | 3 => .incoming 1 | 4 => .outgoing 0 | 5 => .outgoing 1 | _ => .outgoing 2)
  have ci : ∀ i j,c i=c j → i=j := by decide
  refine ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun i => fs _,?_⟩
  intro i j e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with e|e|e|e|e|e <;> obtain ⟨rfl,rfl⟩ := e
  · exact fe _ _ Arc.central
  · exact fe _ _ (Arc.right 0)
  · exact fe _ _ (Arc.right 1)
  · exact fe _ _ (Arc.right 2)
  · exact fe _ _ (Arc.left 0)
  · exact fe _ _ (Arc.left 1)
theorem f2x2x3_3 : BoundN R 10 [(0,1),(0,4),(0,5),(0,6),(2,1),(3,1),(7,8),(8,9)] 11 := pack R (f2x2x3 R T) (f3 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inl 6 | 7 => .inr 0 | 8 => .inr 1 | _ => .inr 2) (by decide) (by decide)
theorem row20202 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(1,3),(3,8),(4,2),(4,9),(4,10),(4,11),(5,0),(6,2),(7,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f0 R) (f2x2x3_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 7) | 2 => some (.inr 1) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inl 0) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 9) | 9 => some (.inr 4) | 10 => some (.inr 5) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row20202
theorem row24474 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,8),(3,9),(3,10),(4,2),(5,0),(6,1),(7,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f0 R) (f2x2x3_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 9) | 3 => some (.inr 0) | 4 => some (.inr 8) | 5 => some (.inl 0) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 6) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row24474
theorem f2x1x4 : BoundN R 7 [(0,1),(0,3),(0,4),(0,5),(0,6),(2,1)] 11 := by
  intro S cap
  obtain ⟨f,fi,fs,fe⟩ := embedDoubleStar R T S 1 4 (by decide) (by decide) cap
  let c : Fin 7 → Node 1 4 := (fun i => match i.val with | 0 => .tail | 1 => .head | 2 => .incoming 0 | 3 => .outgoing 0 | 4 => .outgoing 1 | 5 => .outgoing 2 | _ => .outgoing 3)
  have ci : ∀ i j,c i=c j → i=j := by decide
  refine ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun i => fs _,?_⟩
  intro i j e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with e|e|e|e|e|e <;> obtain ⟨rfl,rfl⟩ := e
  · exact fe _ _ Arc.central
  · exact fe _ _ (Arc.right 0)
  · exact fe _ _ (Arc.right 1)
  · exact fe _ _ (Arc.right 2)
  · exact fe _ _ (Arc.right 3)
  · exact fe _ _ (Arc.left 0)
theorem f2x1x4_3 : BoundN R 10 [(0,1),(0,3),(0,4),(0,5),(0,6),(2,1),(7,8),(8,9)] 11 := pack R (f2x1x4 R T) (f3 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inl 6 | 7 => .inr 0 | 8 => .inr 1 | _ => .inr 2) (by decide) (by decide)
theorem row20287 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(1,3),(3,7),(4,2),(4,8),(4,9),(4,10),(4,11),(5,0),(6,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f0 R) (f2x1x4_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 7) | 2 => some (.inr 1) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inl 0) | 6 => some (.inr 2) | 7 => some (.inr 9) | 8 => some (.inr 3) | 9 => some (.inr 4) | 10 => some (.inr 5) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row20287
theorem row24648 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,7),(3,8),(3,9),(3,10),(4,2),(5,0),(6,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f0 R) (f2x1x4_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 9) | 3 => some (.inr 0) | 4 => some (.inr 8) | 5 => some (.inl 0) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 6) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row24648
theorem f3_0_0 : BoundN R 5 [(0,1),(1,2)] 5 := pack R (f3 R T) (f0_0 R) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inr 0 | _ => .inr 1) (by decide) (by decide)
theorem f2x3x1_3_0_0 : BoundN R 11 [(0,1),(0,5),(2,1),(3,1),(4,1),(6,7),(7,8)] 11 := pack R (f2x3x1 R T) (f3_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row20789 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(1,3),(3,10),(4,2),(4,11),(7,2),(8,2),(9,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x3x1_3_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 6) | 2 => some (.inr 1) | 3 => some (.inr 7) | 4 => some (.inr 0) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 4) | 10 => some (.inr 8) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row20789
theorem row24896 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(3,1),(3,10),(4,2),(7,1),(8,1),(9,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x3x1_3_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 8) | 3 => some (.inr 0) | 4 => some (.inr 7) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 4) | 10 => some (.inr 5) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row24896
theorem f5_0_0 : BoundN R 6 [(1,0),(2,1),(3,1)] 6 := pack R (f5 R T) (f0_0 R) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | _ => .inr 1) (by decide) (by decide)
theorem f2x2x1_5_0_0 : BoundN R 11 [(0,1),(0,4),(2,1),(3,1),(6,5),(7,6),(8,6)] 11 := pack R (f2x2x1 R T) (f5_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row20797 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(1,3),(3,10),(4,2),(4,11),(7,2),(8,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_5_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 7) | 2 => some (.inr 1) | 3 => some (.inr 6) | 4 => some (.inr 0) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 8) | 10 => some (.inr 5) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row20797
theorem row24919 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(3,1),(3,9),(4,2),(7,1),(8,1),(10,4),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_5_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 5) | 3 => some (.inr 0) | 4 => some (.inr 6) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 4) | 10 => some (.inr 7) | _ => some (.inr 8)) (by decide) (by decide)
#print axioms row24919
theorem f4_0_0 : BoundN R 6 [(0,1),(1,2),(1,3)] 6 := pack R (f4 R T) (f0_0 R) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | _ => .inr 1) (by decide) (by decide)
theorem f2x2x1_4_0_0 : BoundN R 11 [(0,1),(0,4),(2,1),(3,1),(5,6),(6,7),(6,8)] 11 := pack R (f2x2x1 R T) (f4_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row20802 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(1,3),(3,9),(3,10),(4,2),(4,11),(7,2),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_4_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 5) | 2 => some (.inr 1) | 3 => some (.inr 6) | 4 => some (.inr 0) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 7) | 10 => some (.inr 8) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row20802
theorem row24920 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(3,1),(3,9),(4,2),(4,11),(7,1),(8,1),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_4_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 7) | 3 => some (.inr 0) | 4 => some (.inr 6) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 4) | 10 => some (.inr 5) | _ => some (.inr 8)) (by decide) (by decide)
#print axioms row24920
theorem f2x2x2_3_0_0 : BoundN R 11 [(0,1),(0,4),(0,5),(2,1),(3,1),(6,7),(7,8)] 11 := pack R (f2x2x2 R T) (f3_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row20805 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(1,3),(3,9),(4,2),(4,10),(4,11),(7,2),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x2_3_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 6) | 2 => some (.inr 1) | 3 => some (.inr 7) | 4 => some (.inr 0) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 8) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row20805
theorem row24917 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(3,1),(3,9),(3,10),(4,2),(7,1),(8,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x2_3_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 8) | 3 => some (.inr 0) | 4 => some (.inr 7) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 4) | 10 => some (.inr 5) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row24917
theorem f2x1x2_5_0_0 : BoundN R 11 [(0,1),(0,3),(0,4),(2,1),(6,5),(7,6),(8,6)] 11 := pack R (f2x1x2 R T) (f5_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row20833 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(1,3),(3,9),(4,2),(4,10),(4,11),(7,2),(8,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_5_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 7) | 2 => some (.inr 1) | 3 => some (.inr 6) | 4 => some (.inr 0) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 8) | 9 => some (.inr 5) | 10 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row20833
theorem row24986 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(3,1),(3,8),(3,9),(4,2),(7,1),(10,4),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_5_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 5) | 3 => some (.inr 0) | 4 => some (.inr 6) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 4) | 10 => some (.inr 7) | _ => some (.inr 8)) (by decide) (by decide)
#print axioms row24986
theorem f2x1x2_4_0_0 : BoundN R 11 [(0,1),(0,3),(0,4),(2,1),(5,6),(6,7),(6,8)] 11 := pack R (f2x1x2 R T) (f4_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row20842 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(1,3),(3,8),(3,9),(4,2),(4,10),(4,11),(7,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_4_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 5) | 2 => some (.inr 1) | 3 => some (.inr 6) | 4 => some (.inr 0) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 7) | 9 => some (.inr 8) | 10 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row20842
theorem row24987 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(3,1),(3,8),(3,9),(4,2),(4,11),(7,1),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_4_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 7) | 3 => some (.inr 0) | 4 => some (.inr 6) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 4) | 10 => some (.inr 5) | _ => some (.inr 8)) (by decide) (by decide)
#print axioms row24987
theorem f2x1x3_3_0_0 : BoundN R 11 [(0,1),(0,3),(0,4),(0,5),(2,1),(6,7),(7,8)] 11 := pack R (f2x1x3 R T) (f3_0_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row20846 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(1,3),(3,8),(4,2),(4,9),(4,10),(4,11),(7,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x3_3_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 6) | 2 => some (.inr 1) | 3 => some (.inr 7) | 4 => some (.inr 0) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 8) | 9 => some (.inr 3) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row20846
theorem row24984 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(0,6),(3,1),(3,8),(3,9),(3,10),(4,2),(7,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x3_3_0_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 8) | 3 => some (.inr 0) | 4 => some (.inr 7) | 5 => some (.inr 9) | 6 => some (.inr 10) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 4) | 10 => some (.inr 5) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row24984
theorem f2x4x1_3_0 : BoundN R 11 [(0,1),(0,6),(2,1),(3,1),(4,1),(5,1),(7,8),(8,9)] 11 := pack R (f2x4x1 R T) (f3_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inl 6 | 7 => .inr 0 | 8 => .inr 1 | 9 => .inr 2 | _ => .inr 3) (by decide) (by decide)
theorem row21510 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(1,3),(3,10),(4,2),(4,11),(6,2),(7,2),(8,2),(9,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x4x1_3_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 7) | 2 => some (.inr 1) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 9) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row21510
theorem row25068 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(3,1),(3,10),(4,2),(6,1),(7,1),(8,1),(9,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x4x1_3_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 9) | 3 => some (.inr 0) | 4 => some (.inr 8) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 6) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row25068
theorem f5_0 : BoundN R 5 [(1,0),(2,1),(3,1)] 5 := pack R (f5 R T) (f0 R) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | _ => .inr 0) (by decide) (by decide)
theorem f2x3x1_5_0 : BoundN R 11 [(0,1),(0,5),(2,1),(3,1),(4,1),(7,6),(8,7),(9,7)] 11 := pack R (f2x3x1 R T) (f5_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row21518 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(1,3),(3,10),(4,2),(4,11),(6,2),(7,2),(8,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x3x1_5_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 8) | 2 => some (.inr 1) | 3 => some (.inr 7) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 9) | 10 => some (.inr 6) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row21518
theorem row25091 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(3,1),(3,9),(4,2),(6,1),(7,1),(8,1),(10,4),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x3x1_5_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 0) | 4 => some (.inr 7) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 8) | _ => some (.inr 9)) (by decide) (by decide)
#print axioms row25091
theorem f4_0 : BoundN R 5 [(0,1),(1,2),(1,3)] 5 := pack R (f4 R T) (f0 R) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | _ => .inr 0) (by decide) (by decide)
theorem f2x3x1_4_0 : BoundN R 11 [(0,1),(0,5),(2,1),(3,1),(4,1),(6,7),(7,8),(7,9)] 11 := pack R (f2x3x1 R T) (f4_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row21523 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(1,3),(3,9),(3,10),(4,2),(4,11),(6,2),(7,2),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x3x1_4_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 6) | 2 => some (.inr 1) | 3 => some (.inr 7) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 8) | 10 => some (.inr 9) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row21523
theorem row25092 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(3,1),(3,9),(4,2),(4,11),(6,1),(7,1),(8,1),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x3x1_4_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 8) | 3 => some (.inr 0) | 4 => some (.inr 7) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 6) | _ => some (.inr 9)) (by decide) (by decide)
#print axioms row25092
theorem f2x3x2_3_0 : BoundN R 11 [(0,1),(0,5),(0,6),(2,1),(3,1),(4,1),(7,8),(8,9)] 11 := pack R (f2x3x2 R T) (f3_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inl 6 | 7 => .inr 0 | 8 => .inr 1 | 9 => .inr 2 | _ => .inr 3) (by decide) (by decide)
theorem row21526 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(1,3),(3,9),(4,2),(4,10),(4,11),(6,2),(7,2),(8,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x3x2_3_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 7) | 2 => some (.inr 1) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 9) | 10 => some (.inr 5) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row21526
theorem row25089 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(3,1),(3,9),(3,10),(4,2),(6,1),(7,1),(8,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x3x2_3_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 9) | 3 => some (.inr 0) | 4 => some (.inr 8) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 6) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row25089
theorem f2x2x2_5_0 : BoundN R 11 [(0,1),(0,4),(0,5),(2,1),(3,1),(7,6),(8,7),(9,7)] 11 := pack R (f2x2x2 R T) (f5_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row21554 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(1,3),(3,9),(4,2),(4,10),(4,11),(6,2),(7,2),(8,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x2_5_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 8) | 2 => some (.inr 1) | 3 => some (.inr 7) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 9) | 9 => some (.inr 6) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row21554
theorem row25171 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(3,1),(3,8),(3,9),(4,2),(6,1),(7,1),(10,4),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x2_5_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 0) | 4 => some (.inr 7) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 8) | _ => some (.inr 9)) (by decide) (by decide)
#print axioms row25171
theorem f2x2x2_4_0 : BoundN R 11 [(0,1),(0,4),(0,5),(2,1),(3,1),(6,7),(7,8),(7,9)] 11 := pack R (f2x2x2 R T) (f4_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row21563 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(1,3),(3,8),(3,9),(4,2),(4,10),(4,11),(6,2),(7,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x2_4_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 6) | 2 => some (.inr 1) | 3 => some (.inr 7) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 8) | 9 => some (.inr 9) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row21563
theorem row25172 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(3,1),(3,8),(3,9),(4,2),(4,11),(6,1),(7,1),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x2_4_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 8) | 3 => some (.inr 0) | 4 => some (.inr 7) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 6) | _ => some (.inr 9)) (by decide) (by decide)
#print axioms row25172
theorem f2x2x3_3_0 : BoundN R 11 [(0,1),(0,4),(0,5),(0,6),(2,1),(3,1),(7,8),(8,9)] 11 := pack R (f2x2x3 R T) (f3_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inl 6 | 7 => .inr 0 | 8 => .inr 1 | 9 => .inr 2 | _ => .inr 3) (by decide) (by decide)
theorem row21567 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(1,3),(3,8),(4,2),(4,9),(4,10),(4,11),(6,2),(7,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x3_3_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 7) | 2 => some (.inr 1) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 9) | 9 => some (.inr 4) | 10 => some (.inr 5) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row21567
theorem row25169 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(3,1),(3,8),(3,9),(3,10),(4,2),(6,1),(7,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x3_3_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 9) | 3 => some (.inr 0) | 4 => some (.inr 8) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 6) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row25169
theorem f2x1x3_5_0 : BoundN R 11 [(0,1),(0,3),(0,4),(0,5),(2,1),(7,6),(8,7),(9,7)] 11 := pack R (f2x1x3 R T) (f5_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row21633 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(1,3),(3,8),(4,2),(4,9),(4,10),(4,11),(6,2),(7,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x3_5_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 8) | 2 => some (.inr 1) | 3 => some (.inr 7) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 9) | 8 => some (.inr 6) | 9 => some (.inr 3) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row21633
theorem row25345 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(3,1),(3,7),(3,8),(3,9),(4,2),(6,1),(10,4),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x3_5_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 0) | 4 => some (.inr 7) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 8) | _ => some (.inr 9)) (by decide) (by decide)
#print axioms row25345
theorem f2x1x3_4_0 : BoundN R 11 [(0,1),(0,3),(0,4),(0,5),(2,1),(6,7),(7,8),(7,9)] 11 := pack R (f2x1x3 R T) (f4_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2 | 9 => .inr 3 | _ => .inr 4) (by decide) (by decide)
theorem row21647 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(1,3),(3,7),(3,8),(4,2),(4,9),(4,10),(4,11),(6,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x3_4_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 6) | 2 => some (.inr 1) | 3 => some (.inr 7) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 8) | 8 => some (.inr 9) | 9 => some (.inr 3) | 10 => some (.inr 4) | _ => some (.inr 5)) (by decide) (by decide)
#print axioms row21647
theorem row25346 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(3,1),(3,7),(3,8),(3,9),(4,2),(4,11),(6,1),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x3_4_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 8) | 3 => some (.inr 0) | 4 => some (.inr 7) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 6) | _ => some (.inr 9)) (by decide) (by decide)
#print axioms row25346
theorem f2x1x4_3_0 : BoundN R 11 [(0,1),(0,3),(0,4),(0,5),(0,6),(2,1),(7,8),(8,9)] 11 := pack R (f2x1x4 R T) (f3_0 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5 | 6 => .inl 6 | 7 => .inr 0 | 8 => .inr 1 | 9 => .inr 2 | _ => .inr 3) (by decide) (by decide)
theorem row21652 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(1,3),(3,7),(4,2),(4,8),(4,9),(4,10),(4,11),(6,2)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x4_3_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 7) | 2 => some (.inr 1) | 3 => some (.inr 8) | 4 => some (.inr 0) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 9) | 8 => some (.inr 3) | 9 => some (.inr 4) | 10 => some (.inr 5) | _ => some (.inr 6)) (by decide) (by decide)
#print axioms row21652
theorem row25343 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,5),(3,1),(3,7),(3,8),(3,9),(3,10),(4,2),(6,1),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x4_3_0 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 9) | 3 => some (.inr 0) | 4 => some (.inr 8) | 5 => some (.inr 10) | 6 => some (.inr 2) | 7 => some (.inr 3) | 8 => some (.inr 4) | 9 => some (.inr 5) | 10 => some (.inr 6) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row25343
theorem row25531 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,10),(4,2),(4,11),(5,1),(6,1),(7,1),(8,1),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x1x1_3_0_0_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 5) | 4 => some (.inl 0) | 5 => some (.inl 7) | 6 => some (.inl 8) | 7 => some (.inl 9) | 8 => some (.inl 10) | 9 => some (.inl 4) | 10 => some (.inl 6) | _ => some (.inl 3)) (by decide) (by decide)
#print axioms row25531
theorem row36266 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(2,0),(2,4),(3,1),(3,10),(5,1),(6,1),(7,1),(8,1),(9,3),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x1x1_3_0_0_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 3) | 1 => none | 2 => some (.inl 0) | 3 => some (.inl 5) | 4 => some (.inl 1) | 5 => some (.inl 7) | 6 => some (.inl 8) | 7 => some (.inl 9) | 8 => some (.inl 10) | 9 => some (.inl 4) | 10 => some (.inl 6) | _ => some (.inl 2)) (by decide) (by decide)
#print axioms row36266
theorem row25608 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,9),(3,10),(4,2),(4,11),(5,1),(6,1),(7,1),(8,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f4_2x1x1_0_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 6) | 1 => none | 2 => some (.inl 5) | 3 => some (.inl 1) | 4 => some (.inl 4) | 5 => some (.inl 8) | 6 => some (.inl 9) | 7 => some (.inl 10) | 8 => some (.inl 0) | 9 => some (.inl 2) | 10 => some (.inl 3) | _ => some (.inl 7)) (by decide) (by decide)
#print axioms row25608
theorem row36343 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(2,0),(2,4),(3,1),(3,9),(3,10),(5,1),(6,1),(7,1),(8,3),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f4_2x1x1_0_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 7) | 1 => none | 2 => some (.inl 4) | 3 => some (.inl 1) | 4 => some (.inl 5) | 5 => some (.inl 8) | 6 => some (.inl 9) | 7 => some (.inl 10) | 8 => some (.inl 0) | 9 => some (.inl 2) | 10 => some (.inl 3) | _ => some (.inl 6)) (by decide) (by decide)
#print axioms row36343
theorem row25713 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,10),(4,2),(4,11),(5,1),(6,1),(7,2),(8,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x3x1_3_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 7) | 4 => some (.inl 0) | 5 => some (.inl 9) | 6 => some (.inl 10) | 7 => some (.inl 3) | 8 => some (.inl 4) | 9 => some (.inl 6) | 10 => some (.inl 8) | _ => some (.inl 5)) (by decide) (by decide)
#print axioms row25713
theorem row36555 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(2,0),(2,4),(3,1),(3,8),(5,1),(6,1),(7,3),(9,4),(10,4),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x3x1_3_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 5) | 1 => none | 2 => some (.inl 0) | 3 => some (.inl 7) | 4 => some (.inl 1) | 5 => some (.inl 9) | 6 => some (.inl 10) | 7 => some (.inl 6) | 8 => some (.inl 8) | 9 => some (.inl 2) | 10 => some (.inl 3) | _ => some (.inl 4)) (by decide) (by decide)
#print axioms row36555
theorem row25754 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,8),(4,2),(4,11),(5,1),(6,1),(7,2),(9,4),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x3x1_5_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => some (.inl 1) | 2 => none | 3 => some (.inl 0) | 4 => some (.inl 7) | 5 => some (.inl 3) | 6 => some (.inl 4) | 7 => some (.inl 10) | 8 => some (.inl 5) | 9 => some (.inl 8) | 10 => some (.inl 9) | _ => some (.inl 6)) (by decide) (by decide)
#print axioms row25754
theorem row36903 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(2,0),(2,4),(3,1),(3,8),(5,1),(6,3),(7,3),(9,4),(10,4),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x3x1_5_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 5) | 1 => none | 2 => some (.inl 0) | 3 => some (.inl 7) | 4 => some (.inl 1) | 5 => some (.inl 10) | 6 => some (.inl 8) | 7 => some (.inl 9) | 8 => some (.inl 6) | 9 => some (.inl 2) | 10 => some (.inl 3) | _ => some (.inl 4)) (by decide) (by decide)
#print axioms row36903
theorem row25755 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,8),(4,2),(4,10),(4,11),(5,1),(6,1),(7,2),(9,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x3x1_4_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => some (.inl 1) | 2 => none | 3 => some (.inl 0) | 4 => some (.inl 7) | 5 => some (.inl 3) | 6 => some (.inl 4) | 7 => some (.inl 10) | 8 => some (.inl 5) | 9 => some (.inl 6) | 10 => some (.inl 8) | _ => some (.inl 9)) (by decide) (by decide)
#print axioms row25755
theorem row36917 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(2,0),(2,4),(3,1),(3,7),(3,8),(5,1),(6,3),(9,4),(10,4),(11,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x3x1_4_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 5) | 1 => none | 2 => some (.inl 0) | 3 => some (.inl 7) | 4 => some (.inl 1) | 5 => some (.inl 10) | 6 => some (.inl 6) | 7 => some (.inl 8) | 8 => some (.inl 9) | 9 => some (.inl 2) | 10 => some (.inl 3) | _ => some (.inl 4)) (by decide) (by decide)
#print axioms row36917
theorem f3_3 : BoundN R 6 [(0,1),(1,2),(3,4),(4,5)] 6 := pack R (f3 R T) (f3 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inr 0 | 4 => .inr 1 | _ => .inr 2) (by decide) (by decide)
theorem f2x2x1_3_3 : BoundN R 11 [(0,1),(0,4),(2,1),(3,1),(5,6),(6,7),(8,9),(9,10)] 11 := pack R (f2x2x1 R T) (f3_3 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row4283 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,8),(3,10),(4,1),(4,11),(5,1),(6,1),(7,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x2x1_3_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 9) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 3) | 7 => some (.inr 5) | 8 => some (.inr 7) | 9 => some (.inr 8) | 10 => some (.inr 10) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row4283
theorem f4_2x1x1_3 : BoundN R 11 [(0,1),(1,2),(1,3),(4,5),(4,7),(6,5),(8,9),(9,10)] 11 := pack R (f4 R T) (f2x1x1_3 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1 | 6 => .inr 2 | 7 => .inr 3 | 8 => .inr 4 | 9 => .inr 5 | _ => .inr 6) (by decide) (by decide)
theorem row4463 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,7),(2,8),(3,10),(4,1),(4,11),(5,1),(6,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f4_2x1x1_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 5) | 2 => some (.inr 1) | 3 => some (.inr 9) | 4 => some (.inr 4) | 5 => some (.inr 6) | 6 => some (.inr 0) | 7 => some (.inr 2) | 8 => some (.inr 3) | 9 => some (.inr 8) | 10 => some (.inr 10) | _ => some (.inr 7)) (by decide) (by decide)
#print axioms row4463
theorem f2x1x2_3_3 : BoundN R 11 [(0,1),(0,3),(0,4),(2,1),(5,6),(6,7),(8,9),(9,10)] 11 := pack R (f2x1x2 R T) (f3_3 R T) (by decide) (fun i => match i.val with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inr 0 | 6 => .inr 1 | 7 => .inr 2 | 8 => .inr 3 | 9 => .inr 4 | _ => .inr 5) (by decide) (by decide)
theorem row4474 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(0,3),(2,7),(3,9),(4,1),(4,10),(4,11),(5,1),(6,2),(8,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.highOut R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f R) (f2x1x2_3_3 R T) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 1) | 2 => some (.inr 6) | 3 => some (.inr 9) | 4 => some (.inr 0) | 5 => some (.inr 2) | 6 => some (.inr 5) | 7 => some (.inr 7) | 8 => some (.inr 8) | 9 => some (.inr 10) | 10 => some (.inr 3) | _ => some (.inr 4)) (by decide) (by decide)
#print axioms row4474
theorem row25575 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,10),(4,2),(4,11),(5,1),(6,1),(7,1),(8,2),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x2x1_3_0_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 6) | 4 => some (.inl 0) | 5 => some (.inl 8) | 6 => some (.inl 9) | 7 => some (.inl 10) | 8 => some (.inl 3) | 9 => some (.inl 5) | 10 => some (.inl 7) | _ => some (.inl 4)) (by decide) (by decide)
#print axioms row25575
theorem row25582 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,9),(4,2),(4,11),(5,1),(6,1),(7,1),(8,2),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x4x1_3_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => some (.inl 1) | 2 => none | 3 => some (.inl 0) | 4 => some (.inl 8) | 5 => some (.inl 3) | 6 => some (.inl 4) | 7 => some (.inl 5) | 8 => some (.inl 10) | 9 => some (.inl 6) | 10 => some (.inl 7) | _ => some (.inl 9)) (by decide) (by decide)
#print axioms row25582
theorem row25598 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(2,8),(3,1),(3,9),(4,2),(4,11),(5,1),(6,1),(7,1),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x4x1_3 R T) (f0 R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => some (.inl 1) | 2 => none | 3 => some (.inl 0) | 4 => some (.inl 8) | 5 => some (.inl 3) | 6 => some (.inl 4) | 7 => some (.inl 5) | 8 => some (.inr 0) | 9 => some (.inl 6) | 10 => some (.inl 7) | _ => some (.inl 9)) (by decide) (by decide)
#print axioms row25598
theorem row25611 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,9),(4,2),(4,10),(4,11),(5,1),(6,1),(7,1),(8,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x1x2_3_0_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 6) | 4 => some (.inl 0) | 5 => some (.inl 8) | 6 => some (.inl 9) | 7 => some (.inl 10) | 8 => some (.inl 5) | 9 => some (.inl 7) | 10 => some (.inl 3) | _ => some (.inl 4)) (by decide) (by decide)
#print axioms row25611
theorem row25735 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,10),(4,2),(4,11),(5,1),(6,1),(7,2),(8,3),(9,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x2x1_5_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 6) | 4 => some (.inl 0) | 5 => some (.inl 9) | 6 => some (.inl 10) | 7 => some (.inl 3) | 8 => some (.inl 7) | 9 => some (.inl 8) | 10 => some (.inl 5) | _ => some (.inl 4)) (by decide) (by decide)
#print axioms row25735
theorem row25740 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,9),(3,10),(4,2),(4,11),(5,1),(6,1),(7,2),(8,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x2x1_4_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 6) | 4 => some (.inl 0) | 5 => some (.inl 9) | 6 => some (.inl 10) | 7 => some (.inl 3) | 8 => some (.inl 5) | 9 => some (.inl 7) | 10 => some (.inl 8) | _ => some (.inl 4)) (by decide) (by decide)
#print axioms row25740
theorem row25743 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,9),(4,2),(4,10),(4,11),(5,1),(6,1),(7,2),(8,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x2x2_3_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 7) | 4 => some (.inl 0) | 5 => some (.inl 9) | 6 => some (.inl 10) | 7 => some (.inl 3) | 8 => some (.inl 6) | 9 => some (.inl 8) | 10 => some (.inl 4) | _ => some (.inl 5)) (by decide) (by decide)
#print axioms row25743
theorem row25751 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,8),(3,9),(4,2),(4,11),(5,1),(6,1),(7,2),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x3x2_3_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => some (.inl 1) | 2 => none | 3 => some (.inl 0) | 4 => some (.inl 8) | 5 => some (.inl 3) | 6 => some (.inl 4) | 7 => some (.inl 10) | 8 => some (.inl 5) | 9 => some (.inl 6) | 10 => some (.inl 7) | _ => some (.inl 9)) (by decide) (by decide)
#print axioms row25751
theorem row25792 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(2,7),(3,1),(3,8),(3,9),(4,2),(4,11),(5,1),(6,1),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x3x2_3 R T) (f0 R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => some (.inl 1) | 2 => none | 3 => some (.inl 0) | 4 => some (.inl 8) | 5 => some (.inl 3) | 6 => some (.inl 4) | 7 => some (.inr 0) | 8 => some (.inl 5) | 9 => some (.inl 6) | 10 => some (.inl 7) | _ => some (.inl 9)) (by decide) (by decide)
#print axioms row25792
theorem row25809 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,9),(4,2),(4,10),(4,11),(5,1),(6,1),(7,3),(8,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x1x2_5_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 6) | 4 => some (.inl 0) | 5 => some (.inl 9) | 6 => some (.inl 10) | 7 => some (.inl 7) | 8 => some (.inl 8) | 9 => some (.inl 5) | 10 => some (.inl 3) | _ => some (.inl 4)) (by decide) (by decide)
#print axioms row25809
theorem row25818 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,8),(3,9),(4,2),(4,10),(4,11),(5,1),(6,1),(7,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x1x2_4_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 6) | 4 => some (.inl 0) | 5 => some (.inl 9) | 6 => some (.inl 10) | 7 => some (.inl 5) | 8 => some (.inl 7) | 9 => some (.inl 8) | 10 => some (.inl 3) | _ => some (.inl 4)) (by decide) (by decide)
#print axioms row25818
theorem row25822 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,8),(4,2),(4,9),(4,10),(4,11),(5,1),(6,1),(7,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x1x3_3_0_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 7) | 4 => some (.inl 0) | 5 => some (.inl 9) | 6 => some (.inl 10) | 7 => some (.inl 6) | 8 => some (.inl 8) | 9 => some (.inl 3) | 10 => some (.inl 4) | _ => some (.inl 5)) (by decide) (by decide)
#print axioms row25822
theorem row26050 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,9),(4,2),(4,10),(4,11),(5,1),(6,2),(7,3),(8,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x2x2_5_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 7) | 4 => some (.inl 0) | 5 => some (.inl 10) | 6 => some (.inl 3) | 7 => some (.inl 8) | 8 => some (.inl 9) | 9 => some (.inl 6) | 10 => some (.inl 4) | _ => some (.inl 5)) (by decide) (by decide)
#print axioms row26050
theorem row26056 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,8),(3,9),(4,2),(4,10),(4,11),(5,1),(6,2),(7,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x2x2_4_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 7) | 4 => some (.inl 0) | 5 => some (.inl 10) | 6 => some (.inl 3) | 7 => some (.inl 6) | 8 => some (.inl 8) | 9 => some (.inl 9) | 10 => some (.inl 4) | _ => some (.inl 5)) (by decide) (by decide)
#print axioms row26056
theorem row26057 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,8),(4,2),(4,9),(4,10),(4,11),(5,1),(6,2),(7,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x2x3_3_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 8) | 4 => some (.inl 0) | 5 => some (.inl 10) | 6 => some (.inl 3) | 7 => some (.inl 7) | 8 => some (.inl 9) | 9 => some (.inl 4) | 10 => some (.inl 5) | _ => some (.inl 6)) (by decide) (by decide)
#print axioms row26057
theorem row26135 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(2,6),(3,1),(3,7),(3,8),(3,9),(4,2),(4,11),(5,1),(10,4)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x2x3_3 R T) (f0 R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => some (.inl 1) | 2 => none | 3 => some (.inl 0) | 4 => some (.inl 8) | 5 => some (.inl 3) | 6 => some (.inr 0) | 7 => some (.inl 4) | 8 => some (.inl 5) | 9 => some (.inl 6) | 10 => some (.inl 7) | _ => some (.inl 9)) (by decide) (by decide)
#print axioms row26135
theorem row26170 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,8),(4,2),(4,9),(4,10),(4,11),(5,1),(6,3),(7,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x1x3_5_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 7) | 4 => some (.inl 0) | 5 => some (.inl 10) | 6 => some (.inl 8) | 7 => some (.inl 9) | 8 => some (.inl 6) | 9 => some (.inl 3) | 10 => some (.inl 4) | _ => some (.inl 5)) (by decide) (by decide)
#print axioms row26170
theorem row26184 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,7),(3,8),(4,2),(4,9),(4,10),(4,11),(5,1),(6,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x1x3_4_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 7) | 4 => some (.inl 0) | 5 => some (.inl 10) | 6 => some (.inl 6) | 7 => some (.inl 8) | 8 => some (.inl 9) | 9 => some (.inl 3) | 10 => some (.inl 4) | _ => some (.inl 5)) (by decide) (by decide)
#print axioms row26184
theorem row26189 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(3,1),(3,7),(4,2),(4,8),(4,9),(4,10),(4,11),(5,1),(6,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x1x4_3_0 R T) (f R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 8) | 4 => some (.inl 0) | 5 => some (.inl 10) | 6 => some (.inl 7) | 7 => some (.inl 9) | 8 => some (.inl 3) | 9 => some (.inl 4) | 10 => some (.inl 5) | _ => some (.inl 6)) (by decide) (by decide)
#print axioms row26189
theorem row26417 (S : Finset V) (sz : S.card=22) (lo : ∀ v∈S,2≤(inc R S v).card ∧ 2≤(out R S v).card) : CopyN R S 12 [(0,1),(0,2),(1,5),(3,1),(3,7),(4,2),(4,8),(4,9),(4,10),(4,11),(6,3)] := by
  obtain ⟨v,hv,high⟩ := Sumner70.high R S T 11 sz (by decide)
  obtain ⟨lowI,lowO⟩ := lo v hv
  exact root R T S v hv (f2x1x4_3 R T) (f0 R) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 2) | 1 => none | 2 => some (.inl 1) | 3 => some (.inl 8) | 4 => some (.inl 0) | 5 => some (.inr 0) | 6 => some (.inl 7) | 7 => some (.inl 9) | 8 => some (.inl 3) | 9 => some (.inl 4) | 10 => some (.inl 5) | _ => some (.inl 6)) (by decide) (by decide)
#print axioms row26417
end Rows72
