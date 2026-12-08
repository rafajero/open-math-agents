import Pack
open Finset Sumner68 Pack71
namespace Four76
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (T : Tour R)
theorem shape8 : BoundN R 4 [(0, 1), (0, 2), (0, 3)] 6 := by
  intro S cap
  obtain ⟨A,sub,sz⟩ := Finset.le_card_iff_exists_subset_card.mp cap
  obtain ⟨v,hv,degree⟩ := Sumner70.highOut R A T 3 sz (by decide)
  have copy : CopyN R A 4 [(0, 1), (0, 2), (0, 3)] := root R T A v hv (fun S h => emptyEdges R S 0 h)
    (fun S h => emptyEdges R S 3 h) (by omega) (by omega) (fun i => match i.val with | 0 => none | 1 => some (.inr 0) | 2 => some (.inr 1) | _ => some (.inr 2)) (by decide) (by decide)
  obtain ⟨f,fi,fs,fe⟩ := copy
  exact ⟨f,fi,fun i => sub (fs i),fe⟩
#print axioms shape8
theorem shape12 : BoundN R 4 [(0, 1), (0, 2), (1, 3)] 4 := by
  intro S cap
  obtain ⟨f,fi,fs,_⟩ := emptyEdges R S 4 cap
  let D (x y : Fin 4) := R (f x) (f y)
  have flip {x y : Fin 4} (ne : x≠y) (no : ¬D x y) : D y x := (T.2 _ _ (fun e => ne (fi e.symm))).mpr no
  have done (c : Fin 4 → Fin 4) (ci : ∀ i j,c i=c j → i=j) (ar : ∀ i j,(i,j)∈([(0, 1), (0, 2), (1, 3)] : List (Fin 4 × Fin 4)) → D (c i) (c j)) : CopyN R S 4 [(0, 1), (0, 2), (1, 3)] :=
    ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun _ => fs _,ar⟩
  by_cases e01 : D 0 1
  ·
    by_cases e02 : D 0 2
    ·
      by_cases e13 : D 1 3
      ·
        apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e01
        · exact e02
        · exact e13
      · have e31 : D 3 1 := flip (by decide) e13
        by_cases e23 : D 2 3
        ·
          apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e02
          · exact e01
          · exact e23
        · have e32 : D 3 2 := flip (by decide) e23
          by_cases e03 : D 0 3
          ·
            apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e03
            · exact e01
            · exact e32
          · have e30 : D 3 0 := flip (by decide) e03
            apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e30
            · exact e31
            · exact e02
    · have e20 : D 2 0 := flip (by decide) e02
      by_cases e23 : D 2 3
      ·
        apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e20
        · exact e23
        · exact e01
      · have e32 : D 3 2 := flip (by decide) e23
        by_cases e03 : D 0 3
        ·
          apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e03
          · exact e01
          · exact e32
        · have e30 : D 3 0 := flip (by decide) e03
          apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 2 | _ => 1) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e30
          · exact e32
          · exact e01
  · have e10 : D 1 0 := flip (by decide) e01
    by_cases e12 : D 1 2
    ·
      by_cases e03 : D 0 3
      ·
        apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e10
        · exact e12
        · exact e03
      · have e30 : D 3 0 := flip (by decide) e03
        by_cases e23 : D 2 3
        ·
          apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e12
          · exact e10
          · exact e23
        · have e32 : D 3 2 := flip (by decide) e23
          by_cases e13 : D 1 3
          ·
            apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e13
            · exact e10
            · exact e32
          · have e31 : D 3 1 := flip (by decide) e13
            apply done (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e31
            · exact e30
            · exact e12
    · have e21 : D 2 1 := flip (by decide) e12
      by_cases e23 : D 2 3
      ·
        apply done (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 3 | _ => 0) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e21
        · exact e23
        · exact e10
      · have e32 : D 3 2 := flip (by decide) e23
        by_cases e13 : D 1 3
        ·
          apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e13
          · exact e10
          · exact e32
        · have e31 : D 3 1 := flip (by decide) e13
          apply done (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 2 | _ => 0) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e31
          · exact e32
          · exact e10
#print axioms shape12
theorem shape19 : BoundN R 4 [(0, 1), (1, 2), (2, 3)] 4 := by
  intro S cap
  obtain ⟨f,fi,fs,_⟩ := emptyEdges R S 4 cap
  let D (x y : Fin 4) := R (f x) (f y)
  have flip {x y : Fin 4} (ne : x≠y) (no : ¬D x y) : D y x := (T.2 _ _ (fun e => ne (fi e.symm))).mpr no
  have done (c : Fin 4 → Fin 4) (ci : ∀ i j,c i=c j → i=j) (ar : ∀ i j,(i,j)∈([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)) → D (c i) (c j)) : CopyN R S 4 [(0, 1), (1, 2), (2, 3)] :=
    ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun _ => fs _,ar⟩
  by_cases e01 : D 0 1
  ·
    by_cases e12 : D 1 2
    ·
      by_cases e23 : D 2 3
      ·
        apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e01
        · exact e12
        · exact e23
      · have e32 : D 3 2 := flip (by decide) e23
        by_cases e13 : D 1 3
        ·
          apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e01
          · exact e13
          · exact e32
        · have e31 : D 3 1 := flip (by decide) e13
          by_cases e03 : D 0 3
          ·
            apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e03
            · exact e31
            · exact e12
          · have e30 : D 3 0 := flip (by decide) e03
            apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e30
            · exact e01
            · exact e12
    · have e21 : D 2 1 := flip (by decide) e12
      by_cases e13 : D 1 3
      ·
        by_cases e32 : D 3 2
        ·
          apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e01
          · exact e13
          · exact e32
        · have e23 : D 2 3 := flip (by decide) e32
          by_cases e02 : D 0 2
          ·
            apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e02
            · exact e21
            · exact e13
          · have e20 : D 2 0 := flip (by decide) e02
            apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e20
            · exact e01
            · exact e13
      · have e31 : D 3 1 := flip (by decide) e13
        by_cases e02 : D 0 2
        ·
          by_cases e23 : D 2 3
          ·
            apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e02
            · exact e23
            · exact e31
          · have e32 : D 3 2 := flip (by decide) e23
            by_cases e03 : D 0 3
            ·
              apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e03
              · exact e32
              · exact e21
            · have e30 : D 3 0 := flip (by decide) e03
              apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 2 | _ => 1) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e30
              · exact e02
              · exact e21
        · have e20 : D 2 0 := flip (by decide) e02
          by_cases e03 : D 0 3
          ·
            apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e20
            · exact e03
            · exact e31
          · have e30 : D 3 0 := flip (by decide) e03
            by_cases e23 : D 2 3
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e23
              · exact e30
              · exact e01
            · have e32 : D 3 2 := flip (by decide) e23
              apply done (fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 0 | _ => 1) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e32
              · exact e20
              · exact e01
  · have e10 : D 1 0 := flip (by decide) e01
    by_cases e02 : D 0 2
    ·
      by_cases e23 : D 2 3
      ·
        apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e10
        · exact e02
        · exact e23
      · have e32 : D 3 2 := flip (by decide) e23
        by_cases e03 : D 0 3
        ·
          apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e10
          · exact e03
          · exact e32
        · have e30 : D 3 0 := flip (by decide) e03
          by_cases e13 : D 1 3
          ·
            apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e13
            · exact e30
            · exact e02
          · have e31 : D 3 1 := flip (by decide) e13
            apply done (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e31
            · exact e10
            · exact e02
    · have e20 : D 2 0 := flip (by decide) e02
      by_cases e03 : D 0 3
      ·
        by_cases e32 : D 3 2
        ·
          apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e10
          · exact e03
          · exact e32
        · have e23 : D 2 3 := flip (by decide) e32
          by_cases e12 : D 1 2
          ·
            apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e12
            · exact e20
            · exact e03
          · have e21 : D 2 1 := flip (by decide) e12
            apply done (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 0 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e21
            · exact e10
            · exact e03
      · have e30 : D 3 0 := flip (by decide) e03
        by_cases e12 : D 1 2
        ·
          by_cases e23 : D 2 3
          ·
            apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e12
            · exact e23
            · exact e30
          · have e32 : D 3 2 := flip (by decide) e23
            by_cases e13 : D 1 3
            ·
              apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e13
              · exact e32
              · exact e20
            · have e31 : D 3 1 := flip (by decide) e13
              apply done (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 2 | _ => 0) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e31
              · exact e12
              · exact e20
        · have e21 : D 2 1 := flip (by decide) e12
          by_cases e13 : D 1 3
          ·
            apply done (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 3 | _ => 0) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e21
            · exact e13
            · exact e30
          · have e31 : D 3 1 := flip (by decide) e13
            by_cases e23 : D 2 3
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 1 | _ => 0) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e23
              · exact e31
              · exact e10
            · have e32 : D 3 2 := flip (by decide) e23
              apply done (fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e32
              · exact e21
              · exact e10
#print axioms shape19
theorem shape24 : BoundN R 4 [(0, 1), (1, 2), (3, 2)] 4 := by
  intro S cap
  obtain ⟨f,fi,fs,_⟩ := emptyEdges R S 4 cap
  let D (x y : Fin 4) := R (f x) (f y)
  have flip {x y : Fin 4} (ne : x≠y) (no : ¬D x y) : D y x := (T.2 _ _ (fun e => ne (fi e.symm))).mpr no
  have done (c : Fin 4 → Fin 4) (ci : ∀ i j,c i=c j → i=j) (ar : ∀ i j,(i,j)∈([(0, 1), (1, 2), (3, 2)] : List (Fin 4 × Fin 4)) → D (c i) (c j)) : CopyN R S 4 [(0, 1), (1, 2), (3, 2)] :=
    ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun _ => fs _,ar⟩
  by_cases e01 : D 0 1
  ·
    by_cases e12 : D 1 2
    ·
      by_cases e32 : D 3 2
      ·
        apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e01
        · exact e12
        · exact e32
      · have e23 : D 2 3 := flip (by decide) e32
        by_cases e13 : D 1 3
        ·
          apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e01
          · exact e13
          · exact e23
        · have e31 : D 3 1 := flip (by decide) e13
          apply done (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 1 | _ => 0) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e23
          · exact e31
          · exact e01
    · have e21 : D 2 1 := flip (by decide) e12
      by_cases e30 : D 3 0
      ·
        apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e30
        · exact e01
        · exact e21
      · have e03 : D 0 3 := flip (by decide) e30
        by_cases e31 : D 3 1
        ·
          apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e03
          · exact e31
          · exact e21
        · have e13 : D 1 3 := flip (by decide) e31
          apply done (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 3 | _ => 0) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e21
          · exact e13
          · exact e03
  · have e10 : D 1 0 := flip (by decide) e01
    by_cases e02 : D 0 2
    ·
      by_cases e32 : D 3 2
      ·
        apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e10
        · exact e02
        · exact e32
      · have e23 : D 2 3 := flip (by decide) e32
        by_cases e13 : D 1 3
        ·
          apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e02
          · exact e23
          · exact e13
        · have e31 : D 3 1 := flip (by decide) e13
          by_cases e21 : D 2 1
          ·
            apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e02
            · exact e21
            · exact e31
          · have e12 : D 1 2 := flip (by decide) e21
            apply done (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 2 | _ => 0) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e31
            · exact e12
            · exact e02
    · have e20 : D 2 0 := flip (by decide) e02
      by_cases e31 : D 3 1
      ·
        apply done (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e31
        · exact e10
        · exact e20
      · have e13 : D 1 3 := flip (by decide) e31
        by_cases e30 : D 3 0
        ·
          apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e13
          · exact e30
          · exact e20
        · have e03 : D 0 3 := flip (by decide) e30
          apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e20
          · exact e03
          · exact e13
#print axioms shape24
theorem shape26 : BoundN R 4 [(0, 1), (2, 1), (3, 1)] 6 := by
  intro S cap
  obtain ⟨A,sub,sz⟩ := Finset.le_card_iff_exists_subset_card.mp cap
  obtain ⟨v,hv,degree⟩ := Sumner70.high R A T 3 sz (by decide)
  have copy : CopyN R A 4 [(0, 1), (2, 1), (3, 1)] := root R T A v hv (fun S h => emptyEdges R S 3 h)
    (fun S h => emptyEdges R S 0 h) (by omega) (by omega) (fun i => match i.val with | 0 => some (.inl 0) | 1 => none | 2 => some (.inl 1) | _ => some (.inl 2)) (by decide) (by decide)
  obtain ⟨f,fi,fs,fe⟩ := copy
  exact ⟨f,fi,fun i => sub (fs i),fe⟩
#print axioms shape26
end Four76
