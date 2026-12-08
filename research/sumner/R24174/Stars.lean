import Pack
open Finset Sumner68 Pack71
namespace Stars74
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (T : Tour R)
theorem starIn : BoundN R 3 [(1, 0), (2, 0)] 4 := by
  intro S cap
  obtain ⟨f,fi,fs,_⟩ := emptyEdges R S 4 cap
  let D (x y : Fin 4) := R (f x) (f y)
  have flip {x y : Fin 4} (ne : x≠y) (no : ¬D x y) : D y x := (T.2 _ _ (fun e => ne (fi e.symm))).mpr no
  have done (c : Fin 3 → Fin 4) (ci : ∀ i j,c i=c j → i=j) (ar : ∀ i j,(i,j)∈([(1, 0), (2, 0)] : List (Fin 3 × Fin 3)) → D (c i) (c j)) : CopyN R S 3 [(1, 0), (2, 0)] :=
    ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun _ => fs _,ar⟩
  by_cases e10 : D 1 0
  ·
    by_cases e20 : D 2 0
    ·
      apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 2) (by decide)
      intro i j mem
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
      · exact e10
      · exact e20
    · have e02 : D 0 2 := flip (by decide) e20
      by_cases e30 : D 3 0
      ·
        apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e10
        · exact e30
      · have e03 : D 0 3 := flip (by decide) e30
        by_cases e12 : D 1 2
        ·
          apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | _ => 1) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e02
          · exact e12
        · have e21 : D 2 1 := flip (by decide) e12
          by_cases e31 : D 3 1
          ·
            apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e21
            · exact e31
          · have e13 : D 1 3 := flip (by decide) e31
            apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | _ => 1) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e03
            · exact e13
  · have e01 : D 0 1 := flip (by decide) e10
    by_cases e21 : D 2 1
    ·
      apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | _ => 2) (by decide)
      intro i j mem
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
      · exact e01
      · exact e21
    · have e12 : D 1 2 := flip (by decide) e21
      by_cases e31 : D 3 1
      ·
        apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e01
        · exact e31
      · have e13 : D 1 3 := flip (by decide) e31
        by_cases e02 : D 0 2
        ·
          apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | _ => 1) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e02
          · exact e12
        · have e20 : D 2 0 := flip (by decide) e02
          by_cases e30 : D 3 0
          ·
            apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e20
            · exact e30
          · have e03 : D 0 3 := flip (by decide) e30
            apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | _ => 1) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e03
            · exact e13
#print axioms starIn
theorem starOut : BoundN R 3 [(0, 1), (0, 2)] 4 := by
  intro S cap
  obtain ⟨f,fi,fs,_⟩ := emptyEdges R S 4 cap
  let D (x y : Fin 4) := R (f x) (f y)
  have flip {x y : Fin 4} (ne : x≠y) (no : ¬D x y) : D y x := (T.2 _ _ (fun e => ne (fi e.symm))).mpr no
  have done (c : Fin 3 → Fin 4) (ci : ∀ i j,c i=c j → i=j) (ar : ∀ i j,(i,j)∈([(0, 1), (0, 2)] : List (Fin 3 × Fin 3)) → D (c i) (c j)) : CopyN R S 3 [(0, 1), (0, 2)] :=
    ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun _ => fs _,ar⟩
  by_cases e01 : D 0 1
  ·
    by_cases e02 : D 0 2
    ·
      apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 2) (by decide)
      intro i j mem
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
      · exact e01
      · exact e02
    · have e20 : D 2 0 := flip (by decide) e02
      by_cases e03 : D 0 3
      ·
        apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e01
        · exact e03
      · have e30 : D 3 0 := flip (by decide) e03
        by_cases e21 : D 2 1
        ·
          apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | _ => 1) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e20
          · exact e21
        · have e12 : D 1 2 := flip (by decide) e21
          by_cases e13 : D 1 3
          ·
            apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e12
            · exact e13
          · have e31 : D 3 1 := flip (by decide) e13
            apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | _ => 1) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e30
            · exact e31
  · have e10 : D 1 0 := flip (by decide) e01
    by_cases e12 : D 1 2
    ·
      apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | _ => 2) (by decide)
      intro i j mem
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
      · exact e10
      · exact e12
    · have e21 : D 2 1 := flip (by decide) e12
      by_cases e13 : D 1 3
      ·
        apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e10
        · exact e13
      · have e31 : D 3 1 := flip (by decide) e13
        by_cases e20 : D 2 0
        ·
          apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | _ => 1) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e20
          · exact e21
        · have e02 : D 0 2 := flip (by decide) e20
          by_cases e03 : D 0 3
          ·
            apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e02
            · exact e03
          · have e30 : D 3 0 := flip (by decide) e03
            apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | _ => 1) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e30
            · exact e31
#print axioms starOut
end Stars74
