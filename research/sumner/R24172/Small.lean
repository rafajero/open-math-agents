import Pack
open Finset Sumner68 Pack71
namespace Small72
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (T : Tour R)
theorem path : BoundN R 3 [(0, 1), (1, 2)] 3 := by
  intro S cap
  obtain ⟨f,fi,fs,_⟩ := emptyEdges R S 3 cap
  let D (x y : Fin 3) := R (f x) (f y)
  have flip {x y : Fin 3} (ne : x≠y) (no : ¬D x y) : D y x := (T.2 _ _ (fun e => ne (fi e.symm))).mpr no
  have done (c : Fin 3 → Fin 3) (ci : ∀ i j,c i=c j → i=j) (ar : ∀ i j,(i,j)∈([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) → D (c i) (c j)) : CopyN R S 3 [(0, 1), (1, 2)] :=
    ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun _ => fs _,ar⟩
  by_cases e01 : D 0 1
  ·
    by_cases e12 : D 1 2
    ·
      apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 2) (by decide)
      intro i j mem
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
      · exact e01
      · exact e12
    · have e21 : D 2 1 := flip (by decide) e12
      by_cases e02 : D 0 2
      ·
        apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 1) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e02
        · exact e21
      · have e20 : D 2 0 := flip (by decide) e02
        apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | _ => 1) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e20
        · exact e01
  · have e10 : D 1 0 := flip (by decide) e01
    by_cases e02 : D 0 2
    ·
      apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | _ => 2) (by decide)
      intro i j mem
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
      · exact e10
      · exact e02
    · have e20 : D 2 0 := flip (by decide) e02
      by_cases e12 : D 1 2
      ·
        apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 0) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e12
        · exact e20
      · have e21 : D 2 1 := flip (by decide) e12
        apply done (fun i => match i.val with | 0 => 2 | 1 => 1 | _ => 0) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e21
        · exact e10
#print axioms path
theorem mixed : BoundN R 4 [(0, 1), (1, 2), (1, 3)] 5 := by
  intro S cap
  obtain ⟨f,fi,fs,_⟩ := emptyEdges R S 5 cap
  let D (x y : Fin 5) := R (f x) (f y)
  have flip {x y : Fin 5} (ne : x≠y) (no : ¬D x y) : D y x := (T.2 _ _ (fun e => ne (fi e.symm))).mpr no
  have done (c : Fin 4 → Fin 5) (ci : ∀ i j,c i=c j → i=j) (ar : ∀ i j,(i,j)∈([(0, 1), (1, 2), (1, 3)] : List (Fin 4 × Fin 4)) → D (c i) (c j)) : CopyN R S 4 [(0, 1), (1, 2), (1, 3)] :=
    ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun _ => fs _,ar⟩
  by_cases e01 : D 0 1
  ·
    by_cases e12 : D 1 2
    ·
      by_cases e13 : D 1 3
      ·
        apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e01
        · exact e12
        · exact e13
      · have e31 : D 3 1 := flip (by decide) e13
        by_cases e14 : D 1 4
        ·
          apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e01
          · exact e12
          · exact e14
        · have e41 : D 4 1 := flip (by decide) e14
          by_cases e03 : D 0 3
          ·
            by_cases e32 : D 3 2
            ·
              apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e03
              · exact e31
              · exact e32
            · have e23 : D 2 3 := flip (by decide) e32
              by_cases e34 : D 3 4
              ·
                apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 4) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e03
                · exact e31
                · exact e34
              · have e43 : D 4 3 := flip (by decide) e34
                by_cases e04 : D 0 4
                ·
                  apply done (fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 1 | _ => 3) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e04
                  · exact e41
                  · exact e43
                · have e40 : D 4 0 := flip (by decide) e04
                  apply done (fun i => match i.val with | 0 => 4 | 1 => 0 | 2 => 1 | _ => 3) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e40
                  · exact e01
                  · exact e03
          · have e30 : D 3 0 := flip (by decide) e03
            by_cases e23 : D 2 3
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e23
              · exact e30
              · exact e31
            · have e32 : D 3 2 := flip (by decide) e23
              by_cases e02 : D 0 2
              ·
                apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e30
                · exact e01
                · exact e02
              · have e20 : D 2 0 := flip (by decide) e02
                by_cases e24 : D 2 4
                ·
                  apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 4) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e12
                  · exact e20
                  · exact e24
                · have e42 : D 4 2 := flip (by decide) e24
                  by_cases e04 : D 0 4
                  ·
                    apply done (fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 1 | _ => 2) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e04
                    · exact e41
                    · exact e42
                  · have e40 : D 4 0 := flip (by decide) e04
                    by_cases e34 : D 3 4
                    ·
                      apply done (fun i => match i.val with | 0 => 3 | 1 => 4 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e34
                      · exact e40
                      · exact e41
                    · have e43 : D 4 3 := flip (by decide) e34
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 3 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e43
                      · exact e30
                      · exact e31
    · have e21 : D 2 1 := flip (by decide) e12
      by_cases e13 : D 1 3
      ·
        by_cases e14 : D 1 4
        ·
          apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 4) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e01
          · exact e13
          · exact e14
        · have e41 : D 4 1 := flip (by decide) e14
          by_cases e02 : D 0 2
          ·
            by_cases e23 : D 2 3
            ·
              apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e02
              · exact e21
              · exact e23
            · have e32 : D 3 2 := flip (by decide) e23
              by_cases e24 : D 2 4
              ·
                apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 4) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e02
                · exact e21
                · exact e24
              · have e42 : D 4 2 := flip (by decide) e24
                by_cases e04 : D 0 4
                ·
                  apply done (fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 1 | _ => 2) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e04
                  · exact e41
                  · exact e42
                · have e40 : D 4 0 := flip (by decide) e04
                  apply done (fun i => match i.val with | 0 => 4 | 1 => 0 | 2 => 1 | _ => 2) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e40
                  · exact e01
                  · exact e02
          · have e20 : D 2 0 := flip (by decide) e02
            by_cases e03 : D 0 3
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e20
              · exact e01
              · exact e03
            · have e30 : D 3 0 := flip (by decide) e03
              by_cases e32 : D 3 2
              ·
                apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e13
                · exact e30
                · exact e32
              · have e23 : D 2 3 := flip (by decide) e32
                by_cases e34 : D 3 4
                ·
                  apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 4) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e13
                  · exact e30
                  · exact e34
                · have e43 : D 4 3 := flip (by decide) e34
                  by_cases e04 : D 0 4
                  ·
                    apply done (fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 1 | _ => 3) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e04
                    · exact e41
                    · exact e43
                  · have e40 : D 4 0 := flip (by decide) e04
                    by_cases e24 : D 2 4
                    ·
                      apply done (fun i => match i.val with | 0 => 2 | 1 => 4 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e24
                      · exact e40
                      · exact e41
                    · have e42 : D 4 2 := flip (by decide) e24
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 2 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e42
                      · exact e20
                      · exact e21
      · have e31 : D 3 1 := flip (by decide) e13
        by_cases e02 : D 0 2
        ·
          by_cases e23 : D 2 3
          ·
            apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e02
            · exact e21
            · exact e23
          · have e32 : D 3 2 := flip (by decide) e23
            by_cases e24 : D 2 4
            ·
              apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 4) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e02
              · exact e21
              · exact e24
            · have e42 : D 4 2 := flip (by decide) e24
              by_cases e03 : D 0 3
              ·
                apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e03
                · exact e31
                · exact e32
              · have e30 : D 3 0 := flip (by decide) e03
                apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e30
                · exact e01
                · exact e02
        · have e20 : D 2 0 := flip (by decide) e02
          by_cases e03 : D 0 3
          ·
            apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e20
            · exact e01
            · exact e03
          · have e30 : D 3 0 := flip (by decide) e03
            by_cases e04 : D 0 4
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 4) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e20
              · exact e01
              · exact e04
            · have e40 : D 4 0 := flip (by decide) e04
              by_cases e23 : D 2 3
              ·
                apply done (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e23
                · exact e30
                · exact e31
              · have e32 : D 3 2 := flip (by decide) e23
                apply done (fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 0 | _ => 1) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e32
                · exact e20
                · exact e21
  · have e10 : D 1 0 := flip (by decide) e01
    by_cases e02 : D 0 2
    ·
      by_cases e03 : D 0 3
      ·
        apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e10
        · exact e02
        · exact e03
      · have e30 : D 3 0 := flip (by decide) e03
        by_cases e04 : D 0 4
        ·
          apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 4) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e10
          · exact e02
          · exact e04
        · have e40 : D 4 0 := flip (by decide) e04
          by_cases e21 : D 2 1
          ·
            by_cases e23 : D 2 3
            ·
              apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e02
              · exact e21
              · exact e23
            · have e32 : D 3 2 := flip (by decide) e23
              by_cases e24 : D 2 4
              ·
                apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 4) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e02
                · exact e21
                · exact e24
              · have e42 : D 4 2 := flip (by decide) e24
                by_cases e13 : D 1 3
                ·
                  apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e13
                  · exact e30
                  · exact e32
                · have e31 : D 3 1 := flip (by decide) e13
                  by_cases e14 : D 1 4
                  ·
                    apply done (fun i => match i.val with | 0 => 1 | 1 => 4 | 2 => 0 | _ => 2) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e14
                    · exact e40
                    · exact e42
                  · have e41 : D 4 1 := flip (by decide) e14
                    by_cases e34 : D 3 4
                    ·
                      apply done (fun i => match i.val with | 0 => 3 | 1 => 4 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e34
                      · exact e40
                      · exact e41
                    · have e43 : D 4 3 := flip (by decide) e34
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 3 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e43
                      · exact e30
                      · exact e31
          · have e12 : D 1 2 := flip (by decide) e21
            by_cases e31 : D 3 1
            ·
              apply done (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e31
              · exact e10
              · exact e12
            · have e13 : D 1 3 := flip (by decide) e31
              by_cases e32 : D 3 2
              ·
                apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e13
                · exact e30
                · exact e32
              · have e23 : D 2 3 := flip (by decide) e32
                by_cases e24 : D 2 4
                ·
                  apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e02
                  · exact e23
                  · exact e24
                · have e42 : D 4 2 := flip (by decide) e24
                  by_cases e34 : D 3 4
                  ·
                    apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 4) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e13
                    · exact e30
                    · exact e34
                  · have e43 : D 4 3 := flip (by decide) e34
                    by_cases e14 : D 1 4
                    ·
                      apply done (fun i => match i.val with | 0 => 1 | 1 => 4 | 2 => 0 | _ => 2) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e14
                      · exact e40
                      · exact e42
                    · have e41 : D 4 1 := flip (by decide) e14
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 0 | _ => 2) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e41
                      · exact e10
                      · exact e12
    · have e20 : D 2 0 := flip (by decide) e02
      by_cases e03 : D 0 3
      ·
        by_cases e04 : D 0 4
        ·
          apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 4) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e10
          · exact e03
          · exact e04
        · have e40 : D 4 0 := flip (by decide) e04
          by_cases e31 : D 3 1
          ·
            by_cases e32 : D 3 2
            ·
              apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e03
              · exact e31
              · exact e32
            · have e23 : D 2 3 := flip (by decide) e32
              by_cases e34 : D 3 4
              ·
                apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 4) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e03
                · exact e31
                · exact e34
              · have e43 : D 4 3 := flip (by decide) e34
                by_cases e12 : D 1 2
                ·
                  apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e12
                  · exact e20
                  · exact e23
                · have e21 : D 2 1 := flip (by decide) e12
                  by_cases e14 : D 1 4
                  ·
                    apply done (fun i => match i.val with | 0 => 1 | 1 => 4 | 2 => 0 | _ => 3) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e14
                    · exact e40
                    · exact e43
                  · have e41 : D 4 1 := flip (by decide) e14
                    by_cases e24 : D 2 4
                    ·
                      apply done (fun i => match i.val with | 0 => 2 | 1 => 4 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e24
                      · exact e40
                      · exact e41
                    · have e42 : D 4 2 := flip (by decide) e24
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 2 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e42
                      · exact e20
                      · exact e21
          · have e13 : D 1 3 := flip (by decide) e31
            by_cases e21 : D 2 1
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 0 | _ => 3) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e21
              · exact e10
              · exact e13
            · have e12 : D 1 2 := flip (by decide) e21
              by_cases e23 : D 2 3
              ·
                apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e12
                · exact e20
                · exact e23
              · have e32 : D 3 2 := flip (by decide) e23
                by_cases e34 : D 3 4
                ·
                  apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 4) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e03
                  · exact e32
                  · exact e34
                · have e43 : D 4 3 := flip (by decide) e34
                  by_cases e24 : D 2 4
                  ·
                    apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 4) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e12
                    · exact e20
                    · exact e24
                  · have e42 : D 4 2 := flip (by decide) e24
                    by_cases e14 : D 1 4
                    ·
                      apply done (fun i => match i.val with | 0 => 1 | 1 => 4 | 2 => 0 | _ => 2) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e14
                      · exact e40
                      · exact e42
                    · have e41 : D 4 1 := flip (by decide) e14
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 0 | _ => 2) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e41
                      · exact e10
                      · exact e12
      · have e30 : D 3 0 := flip (by decide) e03
        by_cases e12 : D 1 2
        ·
          by_cases e23 : D 2 3
          ·
            apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e12
            · exact e20
            · exact e23
          · have e32 : D 3 2 := flip (by decide) e23
            by_cases e24 : D 2 4
            ·
              apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 4) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e12
              · exact e20
              · exact e24
            · have e42 : D 4 2 := flip (by decide) e24
              by_cases e13 : D 1 3
              ·
                apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e13
                · exact e30
                · exact e32
              · have e31 : D 3 1 := flip (by decide) e13
                apply done (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e31
                · exact e10
                · exact e12
        · have e21 : D 2 1 := flip (by decide) e12
          by_cases e13 : D 1 3
          ·
            apply done (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 0 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e21
            · exact e10
            · exact e13
          · have e31 : D 3 1 := flip (by decide) e13
            by_cases e14 : D 1 4
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 0 | _ => 4) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e21
              · exact e10
              · exact e14
            · have e41 : D 4 1 := flip (by decide) e14
              by_cases e23 : D 2 3
              ·
                apply done (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e23
                · exact e30
                · exact e31
              · have e32 : D 3 2 := flip (by decide) e23
                apply done (fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 0 | _ => 1) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e32
                · exact e20
                · exact e21
#print axioms mixed
theorem mixedRev : BoundN R 4 [(1, 0), (2, 1), (3, 1)] 5 := by
  intro S cap
  obtain ⟨f,fi,fs,_⟩ := emptyEdges R S 5 cap
  let D (x y : Fin 5) := R (f x) (f y)
  have flip {x y : Fin 5} (ne : x≠y) (no : ¬D x y) : D y x := (T.2 _ _ (fun e => ne (fi e.symm))).mpr no
  have done (c : Fin 4 → Fin 5) (ci : ∀ i j,c i=c j → i=j) (ar : ∀ i j,(i,j)∈([(1, 0), (2, 1), (3, 1)] : List (Fin 4 × Fin 4)) → D (c i) (c j)) : CopyN R S 4 [(1, 0), (2, 1), (3, 1)] :=
    ⟨fun i => f (c i),fi.comp (fun {_ _} => ci _ _),fun _ => fs _,ar⟩
  by_cases e10 : D 1 0
  ·
    by_cases e21 : D 2 1
    ·
      by_cases e31 : D 3 1
      ·
        apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e10
        · exact e21
        · exact e31
      · have e13 : D 1 3 := flip (by decide) e31
        by_cases e41 : D 4 1
        ·
          apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e10
          · exact e21
          · exact e41
        · have e14 : D 1 4 := flip (by decide) e41
          by_cases e30 : D 3 0
          ·
            by_cases e23 : D 2 3
            ·
              apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e30
              · exact e13
              · exact e23
            · have e32 : D 3 2 := flip (by decide) e23
              by_cases e43 : D 4 3
              ·
                apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 4) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e30
                · exact e13
                · exact e43
              · have e34 : D 3 4 := flip (by decide) e43
                by_cases e40 : D 4 0
                ·
                  apply done (fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 1 | _ => 3) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e40
                  · exact e14
                  · exact e34
                · have e04 : D 0 4 := flip (by decide) e40
                  apply done (fun i => match i.val with | 0 => 4 | 1 => 0 | 2 => 1 | _ => 3) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e04
                  · exact e10
                  · exact e30
          · have e03 : D 0 3 := flip (by decide) e30
            by_cases e32 : D 3 2
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e32
              · exact e03
              · exact e13
            · have e23 : D 2 3 := flip (by decide) e32
              by_cases e20 : D 2 0
              ·
                apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e03
                · exact e10
                · exact e20
              · have e02 : D 0 2 := flip (by decide) e20
                by_cases e42 : D 4 2
                ·
                  apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 4) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e21
                  · exact e02
                  · exact e42
                · have e24 : D 2 4 := flip (by decide) e42
                  by_cases e40 : D 4 0
                  ·
                    apply done (fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 1 | _ => 2) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e40
                    · exact e14
                    · exact e24
                  · have e04 : D 0 4 := flip (by decide) e40
                    by_cases e43 : D 4 3
                    ·
                      apply done (fun i => match i.val with | 0 => 3 | 1 => 4 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e43
                      · exact e04
                      · exact e14
                    · have e34 : D 3 4 := flip (by decide) e43
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 3 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e34
                      · exact e03
                      · exact e13
    · have e12 : D 1 2 := flip (by decide) e21
      by_cases e31 : D 3 1
      ·
        by_cases e41 : D 4 1
        ·
          apply done (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 4) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e10
          · exact e31
          · exact e41
        · have e14 : D 1 4 := flip (by decide) e41
          by_cases e20 : D 2 0
          ·
            by_cases e32 : D 3 2
            ·
              apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e20
              · exact e12
              · exact e32
            · have e23 : D 2 3 := flip (by decide) e32
              by_cases e42 : D 4 2
              ·
                apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 4) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e20
                · exact e12
                · exact e42
              · have e24 : D 2 4 := flip (by decide) e42
                by_cases e40 : D 4 0
                ·
                  apply done (fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 1 | _ => 2) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e40
                  · exact e14
                  · exact e24
                · have e04 : D 0 4 := flip (by decide) e40
                  apply done (fun i => match i.val with | 0 => 4 | 1 => 0 | 2 => 1 | _ => 2) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e04
                  · exact e10
                  · exact e20
          · have e02 : D 0 2 := flip (by decide) e20
            by_cases e30 : D 3 0
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e02
              · exact e10
              · exact e30
            · have e03 : D 0 3 := flip (by decide) e30
              by_cases e23 : D 2 3
              ·
                apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e31
                · exact e03
                · exact e23
              · have e32 : D 3 2 := flip (by decide) e23
                by_cases e43 : D 4 3
                ·
                  apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 4) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e31
                  · exact e03
                  · exact e43
                · have e34 : D 3 4 := flip (by decide) e43
                  by_cases e40 : D 4 0
                  ·
                    apply done (fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 1 | _ => 3) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e40
                    · exact e14
                    · exact e34
                  · have e04 : D 0 4 := flip (by decide) e40
                    by_cases e42 : D 4 2
                    ·
                      apply done (fun i => match i.val with | 0 => 2 | 1 => 4 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e42
                      · exact e04
                      · exact e14
                    · have e24 : D 2 4 := flip (by decide) e42
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 2 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e24
                      · exact e02
                      · exact e12
      · have e13 : D 1 3 := flip (by decide) e31
        by_cases e20 : D 2 0
        ·
          by_cases e32 : D 3 2
          ·
            apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e20
            · exact e12
            · exact e32
          · have e23 : D 2 3 := flip (by decide) e32
            by_cases e42 : D 4 2
            ·
              apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 4) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e20
              · exact e12
              · exact e42
            · have e24 : D 2 4 := flip (by decide) e42
              by_cases e30 : D 3 0
              ·
                apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e30
                · exact e13
                · exact e23
              · have e03 : D 0 3 := flip (by decide) e30
                apply done (fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e03
                · exact e10
                · exact e20
        · have e02 : D 0 2 := flip (by decide) e20
          by_cases e30 : D 3 0
          ·
            apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e02
            · exact e10
            · exact e30
          · have e03 : D 0 3 := flip (by decide) e30
            by_cases e40 : D 4 0
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 4) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e02
              · exact e10
              · exact e40
            · have e04 : D 0 4 := flip (by decide) e40
              by_cases e32 : D 3 2
              ·
                apply done (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e32
                · exact e03
                · exact e13
              · have e23 : D 2 3 := flip (by decide) e32
                apply done (fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 0 | _ => 1) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e23
                · exact e02
                · exact e12
  · have e01 : D 0 1 := flip (by decide) e10
    by_cases e20 : D 2 0
    ·
      by_cases e30 : D 3 0
      ·
        apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3) (by decide)
        intro i j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
        · exact e01
        · exact e20
        · exact e30
      · have e03 : D 0 3 := flip (by decide) e30
        by_cases e40 : D 4 0
        ·
          apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 4) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e01
          · exact e20
          · exact e40
        · have e04 : D 0 4 := flip (by decide) e40
          by_cases e12 : D 1 2
          ·
            by_cases e32 : D 3 2
            ·
              apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e20
              · exact e12
              · exact e32
            · have e23 : D 2 3 := flip (by decide) e32
              by_cases e42 : D 4 2
              ·
                apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 4) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e20
                · exact e12
                · exact e42
              · have e24 : D 2 4 := flip (by decide) e42
                by_cases e31 : D 3 1
                ·
                  apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e31
                  · exact e03
                  · exact e23
                · have e13 : D 1 3 := flip (by decide) e31
                  by_cases e41 : D 4 1
                  ·
                    apply done (fun i => match i.val with | 0 => 1 | 1 => 4 | 2 => 0 | _ => 2) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e41
                    · exact e04
                    · exact e24
                  · have e14 : D 1 4 := flip (by decide) e41
                    by_cases e43 : D 4 3
                    ·
                      apply done (fun i => match i.val with | 0 => 3 | 1 => 4 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e43
                      · exact e04
                      · exact e14
                    · have e34 : D 3 4 := flip (by decide) e43
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 3 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e34
                      · exact e03
                      · exact e13
          · have e21 : D 2 1 := flip (by decide) e12
            by_cases e13 : D 1 3
            ·
              apply done (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e13
              · exact e01
              · exact e21
            · have e31 : D 3 1 := flip (by decide) e13
              by_cases e23 : D 2 3
              ·
                apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e31
                · exact e03
                · exact e23
              · have e32 : D 3 2 := flip (by decide) e23
                by_cases e42 : D 4 2
                ·
                  apply done (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e20
                  · exact e32
                  · exact e42
                · have e24 : D 2 4 := flip (by decide) e42
                  by_cases e43 : D 4 3
                  ·
                    apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 4) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e31
                    · exact e03
                    · exact e43
                  · have e34 : D 3 4 := flip (by decide) e43
                    by_cases e41 : D 4 1
                    ·
                      apply done (fun i => match i.val with | 0 => 1 | 1 => 4 | 2 => 0 | _ => 2) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e41
                      · exact e04
                      · exact e24
                    · have e14 : D 1 4 := flip (by decide) e41
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 0 | _ => 2) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e14
                      · exact e01
                      · exact e21
    · have e02 : D 0 2 := flip (by decide) e20
      by_cases e30 : D 3 0
      ·
        by_cases e40 : D 4 0
        ·
          apply done (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 4) (by decide)
          intro i j mem
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
          rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
          · exact e01
          · exact e30
          · exact e40
        · have e04 : D 0 4 := flip (by decide) e40
          by_cases e13 : D 1 3
          ·
            by_cases e23 : D 2 3
            ·
              apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e30
              · exact e13
              · exact e23
            · have e32 : D 3 2 := flip (by decide) e23
              by_cases e43 : D 4 3
              ·
                apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 4) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e30
                · exact e13
                · exact e43
              · have e34 : D 3 4 := flip (by decide) e43
                by_cases e21 : D 2 1
                ·
                  apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e21
                  · exact e02
                  · exact e32
                · have e12 : D 1 2 := flip (by decide) e21
                  by_cases e41 : D 4 1
                  ·
                    apply done (fun i => match i.val with | 0 => 1 | 1 => 4 | 2 => 0 | _ => 3) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e41
                    · exact e04
                    · exact e34
                  · have e14 : D 1 4 := flip (by decide) e41
                    by_cases e42 : D 4 2
                    ·
                      apply done (fun i => match i.val with | 0 => 2 | 1 => 4 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e42
                      · exact e04
                      · exact e14
                    · have e24 : D 2 4 := flip (by decide) e42
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 2 | 2 => 0 | _ => 1) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e24
                      · exact e02
                      · exact e12
          · have e31 : D 3 1 := flip (by decide) e13
            by_cases e12 : D 1 2
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 0 | _ => 3) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e12
              · exact e01
              · exact e31
            · have e21 : D 2 1 := flip (by decide) e12
              by_cases e32 : D 3 2
              ·
                apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e21
                · exact e02
                · exact e32
              · have e23 : D 2 3 := flip (by decide) e32
                by_cases e43 : D 4 3
                ·
                  apply done (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 4) (by decide)
                  intro i j mem
                  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                  rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                  · exact e30
                  · exact e23
                  · exact e43
                · have e34 : D 3 4 := flip (by decide) e43
                  by_cases e42 : D 4 2
                  ·
                    apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 4) (by decide)
                    intro i j mem
                    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                    rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                    · exact e21
                    · exact e02
                    · exact e42
                  · have e24 : D 2 4 := flip (by decide) e42
                    by_cases e41 : D 4 1
                    ·
                      apply done (fun i => match i.val with | 0 => 1 | 1 => 4 | 2 => 0 | _ => 2) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e41
                      · exact e04
                      · exact e24
                    · have e14 : D 1 4 := flip (by decide) e41
                      apply done (fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 0 | _ => 2) (by decide)
                      intro i j mem
                      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                      rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                      · exact e14
                      · exact e01
                      · exact e21
      · have e03 : D 0 3 := flip (by decide) e30
        by_cases e21 : D 2 1
        ·
          by_cases e32 : D 3 2
          ·
            apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e21
            · exact e02
            · exact e32
          · have e23 : D 2 3 := flip (by decide) e32
            by_cases e42 : D 4 2
            ·
              apply done (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 4) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e21
              · exact e02
              · exact e42
            · have e24 : D 2 4 := flip (by decide) e42
              by_cases e31 : D 3 1
              ·
                apply done (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e31
                · exact e03
                · exact e23
              · have e13 : D 1 3 := flip (by decide) e31
                apply done (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e13
                · exact e01
                · exact e21
        · have e12 : D 1 2 := flip (by decide) e21
          by_cases e31 : D 3 1
          ·
            apply done (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 0 | _ => 3) (by decide)
            intro i j mem
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
            rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
            · exact e12
            · exact e01
            · exact e31
          · have e13 : D 1 3 := flip (by decide) e31
            by_cases e41 : D 4 1
            ·
              apply done (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 0 | _ => 4) (by decide)
              intro i j mem
              simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
              · exact e12
              · exact e01
              · exact e41
            · have e14 : D 1 4 := flip (by decide) e41
              by_cases e32 : D 3 2
              ·
                apply done (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e32
                · exact e03
                · exact e13
              · have e23 : D 2 3 := flip (by decide) e32
                apply done (fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 0 | _ => 1) (by decide)
                intro i j mem
                simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
                rcases mem with mem|mem|mem <;> obtain ⟨rfl,rfl⟩ := mem
                · exact e23
                · exact e02
                · exact e12
#print axioms mixedRev
end Small72
