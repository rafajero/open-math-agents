import CrossLabels
namespace E628.Faces76
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W Q T B C A X U : Finset V} {h b u x y z : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {f : V → Fin 5} {S : Finset (Fin 5)} {J L I : Finset (Finset V)} {g : V → ℕ}

variable {c r : V → Fin 5} {i j : Fin 5}
noncomputable def avail (C : Finset V) (c : V → Fin 5) (x : V) := by
  classical
  exact univ.filter fun i => ∀ y ∈ C, G.Adj x y → i ≠ c y

omit [DecidableEq V] in
theorem allowed : i ∈ avail G C c x ↔ ∀ y ∈ C, G.Adj x y → i ≠ c y := by
  classical
  simp [avail]

def Fit (C A : Finset V) (c : V → Fin 5) :=
  ∀ y ∈ A, (avail G C c y).Nonempty

def Reach (C A : Finset V) (c : V → Fin 5) (x z : V) (i : Fin 5) :=
  i ∈ avail G C c x ∧ ∀ y ∈ A.erase z, ∃ j ∈ avail G C c y, j ≠ i

theorem paintLeaves (pc : TihanySeparator.Proper G C c) (s : Stable G A)
    (u : Disjoint C A) (v : ∀ y ∈ A, r y ∈ avail G C c y) :
    ∃ g, TihanySeparator.Proper G (C ∪ A) g ∧
      (∀ y ∈ C, g y = c y) ∧ ∀ y ∈ A, g y = r y := by
  let g := fun y => if y ∈ C then c y else r y
  have a (y) (m : y ∈ C) : g y = c y := if_pos m
  have b (y) (m : y ∈ A) : g y = r y :=
    if_neg fun i => disjoint_left.mp u i m
  refine ⟨g,?_,a,b⟩
  intro y m z n e
  rcases mem_union.mp m with l|l <;> rcases mem_union.mp n with k|k
  · rw [a y l,a z k]; exact pc y l z k e
  · rw [a y l,b z k]; exact Ne.symm ((allowed G).mp (v z k) y l e.symm)
  · rw [b y l,a z k]; exact (allowed G).mp (v y l) z k e
  exact (s y l z k e).elim

theorem rootIff (pc : TihanySeparator.Proper G C c) (s : Stable G A)
    (u : Disjoint C A) :
    (∃ g, TihanySeparator.Proper G (C ∪ A) g ∧ ∀ y ∈ C, g y = c y) ↔ Fit G C A c := by
  constructor
  · rintro ⟨g,w,k⟩ y m
    refine ⟨g y,(allowed G).mpr ?_⟩
    intro v n e
    rw [← k v n]
    exact w y (mem_union_right _ m) v (mem_union_left _ n) e
  intro fit
  unfold Fit at fit
  unfold Finset.Nonempty at fit
  choose! r a using fit
  obtain ⟨g,w,k,_⟩ := paintLeaves G pc s u a
  exact ⟨g,w,k⟩

theorem faceIff (pc : TihanySeparator.Proper G C c) (s : Stable G A)
    (u : Disjoint C A) (nc : x ∉ C) (na : x ∉ A) (adj : ∀ y ∈ A, G.Adj x y) :
    (∃ g, TihanySeparator.Proper G (insert x (C ∪ A.erase z)) g ∧
      (∀ y ∈ C, g y = c y) ∧ g x = i) ↔ Reach G C A c x z i := by
  have ac (v) (n : v ∈ C) : v ∈ insert x (C ∪ A.erase z) :=
    mem_insert_of_mem (mem_union_left _ n)
  constructor
  · rintro ⟨g,w,k,rfl⟩
    have xx : x ∈ insert x (C ∪ A.erase z) := mem_insert_self _ _
    refine ⟨(allowed G).mpr ?_,?_⟩
    · intro v n e
      rw [← k v n]
      exact w x xx v (ac v n) e
    intro y l
    have yy : y ∈ insert x (C ∪ A.erase z) := mem_insert_of_mem (mem_union_right _ l)
    refine ⟨g y,(allowed G).mpr ?_,Ne.symm (w x xx y yy (adj y (mem_erase.mp l).2))⟩
    intro v n e
    rw [← k v n]
    exact w y yy v (ac v n) e
  rintro ⟨m,q⟩
  choose! r a b using q
  obtain ⟨g,w,k,t⟩ := paintLeaves G pc
    (A:=A.erase z) (fun y l v n => s y (mem_erase.mp l).2 v (mem_erase.mp n).2)
    (u.mono_right (erase_subset _ _)) a
  let f := Function.update g x i
  have xx : f x = i := Function.update_self _ _ _
  have eq (v) (n : v ∈ C ∪ A.erase z) : f v = g v := by
    apply Function.update_of_ne
    rintro rfl
    exact (mem_union.mp n).elim nc (fun l => na (mem_erase.mp l).2)
  have diff (v) (n : v ∈ C ∪ A.erase z) (e : G.Adj x v) : f x ≠ f v := by
    rw [xx,eq v n]
    rcases mem_union.mp n with l|l
    · rw [k v l]; exact (allowed G).mp m v l e
    rw [t v l]; exact Ne.symm (b v l)
  refine ⟨f,?_,fun v n => (eq v (mem_union_left _ n)).trans (k v n),xx⟩
  intro y l v n e
  rcases mem_insert.mp l with rfl|l₁ <;> rcases mem_insert.mp n with rfl|n₁
  · exact (e.ne rfl).elim
  · exact diff _ n₁ e
  · exact Ne.symm (diff _ l₁ e.symm)
  rw [eq _ l₁,eq _ n₁]
  exact w _ l₁ _ n₁ e
#print axioms allowed
#print axioms paintLeaves
#print axioms rootIff
#print axioms faceIff
end E628.Faces76
