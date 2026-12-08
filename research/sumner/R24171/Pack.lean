import Pivot
open Finset Sumner68
namespace Pack71
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
def CopyN (S : Finset V) (n : Nat) (E : List (Fin n × Fin n)) :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i,f i∈S) ∧ ∀ i j,(i,j)∈E → R (f i) (f j)
theorem fresh {n} {S : Finset V} (f : Fin n → V) (fi : Function.Injective f) (fs : ∀ i,f i∈S) :
    (S \ univ.image f).card = S.card-n := by
  rw [card_sdiff (s:=univ.image f) (t:=S) (by intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fs i),card_image_of_injective _ fi];simp
theorem apart {n m} {S : Finset V} (f : Fin n → V) (g : Fin m → V) (fi : Function.Injective f) (gi : Function.Injective g)
    (gs : ∀ j,g j∈S \ univ.image f) : Function.Injective (Sum.elim f g) := by
  have sep i j : f i≠g j := fun e => (mem_sdiff.mp (gs j)).2 (e ▸ mem_image_of_mem _ (mem_univ i))
  rintro (i|j) (k|l) e
  · exact congrArg _ (fi e)
  · exact (sep _ _ e).elim
  · exact (sep _ _ e.symm).elim
  · exact congrArg _ (gi e)
theorem emptyEdges (S : Finset V) (n) (cap : n≤S.card) : CopyN R S n [] := by
  let g := (Fin.castLEEmb (show n≤Fintype.card ↥S by simpa using cap)).trans (Fintype.equivFin S).symm.toEmbedding
  exact ⟨fun i => (g i).val,fun _ _ e => g.injective (Subtype.ext e),fun i => (g i).property,by simp⟩
theorem edge (T : Tour R) (S : Finset V) (cap : 2≤S.card) : CopyN R S 2 [(0,1)] := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp cap
  have make (a b : V) (ha : a∈S) (hb : b∈S) (ab : R a b) : CopyN R S 2 [(0,1)] := by
    let f (i : Fin 2) := if i.val=0 then a else b
    have ne : a≠b := fun e => T.1 b (e ▸ ab)
    refine ⟨f,?_,?_,?_⟩
    · intro i j h;apply Fin.ext; dsimp [f] at h; split at h <;> split at h <;> first | exact (ne h).elim | exact (ne h.symm).elim | omega
    · intro i;dsimp [f];split <;> assumption
    · intro i j h; simp only [List.mem_singleton,Prod.mk.injEq] at h; obtain ⟨rfl,rfl⟩ := h;exact ab
  by_cases h : R a b
  · exact make a b ha hb h
  · exact make b a hb ha ((T.2 b a ne.symm).mpr h)
def BoundN (n : Nat) (E : List (Fin n × Fin n)) (h : Nat) := ∀ (S : Finset V), h≤S.card → CopyN R S n E
def compatible {A B : Type} (E : List (A × A)) (F : List (B × B)) : A ⊕ B → A ⊕ B → Prop
  | .inl i,.inl j => (i,j)∈E
  | .inr i,.inr j => (i,j)∈F
  | _,_ => False
instance {A B : Type} [DecidableEq A] [DecidableEq B] (E : List (A × A)) (F : List (B × B)) : DecidableRel (compatible E F) := by
  rintro (i|j) (k|l) <;> unfold compatible <;> infer_instance
theorem pack {m n t a b h} {E F G} (L : BoundN R m E a) (H : BoundN R n F b)
    (room : a≤h ∧ m+b≤h) (c : Fin t → Fin m ⊕ Fin n) (ci : ∀ i j,c i=c j → i=j)
    (cm : ∀ i j,(i,j)∈G → compatible E F (c i) (c j)) : BoundN R t G h := by
  intro S cap
  obtain ⟨f,fi,fs,fe⟩ := L S (by omega)
  obtain ⟨g,gi,gs,ge⟩ := H (S \ univ.image f) (by rw [fresh f fi fs];omega)
  refine ⟨fun i => Sum.elim f g (c i),(apart f g fi gi gs).comp (fun {_ _} => ci _ _),?_,?_⟩
  · intro i; change Sum.elim f g (c i) ∈ S;cases c i with
    | inl x => exact fs x
    | inr x => exact (mem_sdiff.mp (gs x)).1
  · intro i j e;have h := cm i j e
    cases hi : c i <;> cases hj : c j <;> simp only [hi,hj] at h ⊢ <;> first | exact fe _ _ h | exact ge _ _ h | contradiction
def rootOK {A B : Type} (E : List (A × A)) (F : List (B × B)) : Option (A ⊕ B) → Option (A ⊕ B) → Prop
  | some (.inl _),none | none,some (.inr _) => True
  | some i,some j => compatible E F i j
  | _,_ => False
instance {A B : Type} [DecidableEq A] [DecidableEq B] (E : List (A × A)) (F : List (B × B)) : DecidableRel (rootOK E F) := by
  rintro (_|i|j) (_|k|l) <;> unfold rootOK <;> infer_instance
theorem root {m n t a b} {E F G} (T : Tour R) (S : Finset V) (v : V) (vs : v∈S)
    (L : BoundN R m E a) (H : BoundN R n F b) (ca : a≤(inc R S v).card) (cb : b≤(out R S v).card)
    (c : Fin t → Option (Fin m ⊕ Fin n)) (ci : ∀ i j,c i=c j → i=j)
    (cm : ∀ i j,(i,j)∈G → rootOK E F (c i) (c j)) : CopyN R S t G := by
  obtain ⟨f,fi,fs,fe⟩ := L _ ca
  obtain ⟨g,gi,gs,ge⟩ := H _ cb
  let z (x : Option (Fin m ⊕ Fin n)) := x.elim v (Sum.elim f g)
  refine ⟨fun i => z (c i),(Sumner70.glue R T v S f g fi gi fs gs).comp (fun {_ _} => ci _ _),?_,?_⟩
  · intro i;change z (c i)∈S;rcases c i with (_|i|j) <;> first | exact vs | exact (mem_filter.mp (fs _)).1 | exact (mem_filter.mp (gs _)).1
  · intro i j e;have h := cm i j e
    rcases hi : c i with (_|x|x) <;> rcases hj : c j with (_|y|y) <;> simp only [hi,hj] at h ⊢ <;> first | exact fe _ _ h | exact ge _ _ h | exact (mem_filter.mp (fs _)).2 | exact (mem_filter.mp (gs _)).2 | contradiction
end Pack71
