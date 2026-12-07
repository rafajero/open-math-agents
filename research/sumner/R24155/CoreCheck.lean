import Orbit
namespace Sumner.Round55
def coreTest (m : ℕ) (arcs : ℕ → Edges) (good : ℕ → Bool) : List Edges → List (ℕ × Move) → Bool
  | [],[] => true
  | E::es,(i,p)::ws => good i && p.valid m E (arcs i) && coreTest m arcs good es ws
  | _,_ => false

theorem readCore {m : ℕ} {g : ℕ → Bool} {a : ℕ → Edges} {es : List Edges} {ws}
    (ok : coreTest m a g es ws=true) : ∀ E∈es, ∃ i, g i=true ∧ ∃ p : Move,p.valid m E (a i)=true := by
  induction es generalizing ws with
  | nil => simp
  | cons E es ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨i,p⟩ := w
      obtain ⟨⟨gi,pi⟩,tail⟩ := (by simpa only [coreTest,Bool.and_eq_true] using ok :
        (g i=true ∧ p.valid m E (a i)=true) ∧ coreTest m a g es ws=true)
      intro F mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨i,gi,p,pi⟩
      · exact ih tail _ h

theorem slices {α : Type} {xs : List α} {n w : ℕ} (hw : 0<w) (hn : xs.length≤n*w)
    (P : α → Prop) (parts : ∀ i : Fin n,∀ e∈(xs.drop (i.val*w)).take w,P e) : ∀ e∈xs,P e := by
  intro e he
  obtain ⟨j,jb,jv⟩ := List.mem_iff_getElem.mp he
  let i : Fin n := ⟨j/w,(Nat.div_lt_iff_lt_mul hw).mpr (by omega)⟩
  apply parts i _ 
  have d := Nat.mod_add_div j w
  have rem := Nat.mod_lt j hw
  have eq : i.val*w+j%w=j := by dsimp [i]; rw [Nat.mul_comm]; omega
  apply List.mem_iff_getElem.mpr
  refine ⟨j%w,by simp [List.length_take,List.length_drop];omega,?_⟩
  simpa only [List.getElem_take,List.getElem_drop,eq] using jv
end Sumner.Round55
