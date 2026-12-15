import BQArena
namespace BurrP1.Batch.LocalMove.Replant
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {k m : ℕ}
variable {n : ℕ}

/-- With the root fixed, the first three other vertices occupy both of
its exits. No quota or assumption about their remaining neighbours. -/
theorem forced {a b c : ℕ} (e : beats 0 a) (f : beats b a) (g : beats b c)
    (na : a≠0) (nb : b≠0) (nc : c≠0) (ab : a≠b) (ac : a≠c) :
    a=1 ∧ b=2 := by
  unfold beats at *;omega

theorem saturated (g : Node n → Room n)
    (inj : Set.InjOn g (core n))
    (arcs : ∀ i ∈ core n, ∀ j ∈ core n, (path n).Adj i j → (arena n).Adj (g i) (g j))
    (eq : g (root n)=old (root n)) :
    g (one n)=old (one n) ∧ g (two n)=old (two n) := by
  have a : root n ∈ core n := show 0<n+4 by omega
  have b : one n ∈ core n := show 1<n+4 by omega
  have c : two n ∈ core n := show 2<n+4 by omega
  have d : three n ∈ core n := show 3<n+4 by omega
  have e := arcs _ a _ b (show twig n 0 1 from .inl ⟨rfl,.inl rfl⟩)
  rw [eq] at e
  have f := arcs _ c _ b (show twig n 2 1 from .inr (.inl ⟨rfl,.inl rfl⟩))
  have h := arcs _ c _ d (show twig n 2 3 from .inr (.inl ⟨rfl,.inr rfl⟩))
  have neq {i j : Node n} (hi : i∈core n) (hj : j∈core n) (ne : i.val≠j.val) :
      (g i).val≠(g j).val := fun z => ne (congrArg Fin.val (inj hi hj (Fin.ext z)))
  have u := neq b a (show (1:ℕ)≠0 by decide)
  have v := neq c a (show (2:ℕ)≠0 by decide)
  have w := neq d a (show (3:ℕ)≠0 by decide)
  rw [eq] at u v w
  have t := forced (a:=(g (one n)).val) (b:=(g (two n)).val) (c:=(g (three n)).val)
    e f h u v w (neq b c (show (1:ℕ)≠2 by decide)) (neq b d (show (1:ℕ)≠3 by decide))
  exact ⟨Fin.ext t.1,Fin.ext t.2⟩

theorem mustChange (g : Node n → Room n) (h : Full g) :
    g (root n)≠old (root n) ∧
    (g (one n)≠old (one n) ∨ g (two n)≠old (two n) ∨ g (three n)≠old (three n)) := by
  have first : g (root n)≠old (root n) := by
    intro eq
    obtain ⟨u,v⟩ := saturated g h.1.injOn (fun i _ j _ => h.2 i j) eq
    have a := h.2 (root n) (pend n) (.inl ⟨rfl,.inr rfl⟩)
    rw [eq] at a
    change beats 0 (g (pend n)).val at a
    have ne : (g (pend n)).val≠1 :=
      fun z => (show n+4≠1 by omega) (congrArg Fin.val (h.1 ((Fin.ext z).trans u.symm)))
    have ne' : (g (pend n)).val≠2 :=
      fun z => (show n+4≠2 by omega) (congrArg Fin.val (h.1 ((Fin.ext z).trans v.symm)))
    unfold beats at a;omega
  refine ⟨first,?_⟩
  by_contra! no
  obtain ⟨u,v,w⟩ := no
  have a := h.2 (root n) (one n) (.inl ⟨rfl,.inl rfl⟩)
  rw [u] at a
  change beats (g (root n)).val 1 at a
  have ne : (g (root n)).val≠2 :=
    fun z => (show (0:ℕ)≠2 by decide) (congrArg Fin.val (h.1 ((Fin.ext z).trans v.symm)))
  have ne' : (g (root n)).val≠3 :=
    fun z => (show (0:ℕ)≠3 by decide) (congrArg Fin.val (h.1 ((Fin.ext z).trans w.symm)))
  apply first;apply Fin.ext;change (g (root n)).val=0
  unfold beats at a;omega

theorem noEscape (n : ℕ) : ¬ Escape (arena n) (path n) := by
  intro esc
  have a : root n ∈ core n := show 0<n+4 by omega
  have b : two n ∈ core n := show 2<n+4 by omega
  have c : pend n ∉ core n := lt_irrefl (n+4)
  have pr : core n ≠ Set.univ := fun h => c (h.symm ▸ Set.mem_univ _)
  obtain ⟨cover,nonedge,out⟩ := blocked n
  obtain ⟨g,state,eq,no⟩ := esc _ _ _ _ _ _ Set.Subset.rfl pr (connected n).1 (initial n)
    _ a _ c (show twig n 0 (n+4) from .inl ⟨rfl,.inr rfl⟩) cover _ b nonedge out
  exact no ⟨_,b,(saturated _ state.1 state.2.2.1 eq).2⟩

#print axioms forced
#print axioms saturated
#print axioms mustChange
#print axioms noEscape
end BurrP1.Batch.LocalMove.Replant
