import Orbit
open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture
namespace Sumner.Round55
structure Label {W : Type} (D : Digraph W) (m : ℕ) (E : Edges) where
  num : W → ℕ
  inj : Function.Injective num
  lt : ∀ x, num x<m
  onto : ∀ i<m, ∃ x,num x=i
  edges : ∀ x y,D.Adj x y ↔ (num x,num y)∈E

private theorem validWord {k : ℕ} {E : Edges} (h : E∈coreWords k) :
    ∀ e∈E,e.1<k+1 ∧ e.2<k+1 := by
  induction k generalizing E with
  | zero => simp [coreWords] at h; subst E; simp
  | succ k ih =>
    obtain ⟨F,hF,h⟩ := List.mem_flatMap.mp h
    obtain ⟨tag,t,rfl⟩ := List.mem_map.mp h
    have cap := List.mem_range.mp t
    intro e he
    rcases List.mem_cons.mp he with eq|old
    · subst e; unfold flipEdge; split <;> dsimp <;> omega
    · obtain ⟨a,b⟩ := ih hF e old
      omega

theorem orderedCore (k : ℕ) {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] (size : Fintype.card W=k+1) (tree : IsOrientedTree D) :
    ∃ E∈coreWords k, Nonempty (Label D (k+1) E) := by
  classical
  induction k generalizing W with
  | zero =>
    obtain ⟨T,_,ho⟩ := tree
    haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card W)
    refine ⟨[],by simp [coreWords],⟨⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,by simp,?_,?_⟩⟩⟩
    · intro i hi; exact ⟨w,by omega⟩
    · intro x y
      have no : ¬D.Adj x y := fun h => (ho.1 _ _ h).ne (Subsingleton.elim _ _)
      simp [no]
  | succ k ih =>
    obtain ⟨T,ht,ho⟩ := tree
    haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u,_,_,leaf,_⟩ := ht.exists_ne_and_degree_eq_one
    obtain ⟨p,ap,only⟩ := degree_eq_one_iff_existsUnique_adj.mp leaf
    let S : Set W := {u}ᶜ
    let C : Digraph S := ⟨fun x y => D.Adj x.val y.val⟩
    let _ : DecidableRel C.Adj := fun a b => inferInstanceAs (Decidable (D.Adj a.val b.val))
    have cardS : Fintype.card S=k+1 := by
      have c := Fintype.card_subtype_compl (fun x : W => x=u)
      have one : Fintype.card {x : W // x=u}=1 := Fintype.card_unique
      change Fintype.card {x : W // ¬x=u}=_
      rw [c,one,size]; omega
    have st : (T.induce S).IsTree := ⟨ht.connected.induce_compl_singleton_of_degree_eq_one leaf,ht.isAcyclic.induce _⟩
    obtain ⟨E,mem,⟨s⟩⟩ := ih C cardS ⟨T.induce S,st,fun _ _ e => ho.1 _ _ e,fun _ _ e => ho.2 _ _ e⟩
    let old (x : W) (h : x≠u) : S := ⟨x,h⟩
    let parent := s.num (old p ap.ne.symm)
    let b := decide (D.Adj u p)
    let tag := 2*parent+b.toNat
    have odd : decide (tag%2=1)=b := by cases hb : b <;> simp [tag,hb]
    have par : tag/2=parent := by have vb : b.toNat≤1 := by cases b <;> decide
                                  dsimp [tag]; omega
    have pt : parent<k+1 := s.lt _
    have tg : tag<2*(k+1) := by have vb : b.toNat≤1 := by cases b <;> decide
                                dsimp [tag]; omega
    let f (x : W) := if h : x=u then k+1 else s.num (old x h)
    refine ⟨grow E (k+1) tag,List.mem_flatMap.mpr ⟨E,mem,List.mem_map.mpr ⟨tag,List.mem_range.mpr tg,rfl⟩⟩,
      ⟨⟨f,?_,?_,?_,?_⟩⟩⟩
    · intro x y eq
      by_cases hx : x=u <;> by_cases hy : y=u <;> simp [f,hx,hy] at eq
      · exact hx.trans hy.symm
      · have := s.lt (old y hy); omega
      · have := s.lt (old x hx); omega
      · exact congrArg Subtype.val (s.inj eq)
    · intro x; by_cases hx : x=u <;> simp [f,hx]
      exact Nat.le_of_lt (s.lt _)
    · intro i hi
      by_cases last : i=k+1
      · exact ⟨u,by simp [f,last]⟩
      · obtain ⟨x,h⟩ := s.onto i (by omega)
        exact ⟨x.val,by simpa [f,show x.val≠u from x.property,old] using h⟩
    · intro x y
      have old1 (z : ℕ) : ((k+1,z)∈E) → False := fun he => (Nat.lt_irrefl _) ((validWord mem _ he).1)
      have old2 (z : ℕ) : ((z,k+1)∈E) → False := fun he => (Nat.lt_irrefl _) ((validWord mem _ he).2)
      have out : D.Adj u p ↔ b=true := by simp [b]
      have into : D.Adj p u ↔ b=false := by
        have h := ho.2 _ _ ap.symm
        simp [b,h]
      have eqp (z : W) (hz : z≠u) : s.num (old z hz)=parent ↔ z=p :=
        ⟨fun eq => congrArg Subtype.val (s.inj eq),fun eq => by subst z;rfl⟩
      have fromU (z : W) : D.Adj u z ↔ z=p ∧ b=true :=
        ⟨fun e => by have h := only z (ho.1 _ _ e); exact ⟨h,out.mp (h ▸ e)⟩,by rintro ⟨rfl,h⟩;exact out.mpr h⟩
      have back (z : W) : D.Adj z u ↔ z=p ∧ b=false :=
        ⟨fun e => by have h := only z (ho.1 _ _ e).symm;exact ⟨h,into.mp (h ▸ e)⟩,by rintro ⟨rfl,h⟩;exact into.mpr h⟩
      by_cases hx : x=u <;> by_cases hy : y=u
      · subst x;subst y
        have no : ¬D.Adj u u := fun e => (ho.1 _ _ e).ne rfl
        cases hb : b <;> simp [grow,par,odd,flipEdge,hb,f,no,old1,show k+1≠parent by omega] <;> first | exact old1 _ | intro bad; exact (old1 _ bad).elim
      · subst x
        cases hb : b <;> simp [grow,par,odd,flipEdge,hb,f,hy,old1,fromU,eqp,show k+1≠parent by omega] <;> first | exact old1 _ | intro bad; exact (old1 _ bad).elim
      · subst y
        cases hb : b <;> simp [grow,par,odd,flipEdge,hb,f,hx,old2,back,eqp,show k+1≠parent by omega] <;> first | exact old2 _ | intro bad; exact (old2 _ bad).elim
      · have a := s.lt (old x hx);have c := s.lt (old y hy)
        have orig := s.edges (old x hx) (old y hy)
        cases hb : b <;> simpa [grow,par,odd,flipEdge,hb,f,hx,hy,show s.num (old x hx)≠k+1 by omega,
          show s.num (old y hy)≠k+1 by omega,C,old] using orig
end Sumner.Round55
