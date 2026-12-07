import Boundary
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Repeated Sumner.Short Sumner.Round49 Sumner.Round54
namespace Sumner.Round55
variable {W U V : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
/-- An order-h bound applies also to every larger tournament, by restriction. -/
def Bound (D : Digraph W) (h : ℕ) : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj], G.IsTournament → Fintype.card V=h → Embeds D G

instance restrictedDec (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (restrict G S).Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))

theorem subTour {G : Digraph V} (t : G.IsTournament) (S : Finset V) : (restrict G S).IsTournament :=
  ⟨fun x => t.1 x.val,fun x y ne => t.2 x.val y.val (fun e => ne (Subtype.ext e))⟩

theorem inside {D : Digraph W} {h : ℕ} (bd : Bound D h) (G : Digraph V) [DecidableRel G.Adj]
    (t : G.IsTournament) (S : Finset V) (enough : h≤S.card) :
    ∃ f : D →g G, Function.Injective f ∧ ∀ i, f i∈S := by
  classical
  obtain ⟨A,sub,c⟩ := exists_subset_card_eq enough
  obtain ⟨f,fi⟩ := bd (restrict G A) (subTour t A) (by simpa using c)
  exact ⟨⟨fun i => (f i).val,fun {_ _} e => f.map_adj' e⟩,
    fun _ _ e => fi (Subtype.ext e),fun i => sub (f i).property⟩

theorem monoBound {D : Digraph W} {a b : ℕ} (h : Bound D a) (ab : a≤b) : Bound D b := by
  intro V _ _ G _ t sz
  obtain ⟨f,fi,_⟩ := inside h G t univ (by simpa [sz] using ab)
  exact ⟨f,fi⟩

theorem transportBound {D : Digraph W} {C : Digraph U} {h : ℕ} (f : D →g C)
    (fi : Function.Injective f) (bd : Bound C h) : Bound D h := by
  intro V _ _ G _ t sz
  obtain ⟨g,gi⟩ := bd G t sz
  exact ⟨⟨fun i => g (f i),fun {_ _} e => g.map_adj' (f.map_adj' e)⟩,gi.comp fi⟩

def join (A : Digraph W) (B : Digraph U) : Digraph (W ⊕ U) where
  Adj
    | .inl x,.inl y => A.Adj x y
    | .inr x,.inr y => B.Adj x y
    | _,_ => False

theorem pack {A : Digraph W} {B : Digraph U} {a b h : ℕ} (ha : Bound A a) (hb : Bound B b)
    (ea : a≤h) (eb : Fintype.card W+b≤h) : Bound (join A B) h := by
  intro V _ _ G _ t sz
  classical
  obtain ⟨f,fi⟩ := monoBound ha ea G t sz
  let K := univ.image f
  have room : b≤(univ\K).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,sz,show K.card=Fintype.card W by simp [K,card_image_of_injective _ fi]]
    omega
  obtain ⟨g,gi,mem⟩ := inside hb G t _ room
  have ne (i : W) (j : U) : f i≠g j := fun e =>
    (mem_sdiff.mp (mem j)).2 (e ▸ mem_image_of_mem f (mem_univ i))
  refine ⟨⟨Sum.elim f g,?_⟩,?_⟩
  · rintro (i|i) (j|j) e
    · exact f.map_adj' e
    · contradiction
    · contradiction
    · exact g.map_adj' e
  · rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (fi e)
    · exact (ne i j e).elim
    · exact (ne j i e.symm).elim
    · exact congrArg Sum.inr (gi e)

def line (k : ℕ) (b : ℕ → Bool) : Digraph (Fin k) where
  Adj x y := (x.val+1=y.val ∧ b x.val=true) ∨ (y.val+1=x.val ∧ b y.val=false)

private theorem line_of_route {k h : ℕ} {b : ℕ → Bool}
    (route : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
      G.IsTournament → Fintype.card V=h → ∃ g : ℕ → V,
      (∀ i<k, ∀ j<k, g i=g j → i=j) ∧ ∀ i, i+1<k → step G (b i) (g i) (g (i+1))) :
    Bound (line k b) h := by
  intro V _ _ G _ t sz
  obtain ⟨g,gi,edges⟩ := route G t sz
  refine ⟨⟨fun i => g i.val,?_⟩,fun i j e => Fin.ext (gi _ i.isLt _ j.isLt e)⟩
  intro i j e
  rcases e with ⟨eq,d⟩|⟨eq,d⟩
  · simpa [step,d,eq] using edges i.val (eq ▸ j.isLt)
  · simpa [step,d,eq] using edges j.val (eq ▸ i.isLt)

theorem pathRule {D : Digraph W} {k h : ℕ} (b : ℕ → Bool) (f : D →g line k b)
    (fi : Function.Injective f) (cap : (k≤4 ∧ 4≤h) ∨ (k≤6 ∧ 6≤h)) : Bound D h := by
  apply transportBound f fi
  apply line_of_route
  intro V _ _ G _ t sz
  rcases cap with ⟨lo,hi⟩|⟨lo,hi⟩
  · obtain ⟨g,_,inj,e⟩ := tailFour t univ (by simpa [sz] using hi) b
    exact ⟨g,fun _ i _ j => inj _ (by omega) _ (by omega),fun _ i => e _ (by omega)⟩
  · obtain ⟨g,_,inj,e⟩ := tailSix (fun A _ ta bs => Routes.finiteRoute A ta bs) t univ (by simpa [sz] using hi) b
    exact ⟨g,fun _ i _ j => inj _ (by omega) _ (by omega),fun _ i => e _ (by omega)⟩

private theorem tinyTwo (b : ℕ → Bool) : Bound (line 2 b) 2 := by
    intro V _ _ G _ t sz
    classical
    let e : Fin 2 ≃ V := (Fintype.equivFinOfCardEq sz).symm
    let s : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let g := if step G (b 0) (e 0) (e 1) then e else s.trans e
    have edge : step G (b 0) (g 0) (g 1) := by
      dsimp [g]; split <;> rename_i a
      · exact a
      · simp only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,s]
        have ne := e.injective.ne (by decide : (0 : Fin 2)≠1)
        cases q : b 0 <;> simp [step,q] at a ⊢
        · exact (t.2 _ _ ne).mpr a
        · exact (t.2 _ _ ne.symm).mpr a
    refine ⟨⟨g,?_⟩,g.injective⟩
    intro x y h
    fin_cases x <;> fin_cases y <;> rcases h with ⟨d,v⟩|⟨d,v⟩ <;> first | contradiction | simpa [step,v] using edge
theorem tiny {D : Digraph W} (k : ℕ) (cap : k≤2) (b : ℕ → Bool)
    (f : D →g line k b) (fi : Function.Injective f) : Bound D k := by
  apply transportBound f fi
  intro V _ _ G _ t sz
  classical
  let e := (Fintype.equivFinOfCardEq sz).symm
  by_cases hk : k=2
  · rw [hk]; exact tinyTwo b G t (sz.trans hk)
  · refine ⟨⟨e,?_⟩,e.injective⟩
    intro x y h
    have := x.isLt; have := y.isLt
    rcases h with ⟨d,_⟩|⟨d,_⟩ <;> omega
end Sumner.Round55
