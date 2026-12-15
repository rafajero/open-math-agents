import BPIsland
namespace BurrP1.Batch.LocalMove.Distance
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {k n : ℕ} {V : Type}

def zone (n i : ℕ) : Set (Island n) :=
  {x | ∃ j : Fin (n+3), i≤j.val ∧ x=.inl j}

theorem shut (i : ℕ) (hi : i≤n) : ∀ x ∈ zone n i, ∀ y, (attach n).Adj x y → y ∈ zone n i := by
  rintro _ ⟨j,l,rfl⟩ (v|v) e
  · change dom n j.val v.val at e
    refine ⟨v,?_,rfl⟩
    unfold dom at e;omega
  exact False.elim e

theorem notStart (g : Idx n → Island n) (ok : full (attach n) g)
    (i : Idx n) (hi : i.val≤n) : g i ∉ zone n i.val := by
  intro h
  have tail := tailInside (attach n) _ (shut _ hi) g ok.2 i h
  let code : Island n → ℕ := Sum.elim Fin.val (fun _ => 0)
  have bounds (j : Idx n) (l : i.val≤j.val) : i.val≤code (g j) ∧ code (g j)<n+3 := by
    obtain ⟨x,hx,e⟩ := tail j l
    rw [e];exact ⟨hx,x.isLt⟩
  let u : Idx n → Fin (n+3) := fun j =>
    if a : i.val≤j.val then ⟨code (g j),(bounds _ a).2⟩ else ⟨j.val,by omega⟩
  have ui : Function.Injective u := by
    intro x y e
    have v := congrArg Fin.val e
    simp only [u] at v
    split at v <;> split at v
    · rename_i a b
      obtain ⟨j,_,ej⟩ := tail x a
      obtain ⟨k,_,ek⟩ := tail y b
      change code (g x)=code (g y) at v
      rw [ej,ek] at v
      change j.val=k.val at v
      exact ok.1 (ej.trans ((congrArg Sum.inl (Fin.ext v)).trans ek.symm))
    · rename_i a b;have := (bounds x a).1;simp at v;omega
    · rename_i a b;have := (bounds y b).1;simp at v;omega
    · exact Fin.ext v
  have := Fintype.card_le_of_injective u ui
  simp [Idx] at this

theorem avoid (hn : 0<n) (g : Idx n → Island n) (ok : full (attach n) g) :
    ∀ i, ∃ v : Room n, g i=.inr v := by
  rintro ⟨i,hi⟩
  induction i with
  | zero =>
    rcases e : g ⟨0,hi⟩ with x|x
    · exact (notStart g ok ⟨0,hi⟩ (Nat.zero_le _) ⟨x,Nat.zero_le _,e⟩).elim
    exact ⟨x,rfl⟩
  | succ i ih =>
    have l : i<n+4 := by omega
    obtain ⟨u,eu⟩ := ih l
    rcases e : g ⟨i+1,hi⟩ with x|x
    · have edge := ok.2 ⟨i,l⟩ ⟨i+1,hi⟩ rfl
      rw [eu,e] at edge
      change u.val=0 ∧ x.val=n+2 at edge
      by_cases iz : i=0
      · exact (notStart g ok ⟨i+1,hi⟩ (show i+1≤n by omega)
          ⟨x,show i+1≤x.val by omega,e⟩).elim
      have arc := ok.2 ⟨i-1,by omega⟩ ⟨i,l⟩ (show i-1+1=i by omega)
      rw [eu] at arc
      all_goals
        cases h : g ⟨i-1,by omega⟩ with
        | inl z => rw [h] at arc;exact False.elim arc
        | inr z => rw [h] at arc;change z.val<u.val at arc;omega
    exact ⟨x,rfl⟩

theorem countAll (f g : Idx n → V) (no : ∀ i ∈ core n, g i≠f i) : changes f g=n+3 := by
  unfold changes
  rw [filter_true_of_mem]
  · exact card_range _
  intro i hi
  have l := mem_range.mp hi
  exact ⟨by omega,no ⟨i,by omega⟩ l⟩

theorem allChanged (hn : 0<n) (g : Idx n → Island n) (ok : full (attach n) g) :
    changes prior g=n+3 := by
  apply countAll
  intro i l
  change i.val<n+3 at l
  obtain ⟨v,h⟩ := avoid hn g ok i
  rw [h,prior,dif_pos l]
  exact Sum.inr_ne_inl

theorem outside (n : ℕ) : ∃ g : Idx n → Island n, full (attach n) g := by
  refine ⟨fun i => .inr (old i),?_,?_⟩
  · intro i j eq
    exact Fin.ext (congrArg (fun x : Room n => x.val) (Sum.inr.inj eq))
  intro i j e
  change i.val+1=j.val at e
  change i.val<j.val;omega

#print axioms shut
#print axioms notStart
#print axioms avoid
#print axioms countAll
#print axioms allChanged
#print axioms outside
end BurrP1.Batch.LocalMove.Distance
