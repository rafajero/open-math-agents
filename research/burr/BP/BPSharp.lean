import BPShift
import BPFrozen
namespace BurrP1.Batch.LocalMove.Distance
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {k n : ℕ} {V : Type}

noncomputable def changes (f g : Idx n → V) : ℕ :=
  ((range (n+3)).filter fun i => ∃ h : i<n+4, g ⟨i,h⟩ ≠ f ⟨i,h⟩).card

def full (D : Digraph V) (g : Idx n → V) :=
  Function.Injective g ∧ ∀ i j, (line (n+4)).Adj i j → D.Adj (g i) (g j)

theorem upperCount (f g : Idx n → V) (u : ℕ) (small : u+1<n+3)
    (h : g ⟨u,by omega⟩=f ⟨u,by omega⟩)
    (h' : g ⟨u+1,by omega⟩=f ⟨u+1,by omega⟩) : changes f g ≤ n+1 := by
  let S := range (n+3)
  have a : u ∈ S := mem_range.mpr (by omega)
  have b : u+1 ∈ S.erase u := mem_erase.mpr ⟨by omega,mem_range.mpr small⟩
  unfold changes
  refine (card_le_card (t:=(S.erase u).erase (u+1)) ?_).trans ?_
  · intro i hi
    obtain ⟨m,_,e⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨by rintro rfl;exact e h',mem_erase.mpr ⟨by rintro rfl;exact e h,m⟩⟩
  rw [card_erase_of_mem b,card_erase_of_mem a]
  simp [S]

theorem preserve [Fintype V] (D : Digraph V) (g : Idx n → V) (ok : full D g) :
    State D (line (n+4)) Set.univ true 0 (core n) (core n) g ∧
    (∃ y ∈ (Set.univ : Set V), arc D true (g (parent n)) y ∧ y ∉ g '' core n) := by
  refine ⟨⟨ok.1.injOn,fun _ _ => trivial,fun i _ j _ => ok.2 i j,?_⟩,
    g (last n),trivial,ok.2 _ _ rfl,?_⟩
  · intro i hi
    change i.val<n+3 at hi
    unfold Ready
    -- Only the successor is needed. Use this lemma in finite hosts.
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    exact ⟨g ⟨i.val+1,by omega⟩,trivial,ok.2 _ _ rfl⟩
  rintro ⟨i,h,e⟩
  have := ok.1 e
  subst i;exact lt_irrefl (n+3) h

theorem asSeq (D : Digraph V) (f : Idx n → V)
    (st : State D (line (n+4)) Set.univ true 0 (core n) (core n) f) :
    Seq D (n+3) (fun i => if h : i<n+4 then f ⟨i,h⟩ else f (last n)) := by
  constructor
  · intro i hi j hj e
    simp only [dif_pos (show i<n+4 by omega),dif_pos (show j<n+4 by omega)] at e
    exact congrArg Fin.val (st.1 (show (⟨i,_⟩ : Idx n) ∈ core n from hi)
      (show (⟨j,_⟩ : Idx n) ∈ core n from hj) e)
  intro i hi
  simp only [dif_pos (show i<n+4 by omega),dif_pos (show i+1<n+4 by omega)]
  exact st.2.2.1 _ (show i<n+3 by omega) _ hi rfl

theorem sharpUpper [Fintype V] (D : Digraph V) (tour : Tour D) (f : Idx n → V)
    (st : State D (line (n+4)) Set.univ true 0 (core n) (core n) f)
    (sat : {y | y ∈ (Set.univ : Set V) ∧ arc D true (f (parent n)) y} ⊆ f '' core n)
    (y : V) (fresh : y ∉ f '' core n) :
    ∃ g, full D g ∧ changes f g ≤ n+1 := by
  let F := fun i => if h : i<n+4 then f ⟨i,h⟩ else f (last n)
  have ok : Seq D (n+3) F := asSeq D f st
  have free (i) (hi : i<n+3) : F i≠y := by
    simp only [F,dif_pos (show i<n+4 by omega)]
    exact fun e => fresh ⟨_,hi,e⟩
  have hp : parent n ∈ core n := show n+2<n+3 by omega
  have chord : ∃ j,j+2<n+3 ∧ D.Adj (F (n+3-1)) (F j) := by
    have q := st.2.2.2 _ hp
    obtain ⟨v,h⟩ := (Set.ncard_pos (Set.toFinite _)).mp q
    obtain ⟨i,hi,eq⟩ := sat h
    have a : D.Adj (f (parent n)) (f i) := eq.symm ▸ (show D.Adj (f (parent n)) v from h.2)
    have ne : i.val≠n+2 := by
      intro e
      rw [show i=parent n from Fin.ext e] at a
      exact tour.1 _ _ a a
    have pred : i.val≠n+1 := by
      intro e
      exact tour.1 _ _ a (st.2.2.1 _ hi _ hp (show i.val+1=n+2 by omega))
    change i.val<n+3 at hi
    refine ⟨i.val,by omega,?_⟩
    simp only [F,dif_pos i.isLt,dif_pos (show n+3-1<n+4 by omega)]
    exact a
  obtain ⟨G,sg,u,small,fix,fix'⟩ := twoFixed D tour (by omega) F ok y free chord
  let g : Idx n → V := fun i => G i.val
  refine ⟨g,⟨fun i j e => Fin.ext (sg.1 _ i.isLt _ j.isLt e),?_⟩,upperCount f g u small ?_ ?_⟩
  · intro i j e
    change i.val+1=j.val at e
    change D.Adj (G i.val) (G j.val)
    rw [← e];exact sg.2 _ (by omega)
  · simpa [F,g,show u<n+4 by omega] using fix
  · simpa [F,g,show u+1<n+4 by omega] using fix'

theorem lowerCount (f g : Idx n → V) (mov : ∀ i : Idx n, i.val≤n → g i≠f i) :
    n+1 ≤ changes f g := by
  rw [← card_range (n+1)]
  unfold changes
  apply card_le_card
  intro i h
  have l := mem_range.mp h
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),⟨by omega,mov ⟨i,by omega⟩ (show i≤n by omega)⟩⟩

theorem sharpLower (g : Idx n → Room n) (ok : full (arena n) g) :
    n+1 ≤ changes old g :=
  lowerCount old g (mustMove g ok.1 ok.2)

#print axioms lowerCount
#print axioms upperCount
#print axioms preserve
#print axioms asSeq
#print axioms sharpUpper
#print axioms sharpLower
end BurrP1.Batch.LocalMove.Distance
