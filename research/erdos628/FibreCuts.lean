import GlobalSpread
import ErdosDisp
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P72. Rafael Jerônimo (@rafajero) with Codex.
   Exterior list obstructions in the (6,3) branch. -/
namespace E628.Fibre
open E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}
variable {E : Finset V} {m : V → V}

noncomputable def front (W Q E : Finset V) := by
  classical
  exact (rest G W Q).filter fun y => ∃ z ∈ E, G.Adj z y

def Name (Q : Finset V) (v z : V) := z ∈ Q ∧ ¬ G.Adj v z

def Safe (Q X Y : Finset V) :=
  ∃ c : V → V, (∀ y ∈ Y, Name G Q y (c y)) ∧
    ∀ x ∈ X, ∃ z, Name G Q x z ∧ ∀ y ∈ Y, G.Adj x y → c y ≠ z

theorem boundary (i : y ∈ hard G W Q E X m) : y ∈ front G W Q E := by
  classical
  obtain ⟨l,k,_⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨l,k⟩

theorem project (xs : X ⊆ rest G W Q) (ys : Y ⊆ front G W Q E) :
    Safe G Q X Y ↔ ∃ m, Miss G W Q m ∧ Disjoint Y (hard G W Q E X m) := by
  classical
  obtain ⟨d,hd⟩ := chooseMiss G (W:=W) (Q:=Q)
  constructor
  · rintro ⟨c,r,w⟩
    have aux : ∀ x, ∃ z, (x ∈ X → Name G Q x z ∧ ∀ y ∈ Y, G.Adj x y → c y ≠ z) ∧
        (x ∉ X → z = d x) := by
      intro x
      by_cases i : x ∈ X
      · obtain ⟨z,l⟩ := w x i
        exact ⟨z,fun _ => l,fun n => False.elim (n i)⟩
      exact ⟨d x,fun k => False.elim (i k),fun _ => rfl⟩
    choose m hm using aux
    refine ⟨m,?_,disjoint_left.mpr ?_⟩
    · intro x l n
      by_cases i : x ∈ X
      · exact ((hm x).1 i).1
      rw [(hm x).2 i]
      exact hd x l n
    intro y i j
    obtain ⟨x,l,e,t⟩ := (mem_filter.mp j).2.2 _ (r y i).1 (r y i).2
    exact ((hm x).1 l).2 y i e t.symm
  rintro ⟨m,v,b⟩
  have aux : ∀ y, ∃ z, y ∈ Y → Name G Q y z ∧ ∀ x ∈ X, G.Adj x y → z ≠ m x := by
    intro y
    by_cases i : y ∈ Y
    · by_contra! bad
      obtain ⟨l,k⟩ := mem_filter.mp (ys i)
      apply disjoint_left.mp b i
      refine mem_filter.mpr ⟨l,k,fun z a h => ?_⟩
      obtain ⟨x,j,e,t⟩ := (bad z).2 ⟨a,h⟩
      exact ⟨x,j,e,t.symm⟩
    exact ⟨y,fun k => False.elim (i k)⟩
  choose c hc using aux
  refine ⟨c,fun y i => (hc y i).1,fun x i => ⟨m x,?_,fun y j e => (hc y j).2 x i e⟩⟩
  exact v x (mem_sdiff.mp (xs i)).1 (mem_sdiff.mp (xs i)).2

theorem budget (xs : X ⊆ rest G W Q) (n : ℕ) :
    (∃ m, Miss G W Q m ∧ (hard G W Q E X m).card ≤ n) ↔
    ∃ B ⊆ front G W Q E, B.card ≤ n ∧ Safe G Q X (front G W Q E \ B) := by
  classical
  constructor
  · rintro ⟨m,v,c⟩
    exact ⟨_,fun _ i => boundary G i,c,(project G xs sdiff_subset).mpr
      ⟨m,v,disjoint_left.mpr fun _ i => (mem_sdiff.mp i).2⟩⟩
  rintro ⟨B,_,l,k⟩
  obtain ⟨m,v,d⟩ := (project G xs (E:=E) sdiff_subset).mp k
  refine ⟨m,v,(card_le_card ?_).trans l⟩
  intro y i
  by_contra h
  exact disjoint_left.mp d (mem_sdiff.mpr ⟨boundary G i,h⟩) i

theorem outsideSub : allowed G W Q E ⊆ rest G W Q := by classical exact filter_subset _ _

theorem criterion : Few G W Q E ↔
    ∃ B ⊆ front G W Q E, B.card ≤ 3 ∧
      Safe G Q (allowed G W Q E) (front G W Q E \ B) := by
  rw [← budget G (outsideSub G)]
  unfold Few
  simp only [Nat.lt_succ_iff]

omit [DecidableEq V] [Fintype V] in
theorem shrinkSafe (a : A ⊆ X) (b : B ⊆ Y) (s : Safe G Q X Y) :
    Safe G Q A B := by
  obtain ⟨c,l,k⟩ := s
  refine ⟨c,fun _ i => l _ (b i),fun x i => ?_⟩
  obtain ⟨z,n,v⟩ := k x (a i)
  exact ⟨z,n,fun y j => v y (b j)⟩

omit [Fintype V] in
theorem flipSafe (s : Safe G Q X Y) : Safe G Q Y X := by
  classical
  obtain ⟨c,l,k⟩ := s
  have w : ∀ x, ∃ z, x ∈ X → Name G Q x z ∧ ∀ y ∈ Y, G.Adj x y → c y ≠ z := by
    intro x
    by_cases i : x ∈ X
    · obtain ⟨z,j⟩ := k x i
      exact ⟨z,fun _ => j⟩
    exact ⟨x,fun j => False.elim (i j)⟩
  choose m hm using w
  exact ⟨m,fun x i => (hm x i).1, fun y j => ⟨c y,l y j,
    fun x i e => Ne.symm ((hm x i).2 y j e.symm)⟩⟩

def Minimal (Q X Y : Finset V) :=
  ¬ Safe G Q X Y ∧ ∀ y ∈ Y, Safe G Q X (Y.erase y)

omit [Fintype V] in
theorem extract (bad : ¬ Safe G Q X Y) : ∃ B ⊆ Y, Minimal G Q X B := by
  classical
  let F := Y.powerset.filter fun A => ¬ Safe G Q X A
  have ok : Y ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩
  obtain ⟨B,i,m⟩ := exists_min_image F card ⟨Y,ok⟩
  obtain ⟨j,k⟩ := mem_filter.mp i
  have b := mem_powerset.mp j
  refine ⟨B,b,k,fun y l => ?_⟩
  by_contra n
  exact (card_erase_lt_of_mem l).not_ge (m _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans b),n⟩))

omit [Fintype V] in
theorem transversal (B : Finset V) :
    Safe G Q X (Y \ B) ↔ ∀ C ⊆ Y, Minimal G Q X C → (C ∩ B).Nonempty := by
  constructor
  · intro s C i n
    by_contra h
    exact n.1 (shrinkSafe G Subset.rfl (fun z j =>
      mem_sdiff.mpr ⟨i j,fun k => h ⟨z,mem_inter.mpr ⟨j,k⟩⟩⟩) s)
  intro k
  by_contra n
  obtain ⟨C,i,j⟩ := extract G n
  obtain ⟨x,h⟩ := k C (i.trans sdiff_subset) j
  exact (mem_sdiff.mp (i (mem_inter.mp h).1)).2 (mem_inter.mp h).2

def Core (Q X Y : Finset V) := Minimal G Q X Y ∧ Minimal G Q Y X

omit [Fintype V] in
theorem reduceCore (bad : ¬ Safe G Q X Y) : ∃ A ⊆ X, ∃ B ⊆ Y, Core G Q A B := by
  obtain ⟨B,i,n,r⟩ := extract G bad
  obtain ⟨A,j,t⟩ := extract G (X:=B) (Y:=X) (Q:=Q) (fun s => n (flipSafe G s))
  exact ⟨A,j,B,i,⟨fun s => t.1 (flipSafe G s),
    fun y l => shrinkSafe G j Subset.rfl (r y l)⟩,t⟩

theorem isolate (xs : X ⊆ rest G W Q) (ys : Y ⊆ front G W Q E)
    (m0 : Minimal G Q X Y) (i : y ∈ Y) :
    ∃ m, Miss G W Q m ∧ Y ∩ hard G W Q E X m = {y} := by
  classical
  obtain ⟨m,v,d⟩ := (project G xs ((erase_subset y Y).trans ys)).mp (m0.2 _ i)
  have k : ¬ Disjoint Y (hard G W Q E X m) :=
    fun h0 => m0.1 ((project G xs ys).mpr ⟨m,v,h0⟩)
  have sub : Y ∩ hard G W Q E X m ⊆ {y} := by
    intro x h0
    obtain ⟨a,b⟩ := mem_inter.mp h0
    exact mem_singleton.mpr (by_contra fun l => disjoint_left.mp d (mem_erase.mpr ⟨l,a⟩) b)
  obtain ⟨x,j,l⟩ := not_disjoint_iff.mp k
  have r := mem_inter.mpr ⟨j,l⟩
  exact ⟨m,v,Subset.antisymm sub (singleton_subset_iff.mpr ((mem_singleton.mp (sub r)) ▸ r))⟩

omit [Fintype V] in
theorem localHall (n : Minimal G Q X Y) (i : y ∈ Y) :
    ∃ w : V → V, (∀ z, Name G Q y z → w z ∈ X ∧ G.Adj (w z) y ∧ Name G Q (w z) z) ∧
      Set.InjOn w {z | Name G Q y z} := by
  classical
  obtain ⟨c,l,k⟩ := flipSafe G (n.2 y i)
  have a : ∀ z, ∃ x, Name G Q y z → x ∈ X ∧ G.Adj x y ∧ c x = z := by
    intro z
    by_cases j : Name G Q y z
    · by_contra! h
      apply n.1
      apply flipSafe G
      refine ⟨c,l,fun u r => ?_⟩
      by_cases t : u = y
      · subst u
        exact ⟨z,j,fun x m e => (h x).2 m e.symm⟩
      exact k u (mem_erase.mpr ⟨t,r⟩)
    exact ⟨y,fun a => False.elim (j a)⟩
  choose w hw using a
  refine ⟨w,fun z j => ?_,fun z j u r e => ?_⟩
  · obtain ⟨t,e,b⟩ := hw z j
    exact ⟨t,e,congrArg (Name G Q (w z)) b ▸ l _ t⟩
  exact (hw z j).2.2.symm.trans ((congrArg c e).trans (hw u r).2.2)

noncomputable def fibre (W Q : Finset V) (h : V) (g : V → ℕ) := by
  classical
  exact (common G W Q).filter fun x => g x = g h

noncomputable def carrier (W Q : Finset V) (h : V) (g : V → ℕ) :=
  (rest G W Q).filter fun x => g x = g h

def Pack (W Q E : Finset V) :=
  ∃ X ⊆ allowed G W Q E, Stable G X ∧
    ∃ I : Finset ℕ, I.card = 4 ∧ ∃ A B : ℕ → Finset V,
      (∀ r ∈ I, A r ⊆ X ∧ B r ⊆ front G W Q E ∧ Stable G (B r) ∧ Core G Q (A r) (B r)) ∧
      ∀ r ∈ I, ∀ s ∈ I, r ≠ s → Disjoint (B r) (B s)

theorem actual (rank : rk G W = 8) (q : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) (p : Paint G W Q g)
    (hc : h ∈ common G W Q) :
    carrier G W Q h g ⊆ allowed G W Q (fibre G W Q h g) ∧
    Stable G (carrier G W Q h g) ∧
    ∀ s ∈ ((W \ Q).image g).erase (g h),
      ¬ Safe G Q (carrier G W Q h g) ((front G W Q (fibre G W Q h g)).filter fun y => g y = s) := by
  classical
  have dom (x) (i : x ∈ rest G W Q) := (mem_sdiff.mp i).1
  have l : carrier G W Q h g ⊆ allowed G W Q (fibre G W Q h g) := by
    intro x i
    obtain ⟨j,k⟩ := mem_filter.mp i
    refine mem_filter.mpr ⟨j,fun z a e => ?_⟩
    obtain ⟨v,w⟩ := mem_filter.mp a
    exact p.1 _ ((commonMem G).mp v).1 _ (dom x j) e (w.trans k.symm)
  refine ⟨l,?_,?_⟩
  · intro x i y j e
    exact p.1 _ (dom _ (mem_filter.mp i).1) _ (dom _ (mem_filter.mp j).1) e
      ((mem_filter.mp i).2.trans (mem_filter.mp j).2.symm)
  intro s i safe
  obtain ⟨m,v,d⟩ := (project G (l.trans (outsideSub G)) (E:=fibre G W Q h g)
    (filter_subset _ _)).mp safe
  rw [← spectrum G rank q cap p hc v] at i
  obtain ⟨y,j,k⟩ := mem_image.mp i
  exact disjoint_left.mp d (mem_filter.mpr ⟨boundary G j,k⟩) j

theorem packing (rank : rk G W = 8) (q : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) (p : Paint G W Q g)
    (hc : h ∈ common G W Q) : Pack G W Q (fibre G W Q h g) := by
  classical
  obtain ⟨v,st,r⟩ := actual G rank q cap p hc
  obtain ⟨C,w,_⟩ := repin G rank cap q hc p.1 p.2
  let I := ((W \ Q).image g).erase (g h)
  let Y := fun s => (front G W Q (fibre G W Q h g)).filter fun y => g y = s
  have j : I.card = 4 := by
    unfold I
    rw [card_erase_of_mem (mem_image_of_mem g ((commonMem G).mp hc).1),w.size]
  have k : ∀ s ∈ I, ∃ A ⊆ carrier G W Q h g, ∃ B ⊆ Y s, Core G Q A B :=
    fun s i => reduceCore G (r s i)
  choose! A a B b t using k
  refine ⟨_,v,st,I,j,A,B,fun s i => ⟨a s i,(b s i).trans (filter_subset _ _),?_,t s i⟩,?_⟩
  · intro x h₁ y h₂ e
    obtain ⟨l,m⟩ := mem_filter.mp (b s i h₁)
    obtain ⟨n,o⟩ := mem_filter.mp (b s i h₂)
    exact p.1 _ (mem_sdiff.mp (mem_filter.mp l).1).1 _
      (mem_sdiff.mp (mem_filter.mp n).1).1 e (m.trans o.symm)
  intro s i z l ne
  exact disjoint_left.mpr fun _ m n =>
    ne ((mem_filter.mp (b s i m)).2.symm.trans (mem_filter.mp (b z l n)).2)

theorem singleCover (pk : Pack G W Q E) (c : Finset V)
    (hits : ∀ A ⊆ allowed G W Q E, Stable G A →
      ∀ B ⊆ front G W Q E, Stable G B → Core G Q A B → (B ∩ c).Nonempty) :
    4 ≤ c.card := by
  classical
  obtain ⟨X,l,st,I,w,A,B,i,d⟩ := pk
  have k : ∀ s ∈ I, ∃ y, y ∈ B s ∧ y ∈ c := by
    intro s j
    obtain ⟨a,b,t,n⟩ := i s j
    obtain ⟨y,p⟩ := hits _ (a.trans l) (fun _ u _ v => st _ (a u) _ (a v)) _ b t n
    exact ⟨y,mem_inter.mp p⟩
  by_cases v : Nonempty V
  · choose! f hf using k
    have inj : Set.InjOn f (I : Set ℕ) := by
      intro x a y b e
      by_contra ne
      exact disjoint_left.mp (d x a y b ne) (hf x a).1 (e.symm ▸ (hf y b).1)
    rw [← w,← card_image_of_injOn inj]
    exact card_le_card (image_subset_iff.mpr fun _ z => (hf _ z).2)
  obtain ⟨s,j⟩ := card_pos.mp (show 0 < I.card by omega)
  exact False.elim (v ⟨(k s j).choose⟩)

def Link (W Q E D : Finset V) :=
  ∃ A ⊆ allowed G W Q E, ∃ B ⊆ front G W Q E ∩ allowed G W Q D,
    Stable G A ∧ Stable G B ∧ Core G Q A B

theorem pairLink (rank : rk G W = 8) (q : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) (p : Paint G W Q g)
    (hc : h ∈ common G W Q) (zc : z ∈ common G W Q) (ne : g z ≠ g h) :
    Link G W Q (fibre G W Q h g) (fibre G W Q z g) := by
  classical
  obtain ⟨l,s,v⟩ := actual G rank q cap p hc
  obtain ⟨r,t,_⟩ := actual G rank q cap p zc
  obtain ⟨A,a,B,b,c⟩ := reduceCore G (v _ (mem_erase.mpr
    ⟨ne,mem_image_of_mem g ((commonMem G).mp zc).1⟩))
  have k : B ⊆ carrier G W Q z g := by
    intro y i
    obtain ⟨m,n⟩ := mem_filter.mp (b i)
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,n⟩
  exact ⟨_,a.trans l,_,subset_inter (b.trans (filter_subset _ _)) (k.trans r),
    fun _ i _ j => s _ (a i) _ (a j),fun _ i _ j => t _ (k i) _ (k j),c⟩

def Pattern (W Q : Finset V) (h : V) (E : Finset V) :=
  ∃ g : V → ℕ, ((common G W Q).image g).card = 5 ∧ fibre G W Q h g = E ∧
    (∀ x ∈ common G W Q, Pack G W Q (fibre G W Q x g)) ∧
    ∀ x ∈ common G W Q, ∀ y ∈ common G W Q, g y ≠ g x →
      Link G W Q (fibre G W Q x g) (fibre G W Q y g)

theorem patternOf (rank : rk G W = 8) (q : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) (p : Paint G W Q g)
    (hc : h ∈ common G W Q) : Pattern G W Q h (fibre G W Q h g) := by
  obtain ⟨C,w,_⟩ := repin G rank cap q hc p.1 p.2
  refine ⟨g,?_,rfl,fun _ m => packing G rank q cap p m,
    fun _ i _ j n => pairLink G rank q cap p i j n⟩
  apply le_antisymm ((card_le_card (image_mono g (show common G W Q ⊆ W \ Q from
    fun _ k => ((commonMem G).mp k).1))).trans p.2)
  rw [← w.size,← w.full]
  exact card_le_card (image_mono g w.inside)

theorem conflict (c : Core G Q X Y) (a : X ⊆ rest G W Q) (b : Y ⊆ rest G W Q)
    (v : Miss G W Q m) :
    ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y ∧ m x = m y := by
  by_contra! n
  apply c.1.1
  refine ⟨m,fun y i => v y (mem_sdiff.mp (b i)).1 (mem_sdiff.mp (b i)).2,
    fun x j => ⟨m x,v x (mem_sdiff.mp (a j)).1 (mem_sdiff.mp (a j)).2,?_⟩⟩
  exact fun y i e => Ne.symm (n x j y i e)

variable (d : Scene G W h b u f S L)
include d

theorem meetsBase (q : Q ∈ L) (a : X ⊆ rest G W Q) (b₁ : Y ⊆ rest G W Q)
    (c : Core G Q X Y) (v : Fits G W Q h b u f S m) :
    ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y ∧ m x = m y ∧
      (x ∈ tails G W Q h b u f S ∨ x = b ∨ x = u ∨
       y ∈ tails G W Q h b u f S ∨ y = b ∨ y = u) := by
  obtain ⟨x,i,y,j,e,r⟩ := conflict G c a b₁ v.1
  refine ⟨x,i,y,j,e,r,?_⟩
  rcases splitRest G d q (a i) with l|l|l|l
  · exact .inl l
  · exact .inr (.inl l)
  · exact .inr (.inr (.inl l))
  right;right;right
  rcases splitRest G d q (b₁ j) with k|k|k|k
  · exact .inl k
  · exact .inr (.inl k)
  · exact .inr (.inr k)
  exact False.elim (noInner G d v l k e r)

theorem rejectPatterns (rank : rk G W = 8) (q : Q ∈ L)
    (bad : ∀ E ⊆ common G W Q, h ∈ E → E.card + 4 ≤ (common G W Q).card →
      ¬ Pattern G W Q h E) : feasible G W Q = ∅ := by
  classical
  by_contra no
  obtain ⟨B,i⟩ := nonempty_iff_ne_empty.mpr no
  obtain ⟨g,w⟩ := witnessOf G i
  have t := (d.sd Q q).1
  have j := anchorMem G d q
  obtain ⟨C,l,k,_⟩ := repin G rank d.cap t j w.proper w.size.le
  have a := volume G l k
  exact bad (fibre G W Q h g) (filter_subset _ _) (mem_filter.mpr ⟨j,rfl⟩) (by unfold fibre;omega)
    (patternOf G rank t d.cap ⟨w.proper,w.size.le⟩ j)

theorem five (rank : rk G W = 8) (q : Q ∈ L) (small : (common G W Q).card = 5)
    (no : ¬ Pattern G W Q h {h}) : feasible G W Q = ∅ := by
  apply rejectPatterns G d rank q
  intro E _ i v
  rw [eq_of_subset_of_card_le (singleton_subset_iff.mpr i)
    (by rw [card_singleton];omega) |>.symm]
  exact no

theorem forcedPattern (rank : rk G W = 8) (q : Q ∈ L) (e : pins G W Q h = {B}) :
    Pattern G W Q h (common G W Q \ B.erase h) := by
  classical
  have pin : B ∈ pins G W Q h := by rw [e];simp
  obtain ⟨i,j⟩ := mem_filter.mp pin
  obtain ⟨g,w⟩ := witnessOf G i
  have p : Paint G W Q g := ⟨w.proper,w.size.le⟩
  have fr := fixed G rank d.cap (d.sd Q q).1 e
  have eq : fibre G W Q h g = common G W Q \ B.erase h := by
    ext x
    simp only [fibre,mem_filter,mem_sdiff,mem_erase]
    constructor
    · rintro ⟨l,k⟩
      exact ⟨l,fun t => t.1 (Plateau.injective G w t.2 j k)⟩
    rintro ⟨l,r⟩
    by_cases a : x = h
    · exact ⟨l,congrArg g a⟩
    exact ⟨l,(fr _ p).2 _ l fun n => r ⟨a,n⟩⟩
  rw [← eq]
  exact patternOf G rank (d.sd Q q).1 d.cap p (anchorMem G d q)

def Boost (W : Finset V) (h b u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (L : Finset (Finset V)) (Q : Finset V) :=
  Trigger G W h b u f S L Q ∨
  ∀ A ∈ blocks G W h b u f S L Q, ¬ Pattern G W Q h (common G W Q \ A)

theorem more (rank : rk G W = 8) (ok : Ready G W h L) (q : Q ∈ L)
    (a : Boost G W h b u f S L Q) : 2 ≤ (pins G W Q h).card := by
  rcases a with l|l
  · exact triggerSecond G d rank ok q l
  obtain ⟨B,i⟩ := ok _ q
  by_contra! low
  have e := (eq_of_subset_of_card_le (singleton_subset_iff.mpr i)
    (by rw [card_singleton];omega)).symm
  exact l _ (complete G d q i) (forcedPattern G d rank q e)

theorem bySize (rank : rk G W = 8) (ok : Ready G W h L) (q : Q ∈ L)
    (a : ∀ E ⊆ common G W Q, h ∈ E → Pattern G W Q h E →
      n + 4 + E.card ≤ (common G W Q).card) : Credit G W Q h b u n := by
  classical
  obtain ⟨B,i⟩ := ok _ q
  obtain ⟨g,w⟩ := witnessOf G (mem_filter.mp i).1
  have p : Paint G W Q g := ⟨w.proper,w.size.le⟩
  have t := (d.sd Q q).1
  have j := anchorMem G d q
  exact paid G rank d.cap t j p (a (fibre G W Q h g) (filter_subset _ _)
    (mem_filter.mpr ⟨j,rfl⟩) (patternOf G rank t d.cap p j))

theorem newSlack {K₀ : Finset (Finset V)} (rank : rk G W = 8) (j : J ⊆ L) (k : K₀ ⊆ J)
    (tr : ∀ Q ∈ K₀, Boost G W h b u f S L Q) (pos : 1 ≤ p)
    (low : top J (domain G W h b u f S L J) 4 p - need J < K₀.card ∨
      (K₀.Nonempty ∧ top J (domain G W h b u f S L J) 4 p - need J < p)) :
    ∃ Q ∈ L, feasible G W Q = ∅ := by
  by_contra! no
  have ok := ready G d rank no
  obtain ⟨_,_,_,z⟩ := coherent G d ok
  have i := z J j p pos
  have sub : K₀ ⊆ multiple G W h J :=
    fun Q q => mem_filter.mpr ⟨k q,more G d rank ok (j (k q)) (tr Q q)⟩
  have l := card_le_card sub
  rcases low with a|⟨b,a⟩
  · omega
  rw [noSecond G d j pos a ok,card_empty] at l
  have := card_pos.mpr b
  omega

theorem newCeilings (rank : rk G W = 8) (big : 22 ≤ L.card) (j : J ⊆ L)
    (tr : ∀ Q ∈ J, Boost G W h b u f S L Q)
    (low : ceilingSum G W h b u f S L (powersetCard 3 (region G W h L)) ≤ 87 + 3*J.card ∨
      ceilingSum G W h b u f S L (quiet G W h b u f S L) ≤ 65 + 2*J.card ∨
      ceilingSum G W h b u f S L
        (quiet G W h b u f S L ∩ quiet G W h u b f S L) ≤ 43 + J.card) :
    ∃ Q ∈ L, 6 ≤ rk G (W \ Q) := by
  by_cases ok : ∀ Q ∈ L, (feasible G W Q).Nonempty
  · exact adjusted G d rank big (card_le_card (show J ⊆ multiple G W h L from fun Q q => mem_filter.mpr ⟨j q,more G d rank (ready G d rank ok) (j q) (tr Q q)⟩)) low
  obtain ⟨Q,q,e⟩ := not_forall.mp ok |>.imp fun _ k => not_forall.mp k
  exact (alternative G rank d.cap (h:=h)
    (fun Q q => ⟨(d.sd Q q).1,anchorMem G d q⟩) big).mp (Or.inl ⟨Q,q,e⟩)

theorem newFloor (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (fl : Floor G W (common G W {h,b}).card) (big : 22 ≤ L.card)
    (j : J ⊆ L) (tr : ∀ Q ∈ J, Boost G W h b u f S L Q) :
    504 ≤ subtotal G W {h,b} u f ∧ subtotal G W {h,b} u f ≤ score G W {h,b} u f ∧
    88 + 3 * J.card ≤ total G W h L ∧
    66 + 2 * J.card ≤ reserve G W h b u f S L ∧
    66 + 2 * J.card ≤ reserve G W h u b f S L ∧
    44 + J.card ≤ refuge G W h b u f S L ∧
    ∀ I ⊆ L, ∀ p : ℤ, 1 ≤ p →
      need I + (multiple G W h I).card ≤ top I (domain G W h b u f S L I) 4 p := by
  obtain ⟨x,y,_⟩ := Mixed.simultaneous G d rank ns fl big
  obtain ⟨P,F,w⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have ok := ready G d rank (fun Q i => ⟨_, truePass G w d.cap (d.sd Q i).1⟩)
  obtain ⟨_,_,_,z⟩ := coherent G d ok
  obtain ⟨t,a,b,c⟩ := stronger G d ok
  have k := card_le_card (show J ⊆ multiple G W h L from fun Q q => mem_filter.mpr ⟨j q,more G d rank ok (j q) (tr Q q)⟩)
  exact ⟨x,y,by omega,by omega,by omega,by omega,z⟩



omit d in
omit [Fintype V] in
theorem privateOrTouch (c : Core G Q X Y) (zq : z ∈ Q) :
    (∃ y ∈ Y, G.Adj y z) ∨ ∃ x ∈ X, ∀ v, Name G Q x v → v = z := by
  by_contra! no
  apply c.1.1
  refine ⟨fun _ => z,fun y j => ⟨zq,no.1 y j⟩,fun x i => ?_⟩
  obtain ⟨v,m,n⟩ := no.2 x i
  exact ⟨v,m,fun _ _ _ => n.symm⟩

theorem switched (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (a : x ∈ W) (c : y ∈ W) (e : G.Adj x y) (i : z ∈ W)
    (m : G.Adj x z) (n : G.Adj y z) :
    14 ≤ (common G W {x,y}).card ∧
      ∃ R : Finset (Finset V), 182 ≤ R.card ∧ ∀ T ∈ R, Hit G W {x,y} z T := by
  have kw : ({x,y} : Finset V) ⊆ W := insert_subset a (singleton_subset_iff.mpr c)
  have ck := EdgeHull.pair G e
  have two := card_pair e.ne
  have k : z ∈ common G W {x,y} := by
    rw [commonMem]
    refine ⟨mem_sdiff.mpr ⟨i,by simp [m.ne.symm,n.ne.symm]⟩,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro v (rfl|rfl)
    · exact m.symm
    · exact n.symm
  refine ⟨Fourteen.bound G rank d.cap kw ck two ⟨z,k⟩ ?_,
    Trio.many G rank ns d.cap kw ck two k⟩
  intro t r
  obtain ⟨w,l⟩ := PinnedEdge.triple G kw ck two r
  exact lowOutside G ns w l.ge

theorem coreSwitch (rank : rk G W = 8) (ns : ¬ Split G W 6 3) (q : Q ∈ L)
    (xs : X ⊆ rest G W Q) (ys : Y ⊆ rest G W Q) (c : Core G Q X Y)
    (i : y ∈ Y) :
    ∃ w : V → V, Set.InjOn w {z | Name G Q y z} ∧
    ∀ z, Name G Q y z → w z ∈ X ∧ G.Adj (w z) y ∧ Name G Q (w z) z ∧
      ∀ t ∈ Q, G.Adj (w z) t → G.Adj y t →
        14 ≤ (common G W {w z,y}).card ∧
        ∃ R : Finset (Finset V), 182 ≤ R.card ∧ ∀ T ∈ R, Hit G W {w z,y} t T := by
  obtain ⟨w,m,j⟩ := localHall G c.1 i
  refine ⟨w,j,fun z h₁ => ?_⟩
  obtain ⟨k,e,n⟩ := m z h₁
  exact ⟨k,e,n,fun t l => switched G d rank ns
    (mem_sdiff.mp (mem_sdiff.mp (xs k)).1).1
    (mem_sdiff.mp (mem_sdiff.mp (ys i)).1).1 e ((d.sd Q q).1.1 l)⟩
#print axioms boundary
#print axioms project
#print axioms budget
#print axioms outsideSub
#print axioms criterion
#print axioms shrinkSafe
#print axioms flipSafe
#print axioms extract
#print axioms transversal
#print axioms reduceCore
#print axioms isolate
#print axioms localHall
#print axioms actual
#print axioms packing
#print axioms singleCover
#print axioms pairLink
#print axioms patternOf
#print axioms conflict
#print axioms meetsBase
#print axioms rejectPatterns
#print axioms five
#print axioms forcedPattern
#print axioms more
#print axioms bySize
#print axioms newSlack
#print axioms newCeilings
#print axioms newFloor
#print axioms privateOrTouch
#print axioms switched
#print axioms coreSwitch
end E628.Fibre
