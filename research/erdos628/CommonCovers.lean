import TightPalette
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


def outsideTwo (W : Finset V) (h b u : V) (f : V → Fin 5) (S : Finset (Fin 5)) :=
  ((W \ {h,b}).erase u).filter fun x => f x ∉ S

noncomputable def tails (W Q : Finset V) (h b u : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) := outsideTwo W h b u f S \ common G W Q

def Fits (W Q : Finset V) (h b u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (m : V → V) : Prop :=
  Miss G W Q m ∧ m b ≠ m u ∧
  ∀ x ∈ strip W {h,b} u f S, m x ∈ Q ∧ f (m x) = f x

variable (d : Scene G W h b u f S L)
include d

theorem matchRows (q : Q ∈ L) : Q.image f = S := by
  obtain ⟨t,v,_⟩ := d.sd Q q
  have j : Set.InjOn f (Q : Set V) := by
    intro x i y l e
    by_contra n
    exact d.hf _ (inStrip (v i)).1 _ (inStrip (v l)).1 (t.2.1 i l n) e
  apply eq_of_subset_of_card_le
  · intro _ m
    obtain ⟨x,i,rfl⟩ := mem_image.mp m
    exact (inStrip (v i)).2
  rw [card_image_of_injOn j,d.n,t.2.2]

theorem fit (q : Q ∈ L) : ∃ m, Fits G W Q h b u f S m := by
  classical
  obtain ⟨a,miss,e⟩ := distinctMiss G d q
  let X := strip W {h,b} u f S
  have p (x) : ∃ y, x ∈ X → y ∈ Q ∧ f y = f x := by
    by_cases i : x ∈ X
    · obtain ⟨y,j,k⟩ := mem_image.mp (show f x ∈ Q.image f by
        rw [matchRows G d q];exact (inStrip i).2)
      exact ⟨y,fun _ => ⟨j,k⟩⟩
    exact ⟨x,fun j => (i j).elim⟩
  choose r hr using p
  have ob : b ∉ X := fun v => (mem_sdiff.mp (mem_erase.mp (inStrip v).1).2).2 (by simp)
  have ou : u ∉ X := fun v => (mem_erase.mp (inStrip v).1).1 rfl
  refine ⟨fun x => if x ∈ X then r x else a x,?_,?_,?_⟩
  · intro x i o
    by_cases v : x ∈ X
    · simp only [if_pos v]
      obtain ⟨k,l⟩ := hr x v
      exact ⟨k,fun j => d.hf _ (inStrip v).1 _ (inStrip ((d.sd Q q).2.1 k)).1 j l.symm⟩
    simp only [if_neg v]
    exact miss x i o
  · simpa only [if_neg ob,if_neg ou] using e
  intro x i
  simp only [if_pos (show x ∈ X from i)]
  exact hr x i

theorem pairLow : rk G (tails G W Q h b u f S) ≤ 2 := by
  let D := tails G W Q h b u f S
  have out (x) (i : x ∈ D) := mem_filter.mp (mem_sdiff.mp i).1
  have sub : D.image f ⊆ univ \ S := by
    intro _ i
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    exact mem_sdiff.mpr ⟨mem_univ _,(out x j).2⟩
  have a : rk G D ≤ (D.image f).card := TihanyCompression.lower G (c:=f)
    (fun _ i _ j => d.hf _ (out _ i).1 _ (out _ j).1)
  apply (a.trans (card_le_card sub)).trans
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,d.n]


#print axioms matchRows
#print axioms fit
#print axioms pairLow
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


noncomputable def rest (W Q : Finset V) := (W \ Q) \ common G W Q
variable {m : V → V}

noncomputable def arm (W Q : Finset V) (h b u t : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) (m : V → V) := by
  classical
  exact ((strip W {h,b} u f S) ∩ rest G W Q).filter
    fun x => G.Adj t x ∧ m t = m x

variable (d : Scene G W h b u f S L)
include d

theorem splitRest (q : Q ∈ L) (i : x ∈ rest G W Q) :
    x ∈ tails G W Q h b u f S ∨ x = b ∨ x = u ∨ x ∈ strip W {h,b} u f S := by
  obtain ⟨w,n⟩ := mem_sdiff.mp i
  have a : x ≠ h := fun e => n (e.symm ▸ anchorMem G d q)
  by_cases j : x = b
  · exact Or.inr (Or.inl j)
  by_cases k : x = u
  · exact Or.inr (Or.inr (Or.inl k))
  have o : x ∈ W \ ({h,b} : Finset V) := mem_sdiff.mpr ⟨(mem_sdiff.mp w).1,by simp [a,j]⟩
  by_cases v : f x ∈ S
  · exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr
      ⟨o,fun l => (mem_filter.mp l).2.elim k (fun z => z v)⟩)))
  exact Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨k,o⟩,v⟩,n⟩)

theorem tailSub (q : Q ∈ L) : tails G W Q h b u f S ⊆ rest G W Q := by
  intro x i
  obtain ⟨l,n⟩ := mem_sdiff.mp i
  obtain ⟨o,k⟩ := mem_filter.mp l
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_erase.mp o).2).1,
    fun v => k (inStrip ((d.sd Q q).2.1 v)).2⟩,n⟩

theorem noInner (a : Fits G W Q h b u f S m)
    (i : x ∈ strip W {h,b} u f S) (j : y ∈ strip W {h,b} u f S)
    (e : G.Adj x y) : m x ≠ m y := by
  intro r
  exact d.hf x (inStrip i).1 y (inStrip j).1 e
    ((a.2.2 _ i).2.symm.trans ((congrArg f r).trans (a.2.2 _ j).2))

omit d in
theorem armMem {t : V} : x ∈ arm G W Q h b u t f S m ↔
    (x ∈ strip W {h,b} u f S ∧ x ∈ rest G W Q) ∧ G.Adj t x ∧ m t = m x := by
  classical
  simp only [arm,mem_filter,mem_inter]

def EndSet (W Q : Finset V) (h b u t : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) (m : V → V) (A : Finset V) :=
  A = {t} ∨ A = arm G W Q h b u t f S m

theorem endInfo {t : V} (a : Fits G W Q h b u f S m)
    (z : t ∈ rest G W Q) (e : EndSet G W Q h b u t f S m A) :
    A ⊆ rest G W Q ∧ Stable G A ∧
      (∀ x ∈ rest G W Q, x ∈ strip W {h,b} u f S → G.Adj t x → m t = m x →
        t ∈ A ∨ x ∈ A) := by
  rcases e with rfl|rfl
  · exact ⟨singleton_subset_iff.mpr z,by
      intro x i y j
      rw [mem_singleton.mp i,mem_singleton.mp j]
      exact fun l => l.ne rfl,fun _ _ _ _ _ => Or.inl (mem_singleton_self _)⟩
  refine ⟨fun _ i => ((armMem G).mp i).1.2,?_,fun _ i j k l =>
    Or.inr ((armMem G).mpr ⟨⟨j,i⟩,k,l⟩)⟩
  intro x i y j l
  obtain ⟨⟨v,_⟩,_,o⟩ := (armMem G).mp i
  obtain ⟨⟨w,_⟩,_,p⟩ := (armMem G).mp j
  exact noInner G d a v w l (o.symm.trans p)

theorem endRest (q : Q ∈ L) : b ∈ rest G W Q :=
  mem_sdiff.mpr ⟨outsideQ G d q,noCommon G d q⟩


#print axioms splitRest
#print axioms tailSub
#print axioms noInner
#print axioms armMem
#print axioms endInfo
#print axioms endRest
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


variable {m : V → V}

omit [Fintype V] in
theorem mergeStable (s : Stable G A) (t : Stable G B)
    (no : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : Stable G (A ∪ B) := by
  intro x i y j e
  rcases mem_union.mp i with v|v <;> rcases mem_union.mp j with w|w
  · exact s _ v _ w e
  · exact no _ v _ w e
  · exact no _ w _ v e.symm
  exact t _ v _ w e

variable (d : Scene G W h b u f S L)
include d

theorem fourWays (q : Q ∈ L) (a : Fits G W Q h b u f S m)
    (l : EndSet G W Q h b u b f S m A) (r : EndSet G W Q h b u u f S m B) :
    Cover G W Q m (tails G W Q h b u f S ∪ (A ∪ B)) := by
  obtain ⟨al,_,bl⟩ := endInfo G d a (endRest G d q) l
  obtain ⟨ar,_,br⟩ := endInfo G d a (endRest G (pivot G d) q) r
  let C := tails G W Q h b u f S ∪ (A ∪ B)
  refine ⟨union_subset (tailSub G d q) (union_subset al ar),?_⟩
  intro x i y j e v
  by_contra! k
  have left (x y) (i : x ∈ rest G W Q) (j : y ∈ rest G W Q)
      (e : G.Adj x y) (v : m x = m y) (nx : x ∉ C) (ny : y ∉ C) :
      x ∈ strip W {h,b} u f S := by
    have n : y ∉ tails G W Q h b u f S := fun z => ny (mem_union_left _ z)
    rcases splitRest G d q i with z|rfl|rfl|z
    · exact (nx (mem_union_left _ z)).elim
    · rcases (splitRest G d q j).resolve_left n with rfl|rfl|w
      · exact (e.ne rfl).elim
      · exact (a.2.1 v).elim
      rcases bl _ j w e v with p|p
      · exact (nx (mem_union_right _ (mem_union_left _ p))).elim
      exact (ny (mem_union_right _ (mem_union_left _ p))).elim
    · rcases (splitRest G d q j).resolve_left n with rfl|rfl|w
      · exact (a.2.1 v.symm).elim
      · exact (e.ne rfl).elim
      rcases br _ j w e v with p|p
      · exact (nx (mem_union_right _ (mem_union_right _ p))).elim
      exact (ny (mem_union_right _ (mem_union_right _ p))).elim
    exact z
  exact noInner G d a (left _ _ i j e v k.1 k.2) (left _ _ j i e.symm v.symm k.2 k.1) e v

theorem optimum (rank : rk G W = 8) (q : Q ∈ L) (a : Fits G W Q h b u f S m)
    (l : EndSet G W Q h b u b f S m A) (r : EndSet G W Q h b u u f S m B) :
    let Y := tails G W Q h b u f S
    rk G (Y ∪ (A ∪ B)) = 4 ∧ rk G Y = 2 ∧ rk G (A ∪ B) = 2 ∧
    ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
  intro Y
  have c := fourWays G d q a l r
  have low := coverRank G rank (d.sd Q q).1 d.cap a.1 c
  have st := (endInfo G d a (endRest G d q) l).2.1
  have st' := (endInfo G d a (endRest G (pivot G d) q) r).2.1
  have upper := runion G Y (A ∪ B)
  have upper' := runion G A B
  have i := stableLow G st
  have j := stableLow G st'
  have t : rk G Y ≤ 2 := pairLow G d
  change 4 ≤ rk G (Y ∪ (A ∪ B)) at low
  refine ⟨by omega,by omega,by omega,?_⟩
  by_contra! no
  have := stableLow G (mergeStable G st st' no)
  omega

theorem simultaneous (rank : rk G W = 8) :
    ∃ M : Finset V → V → V, ∀ Q ∈ L, Fits G W Q h b u f S (M Q) ∧
      ∀ A B, EndSet G W Q h b u b f S (M Q) A → EndSet G W Q h b u u f S (M Q) B →
      let C := tails G W Q h b u f S ∪ (A ∪ B)
      Cover G W Q (M Q) C ∧ rk G C = 4 ∧ (∀ m D, Miss G W Q m → Cover G W Q m D →
        rk G C ≤ rk G D) ∧ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
  classical
  have : Nonempty (V → V) := ⟨id⟩
  choose! M v using (fun Q q => fit G d (Q:=Q) q)
  refine ⟨M,fun Q q => ⟨v Q q,?_⟩⟩
  intro A B l r C
  obtain ⟨e,_,_,t⟩ := optimum G d rank q (v Q q) l r
  exact ⟨fourWays G d q (v Q q) l r,e,fun _ _ p c =>
    e.le.trans (coverRank G rank (d.sd Q q).1 d.cap p c),t⟩


#print axioms mergeStable
#print axioms fourWays
#print axioms optimum
#print axioms simultaneous
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


variable {m : V → V}

/-- At the first return to colour g h outside P, the conflict must
touch a neighbour of the g h fibre of P. -/
theorem firstEdge (rank : rk G W = 8) (q : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) (p : Paint G W Q g)
    (hc : h ∈ common G W Q) {s : ℕ} (is' : s ∈ (W \ Q).image g)
    (ne : s ≠ g h) {m : V → V} (miss : Miss G W Q m) :
    ∃ y ∈ rest G W Q, g y = s ∧ (∃ z ∈ common G W Q, g z = g h ∧ G.Adj z y) ∧
      ∃ x ∈ rest G W Q, g x = g h ∧ G.Adj x y ∧ m x = m y := by
  classical
  let R := fun y => (y ∈ common G W Q ∧ g y = g h) ∨
    (g y = s ∧ ∃ z ∈ common G W Q, g z = g h ∧ G.Adj z y)
  have st := Ink.stable G q.1 q.2.1 q.2.2 cap
  by_contra no
  have cl : ∀ x y, R x → Arc G (W \ Q) g (g h) s m x y → R y := by
    rintro x y (⟨i,j⟩|⟨i,z,l,k,a⟩) ⟨xd,yd,e,t|t⟩
    · exact Or.inr ⟨t.2,x,i,j,e⟩
    · exact (ne (t.1.symm.trans j)).elim
    · exact (ne (i.symm.trans t.1)).elim
    by_cases c : y ∈ common G W Q
    · exact Or.inl ⟨c,t.2.1⟩
    exact (no ⟨x,mem_sdiff.mpr ⟨xd,fun r => st _ l _ r a⟩,i,⟨z,l,k,a⟩,
      y,mem_sdiff.mpr ⟨yd,c⟩,t.2.1,e.symm,t.2.2.symm⟩).elim
  obtain ⟨y,v,l,t⟩ := Plateau.cut G rank q.2.2 p (mem_image_of_mem g ((commonMem G).mp hc).1)
    is' ne.symm miss R (fun _ i j => Or.inl ⟨i,j⟩) cl
  rcases t with k|⟨_,z,i,_,e⟩
  · exact ne (l.symm.trans k.2)
  exact st _ i _ v e

/-- Possible opposite endpoints of conflicts meeting one stable colour class. -/
noncomputable def oppositeEnds (W Q E X : Finset V) (m : V → V) := by
  classical
  exact (rest G W Q).filter fun y => (∃ z ∈ E, G.Adj z y) ∧ ∃ x ∈ X, G.Adj x y ∧ m x = m y

/-- Any monochromatic E in the common neighbourhood needs a stable set
of carriers outside it for every assignment. No deletion solver appears. -/
def Pass (W Q E : Finset V) : Prop :=
  ∃ X ⊆ rest G W Q, Stable G (E ∪ X) ∧
    ∀ m : V → V, Miss G W Q m → 4 ≤ (oppositeEnds G W Q E X m).card

theorem testMono (rank : rk G W = 8) (t : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) (p : Paint G W Q g)
    (hc : h ∈ common G W Q) (sub : A ⊆ common G W Q)
    (eq : ∀ x ∈ A, g x = g h) (all : ∀ x ∈ common G W Q, g x = g h → x ∈ A) : Pass G W Q A := by
  classical
  let X := (rest G W Q).filter fun x => g x = g h
  have loc (x) (j : x ∈ A ∪ X) : x ∈ W \ Q ∧ g x = g h := by
    rcases mem_union.mp j with v|v
    · exact ⟨((commonMem G).mp (sub v)).1,eq x v⟩
    exact ⟨(mem_sdiff.mp (mem_filter.mp v).1).1,(mem_filter.mp v).2⟩
  refine ⟨X,filter_subset _ _,?_,?_⟩
  · intro x i y j e
    exact p.1 _ (loc x i).1 _ (loc y j).1 e ((loc x i).2.trans (loc y j).2.symm)
  intro m a
  have hi := mem_image_of_mem g ((commonMem G).mp hc).1
  have z : ((W \ Q).image g).erase (g h) ⊆ (oppositeEnds G W Q A X m).image g := by
    intro s i
    obtain ⟨ne,k⟩ := mem_erase.mp i
    obtain ⟨y,v,l,⟨z,j,d,c⟩,x,w,r,b,e⟩ := firstEdge G rank t cap p hc k ne a
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨v,⟨z,all z j d,c⟩,x,mem_filter.mpr ⟨w,r⟩,b,e⟩,l⟩
  have k := (card_le_card z).trans card_image_le
  rw [card_erase_of_mem hi,(Cross.allLabels G (s:=5) rank t.1 t.2.1 t.2.2 p.1 p.2).1] at k
  exact k

noncomputable def room (W Q : Finset V) (h : V) := by
  classical
  exact (((common G W Q).powerset.filter fun E => h ∈ E ∧ Pass G W Q E).sup
    fun E => E.card)

noncomputable def excess (W Q : Finset V) (h : V) :=
  (common G W Q).card - room G W Q h - 4

theorem monoBound (rank : rk G W = 8) (t : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) (p : Paint G W Q g)
    (hc : h ∈ common G W Q) :
    ((common G W Q).filter fun x => g x = g h).card ≤ room G W Q h := by
  classical
  unfold room
  apply le_sup (f:=fun E : Finset V => E.card)
  exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_filter.mpr ⟨hc,rfl⟩,
    testMono G rank t cap p hc (filter_subset _ _) (fun _ i => (mem_filter.mp i).2)
      (fun _ i e => mem_filter.mpr ⟨i,e⟩)⟩


#print axioms firstEdge
#print axioms testMono
#print axioms monoBound
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


noncomputable def fresh (W Q B : Finset V) (h : V) (g : V → ℕ) :=
  (common G W Q \ B).filter fun x => g x ≠ g h

theorem volume (w : Witness G W Q B g) (hb : h ∈ B) :
    (fresh G W Q B h g).card + 4 +
      ((common G W Q).filter fun x => g x = g h).card = (common G W Q).card := by
  let U := (common G W Q).filter fun x => g x ≠ g h
  have s : B.erase h ⊆ U := by
    intro x a
    obtain ⟨l,m⟩ := mem_erase.mp a
    exact mem_filter.mpr ⟨w.inside m,fun i => l (Plateau.injective G w m hb i)⟩
  have e : fresh G W Q B h g = U \ B.erase h := by
    ext x
    simp only [fresh,U,mem_filter,mem_sdiff,mem_erase]
    constructor
    · exact fun v => ⟨⟨v.1.1,v.2⟩,fun t => v.1.2 t.2⟩
    exact fun v => ⟨⟨v.1.1,fun t => v.2 ⟨fun l => v.1.2 (congrArg g l),t⟩⟩,v.1.2⟩
  have a := card_le_card s
  have k := card_filter_add_card_filter_not (s:=common G W Q) (fun x => g x = g h)
  change _ + U.card = _ at k
  rw [e,card_sdiff_of_subset s]
  rw [card_erase_of_mem hb,w.count] at a ⊢
  omega

theorem replaceOne (t : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (w : Witness G W Q B g) (hb : h ∈ B) (o : x ∈ fresh G W Q B h g) :
    ∃ C ∈ pins G W Q h, C ≠ B ∧ C ⊆ insert x B := by
  obtain ⟨j,ne⟩ := mem_filter.mp o
  obtain ⟨m,nx⟩ := mem_sdiff.mp j
  let D := B.filter fun y => g y ≠ g x
  have e : D.image g = ((W \ Q).image g).erase (g x) := by
    rw [← w.full]
    ext v
    simp only [mem_image,mem_erase,mem_filter,D]
    constructor
    · rintro ⟨z,⟨a,b⟩,rfl⟩
      exact ⟨b,z,a,rfl⟩
    rintro ⟨a,z,b,rfl⟩
    exact ⟨z,⟨b,a⟩,rfl⟩
  have v := mem_image_of_mem g ((commonMem G).mp m).1
  have di : Set.InjOn g (D : Set V) :=
    fun _ i _ k => Plateau.injective G w (mem_filter.mp i).1 (mem_filter.mp k).1
  have no : x ∉ D := fun i => (mem_filter.mp i).2 rfl
  have ww : Witness G W Q (insert x D) g := by
    refine ⟨insert_subset m ((filter_subset _ _).trans w.inside),?_,w.proper,w.size,?_⟩
    · rw [card_insert_of_notMem no,← card_image_of_injOn di,e,card_erase_of_mem v,w.size]
    rw [image_insert,e,insert_erase v]
  exact ⟨_,mem_filter.mpr ⟨fromWitness G cap t ww,
    mem_insert_of_mem (mem_filter.mpr ⟨hb,ne.symm⟩)⟩,fun l => nx (l ▸ mem_insert_self x D),
    insert_subset_insert x (filter_subset _ _)⟩


#print axioms volume
#print axioms replaceOne
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


def layer (K : Finset (Finset V)) (D : Finset V) := K.filter fun T => T ⊆ D

theorem linear (pos : 1 ≤ n) (s : BaseCost G W h L J n) (q : Q ∈ L) (p : B ∈ pins G W Q h)
    (off : ∀ x ∈ X, x ∉ B)
    (r : ∀ x ∈ X, ∃ C ∈ pins G W Q h, C ≠ B ∧ C ⊆ insert x B) :
    n + (n-1)*X.card ≤ (layer (row G W h L J Q) (B ∪ X)).card := by
  induction X using Finset.induction_on with
  | empty =>
    simpa only [card_empty,Nat.mul_zero,Nat.add_zero] using
      (s Q q B p).trans (card_le_card (show part J h B ⊆
        layer (row G W h L J Q) (B ∪ ∅) from fun _ i =>
          mem_filter.mpr ⟨partRow G q p i,((mem_powersetCard.mp
            (mem_inter.mp i).2).1.trans (erase_subset _ _)).trans subset_union_left⟩))
  | @insert x E nx ih =>
    have old := ih (fun _ i => off _ (mem_insert_of_mem i))
      (fun _ i => r _ (mem_insert_of_mem i))
    obtain ⟨C,c,ne,sub⟩ := r x (mem_insert_self _ _)
    let D := layer (row G W h L J Q) (B ∪ E)
    have xt : x ∉ B ∪ E := fun i => (mem_union.mp i).elim (off x (mem_insert_self _ _)) nx
    have bound : (D ∩ part J h C).card ≤ 1 := by
      apply le_trans _ (overlapOne G (J:=J) q p c ne.symm)
      apply card_le_card
      intro A a
      obtain ⟨i,j⟩ := mem_inter.mp a
      obtain ⟨l,k⟩ := mem_inter.mp j
      obtain ⟨m,b⟩ := mem_powersetCard.mp k
      refine mem_inter.mpr ⟨mem_inter.mpr ⟨l,mem_powersetCard.mpr ⟨?_,b⟩⟩,j⟩
      intro y t
      obtain ⟨f,v⟩ := mem_erase.mp (m t)
      refine mem_erase.mpr ⟨f,?_⟩
      rcases mem_insert.mp (sub v) with e|e
      · exact (xt (e ▸ (mem_filter.mp i).2 t)).elim
      exact e
    have step : D ∪ part J h C ⊆ layer (row G W h L J Q) (B ∪ insert x E) := by
      intro A i
      rcases mem_union.mp i with a|a
      · obtain ⟨v,l⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨v,l.trans (union_subset_union (Subset.refl _) (subset_insert _ _))⟩
      refine mem_filter.mpr ⟨partRow G q c a,?_⟩
      have j := ((mem_powersetCard.mp (mem_inter.mp a).2).1.trans (erase_subset _ _)).trans sub
      exact j.trans (insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left)
    have i := card_le_card step
    have k := card_union_add_card_inter D (part J h C)
    have j := s _ q _ c
    change _ ≤ D.card at old
    rw [card_insert_of_notMem nx,Nat.mul_succ]
    omega


#print axioms linear
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


def Credit (W Q : Finset V) (h b u : V) (n : ℕ) : Prop :=
  n ≤ excess G W Q h ∨
  (∃ B g, Witness G W Q B g ∧ h ∈ B ∧ n ≤ (fresh G W Q B h g).card) ∨
  (n ≤ 1 ∧ (Gap G W Q h b u ∨ Gap G W Q h u b ∨ 2 ≤ (pins G W Q h).card))

variable {r : ℕ} (d : Scene G W h b u f S L)
include d

theorem realize (rank : rk G W = 8) (q : Q ∈ L) (ok : Ready G W h L)
    (v : Credit G W Q h b u r) :
    (∃ B g, Witness G W Q B g ∧ h ∈ B ∧ r ≤ (fresh G W Q B h g).card) ∨
      (r ≤ 1 ∧ 2 ≤ (pins G W Q h).card) := by
  rcases v with e|e|⟨k,l⟩
  · obtain ⟨B,p⟩ := ok Q q
    obtain ⟨i,j⟩ := mem_filter.mp p
    obtain ⟨g,w⟩ := witnessOf G i
    have l := monoBound G rank (d.sd Q q).1 d.cap ⟨w.proper,w.size.le⟩ (w.inside j)
    have a := volume G w j
    exact Or.inl ⟨B,g,w,j,by unfold excess at e;omega⟩
  · exact Or.inl e
  right
  refine ⟨k,?_⟩
  rcases l with t|t|t
  · exact (mem_filter.mp (second G d rank q t)).2
  · exact (mem_filter.mp (second G (pivot G d) rank q t)).2
  exact t

theorem places (rank : rk G W = 8) (ok : Ready G W h L)
    {a : Finset V → ℕ} (v : ∀ Q ∈ L, Credit G W Q h b u (a Q)) :
    (L.filter fun Q => 0 < a Q).card ≤ (multiple G W h L).card := by
  apply card_le_card
  intro Q i
  obtain ⟨q,l⟩ := mem_filter.mp i
  refine mem_filter.mpr ⟨q,?_⟩
  rcases realize G d rank q ok (v _ q) with ⟨B,g,w,j,e⟩|⟨_,e⟩
  · obtain ⟨x,t⟩ := card_pos.mp (l.trans_le e)
    obtain ⟨C,c,m,_⟩ := replaceOne G (d.sd Q q).1 d.cap w j t
    exact one_lt_card.mpr ⟨C,c,B,mem_filter.mpr ⟨fromWitness G d.cap (d.sd Q q).1 w,j⟩,m⟩
  exact e

theorem price (rank : rk G W = 8) (q : Q ∈ L) (ok : Ready G W h L)
    (v : Credit G W Q h b u r) (s : BaseCost G W h L J n) (pos : 1 ≤ n) :
    n + (n-1)*r ≤ (row G W h L J Q).card := by
  rcases realize G d rank q ok v with ⟨B,g,w,j,e⟩|⟨l,m⟩
  · have p : B ∈ pins G W Q h := mem_filter.mpr ⟨fromWitness G d.cap (d.sd Q q).1 w,j⟩
    have l := linear G (X:=fresh G W Q B h g) pos s q p
      (fun _ i => (mem_sdiff.mp (mem_filter.mp i).1).2)
      (fun _ i => replaceOne G (d.sd Q q).1 d.cap w j i)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) n).trans
      (l.trans (card_le_card (filter_subset _ _)))
  have c := twoPrice G s q m
  have t := Nat.mul_le_mul_left (n-1) l
  rw [Nat.mul_one] at t
  omega


#print axioms realize
#print axioms places
#print axioms price
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


variable {r t : ℕ}

theorem paid (rank : rk G W = 8) (cap : ∀ R ⊆ W, G.IsClique (R : Set V) → R.card ≤ 4)
    (q : Target G W 3 Q) (hc : h ∈ common G W Q) (p : Paint G W Q g)
    (low : r + 4 + ((common G W Q).filter fun x => g x = g h).card ≤ (common G W Q).card) :
    Credit G W Q h b u r := by
  obtain ⟨B,w,i,_⟩ := repin G rank cap q hc p.1 p.2
  have a := volume G w i
  exact Or.inr (Or.inl ⟨B,g,w,i,by omega⟩)

omit [Fintype V] [DecidableEq V] in
theorem splitCount (T : Finset V) (R : V → Prop) [DecidablePred R] (g : V → ℕ) (t : ℕ) :
    (T.filter fun x => g x = t).card =
      ((T.filter R).filter fun x => g x = t).card +
      ((T.filter fun x => ¬ R x).filter fun x => g x = t).card := by
  rw [filter_comm R,filter_comm (fun x => ¬ R x),card_filter_add_card_filter_not]

theorem swing (rank : rk G W = 8) (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (q : Target G W 3 Q) (hc : h ∈ common G W Q) (p : Paint G W Q g)
    (it : t ∈ (W \ Q).image g) (R : V → Prop) [DecidablePred R] (out : ¬ R h)
    (col : ∀ x, R x → g x = g h ∨ g x = t)
    (cl : ∀ x y, R x → Kempe.Step G (W \ Q) g (g h) t x y → R y)
    (low : r + 4 + ((common G W Q).filter fun x => g x = g h).card +
      (((common G W Q).filter R).filter fun x => g x = t).card ≤
      (common G W Q).card + (((common G W Q).filter R).filter fun x => g x = g h).card) :
    Credit G W Q h b u r := by
  let v := fun x => if R x then Equiv.swap (g h) t (g x) else g x
  have pv : Paint G W Q v := by
    obtain ⟨j,k⟩ := Kempe.switch G p.1 (mem_image_of_mem g ((commonMem G).mp hc).1) it R col cl
    exact ⟨j,(card_le_card k).trans p.2⟩
  apply paid G rank cap q hc pv
  let T := common G W Q
  have a : ((T.filter R).filter fun x => v x = v h) =
      ((T.filter R).filter fun x => g x = t) := by
    apply filter_congr
    intro x i
    have j := (mem_filter.mp i).2
    change R x at j
    simp only [v,if_pos j,if_neg out]
    exact ⟨fun e => (Equiv.swap (g h) t).injective (e.trans (Equiv.swap_apply_right _ _).symm),
      fun e => by rw [e,Equiv.swap_apply_right]⟩
  have c : ((T.filter fun x => ¬ R x).filter fun x => v x = v h) =
      ((T.filter fun x => ¬ R x).filter fun x => g x = g h) := by
    apply filter_congr
    intro x i
    simp only [v,if_neg (mem_filter.mp i).2,if_neg out]
  change _ + (T.filter fun x => v x = v h).card ≤ T.card
  rw [splitCount T R v,a,c]
  rw [splitCount T R g] at low
  unfold T at *
  omega


#print axioms paid
#print axioms splitCount
#print axioms swing
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


/-- A complete cut is constant on the complement of any tight triangle. -/
theorem side (rank : rk G W = 8) (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (q : Target G W 3 Q) (p : Paint G W Q g) (c : V → Bool)
    (cut : ∀ x ∈ W, ∀ y ∈ W, c x ≠ c y → G.Adj x y)
    (i : x ∈ W \ Q) (j : y ∈ W \ Q) : c x = c y := by
  have e := (Cross.allLabels G (s:=5) rank q.1 q.2.1 q.2.2 p.1 p.2).2
  have loc (a) (l : a ∈ W \ Q) : ∃ z ∈ common G W Q, c a = c z := by
    obtain ⟨z,k,r⟩ := mem_image.mp (show g a ∈ (common G W Q).image g by
      rw [e]; exact mem_image_of_mem g l)
    have v := ((commonMem G).mp k).1
    exact ⟨z,k,by
      by_contra no
      exact p.1 _ l _ v (cut _ (mem_sdiff.mp l).1 _ (mem_sdiff.mp v).1 no) r.symm⟩
  obtain ⟨a,l,r⟩ := loc x i
  obtain ⟨b,m,s⟩ := loc y j
  rw [r,s]
  by_contra no
  exact Ink.stable G q.1 q.2.1 q.2.2 cap _ l _ m
    (cut _ (mem_sdiff.mp ((commonMem G).mp l).1).1 _
      (mem_sdiff.mp ((commonMem G).mp m).1).1 no)

theorem noJoin {g' : V → ℕ} (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (q : Target G W 3 Q) (a : Target G W 3 H) (dis : Disjoint Q H)
    (p : Paint G W Q g) (v : Paint G W H g') (c : V → Bool)
    (cut : ∀ x ∈ W, ∀ y ∈ W, c x ≠ c y → G.Adj x y) :
    ∀ x ∈ W, ∀ y ∈ W, c x = c y := by
  have n : ¬ W \ Q ⊆ H := by
    intro s
    have k := (card_image_le (f:=g)).trans (card_le_card s)
    rw [(Cross.allLabels G (s:=5) rank q.1 q.2.1 q.2.2 p.1 p.2).1,a.2.2] at k
    omega
  obtain ⟨z,i,j⟩ := not_subset.mp n
  have l (x) (k : x ∈ W) : c x = c z := by
    by_cases m : x ∈ Q
    · exact side G rank cap a v c cut (mem_sdiff.mpr ⟨k,disjoint_left.mp dis m⟩)
        (mem_sdiff.mpr ⟨(mem_sdiff.mp i).1,j⟩)
    exact side G rank cap q p c cut (mem_sdiff.mpr ⟨k,m⟩) i
  exact fun x k y m => (l x k).trans (l y m).symm


#print axioms side
#print axioms noJoin
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


omit [Fintype V] [DecidableEq V] in
theorem scale (a : Finset V → ℕ) (L : Finset (Finset V)) (n : ℕ) :
    ∑ Q ∈ L, n * a Q = n * ∑ Q ∈ L, a Q := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert x E i ih => rw [sum_insert i,sum_insert i,ih,Nat.mul_add]

variable (d : Scene G W h b u f S L)
include d
variable {a₀ : Finset V → ℕ}

theorem sumPrice (rank : rk G W = 8) (ok : Ready G W h L)
    (v : ∀ Q ∈ L, Credit G W Q h b u (a₀ Q)) (s : BaseCost G W h L J n) (pos : 1 ≤ n) :
    n * L.card + (n-1) * (∑ Q ∈ L, a₀ Q) ≤ weight G W h L J := by
  have l := sum_le_sum fun Q i => price G d rank i ok (v Q i) s pos
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm L.card,scale] at l
  rw [rowSum]
  exact l

theorem tariffs (rank : rk G W = 8) (ok : Ready G W h L)
    (v : ∀ Q ∈ L, Credit G W Q h b u (a₀ Q)) :
    let m := ∑ Q ∈ L, a₀ Q
    4 * L.card + 3 * m ≤ total G W h L ∧
    3 * L.card + 2 * m ≤ reserve G W h b u f S L ∧
    3 * L.card + 2 * m ≤ reserve G W h u b f S L ∧
    2 * L.card + m ≤ refuge G W h b u f S L := by
  intro m
  have r := sumPrice G d rank ok v (bothCost G d) (by decide)
  rw [show 2-1 = 1 from rfl,one_mul] at r
  exact ⟨sumPrice G d rank ok v (allCost G) (by decide),
    sumPrice G d rank ok v (oneCost G d) (by decide),
    sumPrice G d rank ok v (oneCost G (pivot G d)) (by decide),r⟩


#print axioms scale
#print axioms sumPrice
#print axioms tariffs
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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

variable (d : Scene G W h b u f S L)
include d
variable {a₀ : Finset V → ℕ}

theorem deficit (rank : rk G W = 8) (big : 22 ≤ L.card)
    (credit : ∀ Q ∈ L, Credit G W Q h b u (a₀ Q)) (m : n ≤ ∑ Q ∈ L, a₀ Q)
    (low : ceilingSum G W h b u f S L (powersetCard 3 (region G W h L)) ≤ 87 + 3*n ∨
      ceilingSum G W h b u f S L (quiet G W h b u f S L) ≤ 65 + 2*n ∨
      ceilingSum G W h b u f S L
        (quiet G W h b u f S L ∩ quiet G W h u b f S L) ≤ 43 + n) :
    ∃ Q ∈ L, 6 ≤ rk G (W \ Q) := by
  apply (alternative G rank d.cap (h:=h)
    (fun Q q => ⟨(d.sd Q q).1,anchorMem G d q⟩) big).mp
  left
  by_contra! ok
  obtain ⟨t,r,_,v⟩ := tariffs G d rank (ready G d rank ok) credit
  have j : quiet G W h b u f S L ⊆ powersetCard 3 (region G W h L) := filter_subset _ _
  rcases low with a|a|a
  · have l : total G W h L ≤ 87 + 3*n := (Mixed.upper G d (Subset.refl _)).trans a
    omega
  · have l : reserve G W h b u f S L ≤ 65 + 2*n := (Mixed.upper G d j).trans a
    omega
  have l : refuge G W h b u f S L ≤ 43+n :=
    (Mixed.upper G d (inter_subset_left.trans j)).trans a
  omega

theorem joint (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (fl : Floor G W (common G W {h,b}).card) (big : 22 ≤ L.card)
    (credit : ∀ Q ∈ L, Credit G W Q h b u (a₀ Q)) :
    504 ≤ subtotal G W {h,b} u f ∧ subtotal G W {h,b} u f ≤ score G W {h,b} u f ∧
    88 + 3 * (∑ Q ∈ L, a₀ Q) ≤ total G W h L ∧
    66 + 2 * (∑ Q ∈ L, a₀ Q) ≤ reserve G W h b u f S L ∧
    66 + 2 * (∑ Q ∈ L, a₀ Q) ≤ reserve G W h u b f S L ∧
    44 + (∑ Q ∈ L, a₀ Q) ≤ refuge G W h b u f S L := by
  obtain ⟨x,y,_⟩ := Mixed.simultaneous G d rank ns fl big
  obtain ⟨P,F,w⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have ok := ready G d rank (fun Q i => ⟨_, truePass G w d.cap (d.sd Q i).1⟩)
  obtain ⟨t,a,b,c⟩ := tariffs G d rank ok credit
  exact ⟨x,y,by omega,by omega,by omega,by omega⟩



#print axioms deficit
#print axioms joint
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


/-- For fixed labels on X, these vertices cannot avoid a conflict with X. -/
noncomputable def hard (W Q E X : Finset V) (m : V → V) := by
  classical
  exact (rest G W Q).filter fun y => (∃ z ∈ E, G.Adj z y) ∧
    ∀ z ∈ Q, ¬ G.Adj y z → ∃ x ∈ X, G.Adj x y ∧ m x = z

variable {E : Finset V}
theorem minimize (m : V → V) (miss : Miss G W Q m) (st : Stable G X) :
    ∃ a : V → V, Miss G W Q a ∧ (∀ x ∈ X, a x = m x) ∧
      oppositeEnds G W Q E X a = hard G W Q E X m ∧
      ∀ c : V → V, Miss G W Q c → (∀ x ∈ X, c x = m x) →
        hard G W Q E X m ⊆ oppositeEnds G W Q E X c := by
  classical
  have low (c : V → V) (v : Miss G W Q c) (b : ∀ x ∈ X, c x = m x) :
      hard G W Q E X m ⊆ oppositeEnds G W Q E X c := by
    intro y i
    obtain ⟨l,j,k⟩ := mem_filter.mp i
    obtain ⟨o,r⟩ := mem_sdiff.mp l
    obtain ⟨w,t⟩ := v y o r
    obtain ⟨x,p,e,u⟩ := k _ w t
    exact mem_filter.mpr ⟨l,j,x,p,e,(b _ p).trans u⟩
  let free := fun y z => z ∈ Q ∧ ¬ G.Adj y z ∧ ¬ ∃ x ∈ X, G.Adj x y ∧ m x = z
  have pick (y) : ∃ z, (∃ t, free y t) → free y z := by
    by_cases i : ∃ t, free y t
    · exact ⟨_,fun _ => Classical.choose_spec i⟩
    exact ⟨y,fun j => (i j).elim⟩
  choose z k using pick
  let a := fun y => if y ∈ X then m y else if ∃ t, free y t then z y else m y
  have pin (x) (i : x ∈ X) : a x = m x := if_pos i
  have v : Miss G W Q a := by
    intro y l w
    unfold a
    split
    · exact miss _ l w
    split
    · rename_i i
      exact ⟨(k _ i).1,(k _ i).2.1⟩
    exact miss _ l w
  refine ⟨a,v,pin,Subset.antisymm ?_ (low a v pin),low⟩
  intro y l
  obtain ⟨j,r,x,i,e,u⟩ := mem_filter.mp l
  have out : y ∉ X := fun h => st _ i _ h e
  have n : ¬ ∃ t, free y t := by
    intro h
    have eq : a y = z y := by simp only [a,if_neg out,if_pos h]
    exact (k _ h).2.2 ⟨x,i,e,(pin x i).symm.trans (u.trans eq)⟩
  refine mem_filter.mpr ⟨j,r,?_⟩
  intro t w g
  by_contra c
  exact n ⟨t,w,g,c⟩


theorem testHard : Pass G W Q E ↔
    ∃ X ⊆ rest G W Q, Stable G (E ∪ X) ∧
      ∀ m : V → V, Miss G W Q m → 4 ≤ (hard G W Q E X m).card := by
  have st (X : Finset V) (v : Stable G (E ∪ X)) : Stable G X :=
    fun _ i _ j => v _ (mem_union_right _ i) _ (mem_union_right _ j)
  constructor
  · rintro ⟨X,s,v,p⟩
    refine ⟨X,s,v,fun m l => ?_⟩
    obtain ⟨a,j,_,e,_⟩ := minimize G (E:=E) m l (st X v)
    rw [← e]
    exact p _ j
  rintro ⟨X,s,v,p⟩
  refine ⟨X,s,v,fun m l => ?_⟩
  obtain ⟨_,_,_,_,e⟩ := minimize G (E:=E) m l (st X v)
  exact (p _ l).trans (card_le_card (e m l (fun _ _ => rfl)))


#print axioms minimize
#print axioms testHard
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


theorem spectrum (rank : rk G W = 8) (q : Target G W 3 Q)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) (p : Paint G W Q g)
    (hc : h ∈ common G W Q) {m : V → V} (v : Miss G W Q m) :
    let E := (common G W Q).filter fun x => g x = g h
    let D := (rest G W Q).filter fun x => g x = g h
    (hard G W Q E D m).image g = ((W \ Q).image g).erase (g h) := by
  classical
  intro E D
  have dom (x) (i : x ∈ rest G W Q) := (mem_sdiff.mp i).1
  have st : Stable G D := by
    intro x i y j e
    exact p.1 _ (dom _ (mem_filter.mp i).1) _ (dom _ (mem_filter.mp j).1)
      e ((mem_filter.mp i).2.trans (mem_filter.mp j).2.symm)
  obtain ⟨a,w,_,eq,_⟩ := minimize G (E:=E) m v st
  rw [← eq]
  ext s
  constructor
  · intro i
    obtain ⟨y,j,rfl⟩ := mem_image.mp i
    obtain ⟨l,_,x,k,e,_⟩ := mem_filter.mp j
    obtain ⟨o,r⟩ := mem_filter.mp k
    exact mem_erase.mpr ⟨fun t => p.1 _ (dom x o) _ (dom y l) e (r.trans t.symm),
      mem_image_of_mem g (dom y l)⟩
  intro i
  obtain ⟨ne,c⟩ := mem_erase.mp i
  obtain ⟨y,j,e,⟨z,k,r,l⟩,x,o,d,t,u⟩ := firstEdge G rank q cap p hc c ne w
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨j,⟨z,mem_filter.mpr ⟨k,r⟩,l⟩,
    x,mem_filter.mpr ⟨o,d⟩,t,u⟩,e⟩


#print axioms spectrum
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


noncomputable def available (W : Finset V) (h b u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (J : Finset (Finset V)) (Q : Finset V) := by
  classical
  exact J.filter fun A => possible G W h b u f S A Q

/-- A single deficient row is enough, even if other rows have slack. -/
theorem localDeficit {k₀ : ℕ} (d : Scene G W h b u f S L) (rank : rk G W = 8)
    (q : Q ∈ L) (v : Credit G W Q h b u k₀)
    (s : BaseCost G W h L J n) (pos : 1 ≤ n)
    (sub : J ⊆ powersetCard 3 (region G W h L))
    (low : (available G W h b u f S J Q).card < n + (n-1)*k₀) :
    feasible G W Q = ∅ := by
  classical
  by_contra ne
  let K := ({Q} : Finset (Finset V))
  have w : K ⊆ L := singleton_subset_iff.mpr q
  have z : Scene G W h b u f S K := { d with sd := fun _ i => d.sd _ (w i) }
  have ok := ready G z rank (by
    intro R i
    have e : R = Q := mem_singleton.mp i
    exact e.symm ▸ nonempty_iff_ne_empty.mpr ne)
  have qi : Q ∈ K := mem_singleton_self _
  have b' : BaseCost G W h K J n := fun _ i => s _ (w i)
  have a := price G z rank qi ok v b' pos
  apply (not_le_of_gt low) (a.trans (card_le_card ?_))
  intro A i
  obtain ⟨j,l⟩ := mem_filter.mp i
  obtain ⟨o,c⟩ := mem_powersetCard.mp (sub j)
  have r : Q ∈ support G W L (insert h A) := (suppMem G).mpr ⟨q,((suppMem G).mp l).2⟩
  exact mem_filter.mpr ⟨j,admissible G d r o c⟩


#print axioms localDeficit
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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


/-- Project the distance test onto a partial pin, retaining h.
Motivated by the VH01 / DR11 application of the dispersion inequality. -/
def traceOK (W Q A : Finset V) (h : V) : Prop :=
  ∀ T ∈ triangles G W, (insert h A ∩ common G W T).card ≤ 2 + (T ∩ Q).card

noncomputable def pruned (W : Finset V) (h b u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (J : Finset (Finset V)) (Q : Finset V) := by
  classical
  exact (available G W h b u f S J Q).filter fun A => traceOK G W Q A h

theorem trace (p : Q ∈ support G W L (insert h A)) : traceOK G W Q A h := by
  obtain ⟨_,B,i,l⟩ := (suppMem G).mp p
  obtain ⟨g,w⟩ := witnessOf G i
  intro T t
  have r := costDistances G (costOfWitness G w) w.count T t
  have v := card_le_card (inter_subset_inter l (Subset.refl (common G W T)))
  have a := card_sdiff_add_card_inter B (common G W T)
  have j := card_sdiff_add_card_inter T Q
  rw [w.count] at a
  rw [((triangleMem G).mp t).2.2] at j
  omega

theorem anchored (p : Q ∈ support G W L (insert h A)) (out : h ∉ A)
    (t : T ∈ triangles G W) (hc : h ∈ common G W T) :
    (A ∩ common G W T).card ≤ 1 + (T ∩ Q).card := by
  have v := trace G p T t
  have n : h ∉ A ∩ common G W T := fun j => out (mem_inter.mp j).1
  have e : insert h A ∩ common G W T = insert h (A ∩ common G W T) := by
    ext x
    simp only [mem_inter,mem_insert]
    constructor
    · rintro ⟨rfl|l,i⟩
      · exact Or.inl rfl
      exact Or.inr ⟨l,i⟩
    rintro (rfl|l)
    · exact ⟨Or.inl rfl,hc⟩
    exact ⟨Or.inr l.1,l.2⟩
  rw [e,card_insert_of_notMem n] at v
  omega

theorem filtered (d : Scene G W h b u f S L)
    (sub : J ⊆ powersetCard 3 (region G W h L)) :
    row G W h L J Q ⊆ pruned G W h b u f S J Q := by
  classical
  intro A i
  obtain ⟨j,l⟩ := mem_filter.mp i
  obtain ⟨o,c⟩ := mem_powersetCard.mp (sub j)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨j,admissible G d l o c⟩,trace G l⟩


#print axioms trace
#print axioms anchored
#print axioms filtered
end E628.Coherent

/- Erdős 628 P70. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on simultaneous conflict covers in the (6,3) branch. -/
namespace E628.Coherent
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

theorem prunedDeficit {k₀ : ℕ} (d : Scene G W h b u f S L) (rank : rk G W = 8)
    (q : Q ∈ L) (v : Credit G W Q h b u k₀)
    (s : BaseCost G W h L J n) (pos : 1 ≤ n)
    (sub : J ⊆ powersetCard 3 (region G W h L))
    (low : (pruned G W h b u f S J Q).card < n + (n-1)*k₀) :
    feasible G W Q = ∅ := by
  classical
  by_contra ne
  let K := ({Q} : Finset (Finset V))
  have w : K ⊆ L := singleton_subset_iff.mpr q
  have z : Scene G W h b u f S K := { d with sd := fun _ i => d.sd _ (w i) }
  have ok := ready G z rank (by
    intro R i
    have e : R = Q := mem_singleton.mp i
    exact e.symm ▸ nonempty_iff_ne_empty.mpr ne)
  have qi : Q ∈ K := mem_singleton_self _
  have b' : BaseCost G W h K J n := fun _ i => s _ (w i)
  have a := price G z rank qi ok v b' pos
  apply (not_le_of_gt low) (a.trans (card_le_card ?_))
  apply Subset.trans _ (filtered G d sub)
  intro A i
  obtain ⟨j,l⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨j,(suppMem G).mpr ⟨q,((suppMem G).mp l).2⟩⟩

theorem refined (d : Scene G W h b u f S L)
    (sub : J ⊆ powersetCard 3 (region G W h L)) :
    weight G W h L J ≤ ∑ Q ∈ L, (pruned G W h b u f S J Q).card := by
  rw [rowSum]
  exact sum_le_sum fun _ _ => card_le_card (filtered G d sub)

theorem cutRow (d : Scene G W h b u f S L) (rank : rk G W = 8)
    {a₀ : Finset V → ℕ} (v : ∀ Q ∈ L, Credit G W Q h b u (a₀ Q))
    (s : BaseCost G W h L J n) (pos : 1 ≤ n)
    (sub : J ⊆ powersetCard 3 (region G W h L))
    (low : (∑ Q ∈ L, (pruned G W h b u f S J Q).card) <
      n * L.card + (n-1) * (∑ Q ∈ L, a₀ Q)) :
    ∃ Q ∈ L, feasible G W Q = ∅ := by
  by_contra! no
  have ok := ready G d rank no
  exact (not_le_of_gt low) ((sumPrice G d rank ok v s pos).trans (refined G d sub))

#print axioms prunedDeficit
#print axioms refined
#print axioms cutRow
end E628.Coherent

