import Mathlib.Combinatorics.Hall.Finite
import Rank
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

-- Verbatim definition at FormalConjectures/ErdosProblems/743.lean (9097e2f90e66).
namespace Erdos743
def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
    ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet
end Erdos743


/-!
# Erdős 743 P5. Omit the single-edge core

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Context743 consists of Mathlib imports and the verbatim Erdos743.IsPacking
definition at formal-conjectures 9097e2f90e66. For integration replace the
import by FormalConjectures.ErdosProblems.«743».
This is a sufficient condition. Existence of the marked base is open.
-/
namespace E743.Finish
open SimpleGraph Finset Function Erdos743
open scoped Classical

variable {n : ℕ} {V : Type} (T : ∀ k, SimpleGraph (Fin k))

-- The maps are constrained only on the indicated closed interval.
structure Pack (a n : ℕ) (F : ∀ k, Fin k → V) : Prop where
  inj : ∀ k ∈ Icc a n, Injective (F k)
  sep : ∀ i ∈ Icc a n, ∀ j ∈ Icc a n, i < j → ∀ u v,
    ((T i).map (F i)).Adj u v → ¬ ((T j).map (F j)).Adj u v

variable {T} {F : ∀ k, Fin k → V}

theorem prepend {a : ℕ} (p : Pack T (a+1) n F)
    (f : Fin a → V) (inj : Injective f)
    (sep : ∀ j ∈ Icc (a+1) n, ∀ u v,
      ((T a).map f).Adj u v → ¬ ((T j).map (F j)).Adj u v) :
    Pack T a n (update F a f) := by
  constructor
  · intro k hk
    rw [mem_Icc] at hk
    by_cases h : k = a
    · subst k
      simpa using inj
    rw [update_of_ne h]
    exact p.inj _ (mem_Icc.mpr (by omega))
  intro i hi j hj lt
  rw [mem_Icc] at hi hj
  rw [update_of_ne (show j ≠ a by omega)]
  by_cases h : i = a
  · subst i
    rw [update_self]
    exact sep _ (mem_Icc.mpr (by omega))
  rw [update_of_ne h]
  exact p.sep i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega)) lt

theorem toPacking (p : Pack T 2 n F) (e : V ≃ Fin n) :
    IsPacking n (Set.Icc 2 n) T := by
  refine ⟨fun k => e ∘ F k, fun k => e.injective.comp (p.inj _ (mem_Icc.mpr k.2)), ?_⟩
  intro i j lt
  rw [Set.disjoint_left]
  intro edge a b
  induction edge using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet,map_adj'] at a b
    obtain ⟨ne,u,v,h,rfl,rfl⟩ := a
    obtain ⟨_,w,z,g,r,s⟩ := b
    have k : F i u ≠ F i v := fun l => ne (congrArg e l)
    exact p.sep i (mem_Icc.mpr i.2) j (mem_Icc.mpr j.2) lt _ _
      ((map_adj' ..).mpr ⟨k,u,v,h,rfl,rfl⟩)
      ((map_adj' ..).mpr ⟨k,w,z,g,e.injective r,e.injective s⟩)

variable [Fintype V] [DecidableEq V]

noncomputable def used (T : ∀ k, SimpleGraph (Fin k)) (F : ∀ k, Fin k → V)
    (a n : ℕ) : Finset (Sym2 V) :=
  (Icc a n).biUnion (fun i => ((T i).map (F i)).edgeFinset)

theorem mapSize {k : ℕ} (G : SimpleGraph (Fin k)) (f : Fin k → V) (hi : Injective f) :
    (G.map f).edgeFinset.card = G.edgeFinset.card := by
  let e : Fin k ↪ V := ⟨f,hi⟩
  have h := edgeSet_map e G
  have b : Set.BijOn e.sym2Map G.edgeSet (G.map f).edgeSet := by
    change Set.BijOn e.sym2Map G.edgeSet (G.map e).edgeSet
    rw [h]
    exact e.sym2Map.injective.injOn.bijOn_image
  simp only [edgeFinset,Set.toFinset_card]
  exact (Fintype.card_congr (b.equiv _)).symm

theorem offsetCard (t : ℕ) (pos : 2 ≤ t) (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (p : Pack T (t+1) n F) (hn : t ≤ n) :
    (used T F (t+1) n).card + t.choose 2 = n.choose 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases lt : m < t
    · have h : m+1 = t := by omega
      rw [h]
      simp [used]
    have sub : Icc (t+1) m ⊆ Icc (t+1) (m+1) := by
      intro k hk
      rw [mem_Icc] at hk ⊢
      omega
    have last : m+1 ∈ Icc (t+1) (m+1) := mem_Icc.mpr (by omega)
    have h := ih (fun k hk => hT k ⟨hk.1,Nat.le_succ_of_le hk.2⟩)
      ⟨fun k hk => p.inj k (sub hk),fun i hi j hj => p.sep i (sub hi) j (sub hj)⟩ (by omega)
    have d : Disjoint ((T (m+1)).map (F (m+1))).edgeFinset (used T F (t+1) m) := by
      rw [Finset.disjoint_left]
      intro x hx ux
      obtain ⟨i,hi,ix⟩ := mem_biUnion.mp ux
      induction x using Sym2.ind with
      | _ a b =>
        exact p.sep i (sub hi) _ last (by have := mem_Icc.mp hi; omega) a b
          ((mem_edgeSet _).mp (mem_edgeFinset.mp ix))
          ((mem_edgeSet _).mp (mem_edgeFinset.mp hx))
    have add : used T F (t+1) (m+1) =
        ((T (m+1)).map (F (m+1))).edgeFinset ∪ used T F (t+1) m := by
      have z : Icc (t+1) (m+1) = insert (m+1) (Icc (t+1) m) := by ext; simp; omega
      unfold used
      rw [z,biUnion_insert]
    have t := (hT (m+1) ⟨pos.trans hn,le_rfl⟩).card_edgeFinset
    rw [Fintype.card_fin] at t
    have eq : ((T (m+1)).map (F (m+1))).edgeFinset.card = (T (m+1)).edgeFinset.card :=
      mapSize _ _ (p.inj _ last)
    rw [add,card_union_of_disjoint d,eq,Nat.choose_succ_succ,Nat.choose_one_right]
    change _ = m + m.choose 2
    omega

theorem usedCard (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (p : Pack T 3 n F) (hn : 2 ≤ n) :
    (used T F 3 n).card + 1 = n.choose 2 := by
  exact offsetCard 2 le_rfl hT p hn

theorem missing (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (p : Pack T 3 n F) (hn : 2 ≤ n) (size : Fintype.card V = n) :
    ((⊤ : SimpleGraph V).edgeFinset \ used T F 3 n).card = 1 := by
  have sub : used T F 3 n ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    obtain ⟨_,_,a⟩ := mem_biUnion.mp he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at a ⊢
      exact (top_adj ..).mpr a.ne
  rw [card_sdiff_of_subset sub,card_edgeFinset_top_eq_card_choose_two,size]
  have := usedCard hT p hn
  omega

theorem finishTwo (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (p : Pack T 3 n F) (hn : 2 ≤ n) (size : Fintype.card V = n) :
    IsPacking n (Set.Icc 2 n) T := by
  obtain ⟨w,e⟩ := card_eq_one.mp (missing hT p hn size)
  have hw : w ∈ (⊤ : SimpleGraph V).edgeFinset \ used T F 3 n := by rw [e]; exact mem_singleton_self _
  clear e
  induction w using Sym2.ind with
  | _ u v =>
    obtain ⟨a,b⟩ := mem_sdiff.mp hw
    rw [mem_edgeFinset,mem_edgeSet,top_adj] at a
    let f : Fin 2 → V := fun i => if i = 0 then u else v
    have inj : Injective f := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f,a,Ne.symm a]
    refine toPacking (prepend p f inj ?_) (Fintype.equivOfCardEq (by simpa using size))
    intro j hj x y xy h
    apply b
    refine mem_biUnion.mpr ⟨j,hj,mem_edgeFinset.mpr ((mem_edgeSet _).mpr ?_)⟩
    obtain ⟨ne,i,l,_,rfl,rfl⟩ := (map_adj' ..).mp xy
    fin_cases i <;> fin_cases l <;> simp [f] at ne h
    · exact h
    exact h.symm

end E743.Finish

/-!
# From a marked packing to IsPacking without the one-edge mark
Rafael Jerônimo de Lima e Silva (@rafajero), with Codex. E743 P5.
See Finish.lean for the statement import. All additional hypotheses
are grouped in Base. Its existence is NOT assumed in the original problem.
-/
namespace E743.Finish
open SimpleGraph Finset Function Erdos743
open scoped Classical

variable {n : ℕ} {A : Type} {T : ∀ k, SimpleGraph (Fin k)}

theorem centre3 (G : SimpleGraph (Fin 3)) (t : G.IsTree) :
    ∃ c, ∀ i j, G.Adj i j → i = c ∨ j = c := by
  have no : ¬(G.Adj 0 1 ∧ G.Adj 0 2 ∧ G.Adj 1 2) := by
    rintro ⟨a,b,c⟩
    apply t.isAcyclic.cliqueFree (n := 3) le_rfl univ
    refine ⟨?_,by simp⟩
    intro i _ j _ ne
    fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm | exact (ne rfl).elim
  by_cases a : G.Adj 0 1
  · by_cases b : G.Adj 0 2
    · have h : ¬ G.Adj 1 2 := fun e => no ⟨a,b,e⟩
      refine ⟨0,?_⟩
      intro i j e
      fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (h e).elim | exact (h e.symm).elim | exact (e.ne rfl).elim
    refine ⟨1,?_⟩
    intro i j e
    fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (b e).elim | exact (b e.symm).elim | exact (e.ne rfl).elim
  refine ⟨2,?_⟩
  intro i j e
  fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (a e).elim | exact (a e.symm).elim | exact (e.ne rfl).elim

def forks (u v : A) (i : Fin 3) : Option A :=
  if i = 0 then none else if i = 1 then some u else some v

theorem forkInj {u v : A} (ne : u ≠ v) : Injective (forks u v) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [forks,ne,Ne.symm ne]

theorem finishThree [Fintype A] [DecidableEq A] (hn : 3 ≤ n)
    (size : Fintype.card A + 1 = n)
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    {F : ∀ k, Fin k → Option A} (p : Pack T 4 n F)
    (mark : ℕ → A)
    (spoke : ∀ k ∈ Icc 4 n, ∀ u,
      ((T k).map (F k)).Adj none (some u) → u = mark k) :
    IsPacking n (Set.Icc 2 n) T := by
  let D := (Icc 4 n).image mark
  have l : D.card ≤ n+1-4 := (card_image_le.trans (Nat.card_Icc 4 n).le)
  have m : 1 < (univ \ D).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp m
  obtain ⟨c,h⟩ := centre3 (T 3) (hT 3 ⟨by decide,hn⟩)
  let f := forks a b ∘ Equiv.swap c 0
  have inj : Injective f := (forkInj ne).comp (Equiv.swap c 0).injective
  have no (j) (hj : j ∈ Icc 4 n) (v : Fin 3) :
      ¬ ((T j).map (F j)).Adj (f c) (f v) := by
    have z : f c = none := by simp [f,forks]
    rw [z]
    change ¬ ((T j).map (F j)).Adj none (forks a b _)
    generalize Equiv.swap c 0 v = i
    fin_cases i
    · exact fun e => e.ne rfl
    · intro e
      exact (mem_sdiff.mp ha).2 ((spoke j hj a e).symm ▸ mem_image_of_mem mark hj)
    intro e
    exact (mem_sdiff.mp hb).2 ((spoke j hj b e).symm ▸ mem_image_of_mem mark hj)
  have q : Pack T 3 n (update F 3 f) := by
    apply prepend p f inj
    intro j hj u v e eq
    obtain ⟨_,i,l,g,rfl,rfl⟩ := (map_adj' ..).mp e
    rcases h _ _ g with rfl | rfl
    · exact no j hj l eq
    exact no j hj i eq.symm
  exact finishTwo hT q (by omega) (by rw [Fintype.card_option,size])

-- The arbitrary dummy value of old k at its deleted leaf is never used.
structure Base (T : ∀ k, SimpleGraph (Fin k)) (n : ℕ) (A : Type) where
  old : ∀ k, Fin k → A
  leaf : ∀ k, Fin k → Prop
  mark : ℕ → A
  single : ∀ k ∈ Icc 4 n, ∃! u, leaf k u
  pendant : ∀ k ∈ Icc 4 n, ∀ u, leaf k u →
    ∃! v, (T k).Adj u v
  parent : ∀ k ∈ Icc 4 n, ∀ u v, leaf k u → (T k).Adj u v → old k v = mark k
  faithful : ∀ k ∈ Icc 4 n, ∀ u v, ¬ leaf k u → ¬ leaf k v → old k u = old k v → u = v
  distinct : Set.InjOn mark ↑(Icc 4 n : Finset ℕ)
  packed : ∀ i ∈ Icc 4 n, ∀ j ∈ Icc 4 n, i < j →
    ∀ u v w z, ¬ leaf i u → ¬ leaf i v → ¬ leaf j w → ¬ leaf j z →
      (T i).Adj u v → (T j).Adj w z → old i u = old j w → old i v ≠ old j z

namespace Base
variable (B : Base T n A)

noncomputable def put (k : ℕ) (v : Fin k) : Option A :=
  if B.leaf k v then none else some (B.old k v)

theorem inject (k) (hk : k ∈ Icc 4 n) : Injective (B.put k) := by
  intro u v e
  by_cases hu : B.leaf k u <;> by_cases hv : B.leaf k v <;>
    simp [put,hu,hv] at e
  · exact (B.single k hk).unique hu hv
  exact B.faithful k hk _ _ hu hv e

theorem spoke (k) (hk : k ∈ Icc 4 n) (a : A)
    (h : ((T k).map (B.put k)).Adj none (some a)) : a = B.mark k := by
  obtain ⟨_,u,v,e,r,s⟩ := (map_adj' ..).mp h
  by_cases p : B.leaf k u
  · by_cases q : B.leaf k v
    · simp [put,q] at s
    simp [put,q] at s
    exact s.symm.trans (B.parent k hk _ _ p e)
  simp [put,p] at r

theorem inside {k} {a b : A} (h : ((T k).map (B.put k)).Adj (some a) (some b)) :
    ∃ u v, ¬ B.leaf k u ∧ ¬ B.leaf k v ∧ (T k).Adj u v ∧
      B.old k u = a ∧ B.old k v = b := by
  obtain ⟨_,u,v,e,r,s⟩ := (map_adj' ..).mp h
  by_cases p : B.leaf k u
  · simp [put,p] at r
  by_cases q : B.leaf k v
  · simp [put,q] at s
  exact ⟨_,_,p,q,e,by simpa [put,p] using r,by simpa [put,q] using s⟩

theorem large : Pack T 4 n B.put := by
  refine ⟨B.inject,?_⟩
  intro i hi j hj lt u v e g
  have no (a : A) (s : ((T i).map (B.put i)).Adj none (some a))
      (t : ((T j).map (B.put j)).Adj none (some a)) : False :=
    lt.ne (B.distinct hi hj ((B.spoke i hi a s).symm.trans (B.spoke j hj a t)))
  cases u <;> cases v
  · exact e.ne rfl
  · exact no _ e g
  · exact no _ e.symm g.symm
  obtain ⟨u,v,p,q,h,r,s⟩ := B.inside e
  obtain ⟨w,z,l,m,t,b,c⟩ := B.inside g
  exact B.packed i hi j hj lt u v w z p q l m h t (r.trans b.symm) (s.trans c.symm)

include B in
theorem packing [Fintype A] (hn : 3 ≤ n) (size : Fintype.card A + 1 = n)
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree) :
    IsPacking n (Set.Icc 2 n) T :=
  finishThree hn size hT B.large B.mark B.spoke

end Base
end E743.Finish

/-!
# Omitting one row and small orders, Erdős 743 P5
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
-/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V] (L : I → Finset V)
  {U M : Finset I}

theorem omitOne (b : Block L U M) (i : I) :
    (∀ S ⊆ U \ {i}, val L S ≤ 0) ↔ val L M = 0 ∨ (val L M = 1 ∧ i ∈ M) := by
  have pos := b.1.2 ∅ (empty_subset _)
  have z : val L ∅ = 0 := by simp [val]
  constructor
  · intro h
    by_cases a : i ∈ M
    · obtain ⟨S,p⟩ := peakExists L (U \ {i})
      have e := (residual L b (D := {i})
        ⟨i,mem_inter.mpr ⟨a,mem_singleton_self _⟩⟩ p).1
      rw [card_singleton] at e
      have := h S p.1
      simp only [a, and_true]; omega
    have := h M (fun j hj => mem_sdiff.mpr
      ⟨b.1.1 hj,fun r => a ((mem_singleton.mp r) ▸ hj)⟩)
    omega
  rintro (h|⟨h,a⟩) S s
  · exact (b.1.2 S (s.trans sdiff_subset)).trans h.le
  have := strict L b (s.trans sdiff_subset) (fun sub =>
    (mem_sdiff.mp (s (sub a))).2 (mem_singleton_self _))
  omega

theorem representatives (b : Block L U M) (i : I) :
    (∃ f : ↥(U \ {i}) → V, Function.Injective f ∧ ∀ x : ↥(U \ {i}), f x ∈ L x.val) ↔
      val L M = 0 ∨ (val L M = 1 ∧ i ∈ M) := by
  rw [← omitOne L b i, ← Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun x : ↥(U \ {i}) => L x)]
  constructor
  · intro h S s
    let g : ↥S → ↥(U \ {i}) := fun x => ⟨x,s x.2⟩
    have inj : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun t : ↥(U \ {i}) => t.val) e)
    have a := h (univ.image g)
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe] at a
    have y : (univ.image g).biUnion (fun x => L x.val) ⊆ S.biUnion L := by
      intro v hv
      obtain ⟨x,hx,k⟩ := mem_biUnion.mp hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨_,x.2,k⟩
    have := a.trans (card_le_card y)
    unfold val
    omega
  intro h A
  have t := h (A.image Subtype.val) (by
    intro x hx
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    exact x.2)
  unfold val at t
  rw [card_image_of_injective _ Subtype.coe_injective, image_biUnion] at t
  omega
end E743.Cut

namespace E743.Finish
open Finset SimpleGraph Erdos743
open scoped Classical

theorem small (T : ∀ k, SimpleGraph (Fin k)) (n : ℕ) (hn : n ≤ 3)
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree) :
    IsPacking n (Set.Icc 2 n) T := by
  by_cases lo : n ≤ 2
  · refine ⟨fun k => (Fin.castLE k.2.2),fun k => Fin.castLE_injective _,?_⟩
    intro i j lt
    have := i.2.1
    have := j.2.2
    omega
  have eq : n = 3 := by omega
  subst n
  refine finishThree (A := Fin 2) (F := fun _ _ => none) le_rfl (by simp)
    hT ⟨?_,?_⟩ (fun _ => 0) ?_ <;> intro k hk <;> have := mem_Icc.mp hk <;> omega

variable {n : ℕ} {T : ∀ k, SimpleGraph (Fin k)}
/-- A directly usable statement with K_(n-1) as the old vertex set. -/
theorem withoutEdgeMark (hn : 4 ≤ n)
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree) (B : Base T n (Fin (n-1))) :
    IsPacking n (Set.Icc 2 n) T :=
  B.packing (by omega) (by rw [Fintype.card_fin]; omega) hT

/-- The marked old neighbours occupy exactly n-3 spokes. -/
theorem twoSlots (hn : 4 ≤ n) (B : Base T n (Fin (n-1))) :
    (univ \ (Icc 4 n).image B.mark).card = 2 := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_image_of_injOn B.distinct,Nat.card_Icc]
  omega
end E743.Finish

namespace E743.Finish
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {T : ∀ k, SimpleGraph (Fin k)}
/-- Exactly one unused edge remains after excluding every edge at the new vertex. -/
theorem oldGap (hn : 4 ≤ n) (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (B : Base T n (Fin (n-1))) :
    let A := Fin (n-1)
    let spokes := (univ : Finset A).image (fun v => s(none, some v))
    (((⊤ : SimpleGraph (Option A)).edgeFinset \ used T B.put 4 n) \ spokes).card = 1 := by
  let A := Fin (n-1)
  let U := (⊤ : SimpleGraph (Option A)).edgeFinset \ used T B.put 4 n
  let f : A → Sym2 (Option A) := fun v => s(none, some v)
  have sub : used T B.put 4 n ⊆ (⊤ : SimpleGraph (Option A)).edgeFinset := by
    intro e he
    obtain ⟨_,_,a⟩ := mem_biUnion.mp he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at a ⊢
      exact (top_adj ..).mpr a.ne
  have size : Fintype.card (Option A) = n := by
    simp only [Fintype.card_option,A,Fintype.card_fin]; omega
  have three : U.card = 3 := by
    unfold U
    rw [card_sdiff_of_subset sub,card_edgeFinset_top_eq_card_choose_two,size]
    have h := offsetCard 3 (by decide) hT B.large (by omega)
    change (used T B.put 4 n).card + 3 = n.choose 2 at h
    omega
  have test (v : A) : f v ∈ U ↔ v ∉ (Icc 4 n).image B.mark := by
    have top : f v ∈ (⊤ : SimpleGraph (Option A)).edgeFinset := by simp [f]
    rw [show U = (⊤ : SimpleGraph (Option A)).edgeFinset \ used T B.put 4 n from rfl,
      mem_sdiff, and_iff_right top]
    apply not_congr
    constructor
    · intro h
      obtain ⟨k,hk,g⟩ := mem_biUnion.mp h
      exact mem_image.mpr ⟨k,hk,(B.spoke k hk v ((mem_edgeSet _).mp (mem_edgeFinset.mp g))).symm⟩
    intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨u,hu,_⟩ := B.single k hk
    obtain ⟨w,e,_⟩ := B.pendant k hk u hu
    have l : ¬ B.leaf k w := fun h => e.ne ((B.single k hk).unique hu h)
    refine mem_biUnion.mpr ⟨k,hk,mem_edgeFinset.mpr ((mem_edgeSet _).mpr ?_)⟩
    change ((T k).map (B.put k)).Adj none (some (B.mark k))
    exact (map_adj' ..).mpr ⟨by simp,u,w,e,by simp [Base.put,hu],
      by simp [Base.put,l,B.parent k hk _ _ hu e]⟩
  have inter : U ∩ univ.image f = (univ \ (Icc 4 n).image B.mark).image f := by
    ext e
    simp only [mem_inter,mem_image,mem_sdiff,mem_univ,true_and]
    constructor
    · rintro ⟨h,v,rfl⟩
      exact ⟨v,by simpa only [mem_image] using (test v).mp h,rfl⟩
    rintro ⟨v,h,rfl⟩
    exact ⟨(test v).mpr (by simpa only [mem_image] using h),v,rfl⟩
  have inj : Function.Injective f := by intro u v; simp [f]
  change (U \ univ.image f).card = 1
  rw [card_sdiff,inter_comm,inter,card_image_of_injective _ inj,twoSlots hn B,three]
end E743.Finish

/-!
# A pendant donor and two centres at distance two
Erdős 743 P5. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The graphs below are the already embedded colours. No donor existence is assumed
outside the explicit hypotheses. A single-edge unmarked colour may be included.
-/
namespace E743.Fork
open SimpleGraph Function
variable {I V : Type} [DecidableEq V] [DecidableEq I]

structure Donor (G : I → SimpleGraph V) (d : I) (y z : V) : Prop where
  edge : (G d).Adj z y
  leaf : ∀ v, (G d).Adj z v → v = y
  cover : ∀ v w, v ≠ w → ∃! i, (G i).Adj v w

variable {G : I → SimpleGraph V} {d : I} {y z : V}

def start (d i : I) (z v : V) : Option V :=
  if i = d ∧ v = z then none else some v

def switch (y : V) (b : Bool) : Equiv.Perm (Option V) :=
  if b then Equiv.swap none (some y) else Equiv.refl _

def place (d : I) (y z : V) (p : I → Bool) (i : I) (v : V) :=
  switch y (p i) (start d i z v)

theorem inject (d : I) (y z : V) (p : I → Bool) (i : I) :
    Injective (place d y z p i) := by
  intro u v e
  have a := (switch y (p i)).injective e
  unfold start at a
  split at a <;> split at a <;> simp_all

theorem unswap (y : V) (b : Bool) (v : Option V) :
    switch y b (switch y b v) = v := by cases b <;> simp [switch]

def side (y : V) (b : Bool) := if b then none else some y

theorem sideEq (y : V) (a b : Bool) :
    switch y a (side y b) = side y (decide (a ≠ b)) := by
  cases a <;> cases b <;> simp [switch,side]

theorem outside (a : Bool) {v : V} (h : v ≠ y) :
    switch y a (some v) = some v := by
  cases a
  · rfl
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)

theorem before (p : I → Bool) (i : I) (u v : Option V) :
    ((G i).map (place d y z p i)).Adj u v ↔
      ((G i).map (start d i z)).Adj (switch y (p i) u) (switch y (p i) v) := by
  have iff (a : V) (w : Option V) :
      place d y z p i a = w ↔ start d i z a = switch y (p i) w := by
    rw [← (switch y (p i)).injective.eq_iff]
    unfold place
    rw [unswap]
  rw [map_adj', map_adj', (switch y (p i)).injective.ne_iff]
  simp only [iff]

namespace Donor
variable (H : Donor G d y z)
include H

theorem fixed (i : I) {v w : V} (hv : v ≠ y) (hw : w ≠ y) :
    ((G i).map (start d i z)).Adj (some v) (some w) ↔ (G i).Adj v w := by
  rw [map_adj']
  constructor
  · rintro ⟨_,a,b,h,l,r⟩
    unfold start at l r
    split at l <;> split at r <;> simp_all
  intro e
  have l : ¬ (i = d ∧ v = z) := by
    rintro ⟨rfl,rfl⟩
    exact hw (H.leaf w e)
  have r : ¬ (i = d ∧ w = z) := by
    rintro ⟨rfl,rfl⟩
    exact hv (H.leaf v e.symm)
  exact ⟨by simpa using e.ne,v,w,e,by simp [start,l],by simp [start,r]⟩

theorem inner (i : I) :
    ((G i).map (start d i z)).Adj none (some y) ↔ i = d := by
  rw [map_adj']
  constructor
  · rintro ⟨_,a,b,_,l,_⟩
    unfold start at l
    split at l
    · tauto
    contradiction
  rintro rfl
  exact ⟨by simp,z,y,H.edge,by simp [start],by simp [start,Ne.symm H.edge.ne]⟩

theorem radial (i : I) {v : V} (hv : v ≠ y) (b : Bool) :
    ((G i).map (start d i z)).Adj (side y b) (some v) ↔
      b = false ∧ v ≠ z ∧ (G i).Adj y v := by
  cases b
  · change ((G i).map (start d i z)).Adj (some y) (some v) ↔ _
    rw [map_adj']
    constructor
    · rintro ⟨_,a,w,e,r,s⟩
      unfold start at r s
      split at r
      · contradiction
      split at s
      · contradiction
      next ns =>
        have u := Option.some.inj r
        have t := Option.some.inj s
        subst a w
        refine ⟨rfl,?_,e⟩
        intro vz
        subst v
        exact ns ⟨(H.cover y z H.edge.ne.symm).unique e H.edge.symm,rfl⟩
    rintro ⟨_,ne,e⟩
    exact ⟨by simpa using e.ne,y,v,e,by simp [start,H.edge.ne.symm],by simp [start,ne]⟩
  · simp only [side,if_true,map_adj',Bool.true_eq_false,false_and,iff_false]
    rintro ⟨_,a,w,e,r,s⟩
    unfold start at r s
    split at r
    · next h =>
        rcases h with ⟨rfl,rfl⟩
        have t := H.leaf w e
        subst w
        split at s
        · contradiction
        exact hv (Option.some.inj s).symm
    contradiction

variable (p : I → Bool)

theorem bridge (i : I) :
    ((G i).map (place d y z p i)).Adj none (some y) ↔ i = d := by
  rw [before]
  cases p i
  · exact H.inner i
  simpa only [switch,if_true,Equiv.swap_apply_left,Equiv.swap_apply_right] using
    (show ((G i).map (start d i z)).Adj (some y) none ↔ i = d from
      (adj_comm _ _ _).trans (H.inner i))

theorem retained (i : I) {v w : V} (hv : v ≠ y) (hw : w ≠ y) :
    ((G i).map (place d y z p i)).Adj (some v) (some w) ↔ (G i).Adj v w := by
  rw [before,outside _ hv,outside _ hw,H.fixed i hv hw]

theorem spoke (i : I) {v : V} (hv : v ≠ y) (b : Bool) :
    ((G i).map (place d y z p i)).Adj (side y b) (some v) ↔
      p i = b ∧ v ≠ z ∧ (G i).Adj y v := by
  rw [before,sideEq,outside _ hv,H.radial i hv]
  simp

theorem vacant {v : V} (hv : v ≠ y) (b : Bool) {i : I} (e : (G i).Adj y v) :
    (∀ j, ¬ ((G j).map (place d y z p j)).Adj (side y b) (some v)) ↔
      v = z ∨ p i ≠ b := by
  simp only [H.spoke p _ hv]
  constructor
  · intro g
    by_cases a : v = z
    · exact Or.inl a
    exact Or.inr (fun t => g i ⟨t,a,e⟩)
  rintro (rfl|ne) j ⟨a,k,h⟩
  · exact k rfl
  exact ne ((congrArg p ((H.cover y v hv.symm).unique e h)).trans a)

end Donor
end E743.Fork


/-!
# Exact disjointness and a protected choice of colours
Erdős 743 P5, Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The cut at y may include the donor colour after removing the edge yz.
-/
namespace E743.Fork
open SimpleGraph Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {G : I → SimpleGraph V} {d : I} {y z : V}
namespace Donor
variable (H : Donor G d y z) (p : I → Bool)
include H

theorem unique (i j : I) (u v : Option V)
    (a : ((G i).map (place d y z p i)).Adj u v)
    (b : ((G j).map (place d y z p j)).Adj u v) : i = j := by
  have h (t : Bool) (w : V) (hw : w ≠ y)
      (e : ((G i).map (place d y z p i)).Adj (side y t) (some w))
      (g : ((G j).map (place d y z p j)).Adj (side y t) (some w)) : i = j :=
    (H.cover y w hw.symm).unique ((H.spoke p i hw t).mp e).2.2 ((H.spoke p j hw t).mp g).2.2
  have k (e : ((G i).map (place d y z p i)).Adj none (some y))
      (g : ((G j).map (place d y z p j)).Adj none (some y)) : i = j :=
    ((H.bridge p i).mp e).trans ((H.bridge p j).mp g).symm
  cases u <;> cases v
  · exact (a.ne rfl).elim
  · rename_i v
    by_cases l : v = y
    · subst v; exact k a b
    exact h true _ l a b
  · rename_i u
    by_cases l : u = y
    · subst u; exact k a.symm b.symm
    exact h true _ l a.symm b.symm
  rename_i u v
  have ne : u ≠ v := fun q => a.ne (congrArg some q)
  by_cases l : u = y
  · subst u; exact h false _ ne.symm a b
  by_cases r : v = y
  · subst v; exact h false _ ne a.symm b.symm
  exact (H.cover u v ne).unique ((H.retained p i l r).mp a) ((H.retained p j l r).mp b)

theorem disjoint (i j : I) (ne : i ≠ j) :
    Disjoint ((G i).map (place d y z p i)).edgeSet
      ((G j).map (place d y z p j)).edgeSet := by
  rw [Set.disjoint_left]
  intro e a b
  induction e using Sym2.ind with
  | _ u v => exact ne (H.unique p i j u v ((mem_edgeSet _).mp a) ((mem_edgeSet _).mp b))

/-- A is the set of old vertices other than the pivot and the intermediate vertex.
The excluded colour j may be a dummy if no mark is at y. -/
theorem choose (A : Finset V) (away : ∀ v ∈ A, v ≠ y ∧ v ≠ z)
    (own : V → I) (edge : ∀ v ∈ A, (G (own v)).Adj y v)
    (rich : A.card + 2 ≤ 2*(A.image own).card)
    (P : I → V → Prop) (j : I)
    (keep : ∀ i, P i y → i = j) (safe : ¬ P d z)
    (a : ℕ) (small : 2*a ≤ A.card + 1) :
    ∃ q : I → Bool, (∀ i u, P i u → place d y z q i u = some u) ∧
      (A.filter (fun v => q (own v) = true)).card = a ∧
      (A.filter (fun v => q (own v) = false)).card = A.card - a ∧
      (∀ b : Bool, ∀ i, ¬ ((G i).map (place d y z q i)).Adj (side y b) (some z)) ∧
      ∀ v ∈ A, ∀ b : Bool,
        ((∀ i, ¬ ((G i).map (place d y z q i)).Adj (side y b) (some v)) ↔ q (own v) ≠ b) := by
  obtain ⟨B,_,out,lo,hi⟩ := E743.Pivot.splitCounts A (A.image own) own
    (fun _ h => mem_image.mp h) (fun _ h => mem_image_of_mem own h) rich j a small
  let q := fun i => decide (i ∈ B)
  refine ⟨q,?_,by simpa [q] using lo,by simpa [q] using hi,?_,?_⟩
  · intro i u m
    have t : ¬(i = d ∧ u = z) := by
      rintro ⟨rfl,rfl⟩
      exact safe m
    unfold place
    rw [start,if_neg t]
    by_cases e : u = y
    · subst u; rw [keep i m]; simp [switch,q,out]
    exact outside _ e
  · intro b i
    exact ((H.vacant q H.edge.ne b H.edge.symm).mpr (Or.inl rfl)) i
  intro v hv b
  obtain ⟨l,r⟩ := away v hv
  rw [H.vacant q l b (edge v hv)]
  simp [r]

end Donor
end E743.Fork

namespace E743.Fork
open SimpleGraph Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {G : I → SimpleGraph V} {d : I} {y z : V}
namespace Donor
variable (H : Donor G d y z)
include H in
/-- The donor itself can supply a single unit even at a sparse pivot. -/
theorem one (A : Finset V) (away : ∀ v ∈ A, v ≠ y ∧ v ≠ z)
    (own : V → I) (edge : ∀ v ∈ A, (G (own v)).Adj y v)
    (u : V) (hu : u ∈ A) (e : (G d).Adj y u)
    (only : ∀ v ∈ A, (G d).Adj y v → v = u)
    (P : I → V → Prop) (safe : ¬ P d z) (clear : ¬ P d y) :
    ∃ q : I → Bool, (∀ i w, P i w → place d y z q i w = some w) ∧
      A.filter (fun v => q (own v) = true) = {u} ∧
      (∀ b : Bool, ∀ i, ¬ ((G i).map (place d y z q i)).Adj (side y b) (some z)) ∧
      ∀ v ∈ A, ∀ b : Bool,
        ((∀ i, ¬ ((G i).map (place d y z q i)).Adj (side y b) (some v)) ↔ q (own v) ≠ b) := by
  let q := fun i => decide (i = d)
  refine ⟨q,?_,?_,?_,?_⟩
  · intro i w h
    by_cases a : i = d
    · subst i
      have k : w ≠ z := fun s => safe (s ▸ h)
      have l : w ≠ y := fun s => clear (s ▸ h)
      unfold place
      rw [start,if_neg (by simp [k])]
      exact outside _ l
    simp [place,switch,start,q,a]
  · ext v
    simp only [mem_filter,mem_singleton,q,decide_eq_true_eq]
    constructor
    · rintro ⟨hv,r⟩
      apply only v hv
      rw [← r]
      exact edge v hv
    rintro rfl
    exact ⟨hu,(H.cover y v e.ne).unique (edge v hu) e⟩
  · intro b i
    exact ((H.vacant q H.edge.ne b H.edge.symm).mpr (Or.inl rfl)) i
  intro v hv b
  obtain ⟨l,r⟩ := away v hv
  rw [H.vacant q l b (edge v hv)]
  simp [r]
end Donor
end E743.Fork

/-!
# The obstruction to choosing two disjoint pendant edges
Erdős 743 P5, Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The combinatorial lemma is for one candidate edge in each colour.
-/
namespace E743.Arms
open Finset Function
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {U : Finset I} {f : I → Finset V}

theorem pairOfMem {S : Finset V} (k : S.card = 2) {x : V} (h : x ∈ S) :
    ∃ y, x ≠ y ∧ S = {x,y} := by
  obtain ⟨y,e⟩ := card_eq_one.mp (show (S.erase x).card = 1 from
    by rw [card_erase_of_mem h,k])
  have p : y ∈ S.erase x := by rw [e]; simp
  exact ⟨y,(mem_erase.mp p).1.symm,by rw [← e,insert_erase h]⟩

theorem force {x a b : V} {S : Finset V}
    (k : S.card = 2) (ne : a ≠ b)
    (p : ¬Disjoint S {x,a}) (q : ¬Disjoint S {x,b}) (r : x ∉ S) :
    S = {a,b} := by
  have h (c : V) (e : ¬Disjoint S {x,c}) : c ∈ S := by
    obtain ⟨u,t,z⟩ := not_disjoint_iff.mp e
    have := (mem_insert.mp z).resolve_left (fun v => r (v ▸ t))
    rwa [← mem_singleton.mp this]
  exact (eq_of_subset_of_card_le (show ({a,b} : Finset V) ⊆ S by
    exact insert_subset (h a p) (singleton_subset_iff.mpr (h b q))) (by rw [k,card_pair ne])).symm

theorem hub (many : 4 ≤ U.card)
    (size : ∀ i ∈ U, (f i).card = 2) (inj : Set.InjOn f ↑U)
    (hit : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬Disjoint (f i) (f j)) :
    ∃ x, ∀ i ∈ U, x ∈ f i := by
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < U.card by omega)
  obtain ⟨x,p,q⟩ := not_disjoint_iff.mp (hit i hi j hj ij)
  obtain ⟨a,xa,A⟩ := pairOfMem (size i hi) p
  obtain ⟨b,xb,B⟩ := pairOfMem (size j hj) q
  have ab : a ≠ b := by
    intro e
    subst b
    exact ij (inj hi hj (A.trans B.symm))
  refine ⟨x,fun k hk => ?_⟩
  by_contra r
  have ki : k ≠ i := by rintro rfl; contradiction
  have kj : k ≠ j := by rintro rfl; contradiction
  have C := force (size k hk) ab (A ▸ hit k hk i hi ki : ¬ Disjoint (f k) {x,a})
    (B ▸ hit k hk j hj kj) r
  have little : ({i,j,k} : Finset I).card < U.card := by
    have := card_insert_le i ({j,k} : Finset I)
    rw [card_pair kj.symm] at this
    omega
  obtain ⟨l,hl,out⟩ := exists_mem_notMem_of_card_lt_card little
  simp only [mem_insert,mem_singleton,not_or] at out
  have la := hit l hl i hi out.1
  have lb := hit l hl j hj out.2.1
  have lc := hit l hl k hk out.2.2
  rw [A] at la
  rw [B] at lb
  rw [C] at lc
  by_cases h : x ∈ f l
  · obtain ⟨v,t,m⟩ := not_disjoint_iff.mp lc
    have eq (u : V) (ne : x ≠ u) (w : u ∈ f l) : f l = {x,u} :=
      (eq_of_subset_of_card_le (show ({x,u} : Finset V) ⊆ f l by exact insert_subset h (singleton_subset_iff.mpr w))
        (by rw [size l hl,card_pair ne])).symm
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact out.1 (inj hl hi ((eq _ xa t).trans A.symm))
    exact out.2.1 (inj hl hj ((eq _ xb t).trans B.symm))
  exact out.2.2 (inj hl hk ((force (size l hl) ab la lb h).trans C.symm))

theorem second (many : 4 ≤ U.card) (inj : Set.InjOn f ↑U)
    (size : ∀ i ∈ U, (f i).card = 2) {x : V}
    (common : ∀ i ∈ U, x ∈ f i) (k : I) (S : Finset V)
    (s : S.card = 2) (h : x ∉ S) :
    ∃ j ∈ U, k ≠ j ∧ Disjoint S (f j) := by
  by_contra bad
  have sub : (U.erase k).image f ⊆ S.image (fun y => {x,y}) := by
    intro e he
    obtain ⟨j,t,rfl⟩ := mem_image.mp he
    obtain ⟨ne,hj⟩ := mem_erase.mp t
    obtain ⟨y,_,r⟩ := pairOfMem (size j hj) (common j hj)
    have w : ¬ Disjoint S (f j) := fun v => bad ⟨j,hj,ne.symm,v⟩
    obtain ⟨v,p,q⟩ := not_disjoint_iff.mp w
    rw [r] at q
    have := mem_singleton.mp ((mem_insert.mp q).resolve_left (fun a => h (a ▸ p)))
    subst v
    exact mem_image.mpr ⟨_,p,r.symm⟩
  have b := (card_le_card sub).trans card_image_le
  rw [card_image_of_injOn (inj.mono (show (↑(U.erase k) : Set I) ⊆ ↑U from
    fun _ l => mem_of_mem_erase l))] at b
  by_cases m : k ∈ U
  · rw [card_erase_of_mem m] at b
    omega
  rw [erase_eq_of_notMem m] at b
  omega
end E743.Arms

/-
Scope and applications (written proofs, beyond the Lean statements above).

Compile with Rank.lean from afac88737994a5e9805ffef6bbf36b7286101d01 and
its dependencies. Replace the local Erdos743.IsPacking definition by the
official import for integration. Existence of Base in general remains open.

One donor. In the ordinary prefix take all rows of orders 2 through m.
In a marked prefix for the originals of orders 4 through m+1 take their
pruned cores in K_m and include the unique unused edge as an unmarked
row. Work with their images on the m old vertices. Each edge has exactly
one owner. The new vertex x is none. In colour d replace a leaf z adjacent
to y by x. Then swap x and y in each selected colour, possibly d itself.
The old embeddings compose with Fork.inject and remain disjoint by
Donor.disjoint. Edge xy belongs to d. Edges yz and xz are free. For every
other old vertex v exactly one of yv and xv is free, namely yv if and only
if the owner of yv was selected. No other edges are free. This is precisely
the tree with centres y,x at distance two, with one leaf at y per selected
unit of weight deg_i(y) minus the indicator of i=d, and all other leaves
at x. Map leaves on each side by any bijection. Drop the auxiliary edge
after the construction if using marks.

For the ordinary top the side sizes a,b add to m-2. For a marked extension
they add to m-1. Assume 1 <= a <= b, delete a leaf at x on the b side and
mark x. Demand sum a in both cases. Protect the colour marked at y, if
any, and do not move a marked z in d. Donor.choose suffices whenever at
least m/2 distinct colours own edges yv with v different from y,z. This
covers a=b, even when b=1 leaves no short leaf at x after pruning.
For a=1, take the order-three row as donor, pivot at its centre and
select only that row. This always works in the ordinary case. In the
marked case it works if that row is marked at an endpoint (T4 a path):
move the opposite endpoint, keeping the marked one. More generally
Donor.one works at any degree-two donor with unmarked centre in its own
colour and a movable leaf. No simultaneous rich donor is claimed.

Two extended arms. For a top consisting of a hub with exactly two
length-two arms and c other leaves, choose disjoint pendant edges uv
and st of different colours, u and s movable leaves. Replace u and s by
x in their respective rows. The free arms are x-u-v and x-s-t, all other
old vertices are short leaves of x. In the marked version prune a short
leaf first and mark x. Every colour has a movable leaf since it has at
most one mark. The single-edge row is unmarked.

For m >= 5 choose one such edge per colour. If no pair exists, Arms.hub
gives a common vertex h. All m-1 edges at h have been chosen, so h has
degree one in every colour. In every row of order >= 3 it is the movable
leaf of the chosen edge and is unmarked. The order-three path has a
second edge avoiding h. If its other endpoint is marked, swap endpoints
by an automorphism, moving that mark to the unused h. Now Arms.second
supplies a disjoint chosen edge of another colour. This allows changing
representatives in the same rooted types.

For m=4, if the last row is a star, the remaining triangle consists of
a path with centre y and its closing edge. Use the star edge to y with
the closing edge if y is movable in the star. Otherwise use any movable
path leaf edge and the opposite star edge. For a path a-b-c-d the
complement is c-a-d-b, and up to reversal the single edge is ca.
Use ca and db. If b is marked in the order-three row, move the mark to
a by reversal, first reversing the order-four row if its mark is a.
In the exceptional marked case c=0 (original order five), prune one
long arm at its tip. In K3 let uv be the unused edge and w the third
vertex. Use w-x-u-v, leaving xv. Either endpoint w or v can receive the
new mark without collision with the single old mark.
These extension results need a prefix. They exclude tops of globally
minimal counterexamples only for the corresponding prefix hypothesis.
-/
