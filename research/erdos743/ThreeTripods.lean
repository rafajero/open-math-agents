import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card

/-!
Three tripods. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The declaration in Erdos743 is copied for standalone checking.
-/
namespace Erdos743
def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
    ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet
end Erdos743

namespace E743.Three
variable {P L W : Type} [DecidableEq P] [DecidableEq L]

def available (O : Finset W) (src dst : W → P) (pay : W → L)
    (C : Finset P) (reserved : Finset L) : Finset L :=
  (O.filter fun w => src w ∉ C ∧ dst w ∉ C ∧ pay w ∉ reserved).image pay

theorem exactTest (O : Finset W) (src dst : W → P) (pay : W → L)
    (C : Finset P) (fixed paid : Finset L) :
    (∃ w ∈ O, src w ∉ C ∧ dst w ∉ C ∧ pay w ∉ fixed ∧ pay w ∉ paid) ↔
      (available O src dst pay C fixed \ paid).Nonempty := by
  simp only [Finset.Nonempty, Finset.mem_sdiff, available, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨w,h,a,b,c,d⟩
    exact ⟨_,⟨w,⟨h,a,b,c⟩,rfl⟩,d⟩
  · rintro ⟨_,⟨w,⟨h,a,b,c⟩,rfl⟩,d⟩
    exact ⟨w,h,a,b,c,d⟩

theorem threeColors (O : Finset W) (src dst : W → P) (pay : W → L)
    (C : Finset P) (fixed paid : Finset L)
    (h : 3 ≤ (available O src dst pay C fixed).card) (q : paid.card ≤ 2) :
    ∃ w ∈ O, src w ∉ C ∧ dst w ∉ C ∧ pay w ∉ fixed ∧ pay w ∉ paid := by
  rw [exactTest, Finset.sdiff_nonempty]
  intro sub
  have := Finset.card_le_card sub
  omega

open SimpleGraph
variable {V : Type} {n : ℕ} {S : Set ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}

/-- A slot is an original edge address, e.g. physical row and step.
The addresses may be reassigned by switching two edges. -/
structure Layout (V I : Type) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) where
  A : S → Type
  shape : (k : S) → SimpleGraph (A k)
  iso : (k : S) → T k ≃g shape k
  place : (k : S) → A k ↪ V
  edge : I ↪ Sym2 V
  owner : I → S
  realizes : ∀ (k : S) (a b : A k), (shape k).Adj a b →
    ∃ i, owner i = k ∧ edge i = s(place k a, place k b)

variable {I : Type} (D : Layout V I S T) (host : V ≃ Fin n)

def embed (k : S) : Fin k ↪ Fin n :=
  ((D.iso k).toEquiv.toEmbedding.trans (D.place k)).trans host.toEmbedding

theorem decode (k : S) {e : Sym2 (Fin n)}
    (h : e ∈ ((T k).map (embed D host k)).edgeSet) :
    ∃ i, D.owner i = k ∧ host.toEmbedding.sym2Map (D.edge i) = e := by
  rw [edgeSet_map] at h
  obtain ⟨z,hz,rfl⟩ := h
  induction z using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨i,hi,he⟩ := D.realizes k _ _ ((D.iso k).map_adj_iff.mpr ((T k).mem_edgeSet.mp hz))
    exact ⟨i,hi,by rw [he]; rfl⟩

include D host in
theorem toPacking : Erdos743.IsPacking n S T := by
  refine ⟨fun k => embed D host k, fun k => (embed D host k).injective, ?_⟩
  intro k l h
  apply Set.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,hi,ei⟩ := decode D host k he
  obtain ⟨j,hj,ej⟩ := decode D host l hf
  have eq := D.edge.injective (host.toEmbedding.sym2Map.injective (ei.trans ej.symm))
  subst j
  exact (ne_of_lt h) (congrArg Subtype.val (hi.symm.trans hj))

theorem covers (allEdges : ∀ a b : V, a ≠ b → ∃ i, D.edge i = s(a,b))
    (used : ∀ i, ∃ a b, (D.shape (D.owner i)).Adj a b ∧
      D.edge i = s(D.place (D.owner i) a, D.place (D.owner i) b))
    (a b : Fin n) (hab : a ≠ b) :
    ∃ k : S, s(a,b) ∈ ((T k).map (embed D host k)).edgeSet := by
  obtain ⟨i,h⟩ := allEdges (host.symm a) (host.symm b) (host.symm.injective.ne hab)
  obtain ⟨x,y,adj,eq⟩ := used i
  let k := D.owner i
  refine ⟨k, ?_⟩
  rw [edgeSet_map]
  refine ⟨s((D.iso k).symm x,(D.iso k).symm y), (T k).mem_edgeSet.mpr
    ((D.iso k).symm.map_adj_iff.mpr adj), ?_⟩
  have hxy := congrArg host.toEmbedding.sym2Map (eq.symm.trans h)
  change s(host (D.place k ((D.iso k) ((D.iso k).symm x))),
           host (D.place k ((D.iso k) ((D.iso k).symm y)))) = _
  simpa using hxy

end E743.Three

/-! Three ways to split the donor after a chord exchange.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. -/
namespace E743.Three

def parent (s j i : ℕ) := if i = s then j else i-1

/-- A list of vertex positions p and a list of original step numbers u.
Only the entries through length a are read. -/
structure Chain (N s j a : ℕ) (p u : ℕ → ℕ) : Prop where
  inside : ∀ i, i ≤ a → p i ≤ N
  simple : ∀ i k, i ≤ a → k ≤ a → p i = p k → i = k
  step : ∀ i, 1 ≤ i → i ≤ a →
    (p (i-1) = parent s j (u i) ∧ p i = u i) ∨
    (p i = parent s j (u i) ∧ p (i-1) = u i)

def Uses (a : ℕ) (u : ℕ → ℕ) (t : ℕ) := ∃ i, 1 ≤ i ∧ i ≤ a ∧ u i = t

structure Split (N s j a b : ℕ) (p u q v : ℕ → ℕ) : Prop where
  lengths : a+b = N
  left : Chain N s j a p u
  right : Chain N s j b q v
  partition : ∀ t, (1 ≤ t ∧ t ≤ N) ↔ Uses a u t ∨ Uses b v t
  separate : ∀ t, Uses a u t → ¬Uses b v t

variable {N s j : ℕ}

theorem cutBefore (h : j < s-1) (hs : s ≤ N) :
    Split N s j (s-1) (N-(s-1)) id id
      (fun i => if i = 0 then j else s-1+i) (fun i => s-1+i) := by
  refine ⟨by omega, ⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro i hi; simp only [id]; omega
  · intro i k _ _ he; exact he
  · intro i lo hi; left; simp only [parent,id,and_true]; split <;> omega
  · intro i hi; split <;> omega
  · intro i k hi hk he; split_ifs at he <;> omega
  · intro i lo hi; left; simp only [parent]; split_ifs <;> omega
  · intro t; constructor
    · rintro ⟨ht,he⟩
      by_cases g : t < s
      · exact .inl ⟨t,ht,by omega,rfl⟩
      · exact .inr ⟨t-(s-1),by omega,by omega,by dsimp only; omega⟩
    · rintro (⟨i,hi,he,rfl⟩|⟨i,hi,he,rfl⟩) <;> simp only [id] <;> omega
  · rintro _ ⟨i,hi,he,rfl⟩ ⟨k,hk,_,eq⟩; change s-1+k = i at eq; omega

theorem cutMark (h : j < s-1) (hs : s ≤ N) :
    Split N s j j (N-j) id id
      (fun i => if i ≤ s-1-j then s-1-i else j+i)
      (fun i => if i ≤ s-1-j then s-i else j+i) := by
  refine ⟨by omega, ⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro i hi; simp only [id]; omega
  · intro i k _ _ he; exact he
  · intro i lo hi; left; simp only [parent,id,and_true]; split <;> omega
  · intro i hi; split <;> omega
  · intro i k hi hk he; split_ifs at he <;> omega
  · intro i lo hi
    by_cases e : i ≤ s-1-j
    · right; simp only [parent]; split_ifs <;> omega
    · left; simp only [parent]; split_ifs <;> omega
  · intro t; constructor
    · rintro ⟨ht,he⟩
      by_cases g : t ≤ j
      · exact .inl ⟨t,ht,g,rfl⟩
      by_cases r : t < s
      · exact .inr ⟨s-t,by omega,by omega,by dsimp only; split <;> omega⟩
      · exact .inr ⟨t-j,by omega,by omega,by dsimp only; split <;> omega⟩
    · rintro (⟨i,hi,he,rfl⟩|⟨i,hi,he,rfl⟩)
      · simp only [id]; omega
      · dsimp only; split <;> omega
  · rintro _ ⟨i,hi,he,rfl⟩ ⟨k,hk,_,eq⟩; simp only [id] at eq; split at eq <;> omega

def skip (s j i : ℕ) := if i ≤ j then i else i+(s-1-j)

theorem cutMiddle (h : j < s-1) (hs : s ≤ N) :
    Split N s j (s-1-j) (N-(s-1-j)) (fun i => j+i) (fun i => j+i)
      (skip s j) (skip s j) := by
  refine ⟨by omega, ⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro i hi; omega
  · intro i k _ _ he; omega
  · intro i lo hi; left; simp only [parent,and_true]; split <;> omega
  · intro i hi; unfold skip; split <;> omega
  · intro i k hi hk he; unfold skip at he; split_ifs at he <;> omega
  · intro i lo hi; left; simp only [parent,skip,and_true]; split_ifs <;> omega
  · intro t; constructor
    · rintro ⟨ht,he⟩
      by_cases g : t ≤ j
      · exact .inr ⟨t,ht,by omega,by simp [skip,g]⟩
      by_cases r : t < s
      · exact .inl ⟨t-j,by omega,by omega,by dsimp only; omega⟩
      · exact .inr ⟨t-(s-1-j),by omega,by omega,by unfold skip; split <;> omega⟩
    · rintro (⟨i,hi,he,rfl⟩|⟨i,hi,he,rfl⟩)
      · dsimp only; omega
      · unfold skip; split <;> omega
  · rintro _ ⟨i,hi,he,rfl⟩ ⟨k,hk,_,eq⟩; simp only [skip] at eq; split at eq <;> omega

variable {V : Type}
def chord (A : ℕ → V) (s j i : ℕ) : Sym2 V := s(A (parent s j i), A i)
def stepEdge (A : ℕ → V) (i : ℕ) : Sym2 V := s(A (i-1), A i)

theorem physical {a : ℕ} {p u : ℕ → ℕ} (chain : Chain N s j a p u)
    (B : ℕ → V) (hb : ∀ i k, i ≤ N → k ≤ N → B i = B k → i = k) :
    Function.Injective (fun t : Fin (a+1) => B (p t)) ∧
    ∀ i, 1 ≤ i → i ≤ a → stepEdge (B ∘ p) i = chord B s j (u i) := by
  constructor
  · intro i k he
    have hi : i.val ≤ a := Nat.le_of_lt_succ i.isLt
    have hk : k.val ≤ a := Nat.le_of_lt_succ k.isLt
    exact Fin.ext (chain.simple i k hi hk (hb _ _ (chain.inside i hi) (chain.inside k hk) he))
  · intro i lo hi
    unfold stepEdge chord
    simp only [Function.comp_apply]
    rcases chain.step i lo hi with ⟨h,g⟩ | ⟨h,g⟩
    · rw [h,g]
    · rw [h,g,Sym2.eq_swap]

theorem switch (A B : ℕ → V) (f q : ℕ)
    (x : B (s-1) = A f) (y : B s = A (f+q+1)) (b : B j = A (f+q)) :
    (∀ i, chord A (f+q+1) f i =
      if i = f+q+1 then stepEdge B s else stepEdge A i) ∧
    (∀ i, chord B s j i =
      if i = s then stepEdge A (f+q+1) else stepEdge B i) := by
  constructor
  · intro i
    by_cases e : i = f+q+1
    · subst i; simp [chord,parent,stepEdge,x,y]
    · simp [chord,parent,stepEdge,e]
  · intro i
    by_cases e : i = s
    · subst i; simp [chord,parent,stepEdge,b,y]
    · simp [chord,parent,stepEdge,e]

/-- Arms in either direction from the branch point f.
The last arm uses the single new chord as its first edge. -/
theorem arms (A : ℕ → V) (f q g : ℕ) :
    (∀ t, 1 ≤ t → t ≤ f →
      stepEdge (fun i => A (f-i)) t = chord A (f+q+1) f (f+1-t)) ∧
    (∀ t, 1 ≤ t → t ≤ q →
      stepEdge (fun i => A (f+i)) t = chord A (f+q+1) f (f+t)) ∧
    (∀ t, 1 ≤ t → t ≤ g →
      stepEdge (fun i => if i = 0 then A f else A (f+q+i)) t = chord A (f+q+1) f (f+q+t)) := by
  refine ⟨?_,?_,?_⟩ <;> intro t lo hi <;> simp only [stepEdge,chord,parent]
  · rw [if_neg (by omega), show f+1-t-1 = f-t by omega,
        show f-(t-1) = f+1-t by omega, Sym2.eq_swap]
  · rw [if_neg (by omega), show f+(t-1) = f+t-1 by omega]
  · split_ifs <;> first | rfl | exfalso; omega | congr 2; omega

end E743.Three

namespace E743.Three
variable {A : Type} [DecidableEq A]

omit [DecidableEq A] in
theorem full (B U : Finset A) (sub : B ⊆ U) (k : ℕ)
    (h : B.card = k) (hu : U.card ≤ k) : B = U :=
  Finset.eq_of_subset_of_card_le sub (by omega)

theorem branch (B U : Finset A) (x : A) (sub : B ⊆ U) (hx : x ∉ B)
    (hit : x ∈ U) : insert x B ⊆ U ∧ (insert x B).card = B.card+1 :=
  ⟨Finset.insert_subset hit sub,Finset.card_insert_of_notMem hx⟩


variable {P K : Type} [DecidableEq P] [DecidableEq K]

inductive Escape (c₁ c₂ : ℕ) (offers : P → P → K → Prop) (exc : Finset P → Finset K → Prop) :
    Finset P → Finset K → Prop
  | exception {B L} (hb : B.card = c₁) (hl : L.card = c₂) (h : exc B L) :
      Escape c₁ c₂ offers exc B L
  | useOffer {B L x y z} (h : offers x y z) (hx : x ∉ B) (hy : y ∉ B) (hz : z ∉ L)
      (a : B.card < c₁ → Escape c₁ c₂ offers exc (insert x B) L)
      (b : B.card < c₁ → Escape c₁ c₂ offers exc (insert y B) L)
      (c : L.card < c₂ → Escape c₁ c₂ offers exc B (insert z L)) : Escape c₁ c₂ offers exc B L

theorem sound {c₁ c₂ : ℕ} {offers : P → P → K → Prop} {exc : Finset P → Finset K → Prop}
    {B U : Finset P} {L V : Finset K} (cert : Escape c₁ c₂ offers exc B L)
    (hu : U.card ≤ c₁) (hv : V.card ≤ c₂) (he : ¬exc U V)
    (hb : B ⊆ U) (hl : L ⊆ V) :
    ∃ x y z, offers x y z ∧ x ∉ U ∧ y ∉ U ∧ z ∉ V := by
  induction cert with
  | exception u v h =>
    rw [full _ _ hb c₁ u hu, full _ _ hl c₂ v hv] at h
    exact (he h).elim
  | @useOffer B L x y z h hx hy hz _ _ _ a b c =>
    by_cases X : x ∈ U
    · obtain ⟨sub,e⟩ := branch B U x hb hx X
      have := Finset.card_le_card sub
      exact a (by omega) sub hl
    by_cases Y : y ∈ U
    · obtain ⟨sub,e⟩ := branch B U y hb hy Y
      have := Finset.card_le_card sub
      exact b (by omega) sub hl
    by_cases Z : z ∈ V
    · obtain ⟨sub,e⟩ := branch L V z hl hz Z
      have := Finset.card_le_card sub
      exact c (by omega) hb sub
    exact ⟨x,y,z,h,X,Y,Z⟩


end E743.Three
