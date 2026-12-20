import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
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

/-! Edge addresses for tree packing. Rafael Jerônimo de Lima e Silva with Codex. -/
namespace E743.Three
open SimpleGraph
abbrev Orders (n : ℕ) := ↥(Set.Icc 2 n)
abbrev Jobs (n : ℕ) := Σ k : Orders n, Fin (k.val-1)
variable {n m : ℕ}

def triangle (n : ℕ) : Jobs n ≃ (Σ i : Fin n, Fin i.val) where
  toFun := fun ⟨k,t⟩ => ⟨⟨k.val-1,by have := k.property.1; have := k.property.2; omega⟩,t⟩
  invFun := fun ⟨i,t⟩ => ⟨⟨i.val+1,by change 2 ≤ i.val+1 ∧ i.val+1 ≤ n; have := t.isLt; omega⟩,⟨t.val,by simp⟩⟩
  left_inv := by
    rintro ⟨⟨k,hk⟩,t⟩
    obtain ⟨a,b⟩ := hk
    change 2 ≤ k at a
    cases k with
    | zero => omega
    | succ k => rfl
  right_inv := by rintro ⟨i,t⟩; rfl

scoped instance (n : ℕ) : Fintype (Jobs n) := Fintype.ofEquiv _ (triangle n).symm
theorem jobsCount (h : n = 2*m) :
    Fintype.card (Jobs n) = Fintype.card (Fin m × Fin (n-1)) := by
  have aux (r : ℕ) : 2*(∑ i ∈ Finset.range r, i) + r = r*r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, Nat.mul_succ (r+1) r, Nat.succ_mul r r]
      omega
  rw [Fintype.card_congr (triangle n), Fintype.card_sigma, Fintype.card_prod]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  have a := aux n
  have b : n*(n-1)+n=n*n := by
    cases n with
    | zero => rfl
    | succ k => simp [Nat.mul_succ]
  have c : n*(n-1)=2*(m*(n-1)) := by rw [← Nat.mul_assoc,← h]
  omega

variable {V : Type} {T : (k : ℕ) → SimpleGraph (Fin k)}
structure Pieces (V : Type) (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) where
  place : (k : Orders n) → Fin k.val ↪ V
  a : (k : Orders n) → Fin (k.val-1) → Fin k.val
  b : (k : Orders n) → Fin (k.val-1) → Fin k.val
  listEdges : ∀ k u v, (T k.val).Adj u v ↔
    ∃ t, s(a k t,b k t) = s(u,v)

variable (D : Pieces V n T)
def label (w : Jobs n) : Sym2 V :=
  s(D.place w.1 (D.a w.1 w.2), D.place w.1 (D.b w.1 w.2))

variable {I : Type} (e : I ↪ Sym2 V) (p : Jobs n ≃ I)
  (eqn : ∀ w, e (p w) = label D w)

def assemble (eqn : ∀ w, e (p w) = label D w) :
    Layout V I (Set.Icc 2 n) T where
  A k := Fin k.val
  shape k := T k.val
  iso _ := SimpleGraph.Iso.refl
  place := D.place
  edge := e
  owner i := (p.symm i).1
  realizes := by
    intro k a b hab
    obtain ⟨t,ht⟩ := (D.listEdges k a b).mp hab
    refine ⟨p ⟨k,t⟩,by simp,?_⟩
    rw [eqn]
    exact congrArg (D.place k).sym2Map ht

theorem usesAll (i : I) :
    let L := assemble D e p eqn
    ∃ a b, (L.shape (L.owner i)).Adj a b ∧
      L.edge i = s(L.place (L.owner i) a,L.place (L.owner i) b) := by
  let w := p.symm i
  refine ⟨D.a w.1 w.2,D.b w.1 w.2,(D.listEdges _ _ _).mpr ⟨w.2,rfl⟩,?_⟩
  change e i = label D (p.symm i)
  simpa only [Equiv.apply_symm_apply] using eqn (p.symm i)

noncomputable def assigned (h : n = 2*m) (ρ : Jobs n → Fin m × Fin (n-1))
    (onto : Function.Surjective ρ) (σ : Equiv.Perm (Fin m × Fin (n-1))) :
    Jobs n ≃ Fin m × Fin (n-1) :=
  (Equiv.ofBijective ρ ((Fintype.bijective_iff_surjective_and_card ρ).mpr
    ⟨onto,jobsCount h⟩)).trans σ

theorem packRows (host : V ≃ Fin n) (h : n = 2*m)
    (base : (Fin m × Fin (n-1)) ↪ Sym2 V) (ρ : Jobs n → Fin m × Fin (n-1))
    (onto : Function.Surjective ρ) (σ : Equiv.Perm (Fin m × Fin (n-1)))
    (localStep : ∀ w, base (σ (ρ w)) = label D w) :
    Erdos743.IsPacking n (Set.Icc 2 n) T :=
  toPacking (assemble D base (assigned h ρ onto σ) localStep) host

theorem oppositePrefixes {N L M : ℕ} (h : L+M=N) (t : ℕ) :
    (1 ≤ t ∧ t ≤ N) ↔ Uses L id t ∨ Uses M (fun i => N+1-i) t := by
  constructor
  · rintro ⟨a,b⟩
    by_cases c : t ≤ L
    · exact .inl ⟨t,a,c,rfl⟩
    · exact .inr ⟨N+1-t,by omega,by omega,by dsimp only; omega⟩
  · rintro (⟨i,a,b,rfl⟩|⟨i,a,b,rfl⟩) <;> simp only [id] <;> omega

theorem sharedDistinct {N L M i j : ℕ} (h : L+M=N) (a : i ≤ L) (b : j ≤ M) :
    i ≠ N+1-j := by omega

theorem prefixSuffix {N L : ℕ} (h : L ≤ N) (t : ℕ) :
    (1 ≤ t ∧ t ≤ N) ↔ Uses L id t ∨ Uses (N-L) (fun i => L+i) t := by
  constructor
  · rintro ⟨a,b⟩
    by_cases c : t ≤ L
    · exact .inl ⟨t,a,c,rfl⟩
    · exact .inr ⟨t-L,by omega,by omega,by dsimp only; omega⟩
  · rintro (⟨i,a,b,rfl⟩|⟨i,a,b,rfl⟩) <;> simp only [id] <;> omega

def swaps [DecidableEq I] (a b c d f g : I) : Equiv.Perm I :=
  ((Equiv.swap a b).trans (Equiv.swap c d)).trans (Equiv.swap f g)

theorem swapsApply [DecidableEq I] (a b c d f g x : I)
    (ab : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (ac : a ≠ f ∧ a ≠ g ∧ b ≠ f ∧ b ≠ g)
    (bc : c ≠ f ∧ c ≠ g ∧ d ≠ f ∧ d ≠ g) :
    swaps a b c d f g x =
      if x = a then b else if x = b then a else if x = c then d else
      if x = d then c else if x = f then g else if x = g then f else x := by
  simp only [swaps,Equiv.trans_apply,Equiv.swap_apply_def]
  grind

/-- A row recipe lists only its constituent pieces. -/
inductive Recipe (N : ℕ) (hits : ℕ → Prop) : Prop
  | full (all : ∀ i, 1 ≤ i → i ≤ N → hits i)
  | ordinary (l : ℕ) (h : l ≤ N)
      (a : ∀ i, 1 ≤ i → i ≤ l → hits i)
      (b : ∀ i, 1 ≤ i → i ≤ N-l → hits (l+i))
  | shared (l r : ℕ) (h : l+r=N)
      (a : ∀ i, 1 ≤ i → i ≤ l → hits i)
      (b : ∀ i, 1 ≤ i → i ≤ r → hits (N+1-i))
  | donor {s j a b : ℕ} {p u q v : ℕ → ℕ} (split : Split N s j a b p u q v)
      (left : ∀ i, 1 ≤ i → i ≤ a → hits (u i))
      (right : ∀ i, 1 ≤ i → i ≤ b → hits (v i))

theorem rowComplete {N : ℕ} {hits : ℕ → Prop} (r : Recipe N hits)
    (t : ℕ) (ht : 1 ≤ t ∧ t ≤ N) : hits t := by
  cases r with
  | full h => exact h _ ht.1 ht.2
  | ordinary l h a b =>
    rcases (prefixSuffix h t).mp ht with ⟨i,x,y,rfl⟩ | ⟨i,x,y,rfl⟩
    · exact a i x y
    · exact b i x y
  | shared l m h a b =>
    rcases (oppositePrefixes h t).mp ht with ⟨i,x,y,rfl⟩ | ⟨i,x,y,rfl⟩
    · exact a i x y
    · exact b i x y
  | donor s l r =>
    rcases (s.partition t).mp ht with ⟨i,x,y,rfl⟩ | ⟨i,x,y,rfl⟩
    · exact l i x y
    · exact r i x y

theorem rowOnto (ρ : Jobs n → Fin m × Fin (n-1))
    (rows : ∀ r, Recipe (n-1) (fun t => ∃ w, (ρ w).1 = r ∧ (ρ w).2.val+1 = t)) :
    Function.Surjective ρ := by
  rintro ⟨r,t⟩
  obtain ⟨w,a,b⟩ := rowComplete (rows r) (t.val+1) ⟨by omega,by omega⟩
  exact ⟨w,Prod.ext a (Fin.ext (Nat.add_right_cancel b))⟩

theorem packThree (host : V ≃ Fin n) (h : n = 2*m)
    (base : (Fin m × Fin (n-1)) ↪ Sym2 V) (ρ : Jobs n → Fin m × Fin (n-1))
    (rows : ∀ r, Recipe (n-1) (fun t => ∃ w, (ρ w).1 = r ∧ (ρ w).2.val+1 = t))
    (a b c d f g : Fin m × Fin (n-1))
    (loc : ∀ w, base (swaps a b c d f g (ρ w)) = label D w) :
    Erdos743.IsPacking n (Set.Icc 2 n) T :=
  packRows D host h base ρ (rowOnto ρ rows) _ loc

end E743.Three
namespace E743.Three
open SimpleGraph
variable {V : Type} {n m : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}
variable (D : Pieces V n T)

def Occurs (e : Sym2 V) : Prop := ∃ w, label D w = e

theorem packByOccurrences (host : V ≃ Fin n) (h : n = 2*m)
    (base : (Fin m × Fin (n-1)) ↪ Sym2 V)
    (σ : Equiv.Perm (Fin m × Fin (n-1)))
    (allEdges : ∀ a b : V, a ≠ b → ∃ i, base i = s(a,b))
    (rows : ∀ r, Recipe (n-1) (fun t =>
      ∀ i : Fin (n-1), i.val+1 = t → Occurs D (base (σ (r,i))))) :
    ∃ L : Layout V (Fin m × Fin (n-1)) (Set.Icc 2 n) T,
      Erdos743.IsPacking n (Set.Icc 2 n) T ∧
      ∀ a b : Fin n, a ≠ b → ∃ k : Orders n,
        s(a,b) ∈ ((T k.val).map (embed L host k)).edgeSet := by
  have all (i : Fin m × Fin (n-1)) : ∃ w, label D w = base i := by
    obtain ⟨⟨r,t⟩,rfl⟩ := σ.surjective i
    exact rowComplete (rows r) (t.val+1) ⟨by omega,by omega⟩ t rfl
  choose f hf using all
  have inj : Function.Injective f := by
    intro i j eq
    apply base.injective
    rw [← hf, ← hf, eq]
  let g := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,(jobsCount h).symm⟩)
  have eqn (w : Jobs n) : base (g.symm w) = label D w := by
    rw [← hf]
    exact congrArg (label D) (g.apply_symm_apply w)
  let L := assemble D base g.symm eqn
  exact ⟨L,toPacking L host,covers L host allEdges (usesAll D base g.symm eqn)⟩

theorem donorRow {N s j a b : ℕ} {p u q v : ℕ → ℕ}
    (split : Split N s j a b p u q v) (B : ℕ → V)
    (left : ∀ i, 1 ≤ i → i ≤ a → Occurs D (stepEdge (B ∘ p) i))
    (right : ∀ i, 1 ≤ i → i ≤ b → Occurs D (stepEdge (B ∘ q) i))
    (simple : ∀ i k, i ≤ N → k ≤ N → B i = B k → i = k) :
    Recipe N (fun t => Occurs D (chord B s j t)) := by
  refine .donor split ?_ ?_
  · intro i lo hi
    rw [← (physical split.left B simple).2 i lo hi]
    exact left i lo hi
  · intro i lo hi
    rw [← (physical split.right B simple).2 i lo hi]
    exact right i lo hi

theorem sourceInterval (A : ℕ → V) (f q g : ℕ)
    (l : ∀ t, 1 ≤ t → t ≤ f → Occurs D (stepEdge (fun i => A (f-i)) t))
    (r : ∀ t, 1 ≤ t → t ≤ q → Occurs D (stepEdge (fun i => A (f+i)) t))
    (z : ∀ t, 1 ≤ t → t ≤ g →
      Occurs D (stepEdge (fun i => if i = 0 then A f else A (f+q+i)) t))
    (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ f+q+g) :
    Occurs D (chord A (f+q+1) f i) := by
  obtain ⟨h₁,h₂,h₃⟩ := arms A f q g
  by_cases a : i ≤ f
  · have t := l (f+1-i) (by omega) (by omega)
    rw [h₁ _ (by omega) (by omega), show f+1-(f+1-i)=i by omega] at t
    exact t
  by_cases b : i ≤ f+q
  · have t := r (i-f) (by omega) (by omega)
    rw [h₂ _ (by omega) (by omega), show f+(i-f)=i by omega] at t
    exact t
  have t := z (i-(f+q)) (by omega) (by omega)
  rw [h₃ _ (by omega) (by omega), show f+q+(i-(f+q))=i by omega] at t
  exact t
end E743.Three
namespace E743.Three
open SimpleGraph

/-! Finite packing certificates. Rafael Jerônimo de Lima e Silva with Codex. -/
structure Table where
  pts : List (List ℕ)
  inv : List (List ℕ)
  own : List (List ℕ)

def get (l : List (List ℕ)) (i j : ℕ) := ((l[i]?).getD [])[j]?.getD 0

def predAt (l : List (List ℕ)) (k i : ℕ) :=
  if i ∈ (l[k]?).getD [] then 0 else i-1

def testRow (n : ℕ) (L : List (List ℕ)) (D : Table) (k i : ℕ) : Bool :=
  let a := get D.pts k i
  let b := get D.pts k (predAt L k i)
  decide (a < n) && get D.inv k a == i &&
    (i == 0 || (get D.own a b == k && get D.own b a == k))

def accepted (n : ℕ) (L : List (List ℕ)) (D : Table) : Bool :=
  (List.range n).all fun k => (List.range (k+1)).all fun i => testRow n L D k i

def HasShape {n : ℕ} (T : (k : ℕ) → SimpleGraph (Fin k)) (L : List (List ℕ)) :=
  ∃ name : (k : Orders n) → Fin k.val ≃ Fin k.val,
    ∀ k a b, (T k.val).Adj a b →
      (0 < (name k a).val ∧ (name k b).val = predAt L (k.val-1) (name k a).val) ∨
      (0 < (name k b).val ∧ (name k a).val = predAt L (k.val-1) (name k b).val)

theorem tableSound {n : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}
    {L : List (List ℕ)} (D : Table) (ok : accepted n L D = true)
    (shape : HasShape (n := n) T L) : Erdos743.IsPacking n (Set.Icc 2 n) T := by
  obtain ⟨name,hname⟩ := shape
  simp only [accepted,List.all_eq_true,List.mem_range,testRow,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true] at ok
  have valid (k : Orders n) (i : Fin k.val) :=
    ok (k.val-1) (by have : k.val ≤ n := k.property.2; have : 2 ≤ k.val := k.property.1; omega)
      i.val (by omega)
  let f (k : Orders n) (i : Fin k.val) : Fin n :=
    ⟨_,(valid k (name k i)).1.1⟩
  have tag (k : Orders n) (a b : Fin k.val) (e : (T k.val).Adj a b) :
      get D.own (f k a).val (f k b).val = k.val-1 := by
    rcases hname k a b e with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · have q := ((valid k (name k a)).2.resolve_left (by omega)).1
      rw [← hb] at q
      exact q
    · have q := ((valid k (name k b)).2.resolve_left (by omega)).2
      rw [← ha] at q
      exact q
  refine ⟨f,?_,?_⟩
  · intro k x y eq
    apply (name k).injective
    apply Fin.ext
    exact (valid k (name k x)).1.2.symm.trans
      ((congrArg (fun z : Fin n => get D.inv (k.val-1) z.val) eq).trans (valid k (name k y)).1.2)
  · intro k l lt
    apply Set.disjoint_left.mpr
    intro z
    induction z using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_edgeSet,map_adj']
      rintro ⟨_,a,b,h,rfl,rfl⟩ ⟨_,c,d,g,u,v⟩
      have q := tag l c d g
      rw [u,v,tag k a b h] at q
      have : 2 ≤ k.val := k.property.1
      omega
end E743.Three

namespace E743.Three

theorem pack6_0 {T : (k : ℕ) → SimpleGraph (Fin k)}
    (h : HasShape (n := 6) T [[],[],[],[2,3],[2,3],[2,3]]) : Erdos743.IsPacking 6 (Set.Icc 2 6) T := by
  refine tableSound ⟨[[],[3,5],[0,5,1],[2,3,4,5],[1,2,3,4,0],[0,1,2,3,4,5]],[[],[0,0,0,0,0,1],[0,2,0,0,0,1],[0,0,0,1,2,3],[4,0,1,2,3,0],[0,1,2,3,4,5]],[[0,5,5,5,4,2],[5,0,4,4,4,2],[5,4,0,3,3,3],[5,4,3,0,5,1],[4,4,3,5,0,5],[2,2,3,1,5,0]]⟩ ?_ h
  decide +kernel
theorem pack6_1 {T : (k : ℕ) → SimpleGraph (Fin k)}
    (h : HasShape (n := 6) T [[],[],[],[2,3],[2,3],[2,4]]) : Erdos743.IsPacking 6 (Set.Icc 2 6) T := by
  refine tableSound ⟨[[],[2,5],[1,4,2],[3,0,4,5],[1,2,3,5,0],[0,1,2,3,4,5]],[[],[0,0,0,0,0,1],[0,0,2,0,1,0],[1,0,0,0,2,3],[4,0,1,2,0,3],[0,1,2,3,4,5]],[[0,5,5,3,5,4],[5,0,4,4,2,4],[5,4,0,5,2,1],[3,4,5,0,3,3],[5,2,2,3,0,5],[4,4,1,3,5,0]]⟩ ?_ h
  decide +kernel
end E743.Three

namespace E743.Three
open SimpleGraph

variable {n : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}
variable {L : List (List ℕ)} {V : Type}

theorem predBound (l : List (List ℕ)) (k i : ℕ) (hi : 0 < i) :
    predAt l k i < i := by
  unfold predAt
  split <;> omega

/-- It suffices that every prescribed edge has the indicated parent.
For trees, the reverse implication can also be checked by counting. -/
def ExactParents (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (L : List (List ℕ)) (name : (k : Orders n) → Fin k.val ≃ Fin k.val) : Prop :=
  ∀ k a b, (T k.val).Adj a b ↔
    (0 < (name k a).val ∧ (name k b).val = predAt L (k.val-1) (name k a).val) ∨
    (0 < (name k b).val ∧ (name k a).val = predAt L (k.val-1) (name k b).val)

def child (k : Orders n) (i : Fin (k.val-1)) : Fin k.val := ⟨i.val+1,by omega⟩
def up (l : List (List ℕ)) (k : Orders n) (i : Fin (k.val-1)) : Fin k.val :=
  ⟨predAt l (k.val-1) (i.val+1),by
    have := predBound l (k.val-1) (i.val+1) (by omega)
    omega⟩

def piecesOfParents (name : (k : Orders n) → Fin k.val ≃ Fin k.val)
    (shape : ExactParents n T L name)
    (walk : (k : Orders n) → Fin k.val ↪ V) : Pieces V n T where
  place k := (name k).toEmbedding.trans (walk k)
  a k i := (name k).symm (child k i)
  b k i := (name k).symm (up L k i)
  listEdges := by
    intro k a b
    rw [shape]
    have lift (x y : Fin k.val) (h : 0 < (name k x).val)
        (e : (name k y).val = predAt L (k.val-1) (name k x).val) :
        ∃ i, (name k).symm (child k i) = x ∧ (name k).symm (up L k i) = y := by
      let i : Fin (k.val-1) := ⟨(name k x).val-1,by omega⟩
      have hi : i.val+1 = (name k x).val := by dsimp [i]; omega
      refine ⟨i, (name k).symm_apply_eq.mpr (Fin.ext hi), ?_⟩
      apply (name k).symm_apply_eq.mpr
      apply Fin.ext
      change predAt L (k.val-1) (i.val+1) = _
      rw [hi,e]
    constructor
    · rintro (⟨h,e⟩|⟨h,e⟩)
      · obtain ⟨i,u,v⟩ := lift a b h e
        exact ⟨i,by rw [u,v]⟩
      · obtain ⟨i,u,v⟩ := lift b a h e
        exact ⟨i,by rw [u,v,Sym2.eq_swap]⟩
    · rintro ⟨i,eq⟩
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · left; simp [child,up]
      · right; simp [child,up]

theorem childLabel (name : (k : Orders n) → Fin k.val ≃ Fin k.val)
    (shape : ExactParents n T L name)
    (walk : (k : Orders n) → Fin k.val ↪ V) (k : Orders n) (i : Fin (k.val-1)) :
    label (piecesOfParents name shape walk) ⟨k,i⟩ =
      s(walk k (child k i),walk k (up L k i)) := by
  simp [label,piecesOfParents]

theorem walksPack {m : ℕ} (h : n = 2*m) (host : V ≃ Fin n)
    (name : (k : Orders n) → Fin k.val ≃ Fin k.val)
    (shape : ExactParents n T L name)
    (walk : (k : Orders n) → Fin k.val ↪ V)
    (base : (Fin m × Fin (n-1)) ↪ Sym2 V)
    (σ : Equiv.Perm (Fin m × Fin (n-1)))
    (allEdges : ∀ a b : V, a ≠ b → ∃ i, base i = s(a,b))
    (rows : ∀ r, Recipe (n-1) (fun t =>
      ∀ i : Fin (n-1), i.val+1 = t → ∃ k j,
        s(walk k (child k j),walk k (up L k j)) = base (σ (r,i)))) :
    Erdos743.IsPacking n (Set.Icc 2 n) T := by
  let D := piecesOfParents name shape walk
  have steps (r : Fin m) : Recipe (n-1) (fun t =>
      ∀ i : Fin (n-1), i.val+1 = t → Occurs D (base (σ (r,i)))) := by
    have eq : (fun t => ∀ i : Fin (n-1), i.val+1 = t → Occurs D (base (σ (r,i)))) =
        (fun t => ∀ i : Fin (n-1), i.val+1 = t → ∃ k j,
          s(walk k (child k j),walk k (up L k j)) = base (σ (r,i))) := by
      funext t
      apply propext
      constructor
      · intro g i e
        obtain ⟨⟨k,j⟩,a⟩ := g i e
        exact ⟨k,j,(childLabel name shape walk k j).symm.trans a⟩
      · intro g i e
        obtain ⟨k,j,a⟩ := g i e
        exact ⟨⟨k,j⟩,(childLabel name shape walk k j).trans a⟩
    rw [eq]
    exact rows r
  obtain ⟨_,out,_⟩ := packByOccurrences D host h base σ allEdges steps
  exact out
end E743.Three
namespace E743.Three
variable {V : Type} {N d f q g s j a b : ℕ}
structure Route (V : Type) where
  w : ℕ → V
  marks : List ℕ

def Simple (A : ℕ → V) (d : ℕ) := ∀ i k, i ≤ d → k ≤ d → A i = A k → i = k
def Route.Hit (R : Route V) (d : ℕ) (e : Sym2 V) :=
  ∃ i, 1 ≤ i ∧ i ≤ d ∧ s(R.w (if i ∈ R.marks then 0 else i-1), R.w i) = e

def revPart (f i : ℕ) := if i ≤ f then f-i else i
def tri (A : ℕ → V) (f q : ℕ) : Route V :=
  ⟨A ∘ revPart f,[f+1,f+q+1]⟩
def rail (A : ℕ → V) : Route V := ⟨A,[]⟩

theorem triSimple {A : ℕ → V} (ha : Simple A N) (hf : f ≤ d) (hd : d ≤ N) :
    Simple (tri A f q).w d := by
  intro i k hi hk e
  change A (revPart f i) = A (revPart f k) at e
  have h := ha _ _ (by unfold revPart; split <;> omega : revPart f i ≤ N)
    (by unfold revPart; split <;> omega : revPart f k ≤ N) e
  unfold revPart at h
  split at h <;> split at h <;> omega

theorem triHit (A : ℕ → V) (hf : f ≤ d) (hq : 0 < q) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ d) :
    (tri A f q).Hit d (chord A (f+q+1) f t) := by
  by_cases ht : t ≤ f
  · let i := f+1-t
    refine ⟨i,by omega,by omega,?_⟩
    have a : i ≠ f+1 := by omega
    have b : i ≠ f+q+1 := by omega
    have c : t ≠ f+q+1 := by omega
    simp [tri,a,b,chord,parent,c,revPart,show i ≤ f by omega,
      show i-1 ≤ f by omega,show f-(i-1)=t by omega,show f-i=t-1 by omega,Sym2.eq_swap]
  refine ⟨t,lo,hi,?_⟩
  simp only [tri,Function.comp_apply,List.mem_cons,List.not_mem_nil,or_false,chord,parent]
  congr 2
  all_goals unfold revPart; split_ifs <;> omega

theorem railHit (A : ℕ → V) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ d) :
    (rail A).Hit d (stepEdge A t) :=
  ⟨t,lo,hi,by simp [rail,stepEdge]⟩

structure Deal (V : Type) (N : ℕ) where
  A : ℕ → V
  B : ℕ → V
  f : ℕ
  q : ℕ
  g : ℕ
  s : ℕ
  j : ℕ
  a : ℕ
  b : ℕ
  p : ℕ → ℕ
  u : ℕ → ℕ
  r : ℕ → ℕ
  v : ℕ → ℕ
  pos : 0 < f ∧ 0 < q ∧ 0 < g
  bound : f+q+g ≤ N
  cut : j < s-1 ∧ s ≤ N
  paid : 0 < a ∧ 0 < b
  sa : Simple A N
  sb : Simple B N
  x : B (s-1) = A f
  y : B s = A (f+q+1)
  z : B j = A (f+q)
  parts : Split N s j a b p u r v

namespace Deal
variable (D : Deal V N)
def len := D.f+D.q+D.g
def top := tri D.A D.f D.q
def left := rail (D.B ∘ D.p)
def right := rail (D.B ∘ D.r)
theorem valid : Simple D.top.w D.len ∧ Simple D.left.w D.a ∧ Simple D.right.w D.b := by
  refine ⟨triSimple D.sa (by unfold len; omega) D.bound,?_,?_⟩
  · intro i k hi hk eq
    exact D.parts.left.simple i k hi hk (D.sb _ _ (D.parts.left.inside i hi)
      (D.parts.left.inside k hk) eq)
  · intro i k hi hk eq
    exact D.parts.right.simple i k hi hk (D.sb _ _ (D.parts.right.inside i hi)
      (D.parts.right.inside k hk) eq)

theorem transfer (H : Sym2 V → Prop)
    (t : ∀ e, D.top.Hit D.len e → H e)
    (l : ∀ e, D.left.Hit D.a e → H e)
    (r : ∀ e, D.right.Hit D.b e → H e) :
    (∀ i, 1 ≤ i → i ≤ D.len → H (stepEdge D.A i)) ∧
    (∀ i, 1 ≤ i → i ≤ N → H (stepEdge D.B i)) := by
  obtain ⟨h,k⟩ := switch D.A D.B D.f D.q D.x D.y D.z
  have src (i) (lo : 1 ≤ i) (hi : i ≤ D.len) :=
    t _ (triHit D.A (by unfold len; omega) D.pos.2.1 i lo hi)
  have dst (i) (lo : 1 ≤ i) (hi : i ≤ N) : H (chord D.B D.s D.j i) := by
    rcases (D.parts.partition i).mp ⟨lo,hi⟩ with ⟨w,u,v,rfl⟩|⟨w,u,v,rfl⟩
    · rw [← (physical D.parts.left D.B D.sb).2 w u v]
      exact l _ (railHit _ w u v)
    · rw [← (physical D.parts.right D.B D.sb).2 w u v]
      exact r _ (railHit _ w u v)
  constructor
  · intro i lo hi
    by_cases e : i = D.f+D.q+1
    · subst i
      have a := dst D.s (by have := D.cut.1; omega) D.cut.2
      rwa [k,if_pos rfl] at a
    · have a := src i lo hi
      rwa [h,if_neg e] at a
  · intro i lo hi
    by_cases e : i = D.s
    · subst i
      have a := src (D.f+D.q+1) (by omega) (by unfold len; have := D.pos.2.2; omega)
      rwa [h,if_pos rfl] at a
    · have a := dst i lo hi
      rwa [k,if_neg e] at a
end Deal
end E743.Three
namespace E743.Three
variable {V I : Type} {n m : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}

theorem align [Fintype I] (p r : I ↪ Fin m) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, σ (p i) = r i := by
  classical
  suffices ∀ S : Finset I, ∃ σ : Equiv.Perm (Fin m), ∀ i ∈ S, σ (p i) = r i by
    obtain ⟨σ,h⟩ := this Finset.univ
    exact ⟨σ,fun i => h i (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨σ,h⟩ := ih
    refine ⟨σ.trans (Equiv.swap (σ (p i)) (r i)),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simp
    have ne : j ≠ i := by rintro rfl; contradiction
    rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne
      (fun e => ne (p.injective (σ.injective e))) (by rw [h j hj]; exact fun e => ne (r.injective e))]
    exact h j hj

def Models (G : SimpleGraph (Fin n)) (marks : List ℕ) :=
  ∃ φ : Fin n ≃ Fin n, ∀ a b, G.Adj a b ↔
    (0 < (φ a).val ∧ (φ b).val = if (φ a).val ∈ marks then 0 else (φ a).val-1) ∨
    (0 < (φ b).val ∧ (φ a).val = if (φ b).val ∈ marks then 0 else (φ b).val-1)

def Won (V : Type) (n m : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) (host : V ≃ Fin n) :=
  ∃ L : Layout V (Fin m × Fin (n-1)) (Set.Icc 2 n) T,
    Erdos743.IsPacking n (Set.Icc 2 n) T ∧
    ∀ a b : Fin n, a ≠ b → ∃ k : Orders n,
      s(a,b) ∈ ((T k.val).map (embed L host k)).edgeSet

def Found (R : ℕ → Route V) (N : ℕ) (e : Sym2 V) :=
  ∃ d, 1 ≤ d ∧ d ≤ N ∧ (R d).Hit d e

theorem finish (host : V ≃ Fin n) (h : n = 2*m)
    (base : (Fin m × Fin (n-1)) ↪ Sym2 V)
    (allEdges : ∀ a b : V, a ≠ b → ∃ i, base i = s(a,b))
    (R : ℕ → Route V)
    (ok : ∀ d, 1 ≤ d → d ≤ n-1 → Simple (R d).w d ∧ Models (T (d+1)) (R d).marks)
    (cover : ∀ i, Found R (n-1) (base i)) : Won V n m T host := by
  let L := List.ofFn (fun i : Fin n => (R i.val).marks)
  have params (k : Orders n) : 2 ≤ k.val ∧ k.val ≤ n := k.property
  have lk (k : Orders n) : (L[k.val-1]?).getD [] = (R (k.val-1)).marks := by
    have := params k
    simp [L,show k.val-1 < n by omega]
  have good (k : Orders n) : Simple (R (k.val-1)).w (k.val-1) ∧
      Models (T k.val) (R (k.val-1)).marks := by
    have := params k
    have g := ok (k.val-1) (by omega) (by omega)
    rw [show k.val-1+1=k.val by omega] at g
    exact g
  choose φ hp using fun k => (good k).2
  have exactP : ExactParents n T L φ := by
    intro k a b
    simpa only [predAt,lk] using hp k a b
  let walk : (k : Orders n) → Fin k.val ↪ V := fun k =>
    ⟨fun i => (R (k.val-1)).w i.val,fun i j eq =>
      Fin.ext ((good k).1 i j (by omega) (by omega) eq)⟩
  apply packByOccurrences (piecesOfParents φ exactP walk) host h base (Equiv.refl _) allEdges
  intro r
  apply Recipe.full
  intro t _ _ i _
  obtain ⟨d,lo,hi,j,a,b,e⟩ := cover (r,i)
  let k : Orders n := ⟨d+1,show 2 ≤ d+1 ∧ d+1 ≤ n from by omega⟩
  let z : Fin (k.val-1) := ⟨j-1,by simp [k]; omega⟩
  refine ⟨⟨k,z⟩,?_⟩
  rw [childLabel,Sym2.eq_swap,Equiv.refl_apply,← e]
  simp only [walk,Function.Embedding.coeFn_mk,up,child,predAt,k,z,Nat.add_sub_cancel,
    show j-1+1=j by omega]
  have key := lk k
  simp only [k,Nat.add_sub_cancel] at key
  rw [key]
end E743.Three
namespace E743.Three
variable {V I : Type} {N m : ℕ}

def key (N d : ℕ) := min d (N-d)
def tailPath (A : ℕ → V) (d : ℕ) := rail (fun i => A (d+i))
def divide (A : ℕ → V) (x d : ℕ) := if d = x then rail A else tailPath A x
theorem tailSimple {A : ℕ → V} {x d : ℕ} (h : Simple A N) (e : x+d=N) :
    Simple (tailPath A x).w d := by
  intro i j a b c
  exact Nat.add_left_cancel (h (x+i) (x+j) (by omega) (by omega) c)

inductive Role (V : Type) (N : ℕ)
| src (D : Deal V N)
| twin (D E : Deal V N) (sum : D.len+E.len=N) (rev : ∀ i, i ≤ N → E.A i = D.A (N-i))
| pay (D : Deal V N)

namespace Role
def line : Role V N → ℕ → V
| src D | twin D _ _ _ => D.A
| pay D => D.B
def size : Role V N → ℕ
| src D | twin D _ _ _ => D.len
| pay D => D.a
def pick (C : Role V N) (d : ℕ) : Route V :=
  match C with
  | src D => if d = D.len then D.top else tailPath D.A D.len
  | twin D E _ _ => if d = D.len then D.top else E.top
  | pay D => if d = D.a then D.left else D.right
inductive Source : Role V N → Deal V N → Prop
| one D : Source (.src D) D
| fst D E h r : Source (.twin D E h r) D
| snd D E h r : Source (.twin D E h r) E

theorem bounds (C : Role V N) : 1 ≤ C.size ∧ C.size ≤ N := by
  cases C with
  | src D | twin D _ _ _ =>
    exact ⟨by simp only [size,Deal.len]; have := D.pos; omega,D.bound⟩
  | pay D =>
    have := D.parts.lengths
    exact ⟨D.paid.1,by simp only [size]; omega⟩
theorem valid (C : Role V N) (d : ℕ) (eq : key N d = key N C.size)
    (lo : 1 ≤ d) (hi : d ≤ N) : Simple (C.pick d).w d ∧
    ((C.pick d).marks = [] ∨ ∃ D, Source C D ∧ d = D.len ∧ C.pick d = D.top) := by
  have b := C.bounds
  have alt : d ≠ C.size → C.size+d=N := by unfold key at eq; omega
  cases C with
  | src D =>
    simp only [pick,size] at *
    split
    · subst d; exact ⟨D.valid.1,.inr ⟨D,.one _,rfl,rfl⟩⟩
    · exact ⟨tailSimple D.sa (alt (by assumption)),.inl rfl⟩
  | twin D E h r =>
    simp only [pick,size] at *
    split
    · subst d; exact ⟨D.valid.1,.inr ⟨D,.fst _ _ _ _,rfl,rfl⟩⟩
    · have : d = E.len := by omega
      subst d
      exact ⟨E.valid.1,.inr ⟨E,.snd _ _ _ _,rfl,rfl⟩⟩
  | pay D =>
    have := D.parts.lengths
    simp only [pick,size] at *
    split
    · subst d; exact ⟨D.valid.2.1,.inl rfl⟩
    · have : d = D.b := by omega
      subst d
      exact ⟨D.valid.2.2,.inl rfl⟩
theorem lookup {C : Role V N} {D : Deal V N} (h : Source C D) (odd : N+1=2*m) :
    key N D.len = key N C.size ∧ C.pick D.len = D.top := by
  cases h with
  | one | fst => simp [size,pick]
  | snd A B e r =>
    have ne : D.len ≠ A.len := by omega
    simp only [size,pick,if_neg ne,key]
    exact ⟨by omega,trivial⟩
end Role

theorem allocate [Fintype I] (odd : N+1=2*m)
    (C : I → Role V N) (rows : I ↪ Fin m)
    (unique : Function.Injective (fun i => key N (C i).size))
    (A : Fin m → ℕ → V) (sa : ∀ r, Simple (A r) N)
    (top : ∃ i, (C i).size=N) :
    ∃ R : ℕ → Route V,
      (∀ i d, key N d = key N (C i).size → d ≤ N → R d = (C i).pick d) ∧
      (∀ r, (∀ i, rows i ≠ r) → ∃ x, 0 < x ∧ x < N ∧
        R x = rail (A r) ∧ R (N-x) = tailPath (A r) x) ∧
      ∀ d, 1 ≤ d → d ≤ N → Simple (R d).w d ∧
        ((R d).marks = [] ∨ ∃ i D, Role.Source (C i) D ∧ d = D.len ∧ R d = D.top) := by
  classical
  have small (d : ℕ) (hd : d ≤ N) : key N d < m := by unfold key; omega
  let p : I ↪ Fin m := ⟨fun i => ⟨_,small _ (C i).bounds.2⟩,
    fun _ _ e => unique (congrArg Fin.val e)⟩
  obtain ⟨σ,hσ⟩ := align p rows
  let F (x : Fin m) (d : ℕ) := if h : ∃ i, p i = x then (C h.choose).pick d
    else divide (A (σ x)) x.val d
  let R (d : ℕ) := F ⟨_,small (min d N) (min_le_right _ _)⟩ d
  have atKey (d) (hd : d ≤ N) (x : Fin m) (e : key N d = x.val) : R d = F x d := by
    unfold R
    congr 1
    apply Fin.ext
    simpa only [min_eq_left hd] using (show key N (min d N) = x.val by rwa [min_eq_left hd])
  have assigned (i : I) (d) (e : key N d = key N (C i).size) (hd : d ≤ N) :
      R d = (C i).pick d := by
    rw [atKey d hd (p i) e]
    have h : ∃ j, p j = p i := ⟨i,rfl⟩
    unfold F
    rw [dif_pos h,p.injective h.choose_spec]
  refine ⟨R,assigned,?_,?_⟩
  · intro r free
    obtain ⟨x,rfl⟩ := σ.surjective r
    have no : ¬∃ i, p i=x := by rintro ⟨i,rfl⟩; exact free i (hσ i).symm
    obtain ⟨i,hi⟩ := top
    have nz : x.val ≠ 0 := by
      intro e
      apply no
      exact ⟨i,Fin.ext (show key N (C i).size=x.val by simp [hi,key,e])⟩
    refine ⟨x.val,by omega,by omega,?_,?_⟩
    · rw [atKey _ (by omega) x (by unfold key; omega)]
      simp [F,no,divide]
    · rw [atKey _ (by omega) x (by unfold key; omega)]
      simp [F,no,divide,show N-x.val ≠ x.val by omega]
  · intro d lo hi
    let x : Fin m := ⟨_,small d hi⟩
    by_cases h : ∃ i, p i = x
    · obtain ⟨i,e⟩ := h
      have eq : key N d = key N (C i).size := congrArg Fin.val e.symm
      rw [assigned i d eq hi]
      obtain ⟨a,b⟩ := (C i).valid d eq lo hi
      exact ⟨a,b.imp_right (fun w => ⟨i,w⟩)⟩
    · rw [atKey d hi x rfl]
      unfold F
      rw [dif_neg h]
      unfold divide
      split
      · exact ⟨fun i j a b => sa _ i j (by omega) (by omega),.inl rfl⟩
      · have : x.val = min d (N-d) := rfl
        exact ⟨tailSimple (sa _) (by omega),.inl rfl⟩
end E743.Three
namespace E743.Three
variable {V I : Type} {N n m : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}

theorem tailHit (A : ℕ → V) {x i : ℕ} (lo : x < i) (hi : i ≤ N) :
    (tailPath A x).Hit (N-x) (stepEdge A i) := by
  refine ⟨i-x,by omega,by omega,?_⟩
  simp [tailPath,rail,stepEdge,show x+(i-x-1)=i-1 by omega,show x+(i-x)=i by omega]

theorem reverseStep (A B : ℕ → V) (rev : ∀ i, i ≤ N → B i = A (N-i))
    (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ N) :
    stepEdge A i = stepEdge B (N+1-i) := by
  unfold stepEdge
  rw [rev _ (by omega),rev _ (by omega),show N-(N+1-i-1)=i by omega,
    show N-(N+1-i)=i-1 by omega,Sym2.eq_swap]

def Active (C : I → Role V N) (D : Deal V N) := ∃ i, Role.Source (C i) D
def Paired (C : I → Role V N) := ∀ D, Active C D ↔ ∃ j, C j = .pay D

theorem geometry [Fintype I] (host : V ≃ Fin n) (h : n = 2*m) (hn : 1 ≤ n)
    (base : (Fin m × Fin (n-1)) ↪ Sym2 V)
    (allEdges : ∀ a b : V, a ≠ b → ∃ i, base i = s(a,b))
    (A : Fin m → ℕ → V) (sa : ∀ r, Simple (A r) (n-1))
    (edge : ∀ r (t : Fin (n-1)), base (r,t) = stepEdge (A r) (t.val+1))
    (C : I → Role V (n-1)) (rows : I ↪ Fin m)
    (orient : ∀ i t, 1 ≤ t → t ≤ n-1 → ∃ u, 1 ≤ u ∧ u ≤ n-1 ∧
      stepEdge (A (rows i)) t = stepEdge (C i).line u)
    (unique : Function.Injective (fun i => key (n-1) (C i).size))
    (top : ∃ i, (C i).size=n-1) (pairs : Paired C)
    (stars : ∀ D, Active C D → Models (T (D.len+1)) [D.f+1,D.f+D.q+1])
    (paths : ∀ d, 1 ≤ d → d ≤ n-1 → (∀ D, Active C D → d ≠ D.len) →
      Models (T (d+1)) []) : Won V n m T host := by
  classical
  have odd : n-1+1=2*m := by omega
  obtain ⟨R,set,free,ok⟩ := allocate odd C rows unique A sa top
  have installed (D) (act : Active C D) : R D.len = D.top := by
    obtain ⟨i,hi⟩ := act
    obtain ⟨e,a⟩ := Role.lookup hi odd
    exact (set i _ e D.bound).trans a
  apply finish host h base allEdges R
  · intro d lo hi
    obtain ⟨a,b⟩ := ok d lo hi
    refine ⟨a,?_⟩
    rcases b with b|⟨i,D,hs,rfl,e⟩
    · rw [b]
      apply paths d lo hi
      intro D act hd
      rw [hd,installed D act] at b
      contradiction
    · rw [e]
      exact stars D ⟨i,hs⟩
  have deal (D) (act : Active C D) :=
    D.transfer (Found R (n-1))
      (fun e w => ⟨D.len,by unfold Deal.len; have := D.pos; omega,D.bound,
        by rw [installed D act]; exact w⟩)
  have both (D) (act : Active C D) :
      (∀ i, 1 ≤ i → i ≤ D.len → Found R (n-1) (stepEdge D.A i)) ∧
      (∀ i, 1 ≤ i → i ≤ n-1 → Found R (n-1) (stepEdge D.B i)) := by
    obtain ⟨j,hj⟩ := (pairs D).mp act
    have sizes := D.parts.lengths
    have pos := D.paid
    have s := set j
    rw [hj] at s
    simp only [Role.size,Role.pick] at s
    apply deal D act
    · intro e w
      refine ⟨D.a,pos.1,by omega,?_⟩
      rwa [s _ rfl (by omega),if_pos rfl]
    · intro e w
      refine ⟨D.b,pos.2,by omega,?_⟩
      rwa [s _ (by unfold key; omega) (by omega),if_neg (by omega)]
  rintro ⟨r,t⟩
  rw [edge]
  by_cases used : ∃ i, rows i = r
  · obtain ⟨i,rfl⟩ := used
    obtain ⟨u,lo,hi,e⟩ := orient i (t.val+1) (by omega) (by omega)
    rw [e]
    cases hc : C i with
    | pay D =>
      exact (both D ((pairs D).mpr ⟨i,hc⟩)).2 u lo hi
    | src D =>
      by_cases h' : u ≤ D.len
      · exact (both D ⟨i,by rw [hc]; exact .one D⟩).1 u lo h'
      have s := set i
      rw [hc] at s
      simp only [Role.size,Role.pick] at s
      refine ⟨n-1-D.len,by omega,by omega,?_⟩
      rw [s _ (by unfold key; omega) (by omega),if_neg (by omega)]
      exact tailHit D.A (by omega) hi
    | twin D E sum rev =>
      by_cases h' : u ≤ D.len
      · exact (both D ⟨i,by rw [hc]; exact .fst _ _ _ _⟩).1 u lo h'
      rw [Role.line,reverseStep D.A E.A rev u lo hi]
      exact (both E ⟨i,by rw [hc]; exact .snd _ _ _ _⟩).1 _ (by omega) (by omega)
  · obtain ⟨x,a,b,hx,hy⟩ := free r (fun i e => used ⟨i,e⟩)
    by_cases z : t.val+1 ≤ x
    · refine ⟨x,a,by omega,?_⟩
      rw [hx]
      exact railHit _ _ (by omega) z
    · refine ⟨n-1-x,by omega,by omega,?_⟩
      rw [hy]
      exact tailHit _ (by omega) (by omega)
end E743.Three
namespace E743.Three
variable {V : Type} {N n m : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}

structure Offer (V : Type) (N : ℕ) where
  A : ℕ → V
  B : ℕ → V
  f : ℕ
  q : ℕ
  g : ℕ
  s : ℕ
  j : ℕ
  a : ℕ
  pos : 0 < f ∧ 0 < q ∧ 0 < g
  bound : f+q+g ≤ N
  cut : j < s-1 ∧ s ≤ N
  paid : 0 < a
  mode : a = s-1 ∨ a = j ∨ a = s-1-j
  sa : Simple A N
  sb : Simple B N
  x : B (s-1) = A f
  y : B s = A (f+q+1)
  z : B j = A (f+q)

theorem Offer.real (D : Offer V N) :
    ∃ p u r v, Split N D.s D.j D.a (N-D.a) p u r v := by
  rcases D.mode with h|h|h <;> rw [h]
  · exact ⟨_,_,_,_,cutBefore D.cut.1 D.cut.2⟩
  · exact ⟨_,_,_,_,cutMark D.cut.1 D.cut.2⟩
  · exact ⟨_,_,_,_,cutMiddle D.cut.1 D.cut.2⟩

noncomputable def Offer.build (D : Offer V N) : Deal V N :=
  ⟨D.A,D.B,D.f,D.q,D.g,D.s,D.j,D.a,N-D.a,_,_,_,_,D.pos,D.bound,D.cut,
    ⟨D.paid,by have := D.cut; have := D.mode; omega⟩,D.sa,D.sb,D.x,D.y,D.z,
    D.real.choose_spec.choose_spec.choose_spec.choose_spec⟩

def OnLine (P A : ℕ → V) (N : ℕ) :=
  (∀ i, i ≤ N → P i = A i) ∨ (∀ i, i ≤ N → P i = A (N-i))

theorem mapped {X Y : Type} (l : List X) (f : X → Y) (h : (l.map f).Nodup) :
    Function.Injective (fun i => f (l.get i)) := by
  intro i j eq
  let a : Fin (l.map f).length := ⟨i.val,by simp⟩
  let b : Fin (l.map f).length := ⟨j.val,by simp⟩
  have e : (l.map f).get a = (l.map f).get b := by simpa [a,b] using eq
  have ab := congrArg Fin.val (List.nodup_iff_injective_get.mp h e)
  exact Fin.ext ab

theorem casesList (host : V ≃ Fin n) (h : n = 2*m) (hn : 1 ≤ n)
    (base : (Fin m × Fin (n-1)) ↪ Sym2 V)
    (allEdges : ∀ a b : V, a ≠ b → ∃ i, base i = s(a,b))
    (A : Fin m → ℕ → V) (sa : ∀ r, Simple (A r) (n-1))
    (edge : ∀ r (t : Fin (n-1)), base (r,t) = stepEdge (A r) (t.val+1))
    (l : List (Fin m × Role V (n-1)))
    (dis : (l.map Prod.fst).Nodup)
    (unique : (l.map (fun p => key (n-1) p.2.size)).Nodup)
    (lines : ∀ p ∈ l, OnLine p.2.line (A p.1) (n-1))
    (top : ∃ p ∈ l, p.2.size=n-1)
    (pairs : ∀ D, (∃ p ∈ l, Role.Source p.2 D) ↔ ∃ p ∈ l, p.2 = .pay D)
    (stars : ∀ D, (∃ p ∈ l, Role.Source p.2 D) → Models (T (D.len+1)) [D.f+1,D.f+D.q+1])
    (paths : ∀ d, 1 ≤ d → d ≤ n-1 → (∀ D, (∃ p ∈ l, Role.Source p.2 D) → d ≠ D.len) →
      Models (T (d+1)) []) : Won V n m T host := by
  let C := fun i => (l.get i).2
  have mem (P : Role V (n-1) → Prop) : (∃ i, P (C i)) ↔ ∃ p ∈ l, P p.2 := by
    constructor
    · rintro ⟨i,e⟩; exact ⟨_,l.get_mem i,e⟩
    · rintro ⟨p,hp,e⟩
      obtain ⟨i,rfl⟩ := List.get_of_mem hp
      exact ⟨i,e⟩
  have act (D) : Active C D ↔ ∃ p ∈ l, Role.Source p.2 D := mem (fun c => Role.Source c D)
  refine geometry host h hn base allEdges A sa edge C ⟨_,mapped l _ dis⟩ ?_
    (mapped l _ unique) ((mem (fun c => c.size=n-1)).mpr top) ?_
    (fun D a => stars D ((act D).mp a)) (fun d a b k => paths d a b (fun D e => k D ((act D).mpr e)))
  · intro i t lo hi
    change ∃ u, 1 ≤ u ∧ u ≤ n-1 ∧ stepEdge (A (l.get i).1) t = stepEdge (l.get i).2.line u
    rcases lines _ (l.get_mem i) with e|e
    · exact ⟨t,lo,hi,by unfold stepEdge; rw [e _ hi,e _ (by omega)]⟩
    · exact ⟨_,by omega,by omega,reverseStep _ _ e t lo hi⟩
  · intro D
    exact ((act D).trans (pairs D)).trans (mem (fun c => c = .pay D)).symm
end E743.Three
namespace E743.Three
variable {V : Type} {N n m : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}

theorem srcOne (D E : Deal V N) : Role.Source (.src D) E ↔ D = E := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .one D
theorem srcPay (D E : Deal V N) : ¬Role.Source (.pay D) E := by
  intro h; cases h
theorem srcTwin (D E F : Deal V N) (h r) :
    Role.Source (.twin D E h r) F ↔ D = F ∨ E = F := by
  constructor
  · intro e; cases e
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact .fst _ _ _ _
    · exact .snd _ _ _ _

def Offer.length (P : Offer V N) := P.f+P.q+P.g
def Fits (T : (k : ℕ) → SimpleGraph (Fin k)) (P : Offer V N) :=
  Models (T (P.length+1)) [P.f+1,P.f+P.q+1]

structure Decomposition (V : Type) (n m : ℕ) where
  host : V ≃ Fin n
  even : n = 2*m
  pos : 1 ≤ n
  base : (Fin m × Fin (n-1)) ↪ Sym2 V
  allEdges : ∀ a b : V, a ≠ b → ∃ i, base i = s(a,b)
  A : Fin m → ℕ → V
  simple : ∀ r, Simple (A r) (n-1)
  edge : ∀ r (t : Fin (n-1)), base (r,t) = stepEdge (A r) (t.val+1)


theorem distinctOffers (B : Decomposition V n m) (P Q R : Offer V (n-1))
    (top : P.length = n-1)
    (trip : Fits T P ∧ Fits T Q ∧ Fits T R)
    (paths : ∀ d, 1 ≤ d → d ≤ n-1 → d ≠ P.length → d ≠ Q.length → d ≠ R.length →
      Models (T (d+1)) [])
    (a b c d e f : Fin m) (distinct : [a,b,c,d,e,f].Nodup)
    (labels : [key (n-1) P.length,
      key (n-1) Q.length,
      key (n-1) R.length,
      key (n-1) P.a,
      key (n-1) Q.a,
      key (n-1) R.a].Nodup)
    (orient : OnLine P.A (B.A a) (n-1) ∧
      OnLine Q.A (B.A b) (n-1) ∧
      OnLine R.A (B.A c) (n-1) ∧
      OnLine P.B (B.A d) (n-1) ∧
      OnLine Q.B (B.A e) (n-1) ∧
      OnLine R.B (B.A f) (n-1)) :
    Won V n m T B.host := by
  let l : List (Fin m × Role V (n-1)) := [ (a,.src P.build),
    (b,.src Q.build),
    (c,.src R.build),
    (d,.pay P.build),
    (e,.pay Q.build),
    (f,.pay R.build)]
  apply casesList B.host B.even B.pos B.base B.allEdges B.A B.simple B.edge l distinct labels
  · simp [l,Role.line]
    exact orient
  · exact ⟨(_,Role.src P.build),List.mem_cons_self,top⟩
  · intro D
    simp [l,srcOne,srcPay]
  · intro D h
    simp [l,srcOne,srcPay] at h
    rcases h with (rfl|rfl|rfl)
    · exact trip.1
    · exact trip.2.1
    · exact trip.2.2
  · intro d lo hi k
    apply paths d lo hi
    · exact k P.build (by simp [l,srcOne,srcPay])
    · exact k Q.build (by simp [l,srcOne,srcPay])
    · exact k R.build (by simp [l,srcOne,srcPay])



theorem sharedOffers (B : Decomposition V n m) (P Q R : Offer V (n-1))
    (top : P.length = n-1)
    (trip : Fits T P ∧ Fits T Q ∧ Fits T R)
    (paths : ∀ d, 1 ≤ d → d ≤ n-1 → d ≠ P.length → d ≠ Q.length → d ≠ R.length →
      Models (T (d+1)) [])
    (total : Q.length+R.length=n-1) (rev : ∀ i, i ≤ n-1 → R.A i = Q.A (n-1-i))
    (a b c d e : Fin m) (distinct : [a,b,c,d,e].Nodup)
    (labels : [key (n-1) P.length,
      key (n-1) Q.length,
      key (n-1) P.a,
      key (n-1) Q.a,
      key (n-1) R.a].Nodup)
    (orient : OnLine P.A (B.A a) (n-1) ∧
      OnLine Q.A (B.A b) (n-1) ∧
      OnLine P.B (B.A c) (n-1) ∧
      OnLine Q.B (B.A d) (n-1) ∧
      OnLine R.B (B.A e) (n-1)) :
    Won V n m T B.host := by
  let l : List (Fin m × Role V (n-1)) := [ (a,.src P.build),
    (b,.twin Q.build R.build total rev),
    (c,.pay P.build),
    (d,.pay Q.build),
    (e,.pay R.build)]
  have tt (F : Deal V (n-1)) := srcTwin Q.build R.build F total rev
  apply casesList B.host B.even B.pos B.base B.allEdges B.A B.simple B.edge l distinct labels
  · simp [l,Role.line]
    exact orient
  · exact ⟨(_,Role.src P.build),List.mem_cons_self,top⟩
  · intro D
    simp [l,srcOne,tt,srcPay]
  · intro D h
    simp [l,srcOne,tt,srcPay] at h
    rcases h with (rfl|rfl|rfl)
    · exact trip.1
    · exact trip.2.1
    · exact trip.2.2
  · intro d lo hi k
    apply paths d lo hi
    · exact k P.build (by simp [l,srcOne,tt,srcPay])
    · exact k Q.build (by simp [l,srcOne,tt,srcPay])
    · exact k R.build (by simp [l,srcOne,tt,srcPay])

end E743.Three
namespace E743.Three
variable {V : Type} {n m : ℕ}
def lowerPair (host : V ≃ Fin n) (p : Σ i : Fin n, Fin i.val) : Sym2 V :=
  s(host.symm p.1, host.symm ⟨p.2.val,by omega⟩)
theorem lowerInjective (host : V ≃ Fin n) : Function.Injective (lowerPair host) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [lowerPair,Sym2.eq_iff,Equiv.apply_eq_iff_eq] at h
  rcases h with ⟨rfl,e⟩|⟨e,f⟩
  · have eq := congrArg Fin.val e
    have : b=d := Fin.ext eq
    rw [this]
  · have h1 := congrArg Fin.val e
    have h2 := congrArg Fin.val f
    change a.val = d.val at h1
    change b.val = c.val at h2
    omega

theorem baseInjective (host : V ≃ Fin n) (h : n=2*m)
    (E : Fin m × Fin (n-1) → Sym2 V)
    (cover : ∀ a b, a ≠ b → ∃ i, E i = s(a,b)) : Function.Injective E := by
  have hits (z : Σ i : Fin n, Fin i.val) : ∃ i, E i = lowerPair host z := by
    apply cover
    intro eq
    have he := congrArg Fin.val (host.symm.injective eq)
    change z.1.val = z.2.val at he
    omega
  choose p hp using hits
  have inj : Function.Injective p := by
    intro a b he
    apply lowerInjective host
    rw [←hp,←hp,he]
  have onto := ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨inj,(Fintype.card_congr (triangle n)).symm.trans (jobsCount h)⟩).2
  intro i j he
  obtain ⟨a,rfl⟩ := onto i
  obtain ⟨b,rfl⟩ := onto j
  rw [hp,hp] at he
  rw [lowerInjective host he]

structure DirectedRows (V : Type) (n : ℕ) where
  row : ℕ → ℕ → V
  simple : ∀ r, r < n → Simple (row r) (n-1)
  reverse : ∀ r, r < n → ∀ i, i < n → row r i = row (n-1-r) (n-1-i)
  covers : ∀ a b, a ≠ b → ∃ r t, r < n ∧ 1 ≤ t ∧ t < n ∧ row r (t-1)=a ∧ row r t=b

def DirectedRows.reduce (P : DirectedRows V n) (host : V ≃ Fin n) (even : n=2*m)
    (pos : 1 ≤ n) : Decomposition V n m := by
  let E := fun i : Fin m × Fin (n-1) => stepEdge (P.row i.1) (i.2.val+1)
  have cov (a b : V) (ne : a ≠ b) : ∃ i, E i=s(a,b) := by
    obtain ⟨r,t,hr,l,u,x,y⟩ := P.covers a b ne
    have eq : stepEdge (P.row r) t = s(a,b) := by rw [stepEdge,x,y]
    by_cases small : r < m
    · refine ⟨(⟨r,small⟩,⟨t-1,by omega⟩),?_⟩
      change stepEdge (P.row r) (t-1+1)=_
      rwa [show t-1+1=t by omega]
    · have rev (i) (hi : i ≤ n-1) : P.row (n-1-r) i = P.row r (n-1-i) := by
        rw [P.reverse _ (by omega) _ (by omega),show n-1-(n-1-r)=r by omega]
      rw [reverseStep _ _ rev t l (by omega)] at eq
      refine ⟨(⟨n-1-r,by omega⟩,⟨n-1-t,by omega⟩),?_⟩
      change stepEdge (P.row (n-1-r)) (n-1-t+1)=_
      rwa [show n-1-t+1=n-1+1-t by omega]
  exact ⟨host,even,pos,⟨E,baseInjective host even E cov⟩,cov,
    fun r => P.row r,fun r => P.simple _ (by omega),fun _ _ => rfl⟩

def rotateHole (n r i : ℕ) := if i ≤ r then n-r+i else i-r-1
def nextIndex (n i : ℕ) := if i = n then 0 else i+1
def mirrorIndex (n i : ℕ) := if i = n then n else n-1-i

theorem avoidHole {r i : ℕ} (hr : r < n) (hi : i < n) :
    rotateHole n r i ≤ n ∧ rotateHole n r i ≠ n-1-r := by
  unfold rotateHole; split <;> omega

theorem keepArc {r i : ℕ} (hr : r < n) (hi : i ≤ n)
    (a : i ≠ n-1-r) (b : nextIndex n i ≠ n-1-r) :
    ∃ t, 1 ≤ t ∧ t < n ∧ rotateHole n r (t-1)=i ∧ rotateHole n r t=nextIndex n i := by
  unfold nextIndex at *
  by_cases c : i < n-1-r
  · refine ⟨i+r+2,by omega,by split at b <;> omega,?_,?_⟩ <;>
      unfold rotateHole <;> split_ifs <;> omega
  · refine ⟨i-(n-r)+1,by omega,by split at b <;> omega,?_,?_⟩ <;>
      unfold rotateHole <;> split_ifs <;> omega

structure Puncture (V : Type) (n : ℕ) where
  cycle : ℕ → ℕ → Option V
  gap : ∀ r, r < n → ∀ i, i≤n → (cycle r i = none ↔ i=n-1-r)
  simple : ∀ r, r < n → ∀ i j, i≤n → j≤n → cycle r i = cycle r j → i=j
  mirror : ∀ r, r < n → ∀ i, i≤n → cycle r i = cycle (n-1-r) (mirrorIndex n i)
  arcs : ∀ a b : V, a ≠ b → ∃ r i, r < n ∧ i≤n ∧ cycle r i = some a ∧
    cycle r (nextIndex n i) = some b

def Puncture.rows (C : Puncture V n) (v : V) : DirectedRows V n := by
  let A := fun r i => (C.cycle r (rotateHole n r i)).getD v
  have eq (r i) (hr : r < n) (hi : i < n) :
      C.cycle r (rotateHole n r i) = some (A r i) := by
    obtain ⟨le,ne⟩ := avoidHole hr hi
    have e := mt (C.gap r hr _ le).mp ne
    unfold A
    cases h : C.cycle r (rotateHole n r i) with
    | none => contradiction
    | some => rfl
  refine ⟨A,?_,?_,?_⟩
  · intro r hr i j hi hj e
    have h := C.simple r hr _ _ (avoidHole hr (show i < n by omega)).1
      (avoidHole hr (show j < n by omega)).1
      (by rw [eq r i hr (by omega),eq r j hr (by omega),e])
    unfold rotateHole at h
    split at h <;> split at h <;> omega
  · intro r hr i hi
    apply Option.some.inj
    rw [←eq _ _ hr hi,←eq _ _ (by omega) (by omega),C.mirror r hr _ (avoidHole hr hi).1]
    congr 1
    unfold mirrorIndex rotateHole
    split_ifs <;> omega
  · intro a b ne
    obtain ⟨r,i,hr,hi,x,y⟩ := C.arcs a b ne
    have bound : nextIndex n i ≤ n := by unfold nextIndex; split <;> omega
    obtain ⟨t,l,u,p,q⟩ := keepArc hr hi
      (fun e => by have := (C.gap r hr _ hi).mpr e; rw [x] at this; contradiction)
      (fun e => by have := (C.gap r hr _ bound).mpr e; rw [y] at this; contradiction)
    exact ⟨r,t,hr,l,u,by unfold A; rw [p,x]; rfl,by unfold A; rw [q,y]; rfl⟩

variable {G : Type} [AddCommGroup G]
structure Terrace (G : Type) [AddCommGroup G] (n : ℕ) where
  w : ℕ → G
  pos : 0 < n
  inj : ∀ i j, i < n → j < n → w i = w j → i=j
  onto : ∀ x, ∃ i, i < n ∧ w i=x
  dif : ∀ x, x ≠ 0 → ∃ i, i+1 < n ∧ w (i+1)-w i=x
  symm : ∀ i j, i < n → j < n → w (n-1-i)-w (n-1-j)=w i-w j

namespace Terrace
variable (W : Terrace G n)
def point (r i : ℕ) : Option G :=
  if i=n then none else some (W.w i-W.w (n-1-r))

theorem translate (i) (x : G) : ∃ r, r < n ∧ W.w i-W.w (n-1-r) = x := by
  obtain ⟨k,h,e⟩ := W.onto (W.w i-x)
  exact ⟨n-1-k,by omega,by rw [show n-1-(n-1-k)=k by omega,e,sub_sub_cancel]⟩

theorem cover (a b : Option G) (ne : a ≠ b) :
    ∃ r i, r < n ∧ i≤n ∧ W.point r i=a ∧ W.point r (nextIndex n i)=b := by
  have hn := W.pos
  cases a with
  | none =>
    cases b with
    | none => contradiction
    | some y =>
      obtain ⟨r,h,e⟩ := W.translate 0 y
      exact ⟨r,n,h,le_rfl,by simp [point],by simp [point,nextIndex,e,show 0≠n by omega]⟩
  | some x =>
    cases b with
    | none =>
      obtain ⟨r,h,e⟩ := W.translate (n-1) x
      refine ⟨r,n-1,h,by omega,?_,?_⟩ <;>
        simp [point,nextIndex,show n-1≠n by omega,show n-1+1=n by omega,e]
    | some y =>
      obtain ⟨i,h,d⟩ := W.dif (y-x) (sub_ne_zero.mpr (fun e => ne (congrArg some e.symm)))
      obtain ⟨r,u,e⟩ := W.translate i x
      have a : W.w (i+1)-W.w (n-1-r)=y := by
        apply (sub_left_inj (a:=x)).mp
        conv => lhs; rhs; rw [←e]
        rw [sub_sub_sub_cancel_right,d]
      refine ⟨r,i,u,by omega,?_,?_⟩ <;>
        simp [point,nextIndex,show i≠n by omega,show i+1≠n by omega,e,a]

def puncture (name : Option G ≃ Option V) (zero : name (some 0)=none) : Puncture V n := by
  refine ⟨fun r i => name (W.point r i),?_,?_,?_,?_⟩
  · intro r hr i hi
    rw [←zero,name.apply_eq_iff_eq]
    by_cases h : i=n
    · simp [point,h,show n ≠ n-1-r by omega]
    simp only [point,if_neg h,Option.some.injEq,sub_eq_zero]
    exact ⟨W.inj _ _ (by omega) (by omega),fun e => congrArg _ e⟩
  · intro r hr i j hi hj e
    simp only [name.apply_eq_iff_eq,point] at e
    split at e <;> split at e
    · omega
    · contradiction
    · contradiction
    · exact W.inj _ _ (by omega) (by omega) (sub_left_inj.mp (Option.some.inj e))
  · intro r hr i hi
    by_cases h : i=n
    · simp [point,h,mirrorIndex]
    simp only [point,mirrorIndex,if_neg h,if_neg (show n-1-i ≠ n by omega)]
    rw [W.symm i (n-1-r) (by omega) (by omega)]
  · intro a b ne
    obtain ⟨r,i,h,k,x,y⟩ := W.cover (name.symm (some a)) (name.symm (some b))
      (fun e => ne (Option.some.inj (name.symm.injective e)))
    exact ⟨r,i,h,k,by rw [x,name.apply_symm_apply],by rw [y,name.apply_symm_apply]⟩
end Terrace

def zig (n i : ℕ) := if i%2=0 then i/2 else n-1-i/2

theorem zigBound {i : ℕ} (hi : i < n) : zig n i < n := by
  unfold zig; split <;> omega

theorem zigDiff {i : ℕ} (hi : i+1 < n) :
    (zig n (i+1) : ZMod n) - zig n i =
      ↑(if (i+1)%2=0 then i+1 else n-(i+1)) := by
  split
  · have e : zig n (i+1)+n = i+1+zig n i := by unfold zig; split_ifs <;> omega
    apply sub_eq_iff_eq_add.mpr
    rw [←Nat.cast_add,←e,Nat.cast_add,ZMod.natCast_self,add_zero]
  · have e : zig n (i+1) = n-(i+1)+zig n i := by unfold zig; split_ifs <;> omega
    apply sub_eq_iff_eq_add.mpr
    rw [←Nat.cast_add,e]

theorem zigReflect (even : n=2*m) {i : ℕ} (hi : i < n) :
    (zig n (n-1-i) : ZMod n) = zig n i + (m : ZMod n) := by
  have e : zig n (n-1-i) = zig n i + m ∨ zig n (n-1-i) + n = zig n i + m := by
    unfold zig; split_ifs <;> omega
  rw [←Nat.cast_add]
  rcases e with a|a
  · rw [a]
  · rw [←a,Nat.cast_add,ZMod.natCast_self,add_zero]

def zigTerrace (even : n=2*m) (pos : 0 < n) : Terrace (ZMod n) n := by
  letI : NeZero n := ⟨by omega⟩
  refine ⟨fun i => ↑(zig n i),pos,?_,?_,?_,?_⟩
  · intro i j hi hj e
    have h := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (zigBound hi),ZMod.val_natCast_of_lt (zigBound hj)] at h
    unfold zig at h
    split at h <;> split at h <;> omega
  · intro x
    have hx := x.val_lt
    let i := if x.val < m then 2*x.val else 2*(n-1-x.val)+1
    have hi : i < n := by unfold i; split <;> omega
    have h : zig n i = x.val := by unfold zig i; split_ifs <;> omega
    exact ⟨i,hi,by rw [h,ZMod.natCast_zmod_val]⟩
  · intro x ne
    have hx := x.val_lt
    have nz : x.val ≠ 0 := by
      intro e
      exact ne (by rw [←ZMod.natCast_zmod_val x,e,Nat.cast_zero])
    let i := if x.val%2=0 then x.val-1 else n-x.val-1
    have hi : i+1 < n := by unfold i; split <;> omega
    have h : (if (i+1)%2=0 then i+1 else n-(i+1)) = x.val := by
      unfold i; split_ifs <;> omega
    exact ⟨i,hi,by rw [zigDiff hi,h,ZMod.natCast_zmod_val]⟩
  · intro i j hi hj
    rw [zigReflect even hi,zigReflect even hj,add_sub_add_right_eq_sub]

noncomputable def waleckiZ (even : n=2*m) (pos : 0 < n) :
    Decomposition (ZMod n) n m := by
  letI : NeZero n := ⟨by omega⟩
  let C := (zigTerrace even pos).puncture (Equiv.swap (some 0) none)
    (Equiv.swap_apply_left _ _)
  exact (C.rows 0).reduce (ZMod.finEquiv n).toEquiv.symm even pos

def foldU (m i : ℕ) := if i < m then zig m i else zig m (2*m-1-i)+m
theorem uBound {i : ℕ} (even : n=2*m) (hi : i < n) : foldU m i < n := by
  unfold foldU
  split
  · have := zigBound (show i < m by omega); omega
  · have := zigBound (show 2*m-1-i < m by omega); omega

theorem uReflect (even : n=2*m) {i : ℕ} (hi : i < n) :
    (foldU m (n-1-i) : ZMod n) = foldU m i + (m : ZMod n) := by
  have e : foldU m (n-1-i) = foldU m i + m ∨ foldU m (n-1-i) + n = foldU m i + m := by
    unfold foldU
    rw [show 2*m-1-(n-1-i)=i by omega,show 2*m-1-i=n-1-i by omega]
    split_ifs <;> omega
  rw [←Nat.cast_add]
  rcases e with a|a
  · rw [a]
  · rw [←a,Nat.cast_add,ZMod.natCast_self,add_zero]

def uTerrace (even : n=2*m) (pos : 0 < n) : Terrace (ZMod n) n := by
  letI : NeZero n := ⟨by omega⟩
  let w := fun i => (foldU m i : ZMod n)
  have sym (i j) (hi : i < n) (hj : j < n) :
      w (n-1-i)-w (n-1-j)=w i-w j := by
    unfold w
    rw [uReflect even hi,uReflect even hj,add_sub_add_right_eq_sub]
  refine ⟨w,pos,?_,?_,?_,sym⟩
  · intro i j hi hj e
    have h := congrArg ZMod.val e
    unfold w at h
    rw [ZMod.val_natCast_of_lt (uBound even hi),ZMod.val_natCast_of_lt (uBound even hj)] at h
    have inj (a b) (ha : a < m) (hb : b < m) (he : zig m a=zig m b) : a=b := by
      unfold zig at he; split at he <;> split at he <;> omega
    unfold foldU at h
    split at h <;> split at h
    · exact inj _ _ (by omega) (by omega) h
    · have := zigBound (show i < m by omega); omega
    · have := zigBound (show j < m by omega); omega
    · have := inj _ _ (by omega) (by omega) (Nat.add_right_cancel h); omega
  · intro x
    have hx := x.val_lt
    let k := if x.val < m then x.val else x.val-m
    have hk : k < m := by unfold k; split <;> omega
    let j := if 2*k < m then 2*k else 2*(m-1-k)+1
    have hj : j < m := by unfold j; split <;> omega
    have he : zig m j=k := by unfold zig j; split_ifs <;> omega
    by_cases e : x.val < m
    · exact ⟨j,by omega,by simp [w,foldU,hj,he,k,e]⟩
    · refine ⟨2*m-1-j,by omega,?_⟩
      have h : foldU m (2*m-1-j) = x.val := by
        rw [foldU,if_neg (by omega),show 2*m-1-(2*m-1-j)=j by omega,he]
        unfold k; split <;> omega
      unfold w; rw [h,ZMod.natCast_zmod_val]
  · intro x ne
    have hx := x.val_lt
    have nz : x.val ≠ 0 := by
      intro e
      exact ne (by rw [←ZMod.natCast_zmod_val x,e,Nat.cast_zero])
    by_cases center : x.val = m
    · refine ⟨m-1,by omega,?_⟩
      rw [show m-1+1=m by omega,show w m = w (m-1)+↑m from by
        simpa only [show n-1-(m-1)=m by omega] using uReflect even (show m-1 < n by omega),
        add_sub_cancel_left,←center,ZMod.natCast_zmod_val]
    let k := min x.val (n-x.val)
    have hk : 0<k ∧ k < m := by unfold k; omega
    let i := m-k-1
    have hi : i+1 < m := by unfold i; omega
    have diff : w (i+1)-w i = ↑k ∨ w i-w (i+1)=↑k := by
      have a : zig m (i+1)=k+zig m i ∨ zig m i=k+zig m (i+1) := by
        have : i+k+1=m := by unfold i; omega
        unfold zig; split_ifs <;> omega
      simp only [w,foldU,if_pos hi,if_pos (show i < m by omega),sub_eq_iff_eq_add,←Nat.cast_add]
      exact a.imp (congrArg _) (congrArg _)
    have orient : w (i+1)-w i=x ∨ w i-w (i+1)=x := by
      by_cases e : k=x.val
      · rwa [e,ZMod.natCast_zmod_val] at diff
      have h : (k : ZMod n) = -x := by
        rw [show k=n-x.val by unfold k at *; omega,Nat.cast_sub (by omega),
          ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]
      rw [h] at diff
      rcases diff with a|a
      · right; rw [←neg_sub,a,neg_neg]
      · left; rw [←neg_sub,a,neg_neg]
    rcases orient with a|a
    · exact ⟨i,by omega,a⟩
    · refine ⟨n-1-(i+1),by omega,?_⟩
      rw [show n-1-(i+1)+1=n-1-i by omega,sym _ _ (by omega) (by omega),a]

noncomputable def waleckiU (even : n=2*m) (pos : 0 < n) :
    Decomposition (ZMod n) n m := by
  letI : NeZero n := ⟨by omega⟩
  let C := (uTerrace even pos).puncture (Equiv.swap (some 0) none)
    (Equiv.swap_apply_left _ _)
  exact (C.rows 0).reduce (ZMod.finEquiv n).toEquiv.symm even pos
end E743.Three
namespace E743.Three
variable {n : ℕ} {T : SimpleGraph (Fin n)}

def reorder (o a b i : ℕ) :=
  if i ≤ o then i else if i ≤ o+a then i+b else if i ≤ o+a+b then i-a else i

theorem undo (o a b i : ℕ) : reorder o b a (reorder o a b i) = i := by
  unfold reorder
  split_ifs <;> omega

def swapBlocks (o a b : ℕ) (h : o+a+b<n) : Fin n ≃ Fin n where
  toFun i := ⟨reorder o a b i,by unfold reorder; split_ifs <;> omega⟩
  invFun i := ⟨reorder o b a i,by unfold reorder; split_ifs <;> omega⟩
  left_inv i := Fin.ext (undo _ _ _ _)
  right_inv i := Fin.ext (undo _ _ _ _)

def father (l : List ℕ) (i : ℕ) := if i ∈ l then 0 else i-1
theorem moveModels {l r : List ℕ} (g : Models T l) (o a b : ℕ) (h : o+a+b<n)
    (pred : ∀ i, 0 < i → i < n → reorder o a b (father l i) = father r (reorder o a b i)) :
    Models T r := by
  obtain ⟨φ,eq⟩ := g
  refine ⟨φ.trans (swapBlocks o a b h),?_⟩
  have side (i j : Fin n) :
      (0 < i.val ∧ j.val = father l i.val) ↔
      (0 < reorder o a b i.val ∧ reorder o a b j.val = father r (reorder o a b i.val)) := by
    have pos : 0 < reorder o a b i.val ↔ 0 < i.val := by unfold reorder; split_ifs <;> omega
    rw [pos]
    constructor
    · rintro ⟨p,e⟩
      exact ⟨p,by rw [e,pred _ p i.isLt]⟩
    · rintro ⟨p,e⟩
      rw [←pred _ p i.isLt] at e
      have k := congrArg (reorder o b a) e
      rw [undo,undo] at k
      exact ⟨p,k⟩
  intro i j
  rw [eq]
  exact or_congr (side _ _) (side _ _)

theorem switch12 {f q g : ℕ} (h : f+q+g+1=n) (a : 0 < f) (b : 0 < q)
    (model : Models T [f+1,f+q+1]) : Models T [q+1,q+f+1] := by
  apply moveModels model 0 f q (by omega)
  intro i hi bound
  simp only [father,List.mem_cons,List.not_mem_nil,or_false]
  by_cases x : i=f+1
  · subst i; simp [reorder]; split_ifs <;> omega
  by_cases y : i=f+q+1
  · subst i; simp [reorder]; omega
  simp only [if_neg (not_or_intro x y)]
  unfold reorder
  split_ifs <;> omega

theorem switch23 {f q g : ℕ} (h : f+q+g+1=n) (a : 0 < q) (b : 0 < g)
    (model : Models T [f+1,f+q+1]) : Models T [f+1,f+g+1] := by
  apply moveModels model f q g (by omega)
  intro i hi bound
  simp only [father,List.mem_cons,List.not_mem_nil,or_false]
  by_cases x : i=f+1
  · subst i; simp [reorder]; split_ifs <;> omega
  by_cases y : i=f+q+1
  · subst i; simp [reorder]; split_ifs <;> omega
  simp only [if_neg (not_or_intro x y)]
  unfold reorder
  split_ifs <;> omega

theorem allOrders {f q g : ℕ} (h : f+q+g+1=n) (a : 0 < f) (b : 0 < q) (c : 0 < g)
    (model : Models T [f+1,f+q+1]) :
    Models T [q+1,q+f+1] ∧ Models T [f+1,f+g+1] ∧ Models T [q+1,q+g+1] ∧
    Models T [g+1,g+f+1] ∧ Models T [g+1,g+q+1] := by
  have x := switch12 h a b model
  have y := switch23 h b c model
  have z := switch23 (f:=q) (by omega) a c x
  exact ⟨x,y,z,switch12 (g:=q) (by omega) a c y,switch12 (g:=f) (by omega) b c z⟩

theorem fitPerm {V : Type} {N : ℕ} {G : (k : ℕ) → SimpleGraph (Fin k)}
    (D : Offer V N) (f q g : ℕ) (h : D.length=f+q+g)
    (model : Models (G (D.length+1)) [f+1,f+q+1])
    (perm : (D.f=f ∧ D.q=q ∧ D.g=g) ∨ (D.f=q ∧ D.q=f ∧ D.g=g) ∨
      (D.f=f ∧ D.q=g ∧ D.g=q) ∨ (D.f=q ∧ D.q=g ∧ D.g=f) ∨
      (D.f=g ∧ D.q=f ∧ D.g=q) ∨ (D.f=g ∧ D.q=q ∧ D.g=f)) : Fits G D := by
  have pos := D.pos
  obtain ⟨m1,m2,m3,m4,m5⟩ := allOrders (f:=f) (q:=q) (g:=g) (T:=G (D.length+1))
    (by omega) (by omega) (by omega) (by omega) model
  unfold Fits
  rcases perm with h|h|h|h|h|h <;> rw [h.1,h.2.1] <;> assumption
end E743.Three
namespace E743.Three
variable {n m : ℕ} {G : Type} [AddCommGroup G]

def formula (w : ℕ → G) (delta : G) (r t : ℕ) : Option G :=
  if t=r then none else if t < r then some (w (r-1-t)-w r)
  else some (delta+w (t-r-1)-w r)

theorem formulaCorrect (W : Terrace G n) (delta : G)
    (rev : ∀ i, i < n → W.w (n-1-i) = W.w i + delta)
    (r t : ℕ) (hr : r < n) (ht : t < n) :
    W.point r (rotateHole n r t) = formula W.w delta r t := by
  by_cases e : t=r
  · subst t
    simp [rotateHole,Terrace.point,formula,show n-r+r=n by omega]
  by_cases small : t < r
  · rw [rotateHole,if_pos (by omega),Terrace.point,if_neg (by omega),formula,
      if_neg e,if_pos small,show n-r+t=n-1-(r-1-t) by omega,W.symm _ _ (by omega) hr]
  · rw [rotateHole,if_neg (by omega),Terrace.point,if_neg (by omega),formula,
      if_neg e,if_neg small]
    have x := W.symm (t-r-1) (n-1-r) (by omega) (by omega)
    rw [show n-1-(n-1-r)=r by omega,rev _ (by omega),add_comm (W.w _) delta] at x
    exact congrArg some x.symm

theorem formulaRow {V : Type} (W : Terrace G n) (delta : G)
    (rev : ∀ i, i < n → W.w (n-1-i) = W.w i + delta)
    (name : Option G ≃ Option V) (zero : name (some 0)=none) (v : V)
    (r t : ℕ) (hr : r < n) (ht : t < n) :
    ((W.puncture name zero).rows v).row r t =
      (name (formula W.w delta r t)).getD v := by
  rw [← formulaCorrect W delta rev r t hr ht]
  rfl

structure Witness (w : ℕ → G) (delta : G) (n : ℕ) where
  r : ℕ
  R : ℕ
  f : ℕ
  q : ℕ
  g : ℕ
  s : ℕ
  j : ℕ
  a : ℕ
  hr : r < n
  hR : R < n
  pos : 0 < f ∧ 0 < q ∧ 0 < g
  bound : f+q+g ≤ n-1
  cut : j < s-1 ∧ s ≤ n-1
  paid : 0 < a
  mode : a = s-1 ∨ a = j ∨ a = s-1-j
  x : formula w delta R (s-1) = formula w delta r f
  y : formula w delta R s = formula w delta r (f+q+1)
  z : formula w delta R j = formula w delta r (f+q)

def realizeWitness {V : Type} (W : Terrace G n) (delta : G)
    (rev : ∀ i, i < n → W.w (n-1-i) = W.w i + delta)
    (name : Option G ≃ Option V) (zero : name (some 0)=none) (v : V)
    (p : Witness W.w delta n) : Offer V (n-1) := by
  let P := (W.puncture name zero).rows v
  have a := p.pos
  have b := p.bound
  have c := p.cut
  have d := p.hr
  have e := p.hR
  have tr (i j) (u : i < n) (l : j < n)
      (h : formula W.w delta p.R i = formula W.w delta p.r j) :
      P.row p.R i = P.row p.r j := by
    unfold P
    rw [formulaRow W delta rev _ _ _ _ _ e u,formulaRow W delta rev _ _ _ _ _ d l,h]
  exact ⟨P.row p.r,P.row p.R,p.f,p.q,p.g,p.s,p.j,p.a,a,b,c,p.paid,p.mode,
    P.simple _ d,P.simple _ e,tr _ _ (by omega) (by omega) p.x,
    tr _ _ (by omega) (by omega) p.y,tr _ _ (by omega) (by omega) p.z⟩
end E743.Three
namespace E743.Three
variable {V : Type} {n m : ℕ}

def canonRow (even : n=2*m) (r : ℕ) (hr : r < n) : Fin m :=
  ⟨min r (n-1-r),by omega⟩

theorem onCanon (P : DirectedRows V n) (host : V ≃ Fin n) (even : n=2*m) (pos : 1 ≤ n)
    (r : ℕ) (hr : r < n) :
    OnLine (P.row r) ((P.reduce host even pos).A (canonRow even r hr)) (n-1) := by
  change OnLine _ (P.row (min r (n-1-r))) _
  rcases le_total r (n-1-r) with h|h
  · rw [min_eq_left h]; exact .inl (fun _ _ => rfl)
  · rw [min_eq_right h]; exact .inr (fun i hi => P.reverse _ hr i (by omega))

theorem castOk (a b : ℕ) (e : a=b ∨ a+n=b ∨ a=b+n ∨ a=b+n+n) :
    (a : ZMod n) = b := by
  rcases e with h|h|h|h
  · rw [h]
  · rw [←h,Nat.cast_add,ZMod.natCast_self,add_zero]
  · rw [h,Nat.cast_add,ZMod.natCast_self,add_zero]
  · rw [h,Nat.cast_add,Nat.cast_add,ZMod.natCast_self,add_zero,add_zero]

namespace Ray
abbrev size (k : ℕ) := 12+4*k
abbrev half (k : ℕ) := 6+2*k
theorem even (k : ℕ) : size k=2*half k := by unfold size half; omega
theorem pos (k : ℕ) : 0 < size k := by unfold size; omega
abbrev Z (k : ℕ) := zigTerrace (even k) (pos k)
abbrev cert (k : ℕ) := Witness (Z k).w (↑(half k)) (size k)

def first (k : ℕ) : cert k := by
  refine ⟨4,10+2*k,2,4,5+4*k,6,2,5,by unfold size; omega,by unfold size; omega,
    by omega,by unfold size; omega,by unfold size; omega,by omega,by omega,?_,?_,?_⟩
  all_goals
    simp only [formula,Z,zigTerrace,size,half]
    split_ifs <;> try omega
    all_goals
      apply congrArg some
      rw [sub_eq_sub_iff_add_eq_add]
      simp only [←Nat.cast_add]
      apply castOk
      unfold zig
      split_ifs <;> first | contradiction | omega
def second (k : ℕ) : cert k := by
  refine ⟨6+2*k,9+4*k,1,1,1,11+4*k,4+4*k,10+4*k,by unfold size; omega,by unfold size; omega,
    by omega,by unfold size; omega,by unfold size; omega,by omega,by omega,?_,?_,?_⟩
  all_goals
    simp only [formula,Z,zigTerrace,size,half]
    split_ifs <;> try omega
    all_goals
      apply congrArg some
      rw [sub_eq_sub_iff_add_eq_add]
      simp only [←Nat.cast_add]
      apply castOk
      unfold zig
      split_ifs <;> first | contradiction | omega
def third (k : ℕ) : cert k := by
  refine ⟨8+2*k,11+4*k,2,1,1,10+4*k,2,9+4*k,by unfold size; omega,by unfold size; omega,
    by omega,by unfold size; omega,by unfold size; omega,by omega,by omega,?_,?_,?_⟩
  all_goals
    simp only [formula,Z,zigTerrace,size,half]
    split_ifs <;> try omega
    all_goals
      apply congrArg some
      rw [sub_eq_sub_iff_add_eq_add]
      simp only [←Nat.cast_add]
      apply castOk
      unfold zig
      split_ifs <;> first | contradiction | omega

instance nz (k : ℕ) : NeZero (size k) := ⟨by unfold size; omega⟩
def real (k : ℕ) (w : cert k) :=
  realizeWitness (Z k) (↑(half k)) (fun _ h => zigReflect (even k) h)
    (Equiv.swap (some 0) none) (Equiv.swap_apply_left _ _) 0 w

theorem connected (k : ℕ) (w : cert k) :
    OnLine (real k w).A ((waleckiZ (even k) (pos k)).A (canonRow (even k) w.r w.hr)) (size k-1) ∧
    OnLine (real k w).B ((waleckiZ (even k) (pos k)).A (canonRow (even k) w.R w.hR)) (size k-1) := by
  let C := (Z k).puncture (Equiv.swap (some 0) none) (Equiv.swap_apply_left _ _)
  exact ⟨onCanon (C.rows 0) (ZMod.finEquiv _).toEquiv.symm (even k) (pos k) _ w.hr,
    onCanon (C.rows 0) (ZMod.finEquiv _).toEquiv.symm (even k) (pos k) _ w.hR⟩

theorem family (k : ℕ) (T : (d : ℕ) → SimpleGraph (Fin d))
    (top : Models (T (size k)) [3,7])
    (small : Models (T 4) [2,3]) (medium : Models (T 5) [3,4])
    (paths : ∀ d, 1 ≤ d → d < size k → d ≠ size k-1 → d ≠ 3 → d ≠ 4 →
      Models (T (d+1)) []) : Erdos743.IsPacking (size k) (Set.Icc 2 (size k)) T := by
  have eq : (real k (first k)).length=size k-1 := by
    change 2+4+(5+4*k)=12+4*k-1
    omega
  have a : Fits T (real k (first k)) := by
    unfold Fits
    rw [eq,show size k-1+1=size k by have := pos k; omega]
    exact top
  suffices Won (ZMod (size k)) (size k) (half k) T (waleckiZ (even k) (pos k)).host by
    obtain ⟨_,p,_⟩ := this
    exact p
  have p := connected k (first k)
  have q := connected k (second k)
  have r := connected k (third k)
  refine distinctOffers _ (real k (first k)) (real k (second k)) (real k (third k)) eq
    ⟨a,small,medium⟩ ?_ _ _ _ _ _ _ ?_ ?_ ⟨p.1,q.1,r.1,p.2,q.2,r.2⟩
  · intro d lo hi ne
    rw [eq] at ne
    exact paths d lo (by omega) ne
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil, and_true,or_false,Fin.ext_iff,
      canonRow,first,second,third,size]
    simp only [not_false_eq_true,and_true,not_or]; (repeat' apply And.intro) <;> omega
  · rw [eq]
    change [key (size k-1) (size k-1),key (size k-1) 3,key (size k-1) 4,
      key (size k-1) 5,key (size k-1) (10+4*k),key (size k-1) (9+4*k)].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil, and_true,or_false,key,size]
    simp only [not_false_eq_true,and_true,not_or]; (repeat' apply And.intro) <;> omega
def alpha (k : ℕ) : cert k := by
  refine ⟨3,4+2*k,2,4,5+4*k,9+4*k,2,6+4*k,by unfold size; omega,by unfold size; omega,
    by omega,by unfold size; omega,by unfold size; omega,by omega,by omega,?_,?_,?_⟩
  all_goals
    simp only [formula,Z,zigTerrace,size,half]
    split_ifs <;> try omega
    all_goals
      apply congrArg some
      rw [sub_eq_sub_iff_add_eq_add]
      simp only [←Nat.cast_add]
      apply castOk
      unfold zig
      split_ifs <;> first | contradiction | omega
def beta (k : ℕ) : cert k := by
  refine ⟨0,10+4*k,1,1,1,9+4*k,6+4*k,2,by unfold size; omega,by unfold size; omega,
    by omega,by unfold size; omega,by unfold size; omega,by omega,by omega,?_,?_,?_⟩
  all_goals
    simp only [formula,Z,zigTerrace,size,half]
    split_ifs <;> try omega
    all_goals
      apply congrArg some
      rw [sub_eq_sub_iff_add_eq_add]
      simp only [←Nat.cast_add]
      apply castOk
      unfold zig
      split_ifs <;> first | contradiction | omega
def gamma (k : ℕ) : cert k := by
  refine ⟨11+4*k,2,1,2,5+4*k,11+4*k,8+4*k,10+4*k,by unfold size; omega,by unfold size; omega,
    by omega,by unfold size; omega,by unfold size; omega,by omega,by omega,?_,?_,?_⟩
  all_goals
    simp only [formula,Z,zigTerrace,size,half]
    split_ifs <;> try omega
    all_goals
      apply congrArg some
      rw [sub_eq_sub_iff_add_eq_add]
      simp only [←Nat.cast_add]
      apply castOk
      unfold zig
      split_ifs <;> first | contradiction | omega

theorem common (k : ℕ) (T : (d : ℕ) → SimpleGraph (Fin d))
    (top : Models (T (size k)) [3,7])
    (small : Models (T 4) [2,3]) (medium : Models (T (9+4*k)) [2,4])
    (paths : ∀ d, 1 ≤ d → d < size k → d ≠ size k-1 → d ≠ 3 → d ≠ 8+4*k →
      Models (T (d+1)) []) : Erdos743.IsPacking (size k) (Set.Icc 2 (size k)) T := by
  have eq : (real k (alpha k)).length=size k-1 := by
    change 2+4+(5+4*k)=12+4*k-1
    omega
  have eq2 : (real k (gamma k)).length=8+4*k := by
    change 1+2+(5+4*k)=8+4*k
    omega
  have a : Fits T (real k (alpha k)) := by
    unfold Fits
    rw [eq,show size k-1+1=size k by have := pos k; omega]
    exact top
  have b : Fits T (real k (gamma k)) := by
    unfold Fits
    rw [eq2,show 8+4*k+1=9+4*k by omega]
    exact medium
  suffices Won (ZMod (size k)) (size k) (half k) T (waleckiZ (even k) (pos k)).host by
    obtain ⟨_,p,_⟩ := this
    exact p
  have p := connected k (alpha k)
  have q := connected k (beta k)
  have r := connected k (gamma k)
  refine sharedOffers _ (real k (alpha k)) (real k (beta k)) (real k (gamma k)) eq
    ⟨a,small,b⟩ ?_ ?_ ?_ _ _ _ _ _ ?_ ?_ ⟨p.1,q.1,p.2,q.2,r.2⟩
  · intro d lo hi ne
    rw [eq] at ne
    rw [eq2]
    exact paths d lo (by omega) ne
  · rw [eq2]
    change 3+(8+4*k)=12+4*k-1
    omega
  · let C := (Z k).puncture (Equiv.swap (some 0) none) (Equiv.swap_apply_left _ _)
    intro i hi
    have rev := (C.rows 0).reverse (11+4*k) (by unfold size; omega) i (by unfold size at *; omega)
    rw [show size k-1-(11+4*k)=0 by unfold size; omega] at rev
    exact rev
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,
      or_false,Fin.ext_iff,canonRow,alpha,beta,gamma,size,not_false_eq_true,not_or]
    (repeat' apply And.intro) <;> omega
  · rw [eq]
    change [key (size k-1) (size k-1),key (size k-1) 3,
      key (size k-1) (6+4*k),key (size k-1) 2,key (size k-1) (10+4*k)].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,
      or_false,key,size,not_false_eq_true,not_or]
    (repeat' apply And.intro) <;> omega
end Ray
end E743.Three
