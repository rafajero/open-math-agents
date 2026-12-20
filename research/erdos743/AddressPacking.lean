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
