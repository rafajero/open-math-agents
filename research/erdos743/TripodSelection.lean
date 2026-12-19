import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Certificates for two simultaneous cuts
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Local arithmetic, representative families and soundness of resource branching.
-/
namespace E743.Double

theorem hallTwo {A : Type} [DecidableEq A] (S T : Finset A) :
    (∃ a ∈ S, ∃ b ∈ T, a ≠ b) ↔ S.Nonempty ∧ T.Nonempty ∧ 2 ≤ (S ∪ T).card := by
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    have sub : ({a,b} : Finset A) ⊆ S ∪ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ hb
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,by simpa [h] using Finset.card_le_card sub⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,h⟩
    by_contra! bad
    have sub : S ∪ T ⊆ ({a} : Finset A) := by
      intro x hx
      apply Finset.mem_singleton.mpr
      rcases Finset.mem_union.mp hx with h1|h2
      · exact (bad x h1 b hb).trans (bad a ha b hb).symm
      · exact (bad a ha x h2).symm
    have z := Finset.card_le_card sub
    rw [Finset.card_singleton] at z
    omega

theorem six {A : Type} (S : Finset A) (p : Fin 5 → A → Prop)
    (size : 6 ≤ S.card) (w : A) (good : ∀ i, ¬p i w)
    (cell : ∀ i, (∀ x y, p i x → p i y → x = y) ∨ (∀ x, p i x → p i w)) :
    ∃ x ∈ S, ∀ i, ¬p i x := by
  classical
  by_contra! bad
  have ex : ∀ x : S, ∃ i, p i x := fun x => bad x x.property
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y h
    have hy := hf y
    rw [← h] at hy
    rcases cell (f x) with u|u
    · exact Subtype.ext (u x y (hf x) hy)
    · exact (good _ (u _ hy)).elim
  have v := Fintype.card_le_of_injective f inj
  simp at v
  omega

theorem affinePoint (a b c : ℤ) :
    (∀ x y : ℤ, a*x+b=c → a*y+b=c → x=y) ∨
    (∀ x w : ℤ, a*x+b=c → a*w+b=c) := by
  by_cases h : a = 0
  · right
    simp [h]
  · left
    intro x y u v
    exact mul_left_cancel₀ h (add_right_cancel (u.trans v.symm))

theorem twice {A B : Type} (P : A → B → Prop) (S : A → Prop) (T : B → Prop)
    (left : ∀ a b, P a b → ∃ x, S x ∧ P x b)
    (right : ∀ a b, P a b → ∃ y, T y ∧ P a y)
    (h : ∃ a b, P a b) : ∃ x y, S x ∧ T y ∧ P x y := by
  obtain ⟨a,b,hb⟩ := h
  obtain ⟨x,hx,hxb⟩ := left a b hb
  obtain ⟨y,hy,hxy⟩ := right x b hxb
  exact ⟨x,y,hx,hy,hxy⟩

def zig (t : ℤ) := if t%2 = 0 then t/2 else -(t/2)-1
def idx (m x : ℤ) := if x < m then 2*x else 2*(2*m-x)-1
def pos (n h t : ℤ) := if h < t then t-h-1 else t-h+n

theorem inverse (m x : ℤ) (a : 0 ≤ x) (b : x < 2*m) :
    0 ≤ idx m x ∧ idx m x < 2*m ∧
    zig (idx m x) = if x < m then x else x-2*m := by
  unfold idx zig
  split_ifs <;> omega

theorem step (m d : ℤ) (a : 1 ≤ d) (b : d < 2*m) :
    let s := if d%2=0 then d else 2*m-d
    1 ≤ s ∧ s < 2*m ∧ (zig s - zig (s-1) = d ∨ zig s - zig (s-1) = d-2*m) := by
  dsimp only [zig]
  split_ifs <;> omega

theorem puncture (n h t : ℤ) (a : 0 ≤ h) (b : h < n)
    (c : 0 ≤ t) (d : t ≤ n) (e : t ≠ h) :
    0 ≤ pos n h t ∧ pos n h t < n ∧ pos n h n = n-1-h := by
  unfold pos
  split_ifs <;> omega

theorem consecutive (n h t : ℤ) (a : 0 ≤ h) (b : h < n) (_c : 0 ≤ t)
    (_d : t ≤ n) (_e : t ≠ h) (f : (if t=0 then n else t-1) ≠ h) :
    pos n h (if t=0 then n else t-1) + 1 = pos n h t := by
  unfold pos
  split_ifs <;> omega

theorem reflected (x y n : ℤ) :
    min x (n-x) = min y (n-y) ↔ x=y ∨ x+y=n := by omega

theorem lengths (m s : ℤ) (a : 2 ≤ s) (b : s ≤ 2*m-1) :
    1 ≤ min (s-1) (2*m-s) ∧ min (s-1) (2*m-s) < m ∧
    s-1 ≠ 2*m-s ∧ s-1+(2*m-s)=2*m-1 := by omega

theorem coneSplit (x y : ℕ) :
    (∃ u v : ℕ, x=u+v ∧ y=v) ∨ (∃ u v : ℕ, x=u ∧ y=u+v+1) := by
  by_cases h : y ≤ x
  · exact Or.inl ⟨x-y,y,by omega,rfl⟩
  · exact Or.inr ⟨x,y-x-1,rfl,by omega⟩

theorem affineSplit (p a b u v : ℤ) :
    p+a*(u+v)+b*v=p+a*u+(a+b)*v ∧
    p+a*u+b*(u+v+1)=(p+b)+(a+b)*u+b*v := by
  constructor <;> ring

variable {A : Type} [DecidableEq A]

omit [DecidableEq A] in
theorem full (B U : Finset A) (sub : B ⊆ U) (k : ℕ)
    (h : B.card = k) (hu : U.card ≤ k) : B = U :=
  Finset.eq_of_subset_of_card_le sub (by omega)

theorem branch (B U : Finset A) (x : A) (sub : B ⊆ U) (hx : x ∉ B)
    (hit : x ∈ U) : insert x B ⊆ U ∧ (insert x B).card = B.card+1 :=
  ⟨Finset.insert_subset hit sub,Finset.card_insert_of_notMem hx⟩

omit [DecidableEq A] in
theorem chooseBranch (U V : Finset A) (x y z : A) (hit : x ∈ U ∨ y ∈ U ∨ z ∈ V)
    (px : x ∈ U → False) (py : y ∈ U → False) (pz : z ∈ V → False) : False :=
  hit.elim px (fun t => t.elim py pz)

theorem exchange {E : Type} (C D : Set E) (a b : E) :
    (insert a C ∪ insert b D : Set E) = insert b C ∪ insert a D := by
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff]
  tauto

/-- A proof tree against two typed budgets. The exceptional leaves must
be excluded by a separate invariant on the actual forbidden sets. -/
inductive Escape (offers : A → A → A → Prop) (exc : Finset A → Finset A → Prop) :
    Finset A → Finset A → Prop
  | exception {B L} (hb : B.card = 2) (hl : L.card = 2) (h : exc B L) :
      Escape offers exc B L
  | useOffer {B L x y z} (h : offers x y z) (hx : x ∉ B) (hy : y ∉ B) (hz : z ∉ L)
      (a : B.card < 2 → Escape offers exc (insert x B) L)
      (b : B.card < 2 → Escape offers exc (insert y B) L)
      (c : L.card < 2 → Escape offers exc B (insert z L)) : Escape offers exc B L

theorem sound {offers : A → A → A → Prop} {exc : Finset A → Finset A → Prop}
    {B L U V : Finset A} (cert : Escape offers exc B L)
    (hu : U.card ≤ 2) (hv : V.card ≤ 2) (he : ¬exc U V)
    (hb : B ⊆ U) (hl : L ⊆ V) :
    ∃ x y z, offers x y z ∧ x ∉ U ∧ y ∉ U ∧ z ∉ V := by
  induction cert with
  | exception u v h =>
    rw [full _ _ hb 2 u hu, full _ _ hl 2 v hv] at h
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

/-- Each cut replaces a prefix vertex by one outside the suffix. -/
theorem tailInj {V : Type} (f : ℕ → V) (hf : Function.Injective f)
    (s j : ℕ) (hj : j < s) :
    Function.Injective (fun t : ℕ => f (if t = 0 then j else s+t-1)) := by
  intro a b eq
  have h := hf eq
  split_ifs at h <;> omega

end E743.Double

/-! Semantic checking of an instantiated tree of offers.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace E743.Selection

inductive ProofTree
  | stop
  | node (x y z : ℕ) (left right pay : ProofTree)

def valid (P : ℕ → ℕ → ℕ → Bool) (B L : Finset ℕ) : ProofTree → Bool
  | .stop => false
  | .node x y z a b c =>
    P x y z && decide (x ∉ B) && decide (y ∉ B) && decide (z ∉ L) &&
    (if B.card < 2 then valid P (insert x B) L a && valid P (insert y B) L b else true) &&
    (if L.card < 2 then valid P B (insert z L) c else true)

theorem sound (P : ℕ → ℕ → ℕ → Bool) (t : ProofTree) (B L : Finset ℕ)
    (h : valid P B L t = true) :
    Double.Escape (fun x y z => P x y z = true) (fun _ _ => False) B L := by
  induction t generalizing B L with
  | stop => simp [valid] at h
  | node x y z a b c ia ib ic =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hp,hx⟩,hy⟩,hz⟩,hab⟩,hc⟩ := h
    refine .useOffer hp hx hy hz (fun e => ia _ _ ?_) (fun e => ib _ _ ?_) (fun e => ic _ _ ?_)
    · simp [e] at hab
      exact hab.1
    · simp [e] at hab
      exact hab.2
    · simpa [e] using hc

theorem compose (P Q : ℕ → ℕ → ℕ → Bool) (t : ProofTree) (p q : ℕ)
    (cert : valid P ∅ ∅ t = true)
    (ownP : ∀ x y z, P x y z = true → z ≠ p)
    (ownQ : ∀ x y z, Q x y z = true → z ≠ q)
    (two : ∃ a b c d e f, Q a b c = true ∧ Q d e f = true ∧ c ≠ f) :
    ∃ x y z u v w, P x y z = true ∧ Q u v w = true ∧
      x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ z ≠ w ∧ z ≠ p ∧ z ≠ q ∧ w ≠ p ∧ w ≠ q := by
  obtain ⟨a,b,c,d,e,f,ha,hd,hcf⟩ := two
  have pick : ∃ u v w, Q u v w = true ∧ w ≠ p := by
    by_cases h : c = p
    · exact ⟨d,e,f,hd,fun h' => hcf (h.trans h'.symm)⟩
    exact ⟨a,b,c,ha,h⟩
  obtain ⟨u,v,w,hw,hn⟩ := pick
  have small (i j : ℕ) : ({i,j} : Finset ℕ).card ≤ 2 := by
    have h := Finset.card_insert_le i ({j} : Finset ℕ)
    simpa using h
  obtain ⟨x,y,z,hz,hx,hy,hl⟩ := Double.sound (sound P t ∅ ∅ cert)
    (small u v) (small w q) (fun h => h) (Finset.empty_subset _) (Finset.empty_subset _)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy hl
  exact ⟨x,y,z,u,v,w,hz,hw,hx.1,hx.2,hy.1,hy.2,hl.1,ownP x y z hz,hl.2,hn,ownQ u v w hw⟩
end E743.Selection
