import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Hall transfers and pairs of double stars for tree packing

Rafael Jerônimo de Lima e Silva (@rafajero) with OpenAI Codex.
Motivated by the residual H2 of @kumagi (open-math-agents #371723)
and its sibling H1 proved by @Furanmai (#372263).

Auxiliary results. The mixed Hall lemma assumes disjoint cores and local
realizability. The paired-star lemmas partition the edges from two new
vertices to an old host, with the edge between the two vertices assigned
to the double star. They do not construct the old packing. The induction
on trees and the application to the fixed prefix obstruction are external.
-/

/- Rafael Jerônimo de Lima e Silva with OpenAI Codex.
   A cut is saturated exactly when every unmatched request and every
   request matched inside it has its whole list inside the cut. -/
namespace CutChains
open Finset
variable {I X A : Type}

theorem tight (q u r : Finset I) (p : Finset X) [DecidableEq I]
    (sub : q ⊆ u ∪ r) (dis : Disjoint u r) (size : r.card ≤ p.card) :
    q.card = u.card + p.card ↔ u ∪ r ⊆ q ∧ p.card = r.card := by
  have h := card_union_of_disjoint dis
  have le := card_le_card sub
  constructor
  · intro he
    have eq : q = u ∪ r := eq_of_subset_of_card_le sub (by omega)
    exact ⟨eq.ge, by omega⟩
  · rintro ⟨back,b⟩
    rw [Subset.antisymm sub back, h, b]

def least (C : Finset X → Prop) (K : Finset X) :=
  C K ∧ ∀ P, C P → K ⊆ P

def stays (C : Finset X → Prop) (L : A → Finset X) (v : A → X)
    (a : A) (P : Finset X) := C P ∧ (L a ⊆ P → v a ∈ P)

theorem grow {C : Finset X → Prop} {K J H : Finset X}
    {L : A → Finset X} {v : A → X} {a : A}
    (h : least C K) (j : least (stays C L v a) J)
    (cap : ∀ P, C P → P ⊆ H) (ha : L a ⊆ K) (hv : v a ∉ K) :
    K ⊂ J ∧ J ⊆ H ∧ K.card < J.card := by
  have sub := h.2 J j.1.1
  have new : v a ∈ J := j.1.2 (ha.trans sub)
  have lt : K ⊂ J := ⟨sub,fun back => hv (back new)⟩
  exact ⟨lt,cap J j.1.1,card_lt_card lt⟩

theorem forced {C : Finset X → Prop} {K : Finset X}
    (L : A → Finset X) (v : A → X) (S : Finset A)
    (h : least C K) (drop : ∀ P, C P → ∃ a ∈ S, L a ⊆ P ∧ v a ∉ P) :
    ∃ a ∈ S, L a ⊆ K ∧ v a ∉ K ∧
      ∀ P, stays C L v a P → ∃ b ∈ S, b ≠ a ∧ L b ⊆ P ∧ v b ∉ P := by
  obtain ⟨a,hs,ha,hv⟩ := drop K h.1
  refine ⟨a,hs,ha,hv,?_⟩
  intro P hp
  obtain ⟨b,hb,hl,hn⟩ := drop P hp.1
  exact ⟨b,hb,fun e => by subst b; exact hn (hp.2 hl),hl,hn⟩

theorem stuck {C : Finset X → Prop} {K : Finset X}
    (L : A → Finset X) (v : A → X) (allowed : A → Prop)
    (h : least C K)
    (stop : ∀ a, allowed a → L a ⊆ K → v a ∈ K) :
    ¬ ∃ S : Finset A, (∀ a ∈ S, allowed a) ∧
      ∀ P, C P → ∃ a ∈ S, L a ⊆ P ∧ v a ∉ P := by
  rintro ⟨S,hs,hd⟩
  obtain ⟨a,ha,hl,hv⟩ := hd K h.1
  exact hv (stop a (hs a ha) hl)
end CutChains

/- Joint Hall on actual edges. Rafael Jerônimo de Lima e Silva with OpenAI Codex. -/
namespace FinalTransfers
open Finset
variable {I E : Type} {J : I → Type}

def complete (C : Set E) {B : Type} (a : B → E) : Set E :=
  {e | e ∈ C ∨ ∃ j, e = a j}

theorem oneGap (C : Set E) (a : Unit → E) :
    complete C a = insert (a ()) C := by
  ext e
  simp only [complete, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro (h|⟨⟨⟩,h⟩)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h|h)
    · exact Or.inr ⟨(),h⟩
    · exact Or.inl h

theorem apart (R : I → Set E) (f : (Σ i, J i) → E) (inj : Function.Injective f)
    (old : ∀ k x, f x ∉ R k)
    {i k : I} (ne : i ≠ k) (dis : Disjoint (R i) (R k)) :
    Disjoint (complete (R i) fun j => f ⟨i,j⟩) (complete (R k) fun j => f ⟨k,j⟩) := by
  rw [Set.disjoint_left]
  intro e ha hb
  rcases ha with ha|⟨j,rfl⟩
  · rcases hb with hb|⟨l,rfl⟩
    · exact Set.disjoint_left.mp dis ha hb
    · exact old _ _ ha
  · rcases hb with hb|⟨l,h⟩
    · exact old _ _ hb
    · exact ne (congrArg Sigma.fst (inj h))

/-- The upper row participates in Hall. No intermediate packing is required. -/
theorem mixed {X : Type} [DecidableEq X] [Finite (Σ i, J i)]
    {V : I → Type} (T : ∀ i, SimpleGraph (V i))
    (C : I → Set (Sym2 X)) (L : (Σ i, J i) → Finset (Sym2 X))
    (dis : ∀ i k, i ≠ k → Disjoint (C i) (C k))
    (free : ∀ k x e, e ∈ L x → e ∉ C k)
    (realize : ∀ i (r : J i → Sym2 X), Function.Injective r → (∀ j, r j ∈ L ⟨i,j⟩) →
      ∃ g : V i → X, Function.Injective g ∧ ((T i).map g).edgeSet ⊆ complete (C i) r)
    (hall : ∀ S : Finset (Σ i, J i), S.card ≤ (S.biUnion L).card) :
    ∃ f : ∀ i, V i → X, (∀ i, Function.Injective (f i)) ∧
      ∀ i k, i ≠ k → Disjoint ((T i).map (f i)).edgeSet ((T k).map (f k)).edgeSet := by
  obtain ⟨a,ha,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have hi (i : I) : Function.Injective (fun j : J i => a ⟨i,j⟩) :=
    fun _ _ hxy => eq_of_heq (Sigma.mk.inj (ha hxy)).2
  choose g hg cover using (fun i => realize i _ (hi i) (fun j => hm ⟨i,j⟩))
  exact ⟨g,hg,fun i k ne =>
    (apart C a ha (fun k x => free k x _ (hm x)) ne (dis i k ne)).mono (cover i) (cover k)⟩

/-- Project mixed Hall to cuts of sites, with an arbitrary deficiency allowance.
    Old resources count only in the union of the eligible lists of the tested subset. -/
theorem project {X : Type} [DecidableEq X] [DecidableEq E]
    (R : I → Finset X) (A : I → Finset E) (d : ℕ) :
    (∀ t : Finset I, t.card ≤ (t.biUnion R).card + (t.biUnion A).card + d) ↔
      ∀ S : Finset X, ∀ t : Finset I, (∀ i ∈ t, R i ⊆ S) →
        t.card ≤ S.card + (t.biUnion A).card + d := by
  constructor
  · intro h S t ht
    have inc : t.biUnion R ⊆ S := by
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      exact ht i hi hx
    have := card_le_card inc
    specialize h t
    omega
  · intro h t
    apply h (t.biUnion R) t
    intro i hi x hx
    exact mem_biUnion.mpr ⟨i,hi,hx⟩
end FinalTransfers

/- The two new sites are x and y. The double star always owns xy.
   Its leaves are A,B. The other row has central path x,z,y and leaves L,R.
   The two sets P,Q specify the edges spent by the upper tree at x,y.
   Rafael Jerônimo de Lima e Silva with OpenAI Codex. -/
namespace PairedStars
open Finset
variable {X : Type} [DecidableEq X]

def splitAt (U P A L : Finset X) (z : X) : Prop :=
  z ∉ P ∧ z ∉ A ∧ z ∉ L ∧ Disjoint P A ∧ Disjoint P L ∧ Disjoint A L ∧
    U = insert z (P ∪ A ∪ L)

def layout (U P Q : Finset X) (z : X) (a b l r : ℕ) : Prop :=
  ∃ A B L R : Finset X, A.card = a ∧ B.card = b ∧ L.card = l ∧ R.card = r ∧
    Disjoint A B ∧ Disjoint L R ∧ splitAt U P A L z ∧ splitAt U Q B R z

theorem base (U : Finset X) (a b : ℕ) (z : X) (hz : z ∈ U)
    (size : U.card = a + b + 1) : layout U ∅ ∅ z a b b a := by
  have h := card_erase_add_one hz
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq (s := U.erase z) (n := a) (by omega)
  let B := U.erase z \ A
  have cb : B.card = b := by
    have := card_sdiff_add_card_eq_card ha
    unfold B
    omega
  have za : z ∉ A := fun h => notMem_erase _ _ (ha h)
  have zb : z ∉ B := fun h => notMem_erase _ _ (mem_sdiff.mp h).1
  have d : Disjoint A B := disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h)
  have eq : A ∪ B = U.erase z := union_sdiff_of_subset ha
  refine ⟨A,B,B,A,ca,cb,cb,ca,d,d.symm,?_,?_⟩
  · simp [splitAt,za,zb,d,eq,hz]
  · simp [splitAt,za,zb,d.symm,union_comm B A,eq,hz]

theorem restrictTwo {U : Finset X} {p q z : X} {i j : ℕ}
    (hp : p ∈ U) (hq : q ∈ U) (hz : z ∈ U) (pq : p ≠ q) (zp : z ≠ p) (zq : z ≠ q)
    (size : U.card = i + j + 3) :
    ∃ A B : Finset X, A.card = i ∧ B.card = j ∧ Disjoint A B ∧
      p ∉ A ∧ p ∉ B ∧ q ∉ A ∧ q ∉ B ∧ z ∉ A ∧ z ∉ B ∧
      U = insert p (insert q (insert z (A ∪ B))) := by
  have hq' : q ∈ U.erase p := mem_erase.mpr ⟨pq.symm,hq⟩
  have hz' : z ∈ (U.erase p).erase q := mem_erase.mpr ⟨zq,mem_erase.mpr ⟨zp,hz⟩⟩
  have h := card_erase_add_one hp
  have k := card_erase_add_one hq'
  obtain ⟨A,B,L,R,ca,cb,cl,cr,d,e,hx,hy⟩ := base _ i j z hz' (by omega)
  have eq := hx.2.2.2.2.2.2
  rw [empty_union] at eq
  have sub : A ∪ L ⊆ (U.erase p).erase q := by rw [eq]; exact subset_insert _ _
  have safe (x : X) (hx : x ∈ A ∪ L) : x ≠ p ∧ x ≠ q :=
    ⟨(mem_erase.mp (mem_erase.mp (sub hx)).2).1,(mem_erase.mp (sub hx)).1⟩
  refine ⟨A,L,ca,cl,hx.2.2.2.2.2.1,
    fun v => (safe p (mem_union_left _ v)).1 rfl,fun v => (safe p (mem_union_right _ v)).1 rfl,
    fun v => (safe q (mem_union_left _ v)).2 rfl,fun v => (safe q (mem_union_right _ v)).2 rfl,
    hx.2.1,hx.2.2.1,?_⟩
  rw [← eq,insert_erase hq',insert_erase hp]
theorem doubleFirst {U : Finset X} {p q z : X} {i j : ℕ}
    (hp : p ∈ U) (hq : q ∈ U) (hz : z ∈ U) (pq : p ≠ q) (zp : z ≠ p) (zq : z ≠ q)
    (size : U.card = i + j + 3) :
    layout U {p} {q} z (i+1) j j (i+1) := by
  obtain ⟨A,B,ca,cb,d,pa,pb,qa,qb,za,zb,u⟩ :=
    restrictTwo hp hq hz pq zp zq size
  refine ⟨insert q A,B,B,insert p A,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [splitAt,pa,pb,qa,qb,za,zb,ca,cb,d,d.symm,pq,Ne.symm pq,zp,zq]
  all_goals rw [u]; ext x; simp only [mem_insert,mem_union]; tauto

theorem subdividedFirst {U : Finset X} {p q z : X} {i j : ℕ}
    (hp : p ∈ U) (hq : q ∈ U) (hz : z ∈ U) (pq : p ≠ q) (zp : z ≠ p) (zq : z ≠ q)
    (size : U.card = i + j + 3) :
    layout U {p} {q} z (i+1) (j+1) j i := by
  obtain ⟨A,B,ca,cb,d,pa,pb,qa,qb,za,zb,u⟩ :=
    restrictTwo hp hq hz pq zp zq size
  refine ⟨insert q A,insert p B,B,A,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [splitAt,pa,pb,qa,qb,za,zb,ca,cb,d,d.symm,pq,Ne.symm pq,zp,zq]
  all_goals rw [u]; ext x; simp only [mem_insert,mem_union]; tauto

/-- If moving a centre releases at least four old incidences, a path and one
    spare edge cannot exhaust them. -/
theorem noShift (lost path spare : Finset X) (many : 4 ≤ lost.card)
    (deg : path.card ≤ 2) (unit : spare.card ≤ 1) : ¬ lost ⊆ path ∪ spare := by
  intro h
  have := card_le_card h
  have := card_union_le path spare
  omega

/-- All but one incidence at a fixed centre are occupied by the two rows.
    A spanning path uses the residual incidence, leaving no room for the spare. -/
theorem endpoint (U taken path spare : Finset X)
    (one : U.card = taken.card + 1) (sub : taken ⊆ U)
    (available : path ∪ spare ⊆ U \ taken)
    (sep : Disjoint path spare) (pos : path.Nonempty) :
    path.card = 1 ∧ spare = ∅ := by
  have h := card_le_card available
  rw [card_union_of_disjoint sep, card_sdiff_of_subset sub] at h
  have hp := card_pos.mpr pos
  exact ⟨by omega,card_eq_zero.mp (by omega)⟩
end PairedStars
