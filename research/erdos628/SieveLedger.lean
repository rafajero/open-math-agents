import SieveBudget
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P65. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Sieve
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Freeze
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

/-- Charge different triangles to different partitions that already
block the end of the base, hence cannot extend over it. -/
theorem chargeEnd (sys : System G W 5 3 P B₀)
    (low : rk G Z ≤ 3) (aw : a ∈ W)
    (base : ∀ R ∈ M, a ∉ R ∧ Target G W 3 (insert a R) ∧ insert a R ⊆ Z) :
    M.card ≤ (reserved G (W \ Z) a).card := by
  classical
  let D := W \ Z
  have get : ∀ R ∈ M, ∃ g, Proper G D g ∧ (D.image g).card = 5 ∧
      ∀ x ∈ W, Stops G D g 5 x ↔ x ∈ insert a R := by
    intro R i
    obtain ⟨_,q,s⟩ := base R i
    exact (mem_filter.mp ((exactCatalogue G sys low).mpr ⟨q,s⟩)).2.2
  choose! g p n e using get
  apply card_le_card_of_injOn (fun R => trace D (g R))
  · intro R i
    exact mem_filter.mpr ⟨mem_univ _,g R,p R i,(n R i).le,(e R i a aw).mpr
      (mem_insert_self _ _),rfl⟩
  intro R i T j h
  have a₁ := uniqSignature G (e R i) (e T j) (base R i).2.1.1 (base T j).2.1.1 h
  have t := congrArg (fun v : Finset V => v.erase a) a₁
  simpa only [erase_insert (base R i).1,erase_insert (base T j).1] using t

noncomputable def marks (W I : Finset V) (M : Finset (Finset V)) :=
  M.sigma fun R => I ∩ common G W R

theorem chargeMarks (sys : System G W 5 3 P B₀)
    (low : rk G Z ≤ 3) (aw : a ∈ W) (iw : I ⊆ W) (an : a ∉ I)
    (base : ∀ R ∈ M, a ∉ R ∧ Disjoint R I ∧ Target G W 2 R ∧ R ⊆ Z)
    (iz : I ⊆ Z) :
    (marks G W I M).card ≤ (ports G (W \ Z) I a).card := by
  classical
  let D := W \ Z
  let L := marks G W I M
  let tag := fun r : Σ _ : Finset V, V => insert r.2 r.1
  have shape : ∀ r ∈ L, Target G W 3 (tag r) ∧ tag r ⊆ Z ∧
      r.2 ∈ I ∧ Disjoint r.1 I ∧ a ∉ tag r := by
    rintro ⟨R,x⟩ j
    obtain ⟨i,k⟩ := mem_sigma.mp j
    obtain ⟨m,c⟩ := mem_inter.mp k
    obtain ⟨na,dis,t,s⟩ := base R i
    have d := (mem_sdiff.mp ((commonMem G).mp c).1).2
    refine ⟨⟨insert_subset (iw m) t.1,cliqueAdd G t.2.1 c,?_⟩,insert_subset (iz m) s,m,dis,?_⟩
    · change (insert x R).card = 3
      rw [card_insert_of_notMem d,t.2.2]
    intro l
    exact an (((mem_insert.mp l).resolve_right na).symm ▸ m)
  have get : ∀ r ∈ L, ∃ g, Proper G D g ∧ (D.image g).card = 5 ∧
      ∀ y ∈ W, Stops G D g 5 y ↔ y ∈ tag r := by
    intro r i
    exact (mem_filter.mp ((exactCatalogue G sys low).mpr
      ⟨(shape r i).1,(shape r i).2.1⟩)).2.2
  choose! g p n e using get
  have s : ∀ r ∈ L, Single G D I (g r) r.2 := by
    intro r i
    obtain ⟨_,_,m,d,_⟩ := shape r i
    refine ⟨p r i,(n r i).le,m,fun y k => ?_⟩
    rw [e r i y (iw k)]
    exact ⟨fun j => ((mem_insert.mp j).resolve_right (fun b => disjoint_left.mp d b k)).symm,
      fun h => mem_insert.mpr (Or.inl h.symm)⟩
  apply card_le_card_of_injOn (fun r => trace D (g r))
  · intro r i
    exact mem_filter.mpr ⟨mem_univ _,g r,r.2,s r i,
      fun m => (shape r i).2.2.2.2 ((e r i a aw).mp m),rfl⟩
  rintro ⟨R,x⟩ i ⟨T,y⟩ j h
  have eq : x = y := same G (s _ i) (s _ j) h
  subst y
  have b : insert x R = insert x T :=
    uniqSignature G (e _ i) (e _ j) (shape _ i).1.1 (shape _ j).1.1 h
  have ne : x ∉ R := fun m => disjoint_left.mp (shape _ i).2.2.2.1 m (s _ i).2.2.1
  have nt : x ∉ T := fun m => disjoint_left.mp (shape _ j).2.2.2.1 m (s _ j).2.2.1
  have z := congrArg (fun v : Finset V => v.erase x) b
  simp only [erase_insert ne,erase_insert nt] at z
  rw [z]

#print axioms chargeEnd
#print axioms chargeMarks
end E628.Sieve
