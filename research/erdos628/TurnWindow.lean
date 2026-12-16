import TurnClique
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

/-- The three deleted colour classes, without the edge or u. -/
def strip (W K : Finset V) (u : V) (f : V → Fin 5) (S : Finset (Fin 5)) :=
  (W \ K) \ window W K u f S

theorem stripRank (hf : TihanySeparator.Proper G ((W \ K).erase u) f) (n : S.card = 3) :
    rk G (strip W K u f S) ≤ 3 := by
  have sub : strip W K u f S ⊆ (W \ K).erase u := by
    intro x i
    obtain ⟨j,m⟩ := mem_sdiff.mp i
    exact mem_erase.mpr ⟨fun e => m (mem_filter.mpr ⟨j,Or.inl e⟩),j⟩
  have l : (strip W K u f S).image f ⊆ S := by
    intro c i
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    obtain ⟨m,q⟩ := mem_sdiff.mp j
    exact Classical.byContradiction fun e => q (mem_filter.mpr ⟨m,Or.inr e⟩)
  exact (TihanyCompression.lower G (c:=f) (fun _ a _ b => hf _ (sub a) _ (sub b))).trans
    ((card_le_card l).trans n.le)

theorem outside (h : Target G W 3 Q) (sub : Q ⊆ X) (lo : rk G X ≤ 3) :
    common G W Q ⊆ W \ X := by
  intro z i
  obtain ⟨w,_⟩ := mem_sdiff.mp ((commonMem G).mp i).1
  refine mem_sdiff.mpr ⟨w,fun zx => ?_⟩
  have r := (rmono G (insert_subset zx sub)).trans lo
  rw [clRank G (complete G h i).2.1,(complete G h i).2.2] at r
  omega

/-- Each triangle in any three-colourable set occurs as an exact
obstruction set on its complement. The converse does not need a system. -/
theorem exactCatalogue (sys : System G W 5 3 P B₀) (lo : rk G X ≤ 3) :
    Q ∈ signatures G W (W \ X) ↔ Target G W 3 Q ∧ Q ⊆ X := by
  classical
  constructor
  · intro m
    obtain ⟨_,h,g,p,n,e⟩ := mem_filter.mp m
    refine ⟨h,fun x i => ?_⟩
    by_contra no
    exact Trio.slack G p n.le (Subset.refl _) (mem_sdiff.mpr ⟨h.1 i,no⟩) ((e x (h.1 i)).mpr i)
  rintro ⟨h,t⟩
  exact realized G sys h (sdiff_subset_sdiff (Subset.refl _) t) (outside G h t lo)

theorem smallLoss (sys : System G W 5 3 P B₀) (h : Target G W 3 Q)
    (sub : Q ⊆ (W \ K) \ D) (lo : rk G ((W \ K) \ D) ≤ 3)
    (one : common G W Q ∩ K = {a}) :
    B₀ Q \ D ⊆ {a} ∧ 4 ≤ (B₀ Q ∩ D).card := by
  have t : B₀ Q \ D ⊆ {a} := by
    intro x i
    have c := sys.inside Q h (mem_sdiff.mp i).1
    rw [← one]
    refine mem_inter.mpr ⟨c,?_⟩
    by_contra no
    have wx := (mem_sdiff.mp ((commonMem G).mp c).1).1
    exact (mem_sdiff.mp (outside G h sub lo c)).2
      (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨wx,no⟩,(mem_sdiff.mp i).2⟩)
  have q := card_le_card t
  rw [card_singleton] at q
  have n := card_sdiff_add_card_inter (B₀ Q) D
  rw [sys.count _ h] at n
  exact ⟨t,by omega⟩

#print axioms stripRank
#print axioms outside
#print axioms exactCatalogue
#print axioms smallLoss
end E628.Turn
