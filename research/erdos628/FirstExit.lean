import ExitConflict
/- Erdős 628 P58. First exits from an arbitrary induced domain.
   Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.FirstExit
open Finset E628.Block E628.Partners E628.EdgeHull E628.ExchangeRoute
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K J R L : Finset V} {k : ℕ} {f g : V → Fin k} {u v x y : V}

def Reach (R : Finset V) (u v : V) (f g : V → Fin k) (x : V) : Prop :=
  Relation.ReflTransGen (Step G R u v f g) u x

noncomputable def front (J R : Finset V) (u v : V) (f g : V → Fin k) : Finset V := by
  classical
  exact (J \ R).filter fun y => ∃ x, Reach G R u v f g x ∧ Step G J u v f g x y

theorem mem : y ∈ front G J R u v f g ↔ y ∈ J \ R ∧
    ∃ x, Reach G R u v f g x ∧ Step G J u v f g x y := by
  classical
  exact mem_filter

theorem outside : front G J R u v f g ⊆ J \ R := fun _ h => ((mem G).mp h).1

theorem trapped (ur : u ∈ R) (cut : front G J R u v f g ⊆ L)
    (walk : Reach G (J \ L) u v f g x) :
    x ∈ R ∧ Reach G R u v f g x := by
  unfold Reach at walk ⊢
  induction walk with
  | refl => exact ⟨ur,.refl⟩
  | @tail a b _ last ih =>
    obtain ⟨aj,bj,h⟩ := last
    have br : b ∈ R := by
      by_contra no
      have p := mem_sdiff.mp bj
      exact p.2 (cut ((mem G).mpr ⟨mem_sdiff.mpr ⟨p.1,no⟩,a,ih.2,
        (mem_sdiff.mp aj).1,p.1,h⟩))
    exact ⟨br,.tail ih.2 ⟨ih.1,br,h⟩⟩

theorem cost (rank : rk G W = k + 3) (ur : u ∈ R)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (hg : TihanySeparator.Proper G ((W \ K).erase v) g)
    (fail : ¬ Reach G R u v f g v) :
    3 ≤ rk G (K ∪ front G (W \ K) R u v f g) := by
  apply barrier G rank hf hg
  exact fun walk => fail (trapped G ur (Subset.refl _) walk).2

theorem edge (rank : rk G W = k + 3) (two : K.card = 2)
    (ur : u ∈ common G W K)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (hg : TihanySeparator.Proper G ((W \ K).erase v) g)
    (fail : ¬ Reach G (common G W K) u v f g v) :
    ∃ a ∈ front G (W \ K) (common G W K) u v f g,
    ∃ b ∈ front G (W \ K) (common G W K) u v f g, G.Adj a b := by
  let E := front G (W \ K) (common G W K) u v f g
  by_contra! no
  have st : Stable G E := no
  have up := PinnedEdge.shield G (a:=k+1) (W:=W) (K:=K) (by omega) two (outside G) st
  have low := glue G (D:=(W \ K) \ E) sdiff_subset hf hg
    (fun t => fail (trapped G ur (Subset.refl _) t).2)
  exact (Nat.not_succ_le_self k) (up.trans low)

theorem info (vr : v ∈ R) (e : y ∈ front G J R u v f g) :
    y ∈ J \ R ∧ f y ≠ g y ∧
    ∃ x, Reach G R u v f g x ∧ G.Adj x y ∧ g x = f y := by
  obtain ⟨a,x,r,_,_,_,_,xy,d,_,b⟩ := (mem G).mp e
  exact ⟨a,b.resolve_left (fun h => (mem_sdiff.mp a).2 (h.symm ▸ vr)),x,r,xy,d⟩
#print axioms mem
#print axioms outside
#print axioms trapped
#print axioms cost
#print axioms edge
#print axioms info
end E628.FirstExit
