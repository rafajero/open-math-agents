import DriftFront
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

-- With too few free neighbours at w, a long enough contiguous
-- section admits a new fork. Its displacement is paid by early hits.
set_option maxHeartbeats 2200000 in
theorem next (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (L : ℕ) (okL : r.val ≤ L) (span : r.val+L<c)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (p : Fin c → V) (w : V) (pi : Function.Injective (f ∘ p))
    (sep : ∀ i, p i ≠ w) (path : ∀ i k, i.val+1=k.val → A (p k) (p i))
    (cap : ∀ i, 0 < f (p i) ∧ f (p i) ≤ c+(r.val+j)-1)
    (mono : ∀ i k : Fin c, i.val < k.val → f (p i)<f (p k))
    (edge : A (p r) w) (pay : r.val+j ≤ 2*t+2)
    (deg : c+(l+t) ≤ (inc A univ w).card+r.val)
    (absent : ¬ ContainsSubdigraph D (Relay.target r l t)) :
    ∃ i : Fin c, r.val < i.val ∧ i.val ≤ r.val+L ∧ A (p i) w ∧
      L+1 ≤ (hits A w p (i.val-r.val)).card+r.val := by
  let y : Fin c := ⟨r.val-1,by omega⟩
  let z : Fin c := ⟨r.val-2,by omega⟩
  have a : y.val+1=r.val := by dsimp [y];omega
  have b : z.val+1=y.val := by dsimp [z,y];omega
  have mem (v) : p v ∈ univ.image p := mem_image_of_mem _ (mem_univ _)
  have lim := (Jump.inside A ori f ok.safe p pi cap (p r) (p y) (p z) w
    (mem r) (mem y) (mem z) (path _ _ a) (mono z y (by omega)) (mono y r (by omega))
    (a:=0) (d:=l+t) (by omega)).2 edge
  have bound := card_le_card (sdiff_subset_sdiff (Subset.rfl (s:=inc A univ (p r)))
    (subset_insert w (univ.image p)))
  have lack : ¬ l+t ≤ (inc A univ w \ univ.image p).card :=
    fun h => absent (readyDual D A ori sub r p w (Function.Injective.of_comp pi) sep path edge (by omega) h)
  obtain ⟨i,lo,high,hit,count⟩ := lastHit A r p w edge _ span
  have eq : (univ.filter fun z : Fin c => z.val+r.val < i.val) =
      (univ.filter fun z : Fin c => z.val < i.val-r.val) := by
    ext z
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  rw [eq] at count
  change (inc A univ w).card + L ≤ c +
    (inc A univ w \ univ.image p).card + (hits A w p (i.val-r.val)).card at count
  have lt : r.val < i.val := by
    by_contra bad
    rw [show i.val-r.val=0 by omega] at count
    simp [hits] at count
    omega
  exact ⟨i,lt,high,hit,by omega⟩
#print axioms next

end BurrP1.Twin.Spine.Drift
