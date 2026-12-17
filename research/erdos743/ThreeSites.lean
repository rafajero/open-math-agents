import Crossing

/-!
Erdős 743 P9. The three-site test, finite local predicates.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
This treats arbitrary permutations in each row, with fixed transported
marks. The combinatorial construction is explained below.
-/
namespace E743.Sites
def apart (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem triangle : ∀ a b c : Fin 3, apart a b c ↔
    (a.val + b.val + c.val) % 3 = 0 ∧ a ≠ b := by
  unfold apart
  decide

theorem missing : ∀ a b c z : Fin 3, apart a b c →
    (z ≠ b ∧ z ≠ c ↔ z = a) := by
  unfold apart
  decide

theorem affine : ∀ a b c : Fin 3, apart a b c ↔
    ∃ t : Fin 3, t ≠ 0 ∧ b.val = (a.val + t.val) % 3 ∧
    c.val = (a.val + 2 * t.val) % 3 := by
  unfold apart
  decide

variable {I J K : Type}

theorem avoid (L : I → Prop) (E : I → Prop) (q : J → I → Prop) :
    (¬ ∃ f, L f ∧ E f ∧ ∀ i, ¬ q i f) ↔
    ∀ f, L f → E f → ∃ i, q i f := by
  simp

def proper (tri : J → Fin 3 → I) (edge : K → Bool → I) (f : I → Fin 3) :=
  (∀ j, apart (f (tri j 0)) (f (tri j 1)) (f (tri j 2))) ∧
  ∀ k, f (edge k false) ≠ f (edge k true)

theorem system (tri : J → Fin 3 → I) (edge : K → Bool → I) (f : I → Fin 3) :
    proper tri edge f ↔
    (∀ j, ((f (tri j 0)).val + (f (tri j 1)).val + (f (tri j 2)).val) % 3 = 0) ∧
    (∀ j, f (tri j 0) ≠ f (tri j 1)) ∧ ∀ k, f (edge k false) ≠ f (edge k true) := by
  simp only [proper,triangle,forall_and,and_assoc]
end E743.Sites

/-
On X of size three use tokens (row i, site x) even for unused sites.
Take a triangle per row. For each z outside X take the three tokens
(owner(xz),x), x in X. Add a triangle of (owner(X minus x),x), the
omitted sites of the three internal edges. Add a clique on the holders
of X at their source sites. Proper colourings by X are exactly the
row permutations preserving the edge partition and distinct marks:
the outside incidences use all destinations once, and an internal
edge is identified by the unique site it misses. All other edges and
marks stay fixed. Individual permutations need not factor through a
given pair of legal switches.

For a mobile donor and a mobile unit payer from distinct rows, ask to
identify their source tokens (the donor token is at the parent).
For the vacant-parent rule require a leaf parent to differ from every
holder token, with the marked-tip variant allowed. The linear space
of triangle sums over F3, restricted by the requested identification
if any, must avoid the union of the kernels of the listed differences.
If this fails, either one difference vanishes identically there or
at least four distinct proper hyperplanes are needed: the first covers
one third, and each subsequent one adds at most two ninths. This is
a necessary condition for a globally obstructed family on every triple
of every admissible base, not an assertion that such families exist.
-/
