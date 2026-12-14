import WideHall
namespace BurrP1.Twin.Spine.Wide
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k h : ℕ}
def Link (r : Fin c) : Base c → Base c → Prop
  | .inl j, .inl i => i.val+1 = j.val
  | .inl j, .inr _ => j=r
  | _,_ => False

def Edge (r : Fin c) (u : Fin d → Base c) : Base c ⊕ Fin d → Base c ⊕ Fin d → Prop
  | .inl x, .inl y => Link r x y
  | .inr z, .inl i => u z=i
  | _,_ => False

def Shape (h : ℕ) (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Base c ⊕ Fin d), ∃ u : Fin d → Base c, ∃ r : Fin c,
    0 < r.val ∧ (d=0 ∨ 2*r.val+4 ≤ (univ.image u).card+4*h) ∧
      ∀ x y, T.Adj x y → Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2+2*h : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape h T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,pos,spread,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+d+h-2
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2 = 2*k-2+2*h by unfold m;omega];exact chi
  obtain ⟨s,F,ok,reach⟩ := longFork E.Adj ori (c:=c+r.val-1) (by omega) (by unfold m;omega) ch
  obtain ⟨p,w,pi,sep,path,branch,bd,fw,tw⟩ := splitAt E.Adj ok.path r pos reach
  let B := insert w (univ.image p)
  let g : Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj (Function.Injective.of_comp pi) (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ B := by
    rcases x with i|z
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
    exact mem_insert_self _ _
  have ge : ∀ x y, Link r x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Link] at a
    · exact path i j a
    subst j;exact branch
  obtain ⟨l,li,gl⟩ : ∃ l : Fin d → V, Function.Injective l ∧ ∀ z, l z ∈ inc E.Adj univ (g (u z)) \ B := by
    rcases spread with empty|many
    · subst d;exact ⟨Fin.elim0,fun z => Fin.elim0 z,fun z => Fin.elim0 z⟩
    exact fill E.Adj ori F ok.safe p w pi sep bd fw (by omega) u (h:=h) (by unfold m;omega) many
  let f := Sum.elim g l
  have dis (x z) : g x ≠ l z := fun a => (mem_sdiff.mp (gl z)).2 (a ▸ gb x)
  have copy : ∀ x y, Edge r u x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|v) a <;> simp only [Edge] at a
    · exact ge _ _ a
    subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj gi li dis).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩

theorem embedDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2+2*h : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape h (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embed (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

theorem reduceWide (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ¬ Fork.Shape T → ¬ Fork.Shape (rev T) →
      ¬ Third.Shape T → ¬ Third.Shape (rev T) →
      ¬ Shape 0 T → ¬ Shape 0 (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Third.reduceThird
  intro k hk W inst D chi T tree mixed far f g a b r t u v
  by_cases x : Shape 0 T
  · exact embed D hk chi T x
  by_cases y : Shape 0 (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v x y

#print axioms embed
#print axioms embedDual
#print axioms reduceWide
end BurrP1.Twin.Spine.Wide
