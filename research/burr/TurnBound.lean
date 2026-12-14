import TurnCount
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k : ℕ}

def Turns (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Fin c ⊕ Fin d), ∃ u : Fin d → Fin c,
    0 < c ∧ TurnTest true u ∧
    (c ≤ 2*d+3 ∨ ∃ a : Fin c, TurnTest false (turn a ∘ u)) ∧
    ∀ x y, T.Adj x y → CombEdge u (e x) (e y)

theorem extendsJoint (T : Digraph (Fin k)) (old : JointComb T) : Turns T := by
  obtain ⟨c,d,e,u,hc,test,arcs⟩ := old
  let a : Fin c := ⟨0,hc⟩
  have eq : turn a ∘ u = u := by
    funext z
    apply Fin.ext
    simp [turn,a]
  exact ⟨c,d,e,u,hc,improves _ _ test,.inr ⟨a,by rw [eq];exact improves _ _ test⟩,arcs⟩

set_option maxHeartbeats 900000 in
theorem turns (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Turns T) : ContainsSubdigraph D T := by
  classical
  obtain ⟨c,d,e,u,hc,sp,rot,arcs⟩ := shape
  have sz : k = c+d := by simpa using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  have ch : ((2*(k-2)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(k-2)+2 = 2*k-2 by omega];exact chi
  obtain ⟨p,pi,rank,path⟩ := backwards E.Adj hc (by omega) ch
  have edge : ∀ i j, i.val+1=j.val → E.Adj (p j) (p i) := path
  have sizes (i : Fin c) : 2*(c+d) ≤ 2*(inc E.Adj univ (p i)).card+i.val+3 := by
    have h := (rank i).2
    change 2*(k-2)+1 ≤ 2*(inc E.Adj univ (p i)).card+i.val at h
    omega
  have finish (a : Fin c → Fin c) (ai : Function.Injective a)
      (pathA : ∀ i j : Fin c, i.val+1=j.val → E.Adj (p (a j)) (p (a i)))
      (hall : ∀ J : Finset (Fin d), J.card ≤
        (J.biUnion fun z => inc E.Adj univ (p (a (u z))) \ univ.image p).card) :
      ContainsSubdigraph D T := by
    let L := fun z => inc E.Adj univ (p (a (u z))) \ univ.image p
    obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
    have sep (i z) : (p ∘ a) i ≠ g z := fun v => (mem_sdiff.mp (gl z)).2
      (mem_image.mpr ⟨a i,mem_univ _,v⟩)
    let f := Sum.elim (p ∘ a) g
    have copy : ∀ x y, CombEdge u x y → E.Adj (f x) (f y) := by
      rintro (i|z) (j|w) h <;> simp only [CombEdge] at h
      · exact pathA j i h
      subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
    exact ⟨f ∘ e,(Thirteen.joinInj (pi.comp ai) gi sep).comp e.injective,
      fun x y h => sub _ _ (copy _ _ (arcs x y h))⟩
  by_cases closed : ∀ i j : Fin c, i.val+1=c → j.val=0 → E.Adj (p j) (p i)
  · obtain ⟨a,ok⟩ : ∃ a : Fin c, TurnTest false (turn a ∘ u) := by
      rcases rot with bulk|t
      · obtain ⟨a,h⟩ := turnSpacing u hc bulk
        exact ⟨a,improves _ _ ((tails _).mp (fun z => .inl (by have := h z;omega)))⟩
      exact t
    apply finish (turn a) (turnInj a)
    · intro i j h
      rcases turnEdge a i j h with e|⟨t,v⟩
      · exact edge _ _ e
      exact closed _ _ t v
    exact onLine E.Adj ori false _ ok p (by simp) pi edge sizes
  have stop : ∀ i j : Fin c, i.val+1=c → j.val=0 → ¬ E.Adj (p j) (p i) := by
    intro i j hi hj h
    apply closed
    intro x y hx hy
    rw [show x=i from Fin.ext (by omega),show y=j from Fin.ext (by omega)]
    exact h
  exact finish id Function.injective_id edge (onLine E.Adj ori true u sp p (fun _ => stop) pi edge sizes)

theorem turnsDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Turns (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := turns (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

theorem reduceTurns (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ Turns T → ¬ Turns (rev T) →
      ¬ Four T → ¬ Four (rev T) → ¬ Five T → ¬ Five (rev T) →
      ¬ LocalComb D T → ¬ LocalComb (rev D) (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply reduceJoint
  intro k hk W inst D chi T tree mixed far f g a b i j l m v w
  by_cases x : Turns T
  · exact turns D hk chi T x
  by_cases y : Turns (rev T)
  · exact turnsDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g x y i j l m v w
#print axioms extendsJoint
#print axioms turns
#print axioms turnsDual
#print axioms reduceTurns
end BurrP1.Twin.Spine
