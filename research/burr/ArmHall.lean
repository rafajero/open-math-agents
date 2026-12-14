import ArmSlots
namespace BurrP1.Twin.Spine.Arm
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k : ℕ}

def Schedule (r : Fin c) (u : Fin d → Wide.Base c) : Prop :=
  ∀ z, 2*(univ.filter (fun v => weight r (u z) ≤ weight r (u v))).card +
    weight r (u z) ≤ 2*d+1

def Mixed (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    0 < r.val ∧ r.val+1<c ∧ Schedule r u ∧
    ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

-- Each request at the first vertex lets the other targets be two steps further away.
theorem fromSource (r K : Fin c) (last : K.val+1=c) (more : r.val+1<c)
    (u : Fin d → Wide.Base c)
    (fit : ∀ z, weight r (u z) ≤ 2*(univ.filter fun v => u v=Sum.inl K).card+1) :
    Schedule r u := by
  let S := univ.filter fun v => u v=Sum.inl K
  have small : weight r (Sum.inl K) ≤ 1 := by
    change charge r K ≤ 1
    unfold charge;split_ifs <;> omega
  intro z
  let C := univ.filter fun v => weight r (u z) ≤ weight r (u v)
  change 2*C.card+weight r (u z) ≤ 2*d+1
  have ub : C.card ≤ d := by simpa using card_le_univ C
  by_cases low : weight r (u z) ≤ 1
  · omega
  have dis : Disjoint C S := by
    apply Finset.disjoint_left.mpr
    intro t a b
    have cmp := (mem_filter.mp a).2
    rw [(mem_filter.mp b).2] at cmp
    omega
  have both := card_le_univ (C ∪ S)
  rw [card_union_of_disjoint dis, Fintype.card_fin] at both
  have bound : weight r (u z) ≤ 2*S.card+1 := fit z
  omega

theorem sourceOnly (r K : Fin c) (last : K.val+1=c) (more : r.val+1<c) (d : ℕ) :
    Schedule r (fun _ : Fin d => Sum.inl K) := by
  apply fromSource r K last more
  intro z
  change charge r K ≤ _
  unfold charge;split_ifs <;> omega

set_option maxHeartbeats 1700000 in
theorem embedMixed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Mixed T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,pos,more,count,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+d-2
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2 = 2*k-2 by unfold m;omega];exact chi
  obtain ⟨s,F,ok,reach⟩ := longFork E.Adj ori (c:=c+r.val-1) (by omega) (by unfold m;omega) ch
  obtain ⟨p,w,pi,sep,path,branch,free⟩ :=
    lists E.Adj ori r pos more (d:=d) (by unfold m;omega) F ok reach
  let B := insert w (univ.image p)
  let g : Wide.Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj pi (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ B := by
    rcases x with j|t
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ j))
    exact mem_insert_self _ _
  have ge : ∀ x y, Wide.Link r x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Wide.Link] at a
    · exact path i j a
    subst j;exact branch
  let L := fun z => inc E.Adj univ (g (u z)) \ B
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card := by
    have get (z) (hz : z ∈ J) := card_le_card (show L z ⊆ J.biUnion L from
      fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩)
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,mn⟩ := J.exists_min_image (fun t => weight r (u t)) ne
      have lim := card_le_card (show J ⊆ univ.filter (fun v => weight r (u z) ≤ weight r (u v)) from
        fun t ht => mem_filter.mpr ⟨mem_univ _,mn t ht⟩)
      have slots : 2*d ≤ 2*(L z).card+weight r (u z) := free (u z)
      have := count z
      have := get z hz
      omega
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨l,li,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let f := Sum.elim g l
  have dis (x z) : g x ≠ l z := fun a => (mem_sdiff.mp (gl z)).2 (a ▸ gb x)
  have copy : ∀ x y, Wide.Edge r u x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|v) a <;> simp only [Wide.Edge] at a
    · exact ge _ _ a
    subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj gi li dis).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩

theorem embedMixedDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Mixed (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embedMixed (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

theorem reduceMixed (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ¬ Fork.Shape T → ¬ Fork.Shape (rev T) →
      ¬ Third.Shape T → ¬ Third.Shape (rev T) →
      ¬ Wide.Shape 0 T → ¬ Wide.Shape 0 (rev T) →
      ¬ Jump.Shape T → ¬ Jump.Shape (rev T) →
      ¬ JumpSource.Shape T → ¬ JumpSource.Shape (rev T) →
      ¬ Shape 0 T → ¬ Shape 0 (rev T) →
      ¬ Mixed T → ¬ Mixed (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply reduceArm
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd
  by_cases x : Mixed T
  · exact embedMixed D hk chi T x
  by_cases y : Mixed (rev T)
  · exact embedMixedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd x y


#print axioms fromSource
#print axioms sourceOnly
#print axioms embedMixed
#print axioms embedMixedDual
#print axioms reduceMixed
end BurrP1.Twin.Spine.Arm
