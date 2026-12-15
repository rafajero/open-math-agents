import BNLayers
namespace BurrP1.Twin.Spine.Fresh
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A]
  {c m a r s j : ℕ} {K f L G : V → ℕ} {H : V → Prop}
set_option maxHeartbeats 4800000
theorem untie (irr : ∀ v, ¬ A v v) (peak : Maximal A K H f c m s L) {x y : V}
    (xy : A x y) (rank : L x=s+1) (eq : L x=L y) : False := by
  let step := fun a b => A b a ∧ 0 < L a ∧ L a + 1 = L b
  let R := Relation.ReflTransGen step x
  have rx : R x := .refl
  have grows (v) (a : R v) : v=x ∨ L x < L v := by
    induction a with
    | refl => exact .inl rfl
    | @tail u v _ st ih =>
      right
      have := st.2.2
      rcases ih with e|e
      · subst u;omega
      omega

  let G := fun v => if R v then L v+1 else L v
  have above (v) (u : R v) : s < L v := by
    rcases grows v u with e|e
    · subst v;omega
    omega
  have up : Wide.Rise s L G := by
    intro v
    unfold G
    split
    next h => have := above v h;omega
    exact .inl rfl
  have zero (v) (z : L v=0) : G v=0 := by
    rw [show G v=L v from if_neg (fun h => by have := above v h;omega),z]
  have ok : Layers A K H f c m s G := by
    apply grow A peak.1 up (fun v h => zero _ (peak.1.freeze v h)) (fun v _ => zero v)
    · intro v u e pu lt
      by_cases h : R u
      · have hv : L u+1=L v → R v :=
          fun k => Relation.ReflTransGen.tail h (show step u v from ⟨e,pu,k⟩)
        unfold G;rw [if_pos h];split
        · omega
        next no => have : L u+1≠L v := fun z => no (hv z)
                   omega
      unfold G;rw [if_neg h];split <;> omega
    · exact fun v _ _ z p _ => False.elim (p.ne' (zero v z))
    · intro v hv
      by_cases e : v=x
      · subst v
        have ny : ¬ R y := by
          intro hy
          rcases grows _ hy with z|z
          · subst y;exact irr _ xy
          omega
        rw [show G x=L x+1 from if_pos rx,Nat.add_sub_cancel]
        exact .inr ⟨by omega,y,xy,(show G y=L y from if_neg ny).trans eq.symm⟩
      by_cases u : R v
      · obtain ⟨w,k,st⟩ := (Relation.ReflTransGen.cases_tail u).resolve_left e
        rw [show G v=L v+1 from if_pos u,Nat.add_sub_cancel]
        exact .inr ⟨by have := above _ u;omega,w,st.1,(show G w=L w+1 from if_pos k).trans st.2.2⟩
      have val : G v=L v := if_neg u
      rw [val] at hv ⊢
      rcases peak.1.link _ hv with h|⟨l,w,a,k⟩
      · exact .inl h
      have : ¬R w := fun p => u (p.tail (show step w v from ⟨a,by omega,by omega⟩))
      exact .inr ⟨l,w,a,(show G w=L w from if_neg this).trans k⟩
    exact fun v z p => False.elim (p.ne' (zero v z))
  have lt : (∑ v,L v)<∑ v,G v :=
    sum_lt_sum (fun v _ => by have := up v;omega)
      ⟨x,mem_univ _,by rw [show G x=L x+1 from if_pos rx];omega⟩
  exact lt.not_ge (peak.2 _ ok)
#print axioms untie

theorem enroll (irr : ∀ v, ¬ A v v) (hp : ∀ x,H x → 0<f x)
    (peak : Maximal A K H f c m s L) {x : V} (fx : f x=0) (lx : L x=0)
    (av : Eligible A H L s x) :
    2*(inc A (zone f L s) x).card+c+s ≤ 2*(m+1)+(inc A (High L s) x).card := by
  by_contra! big
  let O := univ.filter (A x)
  let b := O.sup L
  have mx (y) (e : A x y) : L y≤b := le_sup (mem_filter.mpr ⟨mem_univ y,e⟩ : y∈O)
  have sb : s≤b := by
    rcases av with ⟨z,_⟩|⟨_,y,e,k⟩
    · omega
    have := mx _ e;omega
  let G := fun v => if v=x then b+1 else L v
  have up : Wide.Rise s L G := by
    intro v;unfold G
    split
    · subst v;omega
    exact .inl rfl
  have gx : G x=b+1 := if_pos rfl
  have fixed (v) (h : 0<f v) : G v=L v := if_neg (by rintro rfl;omega)
  have same (v) (h : 0<L v) : G v=L v := if_neg (by rintro rfl;omega)
  have who (v) (z : L v=0) (p : 0<G v) : v=x := by
    by_contra h
    rw [show G v=L v from if_neg h] at p
    omega
  have ok : Layers A K H f c m s G := by
    apply grow A peak.1 up
    · exact fun v h => (fixed _ (hp _ h)).trans (peak.1.freeze _ h)
    · exact fun v h e => (fixed _ h).trans e
    · intro v w _ p l;rw [same _ p,same v (by omega)];exact l
    · intro v w e z p _
      rw [who _ z p] at e ⊢
      rw [gx,show G w=L w from if_neg (by rintro rfl;exact irr _ e)]
      exact Nat.lt_succ_of_le (mx _ e)
    · intro v h
      by_cases k : v=x
      · subst v;rw [gx,Nat.add_sub_cancel]
        by_cases z : b=0
        · rcases av with u|q
          · exact .inl ⟨z,u.2⟩
          have := q.1;omega
        have ne : O.Nonempty := by by_contra a;simp [b,not_nonempty_iff_eq_empty.mp a] at z
        obtain ⟨u,hu,hmax⟩ := O.exists_max_image L ne
        have e := (mem_filter.mp hu).2
        have ueq : L u=b := le_antisymm (mx _ e) (Finset.sup_le hmax)
        exact .inr ⟨by omega,u,e,(same u (by omega)).trans ueq⟩
      rw [show G v=L v from if_neg k] at h ⊢
      rcases peak.1.link _ h with a|⟨l,u,e,he⟩
      · exact .inl a
      exact .inr ⟨l,u,e,(same u (by omega)).trans he⟩
    intro v z p
    rw [who _ z p]
    have le : Terminal.debit A G s x ≤ (inc A (High L s) x).card := by
      apply card_le_card
      intro u hu
      obtain ⟨h,e⟩ := mem_filter.mp (mem_filter.mp hu).1
      have := (mem_filter.mp h).2
      rw [show G u=L u from if_neg (by rintro rfl;exact irr _ e)] at this
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,this⟩,e⟩
    omega
  have lt : (∑ v,L v)<∑ v,G v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by omega⟩
  exact lt.not_ge (peak.2 _ ok)
#print axioms enroll
end BurrP1.Twin.Spine.Fresh
