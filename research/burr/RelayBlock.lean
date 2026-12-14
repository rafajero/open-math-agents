import RelayTurn
namespace BurrP1.Twin.Spine.Relay
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a l t : ℕ}

-- A necessary obstruction for two simultaneous destinations. At the
-- original threshold a replacement j steps up the long path costs j
-- in the doubled count, and there is credit 2*t for the tip.
set_option maxHeartbeats 3600000 in
theorem blocked (D : Digraph V) (r : Fin c) (pos : 0<r.val)
    (len : c=r.val+1+a) (arm : 0<a) (long : n=r.val+1+(2*a+2*(l+t)))
    (chi : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (missing : ¬ ContainsSubdigraph D (target r l t)) :
    ∃ (E : Digraph V) (g : Fin n → V) (w : V) (R : Fin n),
      R.val=r.val ∧ (∀ x y, E.Adj x y → D.Adj x y) ∧
      (∀ x y, E.Adj x y → ¬ E.Adj y x) ∧
      ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber ∧
      Function.Injective g ∧ (∀ i, i.val ≤ r.val+a → g i ≠ w) ∧
      (∀ i j, i.val+1=j.val → E.Adj (g j) (g i)) ∧ E.Adj (g R) w ∧
      ∀ (K : Fin n) (j : ℕ), K.val=r.val+j → j ≤ a → j ≤ 2*t → ¬ Tip E.Adj g K j t := by
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  have ec := chi
  rw [← eq] at ec
  let m := c+(l+t)-2
  have budget : c+(l+t)=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(m+1)+2=2*(c+1+(l+t))-2 by omega];exact ec
  obtain ⟨s,f,ok,reach⟩ := longFork E.Adj ori (c:=n+r.val-1) (by omega) (by omega) ch
  let R : Fin n := ⟨r.val,by omega⟩
  have rr : R.val=r.val := rfl
  obtain ⟨g,w,gi,sep,path,br,_,_,ceil,positive,mono,pi,back⟩ :=
    ranked E.Adj R long pos a f ok reach
  refine ⟨E,g,w,R,rr,sub,ori,ec,gi,sep,path,br,?_⟩
  intro K j idx lim room tip
  let h := fun i : Fin c => (⟨i.val,by omega⟩ : Fin n)
  let k : Fin c := ⟨K.val,by omega⟩
  have kk : k.val=K.val := rfl
  have hk : h k=K := Fin.ext rfl
  have hi : Function.Injective h := fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
  have cnt := Arm.interior E.Adj ori r k (by omega) arm f ok (g ∘ h)
    (fun i => ceil (h i)) (fun i => positive _) (fun i v e => mono _ _ e)
    (fun i v e => path _ _ e) (pi.comp hi)
    (fun i v far e => back (h i) (h v) (by change i.val < R.val;omega) far e)
  have pref : Arm.prefixSet K g ⊆ Arm.prefixSet k (g ∘ h) := by
    intro z hz
    obtain ⟨i,hj,rfl⟩ := mem_image.mp hz
    have le := (mem_filter.mp hj).2
    exact mem_image.mpr ⟨⟨i.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,le⟩,rfl⟩
  rw [Function.comp_apply,hk] at cnt
  have bound := card_le_card (sdiff_subset_sdiff (Subset.rfl (s:=inc E.Adj univ (g K))) pref)
  exact missing (turn D E.Adj ori sub r K len arm idx (by omega) g gi path (by omega) tip)
#print axioms blocked
end BurrP1.Twin.Spine.Relay
