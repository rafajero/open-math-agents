import MixedRemaining
/- Fixing the first adequate centre cannot be iterated naively.
   The example uses an orientation of the Mycielski graph of K11. -/
namespace BurrP1.Twin.Thirteen.Block
open Finset SimpleGraph
abbrev V := Fin 23
def A (u v : V) : Prop :=
  (u.val < 11 ∧ v.val < u.val) ∨
  (11 ≤ u.val ∧ u.val < 22 ∧ v.val < 11 ∧ v.val+11 ≠ u.val ∧
    ¬(u.val = 13 ∧ v.val ≤ 1)) ∨
  (u.val ≤ 1 ∧ v.val = 13) ∨
  (u.val = 22 ∧ 11 ≤ v.val ∧ v.val < 17) ∨
  (17 ≤ u.val ∧ u.val < 22 ∧ v.val = 22)
instance : DecidableRel A := fun x y => by unfold A;infer_instance

theorem oriented (x y : V) (h : A x y) : ¬ A y x := by
  unfold A at *;omega

def base (i : Fin 11) : V := ⟨i.val,by omega⟩
def twin (i : Fin 11) : V := ⟨i.val+11,by omega⟩

theorem exactChi : (fromRel A).chromaticNumber = ((11 : ℕ) : ℕ∞) + 1 := by
  apply chromaticNumber_eq_iff_colorable_not_colorable.mpr
  constructor
  · let c (v : V) : Fin (11+1) :=
      ⟨if v.val < 11 then v.val else v.val-11,by split <;> omega⟩
    refine ⟨Coloring.mk c ?_⟩
    intro u v h e
    have p := ((fromRel_adj _ _ _).mp h).2
    have q := congrArg Fin.val e
    dsimp only [c] at q
    unfold A at p
    split_ifs at q <;> omega
  rintro ⟨c⟩
  have inj : Function.Injective (fun i => c (base i)) := by
    intro i j e
    by_contra h
    refine c.valid ((fromRel_adj _ (base i) (base j)).mpr ?_) e
    simp only [A,base,ne_eq,Fin.ext_iff];omega
  have onto := Finite.surjective_of_injective inj
  obtain ⟨i,t⟩ := onto (c 22)
  obtain ⟨j,u⟩ := onto (c (twin i))
  by_cases eq : j = i
  · subst j
    refine c.valid ((fromRel_adj _ 22 (twin i)).mpr ?_) (t.symm.trans u)
    simp only [A,twin,ne_eq,Fin.ext_iff];omega
  refine c.valid ((fromRel_adj _ (base j) (twin i)).mpr ?_) u
  simp only [A,base,twin,ne_eq,Fin.ext_iff];omega

/- The hub 22, incoming parent 17 and outgoing parent 13 pass
    the local tests at m=5. The s=1 expansion test needs three in-neighbours. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem viable : A 17 22 ∧ A 22 13 ∧ 5 < (out A univ 22).card ∧
    5 < (out A univ 17).card ∧ 2 < (inc A univ 13 \ {13}).card := by
  decide

theorem firstLayers :
    ([22,17,13,3,0] : List V).Nodup ∧ A 17 22 ∧ A 22 13 ∧ A 17 3 ∧ A 0 13 ∧
    Expand A 2 1 {13} := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro U sub ne _
  obtain ⟨u,hu⟩ := ne
  have e := mem_singleton.mp (sub hu)
  subst u
  have h : U = {13} := Subset.antisymm sub (singleton_subset_iff.mpr hu)
  exact ⟨13,hu,by rw [h];exact viable.2.2.2.2⟩

theorem blocked : ¬ ∃ q v y z : V, A 22 q ∧ A v q ∧ v ≠ 22 ∧ A v y ∧ A v z ∧
      y ≠ q ∧ z ≠ q ∧ y ≠ z := by
  apply noFork
  intro q v a b n y z p r u w
  unfold A at a b p r
  simp only [ne_eq,Fin.ext_iff] at n u w
  apply Fin.ext;omega

def Copy (x : V) :=
  ∃ p q u v y z, [x,p,q,u,v,y,z].Nodup ∧ A p x ∧ A x q ∧ A p u ∧ A v q ∧ A v y ∧ A v z

theorem mustMove : ¬ Copy 22 ∧ Copy 5 := by
  constructor
  · rintro ⟨p,q,u,v,y,z,h,d,a,e,b,l,r⟩
    simp only [List.nodup_cons,List.mem_cons,not_or] at h
    exact blocked ⟨q,v,y,z,a,b,Ne.symm (h.1.2.2.2.1),l,r,
      Ne.symm h.2.2.1.2.2.1,Ne.symm h.2.2.1.2.2.2.1,h.2.2.2.2.2.1.1⟩
  exact ⟨17,4,1,13,3,6,by decide⟩

#print axioms oriented
#print axioms exactChi
#print axioms viable
#print axioms firstLayers
#print axioms blocked
#print axioms mustMove
end BurrP1.Twin.Thirteen.Block
