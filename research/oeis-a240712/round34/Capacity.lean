import Anchor
namespace A240712.Round34
open Round29 Round33

private theorem subset_size (xs ys : List Nat) (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have nx := List.nodup_cons.mp nd
    have m := sub x (by simp)
    have rest := ih (ys.erase x) nx.2 (by
      intro z hz
      exact (List.mem_erase_of_ne (show z≠x from fun e => nx.1 (e ▸ hz))).mpr
        (sub z (List.mem_cons_of_mem _ hz)))
    have len := List.length_erase_of_mem m
    have pos := List.length_pos_of_mem m
    simp only [List.length_cons]; omega

private def sums (L R : List Nat) := L.flatMap fun a => R.map (fun b => a+b)
private theorem sums_length (L R : List Nat) : (sums L R).length=L.length*R.length := by
  induction L with
  | nil => simp [sums]
  | cons a L ih => simpa [sums,Nat.succ_mul,Nat.add_comm] using congrArg (fun k => R.length+k) ih

theorem capacity (T L R : List Nat) (nd : T.Nodup)
    (cover : ∀ t ∈ T, ∃ a ∈ L, ∃ b ∈ R, a+b=t) : T.length ≤ L.length*R.length := by
  rw [←sums_length]
  apply subset_size _ _ nd
  intro t ht
  obtain ⟨a,ha,b,hb,e⟩ := cover t ht
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,e⟩⟩

noncomputable def points (P : Nat → Prop) (x : Nat) : List Nat := by
  classical exact (List.range (x+1)).filter fun a => decide (P a)
private theorem in_points {P : Nat → Prop} {x a} : a ∈ points P x ↔ a≤x ∧ P a := by
  classical simp [points,Nat.lt_succ_iff]
private theorem points_nd (P : Nat → Prop) (x : Nat) : (points P x).Nodup := by
  classical exact List.nodup_range.sublist List.filter_sublist

theorem qualified_count (P : Nat → Prop) (h0 : ¬P 0) (x : Nat) :
    (points (Q P) x).length ≤ 2*((points (Lower P 6) x).length+(points (Lower P 12) x).length) := by
  let L := points (Lower P 6) x
  let R := points (Lower P 12) x
  have sub : ∀ t ∈ points (Q P) x, t ∈ (L ++ L.map (·+6)) ++ (R ++ R.map (·+12)) := by
    intro t h
    obtain ⟨le,ep⟩ := in_points.mp h
    have helper {d} (e : Endpoint P d t) : t ∈ points (Lower P d) x ++ (points (Lower P d) x).map (·+d) := by
      obtain ⟨a,ha,eq⟩ := (endpoint_iff P h0 d t).mp e
      have mem := in_points.mpr (show a≤x ∧ Lower P d a from ⟨by omega,ha⟩)
      rcases eq with z|z
      · exact List.mem_append.mpr (.inl (z.symm ▸ mem))
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,mem,z.symm⟩))
    exact ep.elim (fun h => List.mem_append.mpr (.inl (helper h)))
      (fun h => List.mem_append.mpr (.inr (helper h)))
  have c := subset_size _ _ (points_nd _ _) sub
  simp [L,R] at c;omega

theorem height_capacity (P : Nat → Prop) (Y Z : Nat) (T : List Nat) (nd : T.Nodup)
    (cover : ∀ t ∈ T, ∃ a b, a≤Y ∧ b≤Z ∧ Q P a ∧ Q P b ∧ a+b=t) :
    T.length ≤ (points (Q P) Y).length*(points (Q P) Z).length := by
  apply capacity _ _ _ nd
  intro t mem
  obtain ⟨a,b,la,lb,pa,pb,e⟩ := cover t mem
  exact ⟨a,in_points.mpr ⟨la,pa⟩,b,in_points.mpr ⟨lb,pb⟩,e⟩

private def mult : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*mult k

private theorem mult_pos (c : Nat) : 0 < mult c := by
  induction c with
  | zero => decide
  | succ c ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem divides_mult {d c : Nat} (hd : 0 < d) (hc : d ≤ c) : d ∣ mult c := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases e : d=c+1
    · subst d; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

/-- Every fixed height fails simultaneously at arbitrarily large adjacent indices,
even if the right partner only needs to be prime. -/
theorem adjacent_height_obstruction (Y K : Nat) : ∃ n, K<n ∧ 300<n ∧
    ∀ a≤Y, ¬PrimeD (2*n-a) ∧ ¬PrimeD (2*n+6-a) := by
  let B := (K+Y+310)*mult (Y+8)
  have big : K+Y+310 ≤ B := Nat.le_mul_of_pos_right _ (mult_pos _)
  refine ⟨B-4,by omega,by omega,?_⟩
  intro a ha
  have kill (r : Nat) (lo : 1<r) (hi : r≤Y+8) : ¬PrimeD (2*B-r) := by
    have d : r∣B := Nat.dvd_mul_left_of_dvd (divides_mult (by omega) hi) _
    have e : r∣2*B-r := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd d 2) (Nat.dvd_refl _)
    exact fun hp => hp.2 r lo (by omega) e
  have l := kill (a+8) (by omega) (by omega)
  have r := kill (a+2) (by omega) (by omega)
  exact ⟨(show 2*B-(a+8)=2*(B-4)-a by omega) ▸ l,
         (show 2*B-(a+2)=2*(B-4)+6-a by omega) ▸ r⟩

/-- A complete dyadic block forces many qualified endpoints, including large ones. -/
theorem dyadic_requirement (P : Nat → Prop) (X : Nat)
    (all : ∀ n, X≤n → n<2*X → Round31.QualifiedSum P (2*n)) :
    X ≤ (points (fun z => X≤z ∧ Q P z) (4*X)).length * (points (Q P) (4*X)).length := by
  let T := (List.range X).map fun i => 2*(X+i)
  have nd : T.Nodup := by
    change List.Pairwise (· ≠ ·) ((List.range X).map _)
    rw [List.pairwise_map]
    apply (List.nodup_range (n:=X)).imp
    intro i j h e
    apply h
    omega
  have c := capacity T (points (fun z => X≤z ∧ Q P z) (4*X)) (points (Q P) (4*X)) nd (by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    have lim := List.mem_range.mp hi
    obtain ⟨a,b,ha,hb,eq⟩ := all (X+i) (by omega) (by omega)
    by_cases big : X≤a
    · exact ⟨a,in_points.mpr ⟨by omega,big,ha⟩,b,in_points.mpr ⟨by omega,hb⟩,eq⟩
    · exact ⟨b,in_points.mpr ⟨by omega,by omega,hb⟩,a,in_points.mpr ⟨by omega,ha⟩,by omega⟩)
  simpa [T] using c

#print axioms dyadic_requirement
#print axioms capacity
#print axioms qualified_count
#print axioms height_capacity
#print axioms adjacent_height_obstruction
end A240712.Round34
