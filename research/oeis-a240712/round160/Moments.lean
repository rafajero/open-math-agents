import Residual
namespace A240712.Round160
open Round25

def cost (a v : Int) := (v-a)*(v-a-1)
def zeros : List Nat → Int
  | [] => 0
  | v::vs => (if v=0 then 1 else 0)+zeros vs

theorem cost_nonneg (a v : Int) : 0≤cost a v := by
  unfold cost
  by_cases h : a<v
  · exact Int.mul_nonneg (by omega) (by omega)
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem zero_budget (a : Int) (vs : List Nat) :
    zeros vs*(a*(a+1)) ≤ (vs.map (fun (v : Nat) => cost a v)).sum := by
  induction vs with
  | nil => simp [zeros]
  | cons v vs ih =>
    by_cases h : v=0
    · subst v
      have e : cost a 0=a*(a+1) := by unfold cost; grind
      simp only [zeros,if_true,List.map_cons,List.sum_cons,Int.natCast_zero,Int.add_mul,Int.one_mul,e]
      omega
    · have nn := cost_nonneg a (v:Int)
      simp [zeros,h];omega

theorem factorial_identity (a : Int) (vs : List Nat) :
    (vs.map (fun (v : Nat) => cost a v)).sum =
    (vs.length:Int)*(a*(a+1))-2*a*(vs.map (fun (v : Nat) => (v:Int))).sum+
      (vs.map (fun (v : Nat) => (v:Int)*(v-1:Int))).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
    rw [ih]; unfold cost; grind

private theorem cost_total_nonneg (a : Int) (vs : List Nat) :
    0≤(vs.map (fun (v : Nat) => cost a v)).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih => exact Int.add_nonneg (cost_nonneg _ _) ih

theorem no_missing {a : Int} {vs : List Nat}
    (small : (vs.map (fun (v : Nat) => cost a v)).sum<a*(a+1)) : 0∉vs := by
  intro mem
  have one (xs : List Nat) (m : 0∈xs) : a*(a+1)≤(xs.map (fun (v : Nat) => cost a v)).sum := by
    induction xs with
    | nil => simp at m
    | cons x xs ih =>
      rcases List.mem_cons.mp m with e|e
      · subst x; have nn := cost_total_nonneg a xs
        have eq : cost a 0=a*(a+1) := by unfold cost; grind
        simpa [eq] using (Int.le_add_of_nonneg_right (a:=a*(a+1)) nn)
      · exact Int.le_trans (ih e) (Int.le_add_of_nonneg_left (cost_nonneg a x))
  exact (Int.not_le_of_gt small) (one vs mem)

theorem block_cover {P : Nat → Prop} (ns : List Nat) (M : Nat → Nat) (a : Int)
    (sound : ∀ n∈ns, 0<M n → PairSum (fun x => Endpoint P 6 x ∨ Endpoint P 12 x) (2*n))
    (small : ((ns.map M).map (fun (v : Nat) => cost a v)).sum<a*(a+1)) :
    ∀ n∈ns, PairSum (fun x => Endpoint P 6 x ∨ Endpoint P 12 x) (2*n) := by
  intro n hn
  apply sound n hn
  have no := no_missing small
  have mem := List.mem_map.mpr (show ∃ z∈ns, M z=M n from ⟨n,hn,rfl⟩)
  by_cases h : M n=0
  · exact False.elim (no (h ▸ mem))
  · omega

noncomputable def partners (P : Nat → Prop) (n : Nat) : List Nat := by
  classical
  exact (List.range (2*n+1)).filter fun q =>
    decide (n≤2*q ∧ 2*q≤3*n ∧ Pure P 12 6 q ∧ Pure P 6 12 (2*n-q))

theorem interior_block {P : Nat → Prop} (ns : List Nat) (a : Int)
    (h : ((ns.map (fun n => (partners P n).length)).map
      (fun (v : Nat) => cost a v)).sum < a*(a+1)) :
    ∀ n∈ns, PairSum (fun x => Endpoint P 6 x ∨ Endpoint P 12 x) (2*n) := by
  apply block_cover ns _ a _ h
  intro n _ pos
  classical
  obtain ⟨q,hq⟩ := List.exists_mem_of_length_pos pos
  simp [partners] at hq
  obtain ⟨bound,_,_,t,s⟩ := hq
  exact ⟨2*n-q,q,.inl s.1,.inr t.1,by omega⟩

#print axioms interior_block
#print axioms cost_nonneg
#print axioms zero_budget
#print axioms factorial_identity
#print axioms no_missing
#print axioms block_cover
end A240712.Round160
