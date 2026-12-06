import Sumner_TwoLeafPools

namespace SumnerLocal.Round104
def excesses : List Nat → List Nat
  | [] => []
  | 0::ds => excesses ds
  | 1::ds => excesses ds
  | (k+2)::ds => (k+1)::excesses ds

private theorem balance (ds : List Nat) :
    (excesses ds).sum + ds.length = ds.sum + (ds.filter (· == 0)).length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | zero => simp [excesses,List.filter, List.sum_cons] at *; omega
    | succ d =>
      cases d with
      | zero => simp [excesses,List.filter,List.sum_cons] at *; omega
      | succ d => simp [excesses,List.filter,List.sum_cons] at *; omega

private theorem positive (ds : List Nat) : ∀ x ∈ excesses ds, 0 < x := by
  induction ds with
  | nil => simp [excesses]
  | cons d ds ih =>
    cases d with
    | zero => exact ih
    | succ d =>
      cases d with
      | zero => exact ih
      | succ d => simpa [excesses,List.forall_mem_cons] using And.intro (Nat.zero_lt_succ d) ih

private theorem smallList (es : List Nat) (hp : ∀ x ∈ es, 0 < x) (h : es.sum = 2) :
    es = [2] ∨ es = [1,1] := by
  cases es with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp_all
    | cons b t =>
      have ha := hp a (by simp)
      have hb := hp b (by simp)
      cases t with
      | nil => simp at h; have : a = 1 ∧ b = 1 := by omega
               simp [this.1,this.2]
      | cons c t =>
        have hc := hp c (by simp)
        simp only [List.sum_cons] at h
        omega

/-- For an oriented tree, sum(ds) = vertex count minus one. With three
sinks the branching excess list is [2] or [1,1], in any vertex ordering. -/
theorem three_sinks_forks (ds : List Nat) (tree : ds.sum + 1 = ds.length)
    (sk : (ds.filter (· == 0)).length = 3) :
    excesses ds = [2] ∨ excesses ds = [1,1] := by
  apply smallList _ (positive ds)
  have h := balance ds
  omega

set_option linter.hashCommand false
#print axioms three_sinks_forks
end SumnerLocal.Round104
