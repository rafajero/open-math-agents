import SixHost
open Sumner.Round55 Sumner.Round56
namespace Sumner.Round59
inductive DataTree where
  | nil
  | node (v m : Nat) (cs : List Cut) (l r : DataTree)
def DataTree.keys : DataTree → Keys
  | .nil => .nil
  | .node v _ _ l r => .node v l.keys r.keys
def DataTree.check (E : Edges) (hard : List Nat) : DataTree → Bool
  | .nil => true
  | .node v m cs l r => useCuts E v m cs && (decide (m≤2) || hard.contains v) && l.check E hard && r.check E hard
def DataTree.sound {E hard} (z : DataTree) (ok : z.check E hard=true)
    (pol : ∀ v∈hard, InPolar E v) : Verified E := ⟨z.keys,by
  intro v h
  induction z with
  | nil => simp [DataTree.keys,Keys.find] at h
  | node a m cs l r il ir =>
    simp only [DataTree.check,Bool.and_eq_true] at ok
    simp only [DataTree.keys,Keys.find] at h
    split at h
    · rename_i eq; subst v
      intro V _ _ G _ sz t lo ex
      apply useRows ok.1.1.1 _ G sz t lo ex
      intro hm
      have h := ok.1.1.2
      simp only [Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
      intro U _ _ H _ hs ht hp
      exact pol a (h.resolve_left (by omega)) H hs ht hp
    · split at h
      · exact il ok.1.2 h
      · exact ir ok.2 h⟩
end Sumner.Round59
