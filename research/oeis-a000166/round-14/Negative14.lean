import Close14
import Zero0
import Zero32
import Zero64
import Zero96
namespace A000166.Quad.R14
def tested := z0 ++ z32 ++ z64 ++ z96
theorem noChildren (a b c d : ℕ) (h : (a,b,c,d) ∈ tested) : empty11 a b c d := by
  have ht : tested.all (fun p => mask 7560 11 p.1 p.2.1 p.2.2.1 p.2.2.2 pre11 (2^14641-1) == 0) = true := by
    simp only [tested,List.all_append,zero0,zero32,zero64,zero96,Bool.and_true]
  have hh := List.all_eq_true.mp ht (a,b,c,d) h
  exact beq_iff_eq.mp hh
theorem remaining (h : ∀ a b c d : ℕ, a < 7560 → b < 7560 → c < 7560 → d < 7560 →
    at7560 a b c d → (a,b,c,d) ∉ listed → (a,b,c,d) ∉ tested → empty11 a b c d) : FrontCover := by
  apply fromEmpty
  intro a b c d ha hb hc hd hp he
  by_cases hx : (a,b,c,d) ∈ tested
  · exact noChildren a b c d hx
  · exact h a b c d ha hb hc hd hp he hx
end A000166.Quad.R14
