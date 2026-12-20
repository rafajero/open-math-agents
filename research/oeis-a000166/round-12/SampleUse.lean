import Sample
namespace A000166.Quad
theorem excludeRow (rows : List Row) (ha : rows.all agree = true) {i j k l : ℕ}
    (h : (i%5040,j%5040,k%5040,l%5040,[]) ∈ rows) : ¬ Candidate i j k l := by
  apply zero_excludes
  have e := List.all_eq_true.mp ha _ h
  exact beq_iff_eq.mp (show sieve (i%5040) (j%5040) (k%5040) (l%5040) == 0 from e)
theorem sample_excludes {i j k l : ℕ}
    (h : (i%5040,j%5040,k%5040,l%5040,[]) ∈ sample) : ¬ Candidate i j k l :=
  excludeRow _ sample_agrees h
end A000166.Quad
