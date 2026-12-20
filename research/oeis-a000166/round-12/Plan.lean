import Early
import Extra
import Lines
namespace A000166.Quad

def rs5 : List Filter := [f5q11]
theorem good5 : ∀ r ∈ rs5, Sound 5 r := by
  intro r h
  simp only [rs5, List.mem_cons, List.not_mem_nil, or_false] at h
  subst r
  exact ok5q11

def rs15 : List Filter := [f15q31, f15q61, f15q181]
theorem good15 : ∀ r ∈ rs15, Sound 15 r := by
  intro r h
  simp only [rs15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ok15q31
  · exact ok15q61
  · exact ok15q181

def rs105 : List Filter := [f105q43, f105q211, f105q71, f105q421, f105q29, f105q631, f105q281, f105q127, f105q379, f105q1051]
theorem good105 : ∀ r ∈ rs105, Sound 105 r := by
  intro r h
  simp only [rs105, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok105q43
  · exact ok105q211
  · exact ok105q71
  · exact ok105q421
  · exact ok105q29
  · exact ok105q631
  · exact ok105q281
  · exact ok105q127
  · exact ok105q379
  · exact ok105q1051

def rs210 : List Filter := [f210q61, f210q421, f210q29, f210q281, f210q181, f210q113, f210q241, f210q337, f210q2521]
theorem good210 : ∀ r ∈ rs210, Sound 210 r := by
  intro r h
  simp only [rs210, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok210q61
  · exact ok210q421
  · exact ok210q29
  · exact ok210q281
  · exact ok210q181
  · exact ok210q113
  · exact ok210q241
  · exact ok210q337
  · exact ok210q2521

def rs420 : List Filter := [f420q281, f420q41, f420q113, f420q241, f420q337, f420q2521, f420q73, f420q97, f420q3361, f420q673, f420q601, f420q4201, f420q2017, f420q5881, f420q7561]
theorem good420 : ∀ r ∈ rs420, Sound 420 r := by
  intro r h
  simp only [rs420, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok420q281
  · exact ok420q41
  · exact ok420q113
  · exact ok420q241
  · exact ok420q337
  · exact ok420q2521
  · exact ok420q73
  · exact ok420q97
  · exact ok420q3361
  · exact ok420q673
  · exact ok420q601
  · exact ok420q4201
  · exact ok420q2017
  · exact ok420q5881
  · exact ok420q7561

def rs1260 : List Filter := [f1260q127, f1260q181, f1260q73, f1260q631, f1260q19, f1260q1009, f1260q37, f1260q271, f1260q757, f1260q379, f1260q541, f1260q433, f1260q883]
theorem good1260 : ∀ r ∈ rs1260, Sound 1260 r := by
  intro r h
  simp only [rs1260, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok1260q127
  · exact ok1260q181
  · exact ok1260q73
  · exact ok1260q631
  · exact ok1260q19
  · exact ok1260q1009
  · exact ok1260q37
  · exact ok1260q271
  · exact ok1260q757
  · exact ok1260q379
  · exact ok1260q541
  · exact ok1260q433
  · exact ok1260q883

def rs2520 : List Filter := [f2520q113, f2520q241, f2520q1009, f2520q337, f2520q673, f2520q193, f2520q97, f2520q433, f2520q401, f2520q449, f2520q577, f2520q1153]
theorem good2520 : ∀ r ∈ rs2520, Sound 2520 r := by
  intro r h
  simp only [rs2520, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok2520q113
  · exact ok2520q241
  · exact ok2520q1009
  · exact ok2520q337
  · exact ok2520q673
  · exact ok2520q193
  · exact ok2520q97
  · exact ok2520q433
  · exact ok2520q401
  · exact ok2520q449
  · exact ok2520q577
  · exact ok2520q1153

def rs5040 : List Filter := [f5040q673, f5040q97, f5040q193, f5040q449, f5040q577, f5040q1153, f5040q641]
theorem good5040 : ∀ r ∈ rs5040, Sound 5040 r := by
  intro r h
  simp only [rs5040, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok5040q673
  · exact ok5040q97
  · exact ok5040q193
  · exact ok5040q449
  · exact ok5040q577
  · exact ok5040q1153
  · exact ok5040q641

def rs55440 : List Filter := [f55440q991, f55440q331, f55440q881, f55440q397, f55440q617, f55440q3169, f55440q463, f55440q89, f55440q2311, f55440q199, f55440q353, f55440q661, f55440q23, f55440q67]
theorem good55440 : ∀ r ∈ rs55440, Sound 55440 r := by
  intro r h
  simp only [rs55440, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok55440q991
  · exact ok55440q331
  · exact ok55440q881
  · exact ok55440q397
  · exact ok55440q617
  · exact ok55440q3169
  · exact ok55440q463
  · exact ok55440q89
  · exact ok55440q2311
  · exact ok55440q199
  · exact ok55440q353
  · exact ok55440q661
  · exact ok55440q23
  · exact ok55440q67

def plan : List Stage := [⟨5,rs5⟩, ⟨3,rs15⟩, ⟨7,rs105⟩, ⟨2,rs210⟩, ⟨2,rs420⟩, ⟨3,rs1260⟩, ⟨2,rs2520⟩, ⟨2,rs5040⟩, ⟨11,rs55440⟩]
theorem valid_plan : Checked 1 plan := by
  refine Checked.cons (by decide) (by decide) good5 ?_
  refine Checked.cons (by decide) (by decide) good15 ?_
  refine Checked.cons (by decide) (by decide) good105 ?_
  refine Checked.cons (by decide) (by decide) good210 ?_
  refine Checked.cons (by decide) (by decide) good420 ?_
  refine Checked.cons (by decide) (by decide) good1260 ?_
  refine Checked.cons (by decide) (by decide) good2520 ?_
  refine Checked.cons (by decide) (by decide) good5040 ?_
  refine Checked.cons (by decide) (by decide) good55440 ?_
  exact Checked.nil

end A000166.Quad
