/-!
Erdos 743. Rafael Jeronimo de Lima e Silva and OpenAI Codex.
A criterion on the distribution of leaf counts in a given prefix packing.
The neighbours at each tail must be distinct. The two double counts below
are supplied by the packing, not properties of arbitrary lists of offers.
-/
namespace OrderPressure

def mass {V : Type} (d : V → Nat) (xs : List V) := (xs.map d).sum

theorem ceiling {V : Type} (d : V → Nat) (xs : List V) (b : Nat)
    (h : ∀ x ∈ xs, d x ≤ b) : mass d xs ≤ xs.length * b := by
  unfold mass
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- At most n minus the size of the sample can lie outside the sample.
Here the numbers of leaves and sampled leaves are counted per row. -/
theorem pressure (n s : Nat) (rows : List (Nat × Nat))
    (valid : ∀ z ∈ rows, z.1 + s ≤ n + z.2) :
    (rows.map (fun z => z.1 + s - n)).sum ≤ (rows.map Prod.snd).sum := by
  induction rows with
  | nil => simp
  | cons z zs ih =>
    have h₁ := valid z (by simp)
    have h₂ := ih (fun v hv => valid v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- An arc with enough offers at both ends, without assuming its existence.
The sample is the first s heads at a tail in any fixed enumeration. -/
theorem seed {V : Type} (sites : List V) (heads : V → List V)
    (counts : List Nat) (p q s : Nat)
    (room : p + 2*q < s)
    (total : sites.length * (s-1) < counts.sum)
    (force : s*q < (counts.map (fun l => l+s-sites.length)).sum)
    (doubleCount : counts.sum = mass (fun v => (heads v).length) sites)
    (sample : ∀ x ∈ sites, s ≤ (heads x).length →
      ∃ rows : List (Nat × Nat), rows.map Prod.fst = counts ∧
        (∀ z ∈ rows, z.1 + s ≤ sites.length + z.2) ∧
        (rows.map Prod.snd).sum =
          mass (fun v => (heads v).length) ((heads x).take s)) :
    ∃ x ∈ sites, ∃ y ∈ heads x,
      p + 2*q < (heads x).length ∧ q < (heads y).length := by
  have start : ∃ x ∈ sites, s ≤ (heads x).length := by
    apply Classical.byContradiction
    intro h
    have lo := ceiling (fun v => (heads v).length) sites (s-1) (by
      intro x hx
      have : ¬ s ≤ (heads x).length := fun u => h ⟨x,hx,u⟩
      omega)
    omega
  obtain ⟨x,hx,big⟩ := start
  obtain ⟨rows,hr,hv,hm⟩ := sample x hx big
  have lower := pressure sites.length s rows hv
  rw [← hr, List.map_map] at force
  change s*q < (rows.map (fun z => z.1+s-sites.length)).sum at force
  apply Classical.byContradiction
  intro h
  have up := ceiling (fun v => (heads v).length) ((heads x).take s) q (by
    intro y hy
    have hy' := List.mem_of_mem_take hy
    have : ¬ q < (heads y).length :=
      fun u => h ⟨x,hx,y,hy',Nat.lt_of_lt_of_le room big,u⟩
    omega)
  rw [List.length_take, Nat.min_eq_left big] at up
  omega

/-- Charge every rejected pair to its blocking row or its blocking head. -/
theorem losses {R V : Type} [DecidableEq R] [DecidableEq V]
    (red : List (R × V)) (rows : List R) (heads : List V)
    (hr : (red.map Prod.fst).Nodup) (hv : (red.map Prod.snd).Nodup)
    (blocked : ∀ z ∈ red, z.1 ∈ rows ∨ z.2 ∈ heads) :
    red.length ≤ rows.length + heads.length := by
  induction red generalizing rows heads with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at hr hv
    simp only [List.length_cons]
    rcases blocked a (by simp) with r | v
    · have pos := List.length_pos_of_mem r
      have len := List.length_erase_of_mem r
      have h := ih (rows.erase a.1) heads hr.2 hv.2 (by
        intro z hz
        have ne : z.1 ≠ a.1 := fun e => hr.1 (List.mem_map.mpr ⟨z,hz,e⟩)
        rw [List.mem_erase_of_ne ne]
        exact blocked z (List.mem_cons_of_mem _ hz))
      omega
    · have pos := List.length_pos_of_mem v
      have len := List.length_erase_of_mem v
      have h := ih rows (heads.erase a.2) hr.2 hv.2 (by
        intro z hz
        have ne : z.2 ≠ a.2 := fun e => hv.1 (List.mem_map.mpr ⟨z,hz,e⟩)
        rw [List.mem_erase_of_ne ne]
        exact blocked z (List.mem_cons_of_mem _ hz))
      omega

theorem reserve (p q kept lost : Nat)
    (supply : p + 2*q ≤ kept + lost) (cost : lost ≤ q+q) : p ≤ kept := by
  omega

/-- Closed arithmetic margins in the paired family, t = u+2. -/
theorem family (u : Nat) :
    let t := u+2
    let n := 40*t+1
    let leaves := 288*t*t+56*t
    n*(4*t) < leaves ∧ 4*leaves < n*n ∧
    (4*t+1)*t + 4*t < 8*t*t ∧ n < 2*(3*t+1)+1+(40*t-3) := by
  dsimp
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm u 4, Nat.mul_left_comm u 40]
  omega

end OrderPressure
