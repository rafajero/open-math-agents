/-!
Erdos 743, RM08. Rafael Jeronimo de Lima e Silva and OpenAI Codex.
Two successive samples of destinations and three simultaneous reserves.
The counts, incidence identities and local structure come from a prefix
packing. The graph interpretation is given separately. The elementary
bounds ceiling, pressure and losses are reused from RM07, OrderPressure.
-/
namespace ThreeParents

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


theorem high {V : Type} (d : V → Nat) (xs : List V) (b : Nat)
    (h : xs.length * b < mass d xs) : ∃ v ∈ xs, b < d v := by
  apply Classical.byContradiction
  intro bad
  exact Nat.not_le_of_lt h (ceiling d xs b (fun v hv =>
    Nat.le_of_not_gt (fun g => bad ⟨v,hv,g⟩)))

def Sample (n : Nat) (d : Nat → Nat) (counts vs : List Nat) :=
  ∃ rows : List (Nat × Nat), rows.map Prod.fst = counts ∧
    (∀ z ∈ rows, z.1 + vs.length ≤ n + z.2) ∧
    (rows.map Prod.snd).sum = mass d vs

theorem nextSite (n b : Nat) (d : Nat → Nat) (counts vs : List Nat)
    (h : Sample n d counts vs)
    (bound : vs.length*b < (counts.map (fun l => l+vs.length-n)).sum) :
    ∃ v ∈ vs, b < d v := by
  obtain ⟨rows,r,v,m⟩ := h
  apply high
  rw [← r, List.map_map] at bound
  rw [← m]
  exact Nat.lt_of_lt_of_le bound (pressure n vs.length rows v)

/-- A and B enumerate heads, with row 2 removed only in B.
The local condition states exactly why that deletion suffices. -/
theorem chain (sites counts : List Nat) (A B : Nat → List Nat)
    (row : Nat → Nat → Nat) (s t r : Nat)
    (total : sites.length*(s-1) < counts.sum)
    (first : s*(t-1) < (counts.map (fun l => l+s-sites.length)).sum)
    (second : (t-1)*(r+1) < (counts.map (fun l => l+(t-1)-sites.length)).sum)
    (identity : counts.sum = mass (fun v => (A v).length) sites)
    (sample₁ : ∀ x ∈ sites, s ≤ (A x).length →
      Sample sites.length (fun v => (A v).length) counts ((A x).take s))
    (sample₂ : ∀ y, t ≤ (A y).length →
      Sample sites.length (fun v => (A v).length) counts ((B y).take (t-1)))
    (size : ∀ y, (A y).length ≤ (B y).length + 1)
    (localRule : ∀ x y z, y ∈ A x → z ∈ B y →
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ row x y ≠ row y z ∧ row y z ≠ 2) :
    ∃ x y z, y ∈ A x ∧ z ∈ B y ∧
      (x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ row x y ≠ row y z ∧ row y z ≠ 2) ∧
      s ≤ (A x).length ∧ t ≤ (A y).length ∧ r+2 ≤ (A z).length := by
  rw [identity] at total
  obtain ⟨x,hx,bx⟩ := high _ sites (s-1) total
  have dx : s ≤ (A x).length := by omega
  obtain ⟨y,hy,by'⟩ := nextSite _ (t-1) _ _ _ (sample₁ x hx dx)
    (by rw [List.length_take, Nat.min_eq_left dx]; exact first)
  have dy : t ≤ (A y).length := by omega
  have dy' : t-1 ≤ (B y).length := by have := size y; omega
  obtain ⟨z,hz,bz⟩ := nextSite _ (r+1) _ _ _ (sample₂ y dy)
    (by rw [List.length_take, Nat.min_eq_left dy']; exact second)
  have a := List.mem_of_mem_take hy
  have b := List.mem_of_mem_take hz
  exact ⟨x,y,z,a,b,localRule x y z a b,dx,dy,bz⟩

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


abbrev Offers := List (Nat × Nat)
def Clean (xs : Offers) := (xs.map Prod.fst).Nodup ∧ (xs.map Prod.snd).Nodup

theorem splitSize (xs : Offers) (f : Nat × Nat → Bool) :
    (xs.filter f).length + (xs.filter (fun a => !(f a))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a l ih => cases e : f a <;> simp [e] <;> omega

theorem extend (xs prev : Offers) (k : Nat)
    (a : Clean xs) (b : Clean prev) (room : k + 2*prev.length ≤ xs.length) :
    ∃ ys : Offers, ys.Sublist xs ∧ ys.length = k ∧ Clean (ys ++ prev) := by
  let f := fun z : Nat × Nat =>
    decide (z.1 ∉ prev.map Prod.fst ∧ z.2 ∉ prev.map Prod.snd)
  let bad := xs.filter (fun z => !(f z))
  have sub : bad.Sublist xs := List.filter_sublist
  have cost := losses bad (prev.map Prod.fst) (prev.map Prod.snd)
    (a.1.sublist (sub.map _)) (a.2.sublist (sub.map _)) (by
      intro z hz
      have h := (List.mem_filter.mp hz).2
      by_cases e : z.1 ∈ prev.map Prod.fst
      · exact Or.inl e
      · right
        apply Classical.byContradiction
        intro ne
        have g : f z = true := decide_eq_true ⟨e,ne⟩
        simp [g] at h)
  simp only [List.length_map] at cost
  have sz := splitSize xs f
  have lower : k ≤ (xs.filter f).length := by unfold bad at cost; omega
  let ys := (xs.filter f).take k
  have sy : ys.Sublist xs := (List.take_sublist k _).trans List.filter_sublist
  have ok : ∀ z ∈ ys, z.1 ∉ prev.map Prod.fst ∧ z.2 ∉ prev.map Prod.snd :=
    fun _ hz => of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hz)).2
  refine ⟨ys,sy,by unfold ys; rw [List.length_take,Nat.min_eq_left lower],?_⟩
  unfold Clean
  rw [List.map_append,List.map_append,List.nodup_append,List.nodup_append]
  refine ⟨⟨a.1.sublist (sy.map _),b.1,?_⟩,⟨a.2.sublist (sy.map _),b.2,?_⟩⟩
  · intro i hi j hj eq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact (ok z hz).1 (eq.symm ▸ hj)
  · intro i hi j hj eq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact (ok z hz).2 (eq.symm ▸ hj)

/-- X,Y,Z are the lists after deletion of internal rows and parents.
The witness certifies row and head uniqueness across all three groups. -/
theorem reserve (X Y Z : Offers) (p q r dx dy dz : Nat)
    (cx : Clean X) (cy : Clean Y) (cz : Clean Z)
    (lx : dx ≤ X.length+3) (ly : dy ≤ Y.length+2) (lz : dz ≤ Z.length+2)
    (hx : p+2*q+2*r+3 ≤ dx) (hy : q+2*r+2 ≤ dy) (hz : r+2 ≤ dz) :
    ∃ U V W : Offers, U.Sublist X ∧ V.Sublist Y ∧ W.Sublist Z ∧
      U.length = p ∧ V.length = q ∧ W.length = r ∧ Clean (U ++ (V ++ W)) := by
  obtain ⟨W,sw,lw,cw⟩ := extend Z [] r cz (by simp [Clean]) (by simp; omega)
  rw [List.append_nil] at cw
  obtain ⟨V,sv,lv,cv⟩ := extend Y W q cy cw (by omega)
  obtain ⟨U,su,lu,cu⟩ := extend X (V ++ W) p cx cv (by rw [List.length_append]; omega)
  exact ⟨U,V,W,su,sv,sw,lu,lv,lw,cu⟩

theorem family (u : Nat) :
    let m := u+3
    let n := 80*m+1
    let L := 1152*m*m+112*m
    n*(14*m+2) < L ∧ 4*L < n*n ∧
    (14*m+3)*(5*m) < 14*m*(7*m+1) ∧
    2*(5*m)*(m+1) + 25*m < 25*m*m+6 ∧
    4*m+2 ≤ 5*m+1 ∧ 16*m+4 < 22*m+3 ∧ n < 2*(11*m+2)+1+(80*m-3) := by
  dsimp
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
    Nat.mul_left_comm u 14,Nat.mul_left_comm u 80,Nat.mul_left_comm u 5,
    Nat.mul_left_comm u 7]
  omega

end ThreeParents
