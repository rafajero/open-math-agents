import PairMirror

namespace A240712.Round70
open Round29 Round38

/-- All prime divisors of x are at least k. -/
def Guard (k x : Nat) := ∀ r, PrimeD r → r∣x → k≤r

private theorem prime_factor (m : Nat) (lo : 2≤m) : ∃ r, PrimeD r ∧ r∣m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases p : PrimeD m
    · exact ⟨m,p,Nat.dvd_refl _⟩
    · have e : ∃ d, 1<d ∧ d<m ∧ d∣m := by
        apply Classical.byContradiction
        intro no
        exact p ⟨lo,fun d h1 h2 h3 => no ⟨d,h1,h2,h3⟩⟩
      obtain ⟨d,h1,h2,h3⟩ := e
      obtain ⟨r,pr,dv⟩ := ih d h2 (by omega)
      exact ⟨r,pr,Nat.dvd_trans dv h3⟩

private theorem proper_factor {u : Nat} (lo : 2≤u) (bad : ¬PrimeD u) :
    ∃ r s, PrimeD r ∧ 2≤s ∧ u=r*s := by
  have t : ∃ d, Trial u d := Classical.byContradiction (fun h => bad ((trial_prime lo).mpr h))
  obtain ⟨d,hd,sq,dv⟩ := t
  obtain ⟨r,pr,rd⟩ := prime_factor d (by omega)
  have small := Nat.le_of_dvd (by omega : 0<d) rd
  have du : d<u := by
    have b := Nat.mul_lt_mul_of_pos_left hd (by omega : 0<d)
    omega
  obtain ⟨s,eq⟩ := Nat.dvd_trans rd dv
  refine ⟨r,s,pr,?_,eq⟩
  by_cases zero : s=0
  · simp [zero] at eq;omega
  by_cases one : s=1
  · simp [one] at eq;omega
  omega

theorem cube_factor {x k : Nat} (lo : 2≤x) (g : Guard k x) (cut : x<k*k*k) :
    ¬PrimeD x ↔ ∃ r s, PrimeD r ∧ PrimeD s ∧ k≤r ∧ k≤s ∧ x=r*s := by
  constructor
  · intro bad
    obtain ⟨r,s,pr,ls,eq⟩ := proper_factor lo bad
    have rd : r∣x := ⟨s,eq⟩
    have sd : s∣x := ⟨r,by simpa [Nat.mul_comm] using eq⟩
    have kr := g _ pr rd
    have ps : PrimeD s := by
      apply Classical.byContradiction
      intro bs
      obtain ⟨a,b,pa,lb,se⟩ := proper_factor ls bs
      have ad : a∣s := ⟨b,se⟩
      have bd : b∣s := ⟨a,by simpa [Nat.mul_comm] using se⟩
      obtain ⟨v,pv,vb⟩ := prime_factor b lb
      have ka := g _ pa (Nat.dvd_trans ad sd)
      have kb := Nat.le_trans (g _ pv (Nat.dvd_trans vb (Nat.dvd_trans bd sd))) (Nat.le_of_dvd (by omega) vb)
      have big := Nat.mul_le_mul kr (Nat.mul_le_mul ka kb)
      rw [←se,←eq,←Nat.mul_assoc] at big
      omega
    exact ⟨r,s,pr,ps,kr,g _ ps sd,eq⟩
  · rintro ⟨r,s,pr,ps,_,_,eq⟩ px
    have a:=pr.1
    have b:=ps.1
    have lt := Nat.mul_lt_mul_of_pos_left (show 1<s by omega) (by omega : 0<r)
    exact px.2 r (by omega) (by simpa [eq] using lt) ⟨s,eq⟩

theorem one_square {x k l : Nat} (lo : 2≤x) (g : Guard k x) (cut : x<k*k*k)
    (short : x<k*l) (next : ∀ r, PrimeD r → k≤r → r=k ∨ l≤r)
    (skip : x≠k*k) : PrimeD x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,s,pr,ps,kr,ks,e⟩ := (cube_factor lo g cut).mp bad
  rcases next _ pr kr with eq|lr
  · rcases next _ ps ks with eq'|ls
    · exact skip (by simpa [eq,eq'] using e)
    · have := Nat.mul_le_mul kr ls; omega
  · have h := Nat.mul_le_mul ks lr
    rw [Nat.mul_comm s r] at h; omega

/-- Each trial prime below k is paid for directly or divides one of two sums. -/
theorem two_sum_guard {x u v k : Nat} (pu : PrimeD u) (pv : PrimeD v)
    (lu : k≤u) (lv : k≤v)
    (screen : ∀ r, PrimeD r → r<k → ¬r∣x ∨ r∣x+u ∨ r∣x+v) : Guard k x := by
  intro r pr dv
  apply Classical.byContradiction
  intro h
  have lt : r<k := by omega
  have two := pr.1
  rcases screen r pr lt with no|du|dv'
  · exact no dv
  · exact pu.2 r (by omega) (by omega) ((Nat.dvd_add_iff_right dv).mpr du)
  · exact pv.2 r (by omega) (by omega) ((Nat.dvd_add_iff_right dv).mpr dv')

/-- A right anchor is among the first K at or above n if it has fewer than K predecessors there. -/
def AtRank (C : List Nat) (K n q : Nat) :=
  q∈C ∧ n≤q ∧ (C.filter fun b => decide (n≤b ∧ b<q)).length<K

private theorem mono_count (C : List Nat) {n m q : Nat} (nm : n≤m) :
    (C.filter fun b => decide (m≤b ∧ b<q)).length ≤
    (C.filter fun b => decide (n≤b ∧ b<q)).length := by
  induction C with
  | nil => simp
  | cons a C ih =>
    by_cases h : m≤a ∧ a<q
    · have h' : n≤a ∧ a<q := by omega
      simpa [List.filter,h,h'] using ih
    · by_cases h' : n≤a ∧ a<q
      · simp only [List.filter_cons,decide_eq_false h,decide_eq_true h',Bool.false_eq_true,if_false,if_true,List.length_cons]
        omega
      · simpa only [List.filter_cons,decide_eq_false h,decide_eq_false h',Bool.false_eq_true,if_false] using ih

theorem rank_interval {C : List Nat} {K l n h q : Nat}
    (left : AtRank C K l q) (right : AtRank C K h q) (lo : l≤n) (hi : n≤h) :
    AtRank C K n q := ⟨left.1,Nat.le_trans hi right.2.1,
      Nat.lt_of_le_of_lt (mono_count C lo) left.2.2⟩

private theorem sum_take (rows : List (List Nat)) (K : Nat) :
    ((rows.map fun a => (a.take K).length).sum) ≤ rows.length*K := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have h : (a.take K).length≤K := by rw [List.length_take]; exact Nat.min_le_left _ _
    omega

theorem rank_budget (targets C : List Nat) (K : Nat) :
    (targets.map fun n => ((C.filter fun q => decide (n≤q)).take K).length).sum ≤
      targets.length*K := by
  simpa [List.map_map,Function.comp_def] using
    sum_take (targets.map fun n => C.filter fun q => decide (n≤q)) K

/-- Sum of local Brun–Titchmarsh budgets, with entirely natural-number inputs. -/
theorem interval_budget (lengths hits : List Nat) (H D : Nat)
    (equal : lengths.length=hits.length)
    (localBound : ∀ i, i<hits.length →
      D*hits[i]! ≤ D*H+lengths[i]!) :
    D*hits.sum ≤ hits.length*(D*H)+lengths.sum := by
  induction hits generalizing lengths with
  | nil => simp
  | cons a tail ih =>
    cases lengths with
    | nil => simp at equal
    | cons b rest =>
      have head := localBound 0 (by simp)
      have tailBound := ih rest (by simpa using equal) (by
        intro i hi
        simpa using localBound (i+1) (by simpa using hi))
      simp only [List.getElem!_cons_zero] at head
      simp only [List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul]
      omega

private theorem sorted_take {C : List Nat} (sorted : C.Pairwise (·<·)) (K q : Nat) :
    q∈C.take K ↔ q∈C ∧ (C.filter fun b => decide (b<q)).length<K := by
  induction C generalizing K with
  | nil => simp
  | cons a C ih =>
    obtain ⟨ord,sc⟩ := List.pairwise_cons.mp sorted
    cases K with
    | zero => simp
    | succ K =>
      by_cases eq : a=q
      · subst a
        have none : (C.filter fun b => decide (b<q))=[] :=
          List.filter_eq_nil_iff.mpr (by intro b hb; have := ord b hb; simp; omega)
        simp [none]
      · by_cases lt : a<q
        · have ne : q≠a := Ne.symm eq
          simpa [List.take_succ_cons,List.filter_cons,lt,ne] using ih sc K
        · have absent : q∉C := fun h => lt (ord q h)
          have no : q∉C.take K := fun h => absent (List.mem_of_mem_take h)
          simp [Ne.symm eq,absent,no]

theorem rank_take {C : List Nat} (sorted : C.Pairwise (·<·)) (K n q : Nat) :
    AtRank C K n q ↔ q∈(C.filter fun b => decide (n≤b)).take K := by
  rw [sorted_take (List.Pairwise.filter _ sorted)]
  simp only [AtRank,List.mem_filter,decide_eq_true_eq,List.filter_filter]
  simp [Bool.and_comm,and_assoc]

def Sparse (f : Nat → Nat) := ∀ m, ∃ B, ∀ N, B≤N → m*f N≤N

/-- Any tight local profile and a sparse pool of large summands give zero density. -/
theorem sparse_profile {f primes : Nat → Nat} (sp : Sparse primes) (C : Nat)
    (split : ∀ R, 0<R → ∃ L, ∀ N, f N ≤ L*primes N + C*(N/R+1)) : Sparse f := by
  intro m
  let D := m*C
  let R := 4*D+1
  obtain ⟨L,hL⟩ := split R (by omega)
  obtain ⟨B,hB⟩ := sp (2*(m*L))
  refine ⟨max B R,?_⟩
  intro N big
  have nb : B≤N := Nat.le_trans (Nat.le_max_left _ _) big
  have nr : R≤N := Nat.le_trans (Nat.le_max_right _ _) big
  have h := Nat.mul_le_mul_right (N/R) (show 4*D≤R by omega)
  have div := Nat.mul_div_le N R
  have mul : 4*(D*(N/R))≤N := by simpa [Nat.mul_assoc] using Nat.le_trans h div
  have main := hB N nb
  have bound := Nat.mul_le_mul_left m (hL N)
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc] at bound
  change m*f N ≤ m*L*primes N + D*(N/R+1) at bound
  rw [Nat.mul_add,Nat.mul_one] at bound
  rw [Nat.mul_assoc] at main
  omega

#print axioms rank_take
#print axioms sparse_profile
private theorem sum_add (xs : List Nat) (a b : Nat → Nat) :
    (xs.map (fun x => a x + b x)).sum = (xs.map a).sum+(xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem incidence_transpose (rows cols : List Nat) (mark : Nat → Nat → Nat) :
    (rows.map (fun n => (cols.map (mark n)).sum)).sum =
    (cols.map (fun q => (rows.map (fun n => mark n q)).sum)).sum := by
  induction rows with
  | nil =>
    change 0 = (cols.map (fun _ => (0 : Nat))).sum
    induction cols with
    | nil => rfl
    | cons a l h => simpa only [List.map_cons,List.sum_cons,Nat.zero_add] using h
  | cons n ns ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (sum_add cols (mark n) (fun q => (ns.map (fun s => mark s q)).sum)).symm

/-- If the right pool is sparse and the uniform interval bound holds,
every fixed rank has zero density. The analytic hypotheses are explicit. -/
theorem sparse_rank {f pool : Nat → Nat} (K : Nat) (sp : Sparse pool)
    (budget : ∀ D, 0<D → ∃ H, ∀ X, D*f X ≤ (D*H)*pool X + K*X) : Sparse f := by
  intro m
  by_cases zero : m=0
  · subst m; exact ⟨0,by simp⟩
  let D := (K+1)*(2*m)
  have pos : 0<D := Nat.mul_pos (by omega) (by omega)
  obtain ⟨H,h⟩ := budget D pos
  obtain ⟨B,s⟩ := sp (2*m*H)
  refine ⟨B,?_⟩
  intro X large
  have a := Nat.mul_le_mul_left (K+1) (s X large)
  have b := h X
  have c : (2*(K+1))*(m*f X) ≤ (2*(K+1))*X := by
    calc
      (2*(K+1))*(m*f X) = D*f X := by simp [D,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ ≤ (D*H)*pool X+K*X := b
      _ ≤ (K+1)*X+K*X := by
        apply Nat.add_le_add_right
        simpa [D,Nat.mul_assoc] using a
      _ ≤ (2*(K+1))*X := by rw [Nat.mul_assoc, Nat.succ_mul]; omega
  exact Nat.le_of_mul_le_mul_left c (by omega)

#print axioms incidence_transpose
#print axioms sparse_rank
/-- Includes a directly screened endpoint that is itself the trial prime. -/
theorem cubic_endpoint {x u v k : Nat} (pu : PrimeD u) (pv : PrimeD v)
    (lu : k≤u) (lv : k≤v) (lo : 2≤x) (cut : x<k*k*k)
    (test : ∀ r, PrimeD r → r<k → r=x ∨ ¬r∣x ∨ r∣x+u ∨ r∣x+v)
    (exclude : ¬∃ a b, PrimeD a ∧ PrimeD b ∧ k≤a ∧ k≤b ∧ x=a*b) : PrimeD x := by
  apply Classical.byContradiction
  intro bad
  have guard := two_sum_guard (x:=x) pu pv lu lv (by
    intro r pr lt
    exact (test r pr lt).resolve_left (fun e => bad (e ▸ pr)))
  exact exclude ((cube_factor lo guard cut).mp bad)

#print axioms cubic_endpoint
/-- The semiprime exclusion produces a genuine mixed partition at the original sum. -/
theorem mixed_from_reflection {x u q v k l T : Nat}
    (pq : Endpoint PrimeD 12 q) (tot : x+q=T) (neighbour : u=x+6 ∨ x=u+6)
    (pv : PrimeD v) (bounds : k≤q ∧ k≤v ∧ l≤q ∧ l≤v)
    (sx : ∀ r, PrimeD r → r<k → r=x ∨ ¬r∣x ∨ r∣x+q ∨ r∣x+v)
    (su : ∀ r, PrimeD r → r<l → r=u ∨ ¬r∣u ∨ r∣u+q ∨ r∣u+v)
    (cx : 2≤x ∧ x<k*k*k) (cu : 2≤u ∧ u<l*l*l)
    (nx : ¬∃ a b, PrimeD a ∧ PrimeD b ∧ k≤a ∧ k≤b ∧ x=a*b)
    (nu : ¬∃ a b, PrimeD a ∧ PrimeD b ∧ l≤a ∧ l≤b ∧ u=a*b) :
    Round31.QualifiedSum PrimeD T := by
  have px := cubic_endpoint pq.1 pv bounds.1 bounds.2.1 cx.1 cx.2 sx nx
  have pu := cubic_endpoint pq.1 pv bounds.2.2.1 bounds.2.2.2 cu.1 cu.2 su nu
  have ep : Endpoint PrimeD 6 x := by
    refine ⟨px,?_⟩
    rcases neighbour with h|h
    · exact .inl (h ▸ pu)
    · exact .inr ((show u=x-6 by omega) ▸ pu)
  exact ⟨x,q,.inl ep,.inr pq,tot⟩

#print axioms mixed_from_reflection
#print axioms cube_factor
#print axioms one_square
#print axioms two_sum_guard
#print axioms rank_interval
#print axioms rank_budget
#print axioms interval_budget
end A240712.Round70
