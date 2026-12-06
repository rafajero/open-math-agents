import SieveBridge
namespace A240712.Round24
open Round19 Round22 Round23

structure Form where
  slope : Nat
  plus : Nat
  minus : Nat
def Form.atN (f : Form) (k : Nat) := f.slope*k+f.plus-f.minus
def height (fs : List Form) := 2+(fs.map Form.minus).sum
private theorem below_sum (fs : List Form) (f : Form) (mem : f∈fs) :
    f.minus ≤ (fs.map Form.minus).sum := by
  induction fs with
  | nil => simp at mem
  | cons g t ih =>
    simp only [List.mem_cons] at mem
    simp only [List.map_cons,List.sum_cons]
    rcases mem with e|h
    · subst g; omega
    · have := ih h; omega
private theorem two_le {fs : List Form} {f : Form} (mem : f∈fs) (pos : 0<f.slope) :
    2≤f.atN (height fs) := by
  have h := below_sum fs f mem
  have hs := Nat.mul_le_mul_right (height fs) (show 1≤f.slope by omega)
  simp only [Nat.one_mul] at hs
  unfold Form.atN height at *
  omega
private theorem prodFacts (xs : List Nat) (h : ∀ x∈xs, 2≤x) :
    0<xs.prod ∧ ∀ x∈xs, x∣xs.prod := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hy := h y (by simp)
    obtain ⟨p,d⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨Nat.mul_pos (by omega) p, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e|k
    · subst x; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (d x k) y
/-- One progression simultaneously makes every positive-slope affine entry composite. -/
theorem catalog (fs : List Form) (pos : ∀ f∈fs, 0<f.slope) :
    ∃ h M : Nat, 0<M ∧ ∀ t : Nat, 0<t → ∀ f∈fs,
      1<f.atN h ∧ f.atN h<f.atN (h+t*M) ∧ f.atN h ∣ f.atN (h+t*M) := by
  let h := height fs
  let vs := fs.map (fun f => f.atN h)
  have hh : ∀ v∈vs, 2≤v := by
    intro v hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
    exact two_le hf (pos f hf)
  obtain ⟨p,d⟩ := prodFacts vs hh
  refine ⟨h,vs.prod,p,?_⟩
  intro t ht f hf
  have hv : f.atN h∈vs := List.mem_map.mpr ⟨f,hf,rfl⟩
  have a := hh _ hv
  have plus := Nat.mul_pos (pos _ hf) (Nat.mul_pos ht p)
  have e : f.atN (h+t*vs.prod)=f.atN h + f.slope*(t*vs.prod) := by
    unfold Form.atN at *
    rw [Nat.mul_add]
    omega
  rw [e]
  exact ⟨by omega,by omega,Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (d _ hv) t) f.slope)⟩

theorem rational_slot (D a k plus minus : Nat) (hD : 0<D) (ha : a≤D) :
    2*(D*k)+plus-((a*(D*k))/D+minus) =
    (Form.mk (2*D-a) plus minus).atN k := by
  rw [show a*(D*k)=D*(a*k) by ac_rfl, Nat.mul_div_cancel_left _ hD]
  simp only [Form.atN, Nat.sub_mul, Nat.mul_assoc]
  have hm := Nat.mul_le_mul_right k (show a≤2*D by omega)
  rw [Nat.mul_assoc] at hm
  omega

/-- An aggregate guarantee for a nonempty family. Pigeonhole using signed margins. -/
theorem aggregate {G : Prop} (ms : List Int) (ne : ms≠[]) (total : 0≤ms.sum)
    (sound : ∀ m∈ms, 0≤m → G) : G := by
  by_cases g : G
  · exact g
  · have neg : ∀ m∈ms, m<0 := by
      intro m hm
      by_cases hn : 0≤m
      · exact (g (sound _ hm hn)).elim
      · omega
    have bad (xs : List Int) (hh : ∀ m∈xs, m<0) : xs.sum≤0 := by
      induction xs with
      | nil => simp
      | cons v t ih =>
        have hv := hh v (by simp)
        have h := ih (fun x hx => hh x (by simp [hx]))
        simp; omega
    cases ms with
    | nil => contradiction
    | cons v t =>
      have hv := neg v (by simp)
      have ht := bad t (fun x hx => neg x (by simp [hx]))
      simp at total
      omega
structure Block (P : Nat → Prop) (T : Nat) where
  r : Fin 5
  s : Nat
  t : Fin 320
  L : Nat
  W : Nat
  chain : Chain P T r s t L W
  xs : List (List Nat)
  cut : Nat
  counted : good xs ≤ W
def Block.margin {P T} (b : Block P T) : Int :=
  (b.xs.length : Int) - (debit b.cut b.xs : Int) -
    (((num b.r*b.L+cap b.r)/den b.r+1 : Nat) : Int)
theorem block_goal {P T} (b : Block P T) (hm : 0≤b.margin) : Goal P T := by
  have d : 0<den b.r := by unfold den; split <;> decide
  unfold Block.margin at hm
  have h : (num b.r*b.L+cap b.r)/den b.r < b.xs.length-debit b.cut b.xs := by omega
  have hh := (Nat.div_lt_iff_lt_mul d).mp h
  rw [Nat.mul_comm (b.xs.length-debit b.cut b.xs) (den b.r)] at hh
  exact sieve_goal b.t b.chain b.xs b.cut b.counted hh
theorem aggregate_goal {P T} (bs : List (Block P T)) (ne : bs≠[])
    (h : 0≤(bs.map Block.margin).sum) : Goal P T := by
  apply aggregate (bs.map Block.margin) (by simpa using ne) h
  intro m hm hp
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
  exact block_goal b hp
#print axioms block_goal
#print axioms aggregate_goal
#print axioms catalog
#print axioms rational_slot
#print axioms aggregate
end A240712.Round24
