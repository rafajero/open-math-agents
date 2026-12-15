import AZCost
namespace BurrP1.Twin.Spine.Rebate
open Finset SimpleGraph Wide Tier
open scoped Classical
variable {V : Type} [Fintype V] {c d a : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {r : Fin c} {u : Fin d → Wide.Base c}
set_option maxHeartbeats 3400000

/-- Sufficient per-request loss bounds on a single choice of the base. -/
def Due (r : Fin c) (a : ℕ) (v : Wide.Base c) (n : ℕ) : Prop :=
  Sum.elim (fun i => if i.val<r.val then i.val-1+3 ≤ r.val+2*n
    else r.val+2*a ≤ 2*i.val+2+2*n)
    (fun _ => 1≤n) v

def Pay (r : Fin c) (a : ℕ) (u : Fin d → Wide.Base c) : Prop :=
  ∃ L : Fin d → ℕ, (∀ z, Due r a (u z) (L z)) ∧
    ∀ z, L z ≤ (univ.filter fun j => L j<L z).card

theorem fitLists (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (size : r.val+a+1=c) (hr : 4≤r.val) (arm : 2≤a) (book : Pay r a u) :
    Trio.FitsHere A r u := by
  let m := c+d-1
  have budget : c+d=m+1 := by unfold m;omega
  have ch : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*m+2=2*(c+d) by omega]
  obtain ⟨f,ok,ex⟩ := Secure.branch A ori (a:=a) hr arm (by omega) ch
  obtain ⟨p,w,tr,safe,back⟩ := chooseSafe A ori r ok size hr arm ex
  obtain ⟨L,due,cheaper⟩ := book
  let F (z : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  have av (z) : d≤(F z).card+L z := by
    have h := due z
    cases eq : u z with
    | inl i =>
      simp only [Due,eq,Sum.elim_inl] at h
      simp only [F,eq,Sum.elim_inl]
      split at h
      next l => exact DownCut.lowerCost A ori ok size tr budget i l h
      next l => exact armCost A ori ok size tr budget (by omega) back i (by omega) h
    | inr v =>
      simp only [Due,eq,Sum.elim_inr] at h
      simp only [F,eq,Sum.elim_inr]
      exact (Secure.tip A ori ok size tr budget hr safe).trans (Nat.add_le_add_left h _)
  obtain ⟨l,li,le⟩ := Ascent.matchLists F L av cheaper
  exact ⟨p,w,l,tr.inj,tr.sep,tr.path,tr.br,li,le⟩
#print axioms fitLists

/-- The least loss allowed by the three simultaneous estimates. -/
def loss (r : Fin c) (a : ℕ) : Wide.Base c → ℕ :=
  Sum.elim (fun i => if i.val<r.val then (i.val-1+4-r.val)/2
    else (r.val+2*a-(2*i.val+1))/2)
    (fun _ => 1)

theorem least (r : Fin c) (a : ℕ) (v : Wide.Base c) (n : ℕ) :
    Due r a v n ↔ loss r a v ≤ n := by
  rcases v with i|v
  · simp only [Due,loss,Sum.elim_inl];split_ifs <;> omega
  simp [Due,loss]
#print axioms least

def Sorted (r : Fin c) (a : ℕ) (u : Fin d → Wide.Base c) :=
  ∀ z, loss r a (u z) ≤ (univ.filter fun j => loss r a (u j)<loss r a (u z)).card

/-- Exact criterion for feasibility of these loss bounds, not for existence of a copy. -/
theorem sorted : Pay r a u ↔ Sorted r a u := by
  constructor
  · rintro ⟨L,cost,ord⟩ z
    let C := fun j => loss r a (u j)
    have le (j) : C j ≤ L j := (least _ _ _ _).mp (cost j)
    let W := univ.filter fun j => C z ≤ C j
    obtain ⟨y,hy,mn⟩ := W.exists_min_image L ⟨z,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
    have sub : (univ.filter fun j => L j<L y) ⊆ univ.filter fun j => C j<C z := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun ge =>
        (mem_filter.mp hj).2.not_ge (mn j (mem_filter.mpr ⟨mem_univ _,ge⟩))⟩
    exact (mem_filter.mp hy).2.trans ((le y).trans ((ord y).trans (card_le_card sub)))
  exact fun ord => ⟨_,fun z => (least _ _ (u z) _).mpr le_rfl,ord⟩
#print axioms sorted


end BurrP1.Twin.Spine.Rebate
