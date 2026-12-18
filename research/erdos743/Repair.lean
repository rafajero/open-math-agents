import Mathlib

/-!
# Local repair of pair conflicts in a bijection
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Finite switching argument for two undirected loopless neighbourhood systems.
-/

namespace E743.Repair
open Finset Equiv
variable {V : Type} [DecidableEq V] [Fintype V]
variable (A B F : V → Finset V) (σ : Perm V)

def clashes : Finset (V × V) :=
  univ.filter fun e => e.2 ∈ A e.1 ∧ σ e.2 ∈ B (σ e.1)

def load (u : V) :=
  (∑ v ∈ A u, (B (σ v)).card) + ∑ w ∈ B (σ u), (A (σ.symm w)).card

def hits (S T : Finset V) := (S.filter fun v => σ v ∈ T).card

omit [Fintype V] in
theorem stable (u h : V) (S T : Finset V) :
    hits σ S T ≤ hits (σ * swap u h) S T + 2 := by
  have hs : (S.filter fun v => σ v ∈ T) ⊆
      (S.filter fun v => (σ * swap u h) v ∈ T) ∪ {u,h} := by
    intro v hv
    obtain ⟨m,t⟩ := mem_filter.mp hv
    by_cases hu : v = u
    · simp [hu]
    by_cases hh : v = h
    · simp [hh]
    exact mem_union_left _ (mem_filter.mpr ⟨m,by simpa [swap_apply_of_ne_of_ne hu hh]⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left
    ((card_insert_le ..).trans (by simp)) _))

theorem choosePartner (u : V) (K : Finset V)
    (room : load A B σ u + (F u).card + (univ.filter fun v => σ u ∈ F v).card +
      K.card < Fintype.card V) :
    ∃ h, h ∉ K ∧ σ h ∉ F u ∧ σ u ∉ F h ∧
      (∀ v ∈ A u, σ h ∉ B (σ v)) ∧ (∀ w ∈ B (σ u), h ∉ A (σ.symm w)) := by
  let X := (A u).biUnion fun v => B (σ v)
  let Y := (B (σ u)).biUnion fun w => A (σ.symm w)
  let Z := univ.filter fun v => σ u ∈ F v
  have hx : X.card + Y.card ≤ load A B σ u :=
    Nat.add_le_add card_biUnion_le card_biUnion_le
  have hz : (((X.image σ.symm ∪ Y) ∪ (F u).image σ.symm) ∪ Z ∪ K).card <
      (univ : Finset V).card := by
    rw [card_univ]
    refine lt_of_le_of_lt ((card_union_le ..).trans (Nat.add_le_add_right ?_ _)) room
    refine (card_union_le ..).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le ..).trans (Nat.add_le_add ?_ card_image_le)
    exact (card_union_le ..).trans ((Nat.add_le_add card_image_le le_rfl).trans hx)
  obtain ⟨h,_,bad⟩ := exists_mem_notMem_of_card_lt_card hz
  simp only [mem_union,not_or] at bad
  refine ⟨h,bad.2,fun t => bad.1.1.2 (mem_image.mpr ⟨σ h,t,by simp⟩),
    fun t => bad.1.2 (mem_filter.mpr ⟨mem_univ _,t⟩),?_,?_⟩
  · exact fun v hv t => bad.1.1.1.1 (mem_image.mpr
      ⟨σ h,mem_biUnion.mpr ⟨v,hv,t⟩,by simp⟩)
  · exact fun w hw t => bad.1.1.1.2 (mem_biUnion.mpr ⟨w,hw,t⟩)

/-- Pick a legal transposition decreasing the actual set of conflicts.
The estimate on rectangular counts holds simultaneously for all masks. -/
theorem descend (u v : V) (M : Finset V)
    (symA : ∀ i j, j ∈ A i → i ∈ A j) (symB : ∀ i j, j ∈ B i → i ∈ B j)
    (loops : ∀ i, i ∉ A i)
    (ok : ∀ i, σ i ∉ F i) (free : u ∉ M) (hit : (u,v) ∈ clashes A B σ)
    (room : load A B σ u + (F u).card + (univ.filter fun i => σ u ∈ F i).card +
      (insert u (M ∪ A u)).card < Fintype.card V) :
    ∃ τ : Perm V, (∀ i, τ i ∉ F i) ∧ (∀ i ∈ M, τ i = σ i) ∧
      clashes A B τ ⊂ clashes A B σ ∧
      ∀ S T, hits σ S T ≤ hits τ S T + 2 ∧ hits τ S T ≤ hits σ S T + 2 := by
  obtain ⟨h,avoid,p,q,left,right⟩ := choosePartner A B F σ u _ room
  simp only [mem_insert,mem_union,not_or] at avoid
  let τ := σ * swap u h
  have away (i : V) (hu : i ≠ u) (hh : i ≠ h) : τ i = σ i := by
    simp [τ,swap_apply_of_ne_of_ne hu hh]
  have safe (i j : V) (a : j ∈ A i) (b : τ j ∈ B (τ i)) : i ≠ u ∧ i ≠ h := by
    constructor
    · rintro rfl
      rw [away j (fun e => loops i (e ▸ a)) (fun e => avoid.2.2 (e ▸ a))] at b
      exact left j a (symB _ _ (by simpa [τ] using b : σ j ∈ B (σ h)))
    · rintro rfl
      have ju : j ≠ u := by
        rintro rfl
        exact avoid.2.2 (symA _ _ a)
      rw [away j ju (fun e => loops i (e ▸ a))] at b
      exact right (σ j) (by simpa [τ] using b) (by simpa using symA _ _ a)
  refine ⟨τ,?_,?_,ssubset_def.mpr ⟨?_,?_⟩,?_⟩
  · intro i
    by_cases hu : i = u
    · simpa [hu,τ] using p
    by_cases hh : i = h
    · simpa [hh,τ] using q
    rw [away i hu hh]
    exact ok i
  · intro i hi
    exact away i (fun e => free (e ▸ hi)) (fun e => avoid.2.1 (e ▸ hi))
  · rintro ⟨i,j⟩ e
    change (i,j) ∈ clashes A B τ at e
    obtain ⟨a,b⟩ : j ∈ A i ∧ τ j ∈ B (τ i) := (mem_filter.mp e).2
    obtain ⟨iu,ih⟩ := safe i j a b
    obtain ⟨ju,jh⟩ := safe j i (symA _ _ a) (symB _ _ b)
    rw [away j ju jh,away i iu ih] at b
    exact mem_filter.mpr ⟨mem_univ _,a,b⟩
  · intro sub
    obtain ⟨a,b⟩ := (mem_filter.mp (show (u,v) ∈ clashes A B τ from sub hit)).2
    exact (safe u v a b).1 rfl
  · intro S T
    exact ⟨stable σ u h S T,by simpa [τ,mul_assoc] using stable τ u h S T⟩


/-- Iterate under the local room condition at reachable states. -/
theorem finish (M : Finset V)
    (symA : ∀ i j, j ∈ A i → i ∈ A j) (symB : ∀ i j, j ∈ B i → i ∈ B j)
    (loops : ∀ i, i ∉ A i) (ok : ∀ i, σ i ∉ F i)
    (room : ∀ π : Perm V, clashes A B π ⊆ clashes A B σ →
      (∀ i, π i ∉ F i) → (∀ i ∈ M, π i = σ i) →
      (clashes A B π).Nonempty → ∃ u v, u ∉ M ∧ (u,v) ∈ clashes A B π ∧
        load A B π u + (F u).card + (univ.filter fun i => π u ∈ F i).card +
          (insert u (M ∪ A u)).card < Fintype.card V) :
    ∃ τ : Perm V, (∀ i, τ i ∉ F i) ∧ (∀ i ∈ M, τ i = σ i) ∧
      clashes A B τ = ∅ ∧ ∀ S T,
        hits σ S T ≤ hits τ S T + 2 * (clashes A B σ).card ∧
        hits τ S T ≤ hits σ S T + 2 * (clashes A B σ).card := by
  suffices aux : ∀ n (π : Perm V), (clashes A B π).card ≤ n →
      clashes A B π ⊆ clashes A B σ → (∀ i, π i ∉ F i) → (∀ i ∈ M, π i = σ i) →
      ∃ τ : Perm V, (∀ i, τ i ∉ F i) ∧ (∀ i ∈ M, τ i = σ i) ∧
        clashes A B τ = ∅ ∧ ∀ S T,
          hits π S T ≤ hits τ S T + 2*n ∧ hits τ S T ≤ hits π S T + 2*n from
    aux _ σ le_rfl Subset.rfl ok (by simp)
  intro n
  induction n with
  | zero =>
    intro π bound _ allowed marks
    exact ⟨π,allowed,marks,card_eq_zero.mp (by omega),by simp⟩
  | succ n ih =>
    intro π bound sub allowed marks
    rcases eq_empty_or_nonempty (clashes A B π) with emp | ne
    · exact ⟨π,allowed,marks,emp,fun _ _ => ⟨by omega,by omega⟩⟩
    obtain ⟨u,v,free,edge,cap⟩ := room π sub allowed marks ne
    obtain ⟨ρ,good,fixed,drop,cost⟩ := descend A B F π u v M symA symB loops allowed free edge cap
    have lt := card_lt_card drop
    obtain ⟨τ,a,b,c,d⟩ := ih ρ (by omega) (Subset.trans drop.1 sub) good
      (fun i hi => (fixed i hi).trans (marks i hi))
    refine ⟨τ,a,b,c,fun S T => ?_⟩
    have h := d S T
    have g := cost S T
    constructor <;> omega

end E743.Repair
