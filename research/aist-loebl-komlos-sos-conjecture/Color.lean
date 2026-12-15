import Third
import Lists

/-!
# Applying the two-list bound to Loebl–Komlós–Sós
LKS-16, @rafajero with Codex. Retain one color and the other nonleaves.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Color

variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Absence forces a bound on the whole degree sum over the high set. -/
theorem obstruction (ht : T.IsTree) {A C : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defc : C = Aᶜ.filter fun i => 2 ≤ T.degree i)
    (two : 2 ≤ A.card+C.card)
    (H : Finset (Fin n)) (high : ∀ i ∈ H, k ≤ G.degree i)
    (fail : ¬ Nonempty (T.Copy G)) :
    (∑ x ∈ H, G.degree x) ≤ (C.card-1)*H.card + (A.card-1)*n := by
  classical
  let D := A ∪ C
  have dis : Disjoint A C := by
    rw [defc]; exact disjoint_compl_right.mono_right (filter_subset _ _)
  have size : D.card = A.card+C.card := card_union_of_disjoint dis
  have ne : D.Nonempty := card_pos.mp (by omega)
  have leaf (i) (hi : i ∉ D) : T.degree i ≤ 1 := by
    by_contra! hi'
    have ho : i ∉ A := fun h => hi (mem_union_left _ h)
    exact hi (mem_union_right _ (show i ∈ C by rw [defc]; exact mem_filter.mpr ⟨mem_compl.mpr ho,hi'⟩))
  have tree := Core.prune ht ne leaf
  let S := (D : Set (Fin (k+1)))
  let R : Finset S := univ.filter fun i => i.val ∈ A
  have memR (i : S) : i ∈ R ↔ i.val ∈ A := by simp [R]
  have eq : R.card = A.card := by
    apply card_bij (fun i _ => i.val)
    · exact fun i h => (memR i).mp h
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro a ha
      let i : S := ⟨a,mem_union_left _ ha⟩
      exact ⟨i,(memR i).mpr ha,rfl⟩
  have cs : Fintype.card S = D.card := by simp [S]
  have co := card_add_card_compl R
  have eqc : Rᶜ.card = C.card := by omega
  have colors (x y : S) (e : (T.induce S).Adj x y) : x ∈ R ↔ y ∉ R := by
    rw [memR,memR]; exact part _ _ e
  have stop : ¬ ∃ f : (T.induce S).Copy G, (∀ i ∈ R, f i ∈ H) ∧ ∀ i ∈ Rᶜ, f i ∈ univ := by
    rintro ⟨f,ok,_⟩
    obtain ⟨r,hr⟩ := ne
    let g (x : Fin (k+1)) : Fin n := (f (if h : x ∈ D then ⟨x,h⟩ else ⟨r,hr⟩))
    have fixed (x) (hx : x ∈ D) : g x = f ⟨x,hx⟩ := by simp [g,hx]
    let e : PartEmb T G D := {
      toFun := g
      injOn := by
        intro x hx y hy eq
        rw [fixed _ hx, fixed _ hy] at eq
        exact congrArg Subtype.val (f.injective eq)
      mapAdj := by
        intro x hx y hy xy
        rw [fixed _ hx, fixed _ hy]
        exact f.toHom.map_rel (show (T.induce (D : Set (Fin (k+1)))).Adj ⟨x,hx⟩ ⟨y,hy⟩ from xy) }
    apply fail
    apply Far.restore ht ⟨r,hr⟩ e (A := D) (X := H) (fun _ _ w h _ => leaf w h) (fun _ h _ => h)
    intro x hx w hw xw low
    have xa : x ∈ A := (part _ _ xw).mpr (fun ha => hw (mem_union_left _ ha))
    have v : e.toFun x ∈ H := by
      change g x ∈ H
      rw [fixed x hx]; exact ok _ ((memR _).mpr xa)
    exact (low.not_ge (high _ v)).elim
  have top := Lists.bound (T.induce S) tree (by omega) R colors G H univ stop
  simpa only [eqc,eq,inter_univ,card_neighborFinset_eq_degree,card_univ,Fintype.card_fin] using top

theorem many_leaves (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A C : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defc : C = Aᶜ.filter fun i => 2 ≤ T.degree i)
    (leaves : A.card + C.card ≤ Aᶜ.card + 1) : Nonempty (T.Copy G) := by
  let H := univ.filter fun v => k ≤ G.degree v
  let R := A.filter fun i => 2 ≤ T.degree i
  have med' : n ≤ 2*H.card := med
  by_contra fail
  obtain ⟨_,_,rc,cc,_⟩ := Far.shape hn ht med fail part defc (R := R) rfl rfl
  have ra : R.card ≤ A.card := card_le_card (filter_subset _ _)
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  have low : k*H.card ≤ ∑ x ∈ H, G.degree x := by
    calc
      _ = ∑ _ ∈ H, k := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun _ h => (mem_filter.mp h).2
  have stop := obstruction ht part defc (by omega) H (fun _ h => (mem_filter.mp h).2) fail
  have cost : C.card-1+(A.card-1)*2 < k := by omega
  have up := Nat.mul_lt_mul_of_pos_right cost (show 0 < H.card by omega)
  rw [Nat.add_mul,Nat.mul_assoc] at up
  have smaller := Nat.mul_le_mul_left (A.card-1) med'
  omega

theorem third (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree)
    (A : Finset (Fin (k+1)))
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (shape : 3*A.card ≤ k+3) : Nonempty (T.Copy G) := by
  classical
  by_cases tiny : n ≤ k+5
  · exact Finish.up_to_five n k hn tiny G med T ht
  by_contra fail
  by_cases zero : k = 0
  · subst k
    exact fail (lks_of_min_deg hn G (fun _ => Nat.zero_le _) T ht)
  have large := (Bridge.necessary hn (by omega : 1 ≤ k) G med T ht fail).1
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  have hs' : Fintype.card (Fin n) = Fintype.card (Fin (k+1))+(n-(k+1)) := by
    simp only [Fintype.card_fin]; omega
  have md : Fintype.card (Fin n) ≤ 2*(univ.filter fun x =>
      Fintype.card (Fin (k+1)) ≤ G.degree x + 1).card := by
    simpa only [Fintype.card_fin,Nat.succ_le_succ_iff] using med
  obtain ⟨_,sum,_⟩ := Five.setup ht part (by omega) (by omega) hs' md
  let C := Aᶜ.filter fun x => 2 ≤ T.degree x
  have count : C.card ≤ ∑ x ∈ Aᶜ, (T.degree x-1) := by
    calc
      _ = ∑ _ ∈ C, 1 := by simp
      _ ≤ ∑ x ∈ C, (T.degree x-1) := by
        apply sum_le_sum
        intro x hx
        have : 2 ≤ T.degree x := (mem_filter.mp hx).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  exact fail (many_leaves hn ht med part (C := C) rfl (by omega))

end LKS.Color
