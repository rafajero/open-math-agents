import Balance

/-!
# Equality in the terminal edge of a charged tree
LKS-19, @rafajero with Codex, following Root.md §4.
-/
open SimpleGraph Erdos548 Finset LKS_H2 LKS.Moving
namespace LKS.Boundary
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {U : Type} [Fintype U] [DecidableEq U] {n : ℕ}

/-- The part left after peeling a second-color tip gains both the
ordinary gluing term and the entire allowance of that tip. -/
theorem peel (F : SimpleGraph U) (tree : F.IsTree) (R : Finset U)
    (part : ∀ x y, F.Adj x y → (x ∈ R ↔ y ∉ R)) (two : 3 ≤ Fintype.card U)
    (hC : 2 ≤ Rᶜ.card) (r s : U) (hr : r ∈ R) (adj : F.Adj r s)
    (tip : ∀ z, F.Adj s z → z=r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (t : U → ℕ)
    (zero : ∀ i ∈ R, t i = 0)
    (eq : (∑ x ∈ H, G.degree x) =
      (Rᶜ.card-1)*H.card + (R.card-1)*n + (∑ i,t i)*Hᶜ.card)
    (l : List (Fin n)) (hl : l.Nodup) (hall : ∀ b, b ∈ l) :
    let A : Set U := {s}ᶜ
    H.card * (l.length-1).factorial + t s * (Hᶜ.card * (l.length-1).factorial) ≤
      Charged.count (F.induce A) ⟨r,adj.ne⟩ (fun i => decide (i.val ∈ R)) G
        (fun b => if b then H else univ) Hᶜ (fun i => t i.val) l := by
  classical
  let A : Set U := {s}ᶜ
  let a : A := ⟨r,adj.ne⟩
  let B : Finset A := univ.filter fun i => i.val ∈ R
  let d : A → ℕ := fun i => t i.val
  have memB (i : A) : i ∈ B ↔ i.val ∈ R := by simp [B]
  have ns : s ∉ R := (part r s adj).mp hr
  have deg : F.degree s = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨r,adj.symm,tip⟩
  have treeA : (F.induce A).IsTree :=
    ⟨tree.connected.induce_compl_singleton_of_degree_eq_one deg,tree.isAcyclic.induce A⟩
  have cardA : Fintype.card A = Fintype.card U - 1 := by
    simp only [A,Fintype.card_compl_set,Fintype.card_unique]
  have cardB : B.card = R.card := by
    apply card_bij (fun i _ => i.val)
    · exact fun i h => (memB _).mp h
    · exact fun _ _ _ _ h => Subtype.ext h
    intro i hi
    have ne : i ≠ s := by rintro rfl; exact ns hi
    exact ⟨⟨i,ne⟩,(memB _).mpr hi,rfl⟩
  have cardC : Rᶜ.card-1 = (Bᶜ.card-1)+1 := by
    have := card_add_card_compl B
    have := card_add_card_compl R
    omega
  have den : (∑ i,d i) + t s = ∑ i,t i := Lists.dropWeight t s
  have color (i j : A) (e : (F.induce A).Adj i j) : i ∈ B ↔ j ∉ B := by
    rw [memB,memB]
    exact part _ _ e
  have zeroA (i) (hi : i ∈ B) : d i = 0 := zero _ ((memB _).mp hi)
  have bound := Charged.rooted (F.induce A) treeA (by omega) a B color G H univ Hᶜ d zeroA l hl hall
  have co : (fun i : A => decide (i ∈ B)) = fun i => decide (i.val ∈ R) := by
    funext i
    simp [memB]
  simp only [co,Finset.inter_univ,Finset.univ_inter,card_neighborFinset_eq_degree,
    cardB,card_univ,Fintype.card_fin] at bound
  rw [eq,cardC,← den,Nat.add_mul _ 1,one_mul,Nat.add_mul _ (t s)] at bound
  simp only [Nat.add_mul,Nat.mul_assoc] at bound
  change H.card * (l.length-1).factorial + t s * (Hᶜ.card * (l.length-1).factorial) ≤
    Charged.count (F.induce A) a (fun i => decide (i.val ∈ R)) G
      (fun b => if b then H else univ) Hᶜ d l
  omega


/-- In a tight obstruction the deleted edge must itself be tight.
This is the direction of the inequality complementary to Charged.edge. -/
theorem forced (F : SimpleGraph U) (tree : F.IsTree) (R : Finset U)
    (part : ∀ x y, F.Adj x y → (x ∈ R ↔ y ∉ R)) (two : 3 ≤ Fintype.card U)
    (hC : 2 ≤ Rᶜ.card) (r s : U) (hr : r ∈ R) (adj : F.Adj r s)
    (tip : ∀ z, F.Adj s z → z=r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (t : U → ℕ)
    (zero : ∀ i ∈ R, t i = 0)
    (eq : (∑ x ∈ H, G.degree x) =
      (Rᶜ.card-1)*H.card + (R.card-1)*n + (∑ i,t i)*Hᶜ.card)
    (fail : ¬ Charged.valid F R G H univ Hᶜ t)
    (l : List (Fin n)) (hl : l.Nodup) (hall : ∀ b, b ∈ l) :
    let A : Set U := {s}ᶜ
    let B : Set U := Aᶜ ∪ {r}
    let L : Bool → Finset (Fin n) := fun b => if b then H else univ
    Charged.count (F.induce B) ⟨r,Or.inr rfl⟩ (fun i => decide (i.val ∈ R)) G L Hᶜ
        (fun i => t i.val) l + t s * (Hᶜ.card * (l.length-1).factorial) ≤
      fullWordCount l (Lists.mark G L true) (fun _ _ => True) := by
  classical
  let A : Set U := {s}ᶜ
  let B : Set U := Aᶜ ∪ {r}
  let a : A := ⟨r,adj.ne⟩
  let b : B := ⟨r,Or.inr rfl⟩
  let L : Bool → Finset (Fin n) := fun z => if z then H else univ
  let c : U → Bool := fun i => decide (i ∈ R)
  have cr : c r = true := by simp [c,hr]
  have sep (x) (_hx : x ∈ A) (y) (hy : y ∉ A) (e : F.Adj x y) : x = r := by
    have ey : y = s := by simpa [A] using hy
    subst y
    exact tip x e.symm
  have glue := Charged.glueStep c L F G A r adj.ne sep Hᶜ t l hl
  have no : Charged.count F r c G L Hᶜ t l = 0 := by
    unfold Charged.count fullWordCount
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨q,k⟩ hp
    obtain ⟨_,_,x,z,_,_,ok⟩ := (mem_fullGoodWordCuts _ _ _ _ _).mp hp
    exact fail (Saturate.whole F R r G H t _ _ ok)
  rw [no,Nat.add_zero,cr] at glue
  let p := Charged.count (F.induce A) a (fun i => c i.val) G L Hᶜ (fun i => t i.val) l
  let q := Charged.count (F.induce B) b (fun i => c i.val) G L Hᶜ (fun i => t i.val) l
  let m := fullWordCount l (Lists.mark G L true) (fun _ _ => True)
  let N := (l.length-1).factorial
  have gain : H.card*N + t s * (Hᶜ.card * N) ≤ p :=
    peel F tree R part two hC r s hr adj tip G H t zero eq l hl hall
  change p+q ≤ m + H.card*N at glue
  change q + t s * (Hᶜ.card * N) ≤ m
  omega

end LKS.Boundary
