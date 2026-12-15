import Exchange

/-!
# LKS-16. Excess degree in graphs missing a tree

@rafajero with Codex. Section 6 of Far.md, by deletion of vertices alone.
An exact identity lets us count only neighbors of degree strictly above k.
The embedding step uses Exchange.embed. The reindexing adapts Minimal
(LKS-12), and the degree sums use R1.H2 by @PhantasticUniverse.
-/

open SimpleGraph Finset LKS_H2
namespace LKS.Excess
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Deleting x costs its own excess plus one unit at each neighbor of
degree strictly above k, all degrees measured inside X before deletion. -/
lemma loss (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    {X : Finset (Fin n)} {x : Fin n} (hx : x ∈ X) :
    (∑ i ∈ X, (degIn G X i - k)) =
      (∑ i ∈ X.erase x, (degIn G (X.erase x) i - k)) +
      (degIn G X x - k) + degIn G (X.filter fun i => k < degIn G X i) x := by
  have split (i) : degIn G (X.erase x) i + degIn G {x} i = degIn G X i := by
    simpa only [sdiff_singleton_eq_erase] using degIn_sdiff_add G (singleton_subset_iff.mpr hx) i
  have same : degIn G (X.erase x) x = degIn G X x := by
    have h : degIn G {x} x = 0 := degIn_eq_zero G (fun i hi => by rw [mem_singleton.mp hi]; simp)
    simpa only [h,add_zero] using split x
  have one (i) : degIn G X i - k = (degIn G (X.erase x) i - k) +
      if k < degIn G X i then degIn G {x} i else 0 := by
    have b : degIn G {x} i ≤ 1 :=
      (card_le_card inter_subset_right).trans (card_singleton x).le
    have := split i
    split <;> omega
  calc
    _ = ∑ i ∈ X, ((degIn G (X.erase x) i - k) +
        if k < degIn G X i then degIn G {x} i else 0) := sum_congr rfl fun i _ => one i
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_degIn_comm G _ {x}, sum_singleton,
        ← sum_erase_add X _ hx, same]

/-- Strict excess on X yields a subset U with a nonempty set P of
vertices of degree above k. Every other vertex sees at least t in P. -/
theorem core {X : Finset (Fin n)} {t : ℕ}
    (many : (t-1)*X.card < ∑ i ∈ X, (degIn G X i - k)) :
    ∃ U ⊆ X, ∃ P ⊆ U, P.Nonempty ∧ (∀ x ∈ P, k < degIn G U x) ∧
      ∀ y ∈ U, y ∉ P → t ≤ degIn G P y := by
  let P := X.filter fun i => k < degIn G X i
  have pos : P.Nonempty := by
    by_contra empty
    have zero : (∑ i ∈ X, (degIn G X i - k)) = 0 := by
      apply sum_eq_zero
      intro i hi
      exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => empty ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)
    omega
  by_cases done : ∀ y ∈ X, y ∉ P → t ≤ degIn G P y
  · exact ⟨X,Subset.refl _,P,filter_subset _ _,pos,fun _ h => (mem_filter.mp h).2,done⟩
  push Not at done
  obtain ⟨y,hy,out,small⟩ := done
  have zero : degIn G X y - k = 0 :=
    Nat.sub_eq_zero_of_le (le_of_not_gt fun h => out (mem_filter.mpr ⟨hy,h⟩))
  have cy := card_erase_add_one hy
  have keep : (t-1)*(X.erase y).card < ∑ i ∈ X.erase y, (degIn G (X.erase y) i - k) := by
    rw [loss G k hy,zero,← cy,Nat.mul_add,mul_one] at many
    unfold P at small
    omega
  obtain ⟨U,sub,rest⟩ := core keep
  exact ⟨U,sub.trans (erase_subset _ _),rest⟩
termination_by X.card
decreasing_by omega

variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Apply the exchange criterion within any subset U of the host.
Degrees in the hypotheses count only retained neighbors. -/
theorem inside (ht : T.IsTree) {U P : Finset (Fin n)} (sub : P ⊆ U) (ne : P.Nonempty)
    (high : ∀ x ∈ P, k ≤ degIn G U x) {t : ℕ}
    (low : ∀ y ∈ U, y ∉ P → t ≤ degIn G P y)
    (lim : 2*(k+1)+(univ.filter fun i => T.degree i = 1).card ≤ 3*t+4) :
    Nonempty (T.Copy G) := by
  classical
  let e : (U : Type) ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let f : Fin U.card ↪ Fin n :=
    ⟨fun i => (e.symm i).val,fun _ _ eq => e.symm.injective (Subtype.ext eq)⟩
  let J := G.comap f
  let pre (S : Finset (Fin n)) := univ.filter fun i => f i ∈ S
  have mem (i) : f i ∈ U := (e.symm i).property
  have onto (x) (hx : x ∈ U) : ∃ i, f i = x := by
    refine ⟨e ⟨x,hx⟩,?_⟩
    change (e.symm (e ⟨x,hx⟩)).val = x
    rw [e.symm_apply_apply]
  have back (i) (S : Finset (Fin n)) : i ∈ pre S ↔ f i ∈ S := by simp [pre]
  have degree (i) {S : Finset (Fin n)} (su : S ⊆ U) :
      degIn J (pre S) i = degIn G S (f i) := by
    unfold degIn
    apply Finset.card_bij (fun j _ => f j)
    · intro j hj
      obtain ⟨a,b⟩ := mem_inter.mp hj
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((J.mem_neighborFinset _ _).mp a),
        (back j S).mp b⟩
    · exact fun _ _ _ _ h => f.injective h
    intro z hz
    obtain ⟨adj,zs⟩ := mem_inter.mp hz
    obtain ⟨j,rfl⟩ := onto _ (su zs)
    exact ⟨j,mem_inter.mpr ⟨(J.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj),
      (back j S).mpr zs⟩,rfl⟩
  have pos : (pre P).Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨i,rfl⟩ := onto _ (sub hx)
    exact ⟨i,(back i P).mpr hx⟩
  have large (i) (hi : i ∈ pre P) : k ≤ J.degree i :=
    (high _ ((back i P).mp hi)).trans
      ((degree i (Subset.refl U)).symm.le.trans (degIn_le_degree J _ _))
  have enough (i) (hi : i ∉ pre P) : t ≤ degIn J (pre P) i := by
    rw [degree i sub]
    exact low _ (mem i) (fun h => hi ((back i P).mpr h))
  obtain ⟨copy⟩ := Exchange.embed ht pos large enough lim
  let lift : J.Copy G := ⟨⟨f,fun {_ _} h => h⟩,f.injective⟩
  exact ⟨lift.comp copy⟩

/-- The excess bound holds in every induced subgraph of a host omitting T. -/
theorem excess (ht : T.IsTree) (fail : ¬ Nonempty (T.Copy G)) {t : ℕ}
    (lim : 2*(k+1)+(univ.filter fun i => T.degree i = 1).card ≤ 3*t+4)
    (X : Finset (Fin n)) :
    (∑ i ∈ X, (degIn G X i - k)) ≤ (t-1)*X.card := by
  by_contra! many
  obtain ⟨U,_,P,sub,pos,high,low⟩ := core many
  exact fail (inside ht sub pos (fun i hi => (high i hi).le) low lim)

/-- Double the number of edges is at most (k+t-1)n for positive t. -/
theorem edges (ht : T.IsTree) (fail : ¬ Nonempty (T.Copy G)) {t : ℕ}
    (lim : 2*(k+1)+(univ.filter fun i => T.degree i = 1).card ≤ 3*t+4) :
    2*G.edgeFinset.card ≤ (k+(t-1))*n := by
  have cap := excess ht fail lim univ
  simp only [degIn_univ,card_univ,Fintype.card_fin] at cap
  rw [← G.sum_degrees_eq_twice_card_edges,Nat.add_mul]
  calc
    _ ≤ ∑ i, (k + (G.degree i - k)) := sum_le_sum fun i _ => by omega
    _ = k*n + ∑ i, (G.degree i - k) := by
      rw [sum_add_distrib]
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left cap _

/-- The least allowed t is the ceiling of (2(k+1)+leaves-4)/3,
computed with natural subtraction. -/
theorem rounded (ht : T.IsTree) (fail : ¬ Nonempty (T.Copy G)) :
    let t := (2*(k+1)+(univ.filter fun i => T.degree i = 1).card-2)/3
    (∑ i, (G.degree i - k)) ≤ (t-1)*n ∧ 2*G.edgeFinset.card ≤ (k+(t-1))*n := by
  intro t
  have lim : 2*(k+1)+(univ.filter fun i => T.degree i = 1).card ≤ 3*t+4 := by
    unfold t
    omega
  exact ⟨by simpa only [degIn_univ,card_univ,Fintype.card_fin] using excess ht fail lim univ,
    edges ht fail lim⟩

end LKS.Excess
