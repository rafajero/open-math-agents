/- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 19 Dec 2026.
   Erdos 580. Conditional graph lemmas for a shifted spine and a rooted
   counting criterion inspired by LKS.Both.rooted and the permutation
   method of Erdos548.lean (GPT-6 Astra, FrontierMath Erdos benchmark).
   No claim of the full conjecture or of a formal DFS construction. -/
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite

open Finset SimpleGraph
namespace E580.SuccessorK
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- S is the whole region reached in the residual graph. An unseen free
high vertex has its entire neighbourhood, and itself, outside S. -/
theorem ceiling (H S B : Finset V) (r w : ℕ)
    (size : Fintype.card V ≤ 2*r) (balance : Fintype.card V ≤ 2*H.card)
    (deg : ∀ x ∈ H, r ≤ G.degree x) (count : (H ∩ S).card = w)
    (closed : ∀ x ∈ H, x ∉ B → x ∉ S → ∀ y ∈ S, ¬ G.Adj x y) :
    (S \ H).card ≤ max (w+B.card) (r-1-w) := by
  have eq : (S \ H).card + w = S.card := by
    rw [← count, inter_comm H S, card_sdiff_add_card_inter]
  by_cases all : H ⊆ (H ∩ S) ∪ B
  · have c := (card_le_card all).trans (card_union_le _ _)
    have a := card_le_card (show S \ H ⊆ univ \ H from
      fun i hi => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩)
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at a
    omega
  obtain ⟨x,hx,out⟩ := not_subset.mp all
  simp only [mem_union,mem_inter,hx,true_and,not_or] at out
  have sub : insert x (G.neighborFinset x) ⊆ univ \ S := by
    intro y hy
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hy with h|h
    · exact h.symm ▸ out.1
    exact fun yy => closed x hx out.2 out.1 y yy ((G.mem_neighborFinset x y).mp h)
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,
    card_sdiff_of_subset (subset_univ _),card_univ] at c
  have := deg x hx
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem successor (H : Finset V) (z : ℕ → V) (j n : ℕ)
    (ind : ∀ u v, G.Adj u v → u ∉ H → v ∈ H)
    (step : ∀ i < j, G.Adj (z i) (z (i+1))) (last : z j ∈ H)
    (le : n ≤ j) (low : z n ∉ H) : n+1 ≤ j ∧ z (n+1) ∈ H := by
  have ne : n ≠ j := fun h => low (h.symm ▸ last)
  exact ⟨by omega,ind _ _ (step n (by omega)) low⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem appendPoint (P : ℕ → ℕ) (f : ℕ → V) (k : ℕ) (x : V)
    (one : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (links : ∀ i, 0 < i → i < k → G.Adj (f (P i)) (f i))
    (back : ∀ i, 0 < i → i ≤ k → P i < i)
    (fresh : ∀ i < k, f i ≠ x) (edge : G.Adj (f (P k)) x) :
    ∃ g : ℕ → V, (∀ i < k, g i = f i) ∧ g k = x ∧
      (∀ i < k+1, ∀ j < k+1, g i = g j → i = j) ∧
      (∀ i, 0 < i → i < k+1 → G.Adj (g (P i)) (g i)) := by
  refine ⟨fun i => if i = k then x else f i,fun i hi => if_neg (by omega),if_pos rfl,?_,?_⟩
  · intro i hi j hj h
    dsimp only at h
    split at h <;> split at h
    · omega
    · exact False.elim (fresh j (by omega) h.symm)
    · exact False.elim (fresh i (by omega) h)
    · exact one i (by omega) j (by omega) h
  · intro i hi lt
    have := back i hi (by omega)
    dsimp only
    rw [if_neg (show P i ≠ k by omega)]
    by_cases ik : i = k
    · subst i
      simpa using edge
    rw [if_neg ik]
    exact links i hi (by omega)

theorem complete (N k : ℕ) (T : SimpleGraph (Fin N)) (P : ℕ → ℕ)
    (shape : ∀ i j, T.Adj i j → (0 < j.val ∧ i.val = P j.val) ∨
      (0 < i.val ∧ j.val = P i.val))
    (back : ∀ i, 0 < i → i < N → P i < i)
    (f : ℕ → V) (one : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (links : ∀ i, 0 < i → i < k → G.Adj (f (P i)) (f i))
    (rest : ∀ i, k ≤ i → i < N → P i < k ∧ N ≤ G.degree (f (P i))) :
    T.IsContained G := by
  by_cases h : N ≤ k
  · refine isContained_iff_exists_le_comap.mpr ⟨⟨fun i => f i.val,?_⟩,?_⟩
    · intro i j e
      exact Fin.ext (one _ (lt_of_lt_of_le i.isLt h) _ (lt_of_lt_of_le j.isLt h) e)
    · intro i j e
      change G.Adj (f i.val) (f j.val)
      rcases shape i j e with ⟨p,q⟩|⟨p,q⟩
      · rw [q]
        exact links _ p (by omega)
      rw [q]
      exact (links _ p (by omega)).symm
  have dk := (rest k le_rfl (by omega)).2
  have c := card_image_le (s := range k) (f := f)
  rw [card_range] at c
  obtain ⟨x,adj,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ((range k).image f).card < (G.neighborFinset (f (P k))).card by
      rw [card_neighborFinset_eq_degree]; omega)
  obtain ⟨g,eq,_,inj,ed⟩ := appendPoint G P f k x one links
    (fun i p l => back i p (by omega))
    (fun i lt e => out (mem_image.mpr ⟨i,mem_range.mpr lt,e⟩))
    ((G.mem_neighborFinset _ _).mp adj)
  apply complete N (k+1) T P shape back g inj ed
  intro i a b
  obtain ⟨p,d⟩ := rest i (by omega) b
  rw [eq _ p]
  exact ⟨by omega,d⟩
termination_by N-k
decreasing_by omega

/- Only positions s and n-2 are struck from this range. In the last
slot a paid endpoint replaces a low contact for counting purposes. -/
omit [Fintype V] [DecidableRel G.Adj] in
theorem twoHoles (n s : ℕ) (a : s < n-2) (W : Finset V)
    (large : n ≤ W.card) (p : ℕ → V) (u : V)
    (self : p s ∉ W) (hole : p (n-2) ∉ W) (last : u ≠ p n → p n ∉ W) :
    ∃ x ∈ W, x ≠ u ∧ ∀ i ≤ n, p i ≠ x := by
  let R := ((range (n+1)).erase s).erase (n-2)
  let g := fun i => if i = n then u else p i
  have sz : (R.image g).card < W.card := by
    have h := card_image_le (s := R) (f := g)
    unfold R at h ⊢
    rw [card_erase_of_mem (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩),
      card_erase_of_mem (mem_range.mpr (by omega)),card_range] at h
    omega
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card sz
  have ne : x ≠ u := by
    intro e
    apply out
    exact mem_image.mpr ⟨n,mem_erase.mpr ⟨by omega,mem_erase.mpr
      ⟨by omega,mem_range.mpr (by omega)⟩⟩,by simp [g,e]⟩
  refine ⟨x,hx,ne,?_⟩
  intro i hi eq
  have inside : p i ∈ W := eq.symm ▸ hx
  by_cases k : i = n
  · subst i
    exact last (fun h => ne (eq.symm.trans h.symm)) inside
  have z : i ≠ s := fun e => self (e ▸ inside)
  have t : i ≠ n-2 := fun e => hole (e ▸ inside)
  exact out (mem_image.mpr ⟨i,mem_erase.mpr ⟨t,mem_erase.mpr
    ⟨z,mem_range.mpr (by omega)⟩⟩,by simp [g,k,eq]⟩)

set_option maxHeartbeats 800000 in
theorem branch (H : Finset V) (n s : ℕ) (hn : s < n-2)
    (T : SimpleGraph (Fin (n+7))) (P : ℕ → ℕ)
    (shape : ∀ i j, T.Adj i j → (0 < j.val ∧ i.val = P j.val) ∨
      (0 < i.val ∧ j.val = P i.val))
    (line : ∀ i, 0 < i → i ≤ n → P i = i-1)
    (tr : P (n+1) = s) (tip : P (n+2) = n)
    (tail : ∀ i, n+3 ≤ i → i < n+7 → P i = 0 ∨ P i = n-1 ∨ P i = n+1)
    (deg : ∀ x ∈ H, n+7 ≤ G.degree x)
    (p : ℕ → V) (one : ∀ i ≤ n, ∀ j ≤ n, p i = p j → i = j)
    (links : ∀ i < n, G.Adj (p i) (p (i+1)))
    (short : p 0 ∈ H) (far : p (n-1) ∈ H)
    (x : V) (hx : x ∈ H) (ex : G.Adj (p s) x) (out : ∀ i ≤ n, p i ≠ x)
    (pay : p n ∉ H → ∃ y, G.Adj (p n) y ∧ x ≠ y ∧ ∀ i ≤ n, p i ≠ y) :
    T.IsContained G := by
  have back : ∀ i, 0 < i → i < n+7 → P i < i := by
    intro i a b
    by_cases c : i ≤ n
    · rw [line i a c]; omega
    by_cases d : i = n+1
    · rw [d,tr]; omega
    by_cases e : i = n+2
    · rw [e,tip]; omega
    have := tail i (by omega) b
    omega
  have edges : ∀ i, 0 < i → i < n+1 → G.Adj (p (P i)) (p i) := by
    intro i a b
    rw [line i a (by omega)]
    have h := links (i-1) (by omega)
    rwa [Nat.sub_add_cancel a] at h
  obtain ⟨g,eq,v,inj,ed⟩ := appendPoint G P p (n+1) x
    (fun i a j b => one i (by omega) j (by omega)) edges
    (fun i a b => back i a (by omega)) (fun i h => out i (by omega)) (tr.symm ▸ ex)
  have hi : ∀ i, n+3 ≤ i → i < n+7 → P i < n+2 ∧ n+7 ≤ G.degree (g (P i)) := by
    intro i a b
    have h := tail i a b
    refine ⟨by omega,deg _ ?_⟩
    rcases h with h|h|h
    · rwa [h,eq _ (by omega)]
    · rw [h,eq _ (by omega)]; exact far
    rw [h,v]; exact hx
  by_cases high : p n ∈ H
  · apply complete G _ _ T P shape back g inj ed
    intro i a b
    by_cases h : i = n+2
    · rw [h,tip,eq _ (by omega)]
      exact ⟨by omega,deg _ high⟩
    exact hi i (by omega) b
  obtain ⟨y,ey,xy,py⟩ := pay high
  have miss : ∀ i < n+2, g i ≠ y := by
    intro i a
    by_cases h : i = n+1
    · rw [h,v]; exact xy
    rw [eq i (by omega)]
    exact py i (by omega)
  obtain ⟨f,old,_,inject,edge⟩ := appendPoint G P g (n+2) y inj ed
    (fun i a b => back i a (by omega)) miss (by rw [tip,eq _ (by omega)];exact ey)
  apply complete G _ _ T P shape back f inject edge
  intro i a b
  obtain ⟨u,d⟩ := hi i a b
  rw [old _ u]
  exact ⟨by omega,d⟩

set_option maxHeartbeats 800000 in
theorem shifted (H : Finset V) (n s : ℕ) (hn : s < n-2)
    (T : SimpleGraph (Fin (n+7))) (P : ℕ → ℕ)
    (shape : ∀ i j, T.Adj i j → (0 < j.val ∧ i.val = P j.val) ∨
      (0 < i.val ∧ j.val = P i.val))
    (line : ∀ i, 0 < i → i ≤ n → P i = i-1)
    (tr : P (n+1) = s) (tip : P (n+2) = n)
    (tail : ∀ i, n+3 ≤ i → i < n+7 → P i = 0 ∨ P i = n-1 ∨ P i = n+1)
    (deg : ∀ x ∈ H, n+7 ≤ G.degree x)
    (ind : ∀ u v, G.Adj u v → u ∉ H → v ∈ H)
    (z : ℕ → V) (j : ℕ) (len : n+1 ≤ j) (last : z j ∈ H)
    (one : ∀ i ≤ j, ∀ k ≤ j, z i = z k → i = k)
    (step : ∀ i < j, G.Adj (z i) (z (i+1)))
    (left : z 0 ∈ H) (nextLeft : z 1 ∈ H)
    (f : V) (good : f ∈ H) (reserve : G.Adj (z s) f) (away : ∀ i ≤ j, z i ≠ f)
    (wide : n ≤ (H.filter (G.Adj (z (s+1)))).card) : T.IsContained G := by
  by_cases far : z (n-1) ∈ H
  · apply branch G H n s hn T P shape line tr tip tail deg z
      (fun i a k b => one i (by omega) k (by omega))
      (fun i a => step i (by omega)) left far f good reserve (fun i a => away i (by omega))
    intro _
    refine ⟨z (n+1),step _ len,(away _ len).symm,?_⟩
    intro i a e
    have := one i (by omega) _ len e
    omega
  have nh := (successor G H z j (n-1) ind step last (by omega) far).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at nh
  let p := fun i => z (i+1)
  let W := H.filter (G.Adj (p s))
  let u := if p n ∈ H then p n else z (n+2)
  have self : p s ∉ W := by simp [W]
  have hole : p (n-2) ∉ W := by
    intro h
    have h' : z (n-2+1) ∈ H := (mem_filter.mp h).1
    rw [show n-2+1 = n-1 by omega] at h'
    exact far h'
  have lt : u ≠ p n → p n ∉ W := by
    intro ne h
    exact ne (if_pos (mem_filter.mp h).1)
  obtain ⟨x,hx,ne,fresh⟩ := twoHoles n s hn W wide p u self hole lt
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  have inj : ∀ i ≤ n, ∀ k ≤ n, p i = p k → i = k := by
    intro i a k b e
    have := one (i+1) (by omega) (k+1) (by omega) e
    omega
  apply branch G H n s hn T P shape line tr tip tail deg p inj
    (fun i a => step (i+1) (by omega)) nextLeft
    (by dsimp [p];rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]) x hx ex fresh
  intro low
  have ok := (successor G H z j (n+1) ind step last len low).1
  rw [show u = z (n+2) from if_neg low] at ne
  refine ⟨z (n+2),step _ ok,ne,?_⟩
  intro i a e
  have := one (i+1) (by omega) (n+2) ok e
  omega

/- A cut in a permutation with designated head and mark. The injected
tag records the head, neighbour number, cut index and residual ordering.
The hypothesis on the total is the input from the rooted word method. -/
set_option maxHeartbeats 550000 in
omit [Fintype V] in
theorem marked {C : Type} (S : Finset C) (W B : Finset V)
    (head : C → V) (rank pos code : C → ℕ)
    (N t e cost M F : ℕ) (positive : 0 < F)
    (mass : e * (N-1) * F ≤ S.card + cost * (N-1) * F)
    (budget : cost * (N-1) + B.card*M*(N+1-t) < e*(N-1))
    (tag : ∀ i ∈ S, head i ∉ W →
      head i ∈ B ∧ rank i < M ∧ pos i < N ∧ code i < F)
    (core : ∀ i ∈ S, ∃ U : Finset V, U.card = t ∧ U.card ≤ pos i + 1)
    (inj : ∀ i ∈ S, ∀ j ∈ S, head i = head j → rank i = rank j →
        pos i = pos j → code i = code j → i = j) :
    ∃ i ∈ S, head i ∈ W := by
  by_contra! no
  let f := fun i => (head i,rank i,pos i - (t-1),code i)
  have bound : S.card ≤ (B ×ˢ (range M ×ˢ (range (N+1-t) ×ˢ range F))).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hb,hr,hp,hc⟩ := tag i hi (no i hi)
      obtain ⟨U,eq,le⟩ := core i hi
      simp only [f,mem_coe,mem_product,mem_range]
      exact ⟨hb,hr,by omega,hc⟩
    · intro i hi j hj eq
      simp only [f,Prod.mk.injEq] at eq
      obtain ⟨U,eu,hu⟩ := core i hi
      obtain ⟨V',ev,hv⟩ := core j hj
      exact inj i hi j hj eq.1 eq.2.1 (by omega) eq.2.2.2
  simp only [card_product,card_range,← Nat.mul_assoc] at bound
  have h := Nat.mul_lt_mul_of_pos_right budget positive
  rw [Nat.add_mul] at h
  omega
end E580.SuccessorK
