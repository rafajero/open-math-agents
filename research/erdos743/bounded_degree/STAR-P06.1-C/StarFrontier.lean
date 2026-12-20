import StarAdaptive
/- Dense prefix of the static packing in Erdos 743 GL. Rafael Jerônimo de Lima
   e Silva with Codex. Partial results for H1 of #299397 by @science-prince,
   along the route of @hackoria. The dense prefix admits complete embeddings.
   The remaining core process can still stop if no cell meets the rate bounds.
   The exchange argument adapts StarBalance, StarRoute and Sauer-Spencer
   (see also Wentao Li, FCPalomar/SauerSpencer). -/
namespace StarEarly
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {k n : ℕ}

theorem smallExp (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1/200) :
    exp x ≤ 1 + 1.01*x := by
  have e := add_one_le_exp (-x)
  rw [exp_neg] at e
  have a := mul_le_mul_of_nonneg_right e (exp_pos x).le
  rw [inv_mul_cancel₀ (exp_pos x).ne'] at a
  apply le_of_mul_le_mul_left _ (show 0 < -x+1 by linarith)
  nlinarith

def pot (p : Fin n → ℝ) := ∑ x, exp (p x)

theorem pick (p : Fin n → ℝ) (b : Fin n → Finset (Fin n)) (A : Finset (Fin n))
    (hne : A.Nonempty) (few : ∀ x, 101*(b x).card ≤ 18*A.card)
    (v : ℝ) (h : 0 ≤ v) (hv : v ≤ 1/200) :
    ∃ y ∈ A, pot (fun x => p x + if y ∈ b x then v else 0) ≤ pot p * exp (0.185*v) := by
  apply exists_le_of_sum_le hne
  unfold pot
  rw [sum_comm]
  conv_rhs => enter [2, y]; rw [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro x _
  simp only [exp_add,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have l : ((A.filter fun y => y ∈ b x).card : ℝ)*101 ≤ (A.card : ℝ)*18 := by
    have aux : (A.filter fun y => y ∈ b x) ⊆ b x := fun _ hy => (mem_filter.mp hy).2
    exact_mod_cast (show (A.filter fun y => y ∈ b x).card *101 ≤ A.card*18 by
      have := card_le_card aux
      have := few x
      omega)
  calc
    _ ≤ ∑ y ∈ A, (1 + if y ∈ b x then 1.01*v else 0) := by
      apply sum_le_sum
      intro y _
      split
      · exact smallExp v h hv
      · simp
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter]
      simp only [sum_const,nsmul_eq_mul]
      have hw := mul_le_mul_of_nonneg_right l h
      have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (0.185*v)) (Nat.cast_nonneg (α := ℝ) A.card)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) h]

def score (b : Fin n → Finset (Fin n)) (w : Fin k → ℕ) (t : ℝ)
    (P : Finset (Fin k)) (f : Fin k → Fin n) (x : Fin n) :=
  ∑ i ∈ P, if f i ∈ b x then t*(w i : ℝ) else 0

theorem seed (G : SimpleGraph (Fin k)) (b : Fin n → Finset (Fin n))
    (sym : ∀ x y, x ∈ b y → y ∈ b x)
    (c : ℕ) (bc : ∀ x, (b x).card ≤ c)
    (w : Fin k → ℕ) (t : ℝ) (tp : 0 < t) (tw : ∀ i, t*w i ≤ 1/200)
    (kn : k ≤ n)
    (leaf : ∀ P : Finset (Fin k), P.Nonempty → ∃ i ∈ P, ∃ r : Fin k,
      ∀ j ∈ P, G.Adj i j → j = r)
    (P : Finset (Fin k)) (size : 119*c+18*P.card ≤ 18*n) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧
      (∀ i ∈ P, ∀ j ∈ P, G.Adj i j → f i ∉ b (f j)) ∧
      pot (score b w t P f) ≤ n * exp (0.185*t*(∑ i ∈ P, (w i : ℝ))) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with he|ne
    · subst P
      refine ⟨Fin.castLE kn,Fin.castLE_injective kn,by simp,?_⟩
      simp [pot,score]
    obtain ⟨i,hi,r,hr⟩ := leaf P ne
    let Q := P.erase i
    have ss : Q ⊂ P := erase_ssubset hi
    have lt := card_lt_card ss
    obtain ⟨f,hf,old,hpot⟩ := ih Q ss (by omega)
    let B := (Q.image f) ∪ b (f r)
    let A := univ \ B
    have base : n ≤ A.card + (Q.card+c) := by
      have s := card_union_le (Q.image f) (b (f r))
      rw [card_image_of_injective _ hf] at s
      have d : A.card + B.card = n := by
        rw [show A = univ \ B from rfl,card_sdiff_add_card_eq_card (subset_univ _)]
        simp
      unfold B at d
      have := bc (f r)
      omega
    obtain ⟨y,hy,bal⟩ := pick (score b w t Q f) b A (card_pos.mp (by omega))
      (fun x => by have := bc x; omega) (t*w i) (by positivity) (tw i)
    let F := Equiv.swap (f i) y ∘ f
    have fi : F i = y := by simp [F]
    have miss := (mem_sdiff.mp hy).2
    have fix (j) (hj : j ∈ Q) : F j = f j := by
      have a : f j ≠ f i := fun e => (mem_erase.mp hj).1 (hf e)
      have z : f j ≠ y := fun e => miss (mem_union_left _ (mem_image.mpr ⟨j,hj,e⟩))
      exact Equiv.swap_apply_of_ne_of_ne a z
    have ok (j) (hj : j ∈ P) (e : G.Adj i j) : F i ∉ b (F j) := by
      rw [fi,fix j (mem_erase.mpr ⟨e.ne.symm,hj⟩),hr j hj e]
      exact fun a => miss (mem_union_right _ a)
    refine ⟨F,(Equiv.swap _ _).injective.comp hf,?_,?_⟩
    · intro a ha j hj e
      by_cases ai : a = i
      · subst a; exact ok j hj e
      by_cases ji : j = i
      · subst j; exact fun h => ok a ha e.symm (sym _ _ h)
      have x : a ∈ Q := mem_erase.mpr ⟨ai,ha⟩
      have z : j ∈ Q := mem_erase.mpr ⟨ji,hj⟩
      rw [fix a x,fix j z]
      exact old a x j z e
    have eq : score b w t P F = fun x => score b w t Q f x +
        if y ∈ b x then t*w i else 0 := by
      funext x
      unfold score
      rw [← sum_erase_add _ _ hi,fi]
      congr 1
      exact sum_congr rfl fun j hj => by rw [fix j hj]
    rw [eq,← sum_erase_add _ _ hi]
    refine bal.trans ((mul_le_mul_of_nonneg_right hpot (exp_pos _).le).trans ?_)
    rw [mul_assoc,← exp_add,mul_add]
    exact le_of_eq (by unfold Q; ring_nf)
end
end StarEarly
/- Low-degree exchange with protected centers. Adapted from StarBalance.repair,
   StarRoute.partner and the Sauer-Spencer exchange method. -/
namespace StarEarly
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {k n : ℕ}
def high (G : SimpleGraph (Fin k)) := univ.filter fun i => 3 < G.degree i
def exc (G : SimpleGraph (Fin k)) (i : Fin k) := G.degree i - 3

theorem partner (G : SimpleGraph (Fin k)) (b : Fin n → Finset (Fin n))
    (sym : ∀ x y, x ∈ b y → y ∈ b x) (c : ℕ) (bc : ∀ x, (b x).card ≤ c)
    (f : Fin k → Fin n) (hf : Function.Injective f)
    (i : Fin k) (lo : i ∉ high G)
    (bound : 6*c+4+(high G).card+
      (∑ j ∈ high G, if f j ∈ b (f i) then exc G j else 0) < k) :
    ∃ j, j ∉ high G ∧ j ≠ i ∧ ¬ G.Adj i j ∧
      (∀ r, G.Adj i r → f j ∉ b (f r)) ∧ (∀ r, G.Adj j r → f i ∉ b (f r)) := by
  let T := fun x => univ.filter fun j => f j ∈ b x
  have thin (x) : (T x).card ≤ c := by
    rw [← card_image_of_injective _ hf]
    refine (card_le_card ?_).trans (bc x)
    rintro _ hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hj).2
  have small : (G.neighborFinset i).card ≤ 3 := by
    simpa [high] using lo
  let X := (G.neighborFinset i).biUnion fun r => T (f r)
  let Y := (T (f i)).biUnion (fun x => G.neighborFinset x)
  have lx : X.card ≤ 3*c := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (g := fun _ => c) (fun r _ => thin (f r))).trans
      (by simpa using Nat.mul_le_mul_right c small)
  have ly : Y.card ≤ 3*c + ∑ j ∈ high G, if f j ∈ b (f i) then exc G j else 0 := by
    refine card_biUnion_le.trans ?_
    simp only [card_neighborFinset_eq_degree]
    calc
      _ ≤ ∑ r ∈ T (f i), (3 + exc G r) := sum_le_sum fun r _ => by unfold exc; omega
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm,← sum_filter]
        apply Nat.add_le_add (Nat.mul_le_mul_left 3 (thin _))
        rw [← sum_filter_of_ne (p := fun j => 3 < G.degree j) (fun j _ h => by
          unfold exc at h; omega)]
        apply sum_le_sum_of_subset
        exact fun j hj => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,
          (mem_filter.mp (mem_filter.mp hj).1).2⟩
  let Z := high G ∪ insert i (G.neighborFinset i ∪ (X ∪ Y))
  have z : Z.card < (univ : Finset (Fin k)).card := by
    simp only [Z,card_univ,Fintype.card_fin]
    have := card_union_le (high G) (insert i (G.neighborFinset i ∪ (X ∪ Y)))
    have := card_insert_le i (G.neighborFinset i ∪ (X ∪ Y))
    have := card_union_le (G.neighborFinset i) (X ∪ Y)
    have := card_union_le X Y
    omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card z
  simp only [Z,mem_union,mem_insert,not_or,mem_neighborFinset] at hj
  refine ⟨j,hj.1,hj.2.1,hj.2.2.1,?_,?_⟩
  · exact fun r e a => hj.2.2.2.1 (mem_biUnion.mpr
      ⟨r,by simpa using e,mem_filter.mpr ⟨mem_univ _,a⟩⟩)
  · exact fun r e a => hj.2.2.2.2 (mem_biUnion.mpr
      ⟨r,mem_filter.mpr ⟨mem_univ _,sym _ _ a⟩,by simpa using e.symm⟩)

theorem repair (G : SimpleGraph (Fin k)) (b : Fin n → Finset (Fin n))
    (sym : ∀ x y, x ∈ b y → y ∈ b x) (c : ℕ) (bc : ∀ x, (b x).card ≤ c)
    (g : Fin k → Fin n) (hg : Function.Injective g)
    (fixed : ∀ i ∈ high G, ∀ j ∈ high G, G.Adj i j → g i ∉ b (g j))
    (budget : ∀ x, 6*c+4+(high G).card+
      (∑ j ∈ high G, if g j ∈ b x then exc G j else 0) < k) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i j, G.Adj i j → f i ∉ b (f j) := by
  let Ω := univ.filter fun f : Fin k → Fin n => Function.Injective f ∧ ∀ i ∈ high G, f i = g i
  let faults (f : Fin k → Fin n) := univ.filter fun i =>
    i ∉ high G ∧ ∃ j, G.Adj i j ∧ f i ∈ b (f j)
  obtain ⟨f,hf,opt⟩ := exists_min_image Ω (fun f => (faults f).card)
    ⟨g,mem_filter.mpr ⟨mem_univ _,hg,fun _ _ => rfl⟩⟩
  obtain ⟨_,inj,key⟩ := mem_filter.mp hf
  suffices clean : ∀ i, i ∉ faults f by
    refine ⟨f,inj,?_⟩
    intro i j e a
    by_cases x : i ∈ high G
    · by_cases y : j ∈ high G
      · rw [key i x,key j y] at a
        exact fixed i x j y e a
      exact clean j (mem_filter.mpr ⟨mem_univ _,y,i,e.symm,sym _ _ a⟩)
    exact clean i (mem_filter.mpr ⟨mem_univ _,x,j,e,a⟩)
  intro i hi
  have lo := (mem_filter.mp hi).2.1
  obtain ⟨j,hj,ne,far,left,right⟩ := partner G b sym c bc f inj i lo (by
    convert budget (f i) using 2
    exact sum_congr rfl fun r hr => by rw [key r hr])
  let F := f ∘ Equiv.swap i j
  have fi : F i = f j := by simp [F]
  have fj : F j = f i := by simp [F]
  have stable (r) (ri : r ≠ i) (rj : r ≠ j) : F r = f r := by
    simp [F, Equiv.swap_apply_of_ne_of_ne ri rj]
  have hF : F ∈ Ω := mem_filter.mpr ⟨mem_univ _,inj.comp (Equiv.swap _ _).injective,
    fun r hr => (stable r (fun e => lo (e ▸ hr)) (fun e => hj (e ▸ hr))).trans (key r hr)⟩
  have safe (x r) (hx : x = i ∨ x = j) (hr : G.Adj x r) : F x ∉ b (F r) := by
    rcases hx with rfl|rfl
    · rw [fi,stable r hr.ne.symm (fun e => far (e ▸ hr))]
      exact left r hr
    · rw [fj,stable r (fun e => far (e ▸ hr.symm)) hr.ne.symm]
      exact right r hr
  have old (x) (hx : x ∈ faults F) : x ≠ i ∧ x ∈ faults f := by
    obtain ⟨_,xl,y,e,a⟩ := mem_filter.mp hx
    have nx := not_or.mp (show ¬(x = i ∨ x = j) from fun h => safe x y h e a)
    have ny := not_or.mp (show ¬(y = i ∨ y = j) from fun h => safe y x h e.symm (sym _ _ a))
    rw [stable x nx.1 nx.2,stable y ny.1 ny.2] at a
    exact ⟨nx.1,mem_filter.mpr ⟨mem_univ _,xl,y,e,a⟩⟩
  have lt : faults F ⊂ faults f :=
    ⟨fun {_} h => (old _ h).2,fun sub => (old i (sub hi)).1 rfl⟩
  exact (opt F hF).not_gt (card_lt_card lt)
end
end StarEarly
namespace StarEarly
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)}

theorem strip (tree : G.IsTree) (P : Finset (Fin k)) (ne : P.Nonempty) :
    ∃ i ∈ P, ∃ r : Fin k, ∀ j ∈ P, G.Adj i j → j = r := by
  obtain ⟨f,p,q,h,eq,_⟩ := StarFive.whole tree (le_refl _) 1
  let S := (range k).filter (fun j => f j ∈ P)
  have nz : S.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨i,hi,e⟩ := mem_image.mp (show x ∈ (range k).image f by rw [eq];simp)
    exact ⟨i,mem_filter.mpr ⟨hi,e.symm ▸ hx⟩⟩
  let a := S.max' nz
  obtain ⟨ha,ha'⟩ := mem_filter.mp (show a ∈ S from max'_mem S nz)
  refine ⟨f a,ha',f (p a),?_⟩
  intro j hj e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show j ∈ (range k).image f by rw [eq];simp)
  have ia : i < a := lt_of_le_of_ne (le_max' S i (mem_filter.mpr ⟨hi,hj⟩))
    (fun w => e.ne (congrArg f w.symm))
  exact congrArg f (((h.parent a (mem_range.mp ha) (by omega)).2 i ia).mp e.symm)

theorem mass (tree : G.IsTree) (hk : 2 ≤ k) :
    3*(high G).card ≤ k ∧ (∑ i ∈ high G, exc G i) + 2*(high G).card ≤ k := by
  let : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have h := G.sum_degrees_eq_twice_card_edges
  have s := tree.card_edgeFinset
  rw [Fintype.card_fin] at s
  have e : (∑ i ∈ high G, exc G i) + 2*(high G).card ≤ k := by
    have l : ∑ i ∈ high G, (exc G i + 2) ≤ ∑ i, (G.degree i - 1) := by
      refine (sum_le_sum (g := fun i => G.degree i - 1) ?_).trans
        (sum_le_sum_of_subset (subset_univ _))
      intro i hi
      have hhi : 3 < G.degree i := (mem_filter.mp hi).2
      unfold exc
      omega
    have pos (i : Fin k) : 1 ≤ G.degree i := by
      simpa [tree.minDegree_eq_one_of_nontrivial] using G.minDegree_le_degree i
    have u : ∑ i, (G.degree i - 1 + 1) = ∑ i, G.degree i :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (pos i)
    rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm] at l
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at u
    omega
  have g : ∑ _ ∈ high G, 1 ≤ ∑ i ∈ high G, exc G i := by
    apply sum_le_sum
    intro i hi
    have hhi : 3 < G.degree i := (mem_filter.mp hi).2
    unfold exc
    omega
  simp at g
  omega

theorem dense (tree : G.IsTree) (deg : G.maxDegree ≤ d)
    (b : Fin n → Finset (Fin n)) (sym : ∀ x y, x ∈ b y → y ∈ b x)
    (c : ℕ) (bc : ∀ x, (b x).card ≤ c)
    (few : 10000*c ≤ 1001*n) (kn : k ≤ n) (near : 999*n ≤ 1000*k)
    (hn : 10000 ≤ n) (t : ℝ) (tp : 0 < t) (td : t*d ≤ 1/200)
    (big : log n ≤ t*n/500) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i j, G.Adj i j → f i ∉ b (f j) := by
  obtain ⟨lh,le⟩ := mass tree (by omega)
  have tw (i : Fin k) : t*exc G i ≤ 1/200 := by
    apply le_trans _ td
    apply mul_le_mul_of_nonneg_left _ tp.le
    exact_mod_cast (Nat.sub_le (G.degree i) 3).trans ((G.degree_le_maxDegree _).trans deg)
  obtain ⟨g,hg,ok,hp⟩ := seed G b sym c bc (exc G) t tp tw kn (strip tree) (high G) (by omega)
  apply repair G b sym c bc g hg ok
  intro x
  have v := (single_le_sum (f := fun y => exp (score b (exc G) t (high G) g y))
    (fun y _ => (exp_pos _).le) (mem_univ x)).trans hp
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  conv_rhs at v => lhs; rw [← exp_log np]
  rw [← exp_add,exp_le_exp] at v
  let M := ∑ j ∈ high G, if g j ∈ b x then exc G j else 0
  have eq : score b (exc G) t (high G) g x = t*(M : ℝ) := by
    simp [M,score,mul_sum,mul_ite]
  rw [eq] at v
  have bd : (M : ℝ) ≤ n/500 + 0.185*(∑ i ∈ high G, (exc G i : ℝ)) := by
    apply le_of_mul_le_mul_left _ tp
    linarith
  have l1 : (3:ℝ)*(high G).card ≤ k := by exact_mod_cast lh
  have l2 : (∑ i ∈ high G, (exc G i : ℝ)) + 2*(high G).card ≤ k := by exact_mod_cast le
  have l3 : (10000:ℝ)*c ≤ 1001*n := by exact_mod_cast few
  have l4 : (999:ℝ)*n ≤ 1000*k := by exact_mod_cast near
  have l5 : (10000:ℝ) ≤ n := by exact_mod_cast hn
  exact_mod_cast (show (6:ℝ)*c+4+(high G).card+M < k by linarith)
end
end StarEarly
namespace StarEarly
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {k n d : ℕ}

def line (G : SimpleGraph (Fin n)) (x : Fin n) := univ.filter (G.Adj x)

@[simp] theorem line_iff {G : SimpleGraph (Fin n)} {x y : Fin n} : y ∈ line G x ↔ G.Adj x y := by simp [line]

theorem row {G : SimpleGraph (Fin k)} (deg : G.maxDegree ≤ d)
    (f : Fin k ↪ Fin n) (x : Fin n) : (line (G.map f) x).card ≤ d := by
  by_cases h : ∃ i, f i = x
  · obtain ⟨i,rfl⟩ := h
    have sub : line (G.map f) (f i) ⊆ (G.neighborFinset i).image f := by
      intro j hj
      obtain ⟨u,v,e,a,rfl⟩ := (map_adj f G _ _).mp (line_iff.mp hj)
      obtain rfl := f.injective a
      exact mem_image.mpr ⟨v,by simpa using e,rfl⟩
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree i).trans deg
  have e : line (G.map f) x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨u,_,_,a,_⟩ := (map_adj f G _ _).mp (line_iff.mp hy)
    exact h ⟨u,a⟩
  simp [e]

theorem pack (T : (i : ℕ) → SimpleGraph (Fin i)) (S : Finset ℕ)
    (data : ∀ i ∈ S, (T i).IsTree ∧ (T i).maxDegree ≤ d ∧ i ≤ n ∧ 999*n ≤ 1000*i)
    (b : Fin n → Finset (Fin n)) (sym : ∀ x y, x ∈ b y → y ∈ b x)
    (c : ℕ) (bc : ∀ x, (b x).card ≤ c)
    (few : 10000*(c+S.card*d) ≤ 1001*n)
    (hn : 10000 ≤ n) (t : ℝ) (tp : 0 < t) (td : t*d ≤ 1/200)
    (big : log n ≤ t*n/500) :
    ∃ C : ℕ → SimpleGraph (Fin n),
      (∀ i ∈ S, (∃ f : Fin i ↪ Fin n, C i = (T i).map f) ∧
        ∀ x y, (C i).Adj x y → x ∉ b y) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (C i).edgeSet (C j).edgeSet) ∧
      ∀ x, (S.biUnion fun i => line (C i) x).card ≤ S.card*d := by
  induction S using Finset.induction_on generalizing b c with
  | empty => exact ⟨fun _ => ⊥,by simp⟩
  | @insert k S hk ih =>
    rw [card_insert_of_notMem hk,Nat.add_mul S.card 1 d,one_mul] at few
    obtain ⟨tree,deg,kn,near⟩ := data k (mem_insert_self _ _)
    obtain ⟨f,inj,ok⟩ := dense tree deg b sym c bc (by omega) kn near hn t tp td big
    let g : Fin k ↪ Fin n := ⟨f,inj⟩
    let A := (T k).map g
    let b' := fun x => b x ∪ line A x
    have sb (x y) (h : x ∈ b' y) : y ∈ b' x := by
      rcases mem_union.mp h with a|a
      · exact mem_union_left _ (sym _ _ a)
      exact mem_union_right _ (line_iff.mpr (line_iff.mp a).symm)
    have bound (x) : (b' x).card ≤ c+d :=
      (card_union_le _ _).trans (Nat.add_le_add (bc x) (row deg g x))
    obtain ⟨C,hC,sep,cost⟩ := ih (fun i hi => data i (mem_insert_of_mem hi)) b' sb (c+d)
      bound (by omega)
    let D := Function.update C k A
    have eq : D k = A := by simp [D]
    have old (i) (hi : i ∈ S) : D i = C i := Function.update_of_ne
      (show i ≠ k from fun e => hk (e ▸ hi)) _ _
    have dis (i) (hi : i ∈ S) : Disjoint (D k).edgeSet (D i).edgeSet := by
      rw [eq,old i hi]
      apply Set.disjoint_left.mpr
      rintro e he hf
      induction e using Sym2.inductionOn with
      | _ x y =>
        exact (hC i hi).2 x y hf (mem_union_right _ (line_iff.mpr
          ((A.mem_edgeSet).mp he).symm))
    refine ⟨D,?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · rw [eq]
        refine ⟨⟨g,rfl⟩,?_⟩
        intro x y a
        obtain ⟨u,v,e,rfl,rfl⟩ := (map_adj g (T _) _ _).mp a
        exact ok u v e
      rw [old i h]
      exact ⟨(hC i h).1,fun x y e w => (hC i h).2 x y e (mem_union_left _ w)⟩
    · intro i hi j hj ne
      rcases mem_insert.mp hi with a|a <;> rcases mem_insert.mp hj with z|z
      · exact (ne (a.trans z.symm)).elim
      · rw [a]; exact dis j z
      · rw [z]; exact (dis i a).symm
      rw [old i a,old j z]
      exact sep i a j z ne
    · intro x
      rw [biUnion_insert,eq,card_insert_of_notMem hk,Nat.add_mul S.card 1 d,one_mul,Nat.add_comm]
      refine (card_union_le _ _).trans (Nat.add_le_add (row deg g x) ?_)
      convert cost x using 2
      exact biUnion_congr rfl (fun i hi => by rw [old i hi])

theorem logBound (hn : 0 < n) (t : ℝ) (tp : 0 < t)
    (big : (1000/t)^2 ≤ n) : log n ≤ t*n/500 := by
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have q := log_le_sub_one_of_pos (sqrt_pos.2 np)
  rw [log_sqrt np.le] at q
  have h : 1000/t ≤ √(n : ℝ) := le_sqrt_of_sq_le big
  have u := mul_le_mul_of_nonneg_right ((div_le_iff₀ tp).mp h) (sqrt_nonneg (n:ℝ))
  nlinarith [congrArg (fun a : ℝ => a*t) (sq_sqrt np.le)]
end
end StarEarly
namespace StarEarly
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d : ℕ}

def front (S : Finset ℕ) (n m : ℕ) := S.filter fun k => n-m < k

theorem frontSize (S : Finset ℕ) (m : ℕ) (le : ∀ k ∈ S, k ≤ n) :
    (front S n m).card ≤ m := by
  have s : front S n m ⊆ Ioc (n-m) n := by
    intro k hk
    obtain ⟨a,b⟩ := mem_filter.mp hk
    exact mem_Ioc.mpr ⟨b,le k a⟩
  exact (card_le_card s).trans (by rw [Nat.card_Ioc];omega)

theorem threshold (d : ℕ) (hd : 3 ≤ d) (hn : (200000*d)^2 ≤ n) :
    ∃ t : ℝ, 0 < t ∧ t*d ≤ 1/200 ∧ log n ≤ t*n/500 := by
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have dpn : 0 < d := by omega
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  refine ⟨1/(200*d),by positivity,by field_simp; exact le_rfl,logBound np _ (by positivity) ?_⟩
  rw [show (1000:ℝ)/(1/(200*d)) = 200000*d by field_simp; ring]
  exact_mod_cast hn

/-- The dense prefix can be removed before choosing stars. A separate symmetric
    reserve is allowed. The residual loss per row is at most m*d. -/
theorem frontPack (G : SimpleGraph (Fin n)) (T : (i : ℕ) → SimpleGraph (Fin i))
    (S : Finset ℕ) (sub : S ⊆ Icc 2 n)
    (data : ∀ i ∈ S, (T i).IsTree ∧ (T i).maxDegree ≤ d)
    (hd : 3 ≤ d) (hn : (200000*d)^2 ≤ n)
    (η p : ℝ) (ep : 0 < η) (eu : η ≤ 1/1000) (pu : p ≤ 1/10)
    (reg : ∀ x, |(G.degree x : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n)
    (R : Fin n → Finset (Fin n)) (sym : ∀ x y, x ∈ R y → y ∈ R x)
    (r m : ℕ) (bc : ∀ x, (R x).card ≤ r) (room : 10000*(r+m*d) ≤ n) :
    ∃ C : ℕ → SimpleGraph (Fin n),
      (∀ i ∈ front S n m, (∃ f : Fin i ↪ Fin n, C i = (T i).map f) ∧
        C i ≤ G ∧ ∀ x y, (C i).Adj x y → x ∉ R y) ∧
      (∀ i ∈ front S n m, ∀ j ∈ front S n m, i ≠ j →
        Disjoint (C i).edgeSet (C j).edgeSet) ∧
      (∀ x, ((front S n m).biUnion fun i => line (C i) x).card ≤ m*d) ∧
      (∀ i ∈ S, i ∉ front S n m → i + m ≤ n) := by
  have sz : 10000 ≤ n := le_trans (by nlinarith) hn
  have sm : 10000*m ≤ n := by
    have h : m ≤ m*d := by simpa using Nat.mul_le_mul_left m (show 1 ≤ d by omega)
    omega
  have le (i) (hi : i ∈ S) := (mem_Icc.mp (sub hi)).2
  have count := Nat.mul_le_mul_right d (frontSize S m le)
  let B := fun x => (univ \ G.neighborFinset x) ∪ R x
  have flip (x y) (h : x ∈ B y) : y ∈ B x := by
    simp only [B,mem_union,mem_sdiff,mem_univ,true_and,mem_neighborFinset] at h ⊢
    exact h.imp (fun a z => a z.symm) (sym _ _)
  have bd (x) : (B x).card ≤ n/10+r := by
    apply (card_union_le _ _).trans (Nat.add_le_add _ (bc x))
    have z := (abs_le.mp (reg x)).1
    have u : (9:ℝ)*n ≤ 10*G.degree x := by
      have h : 0 ≤ 1/10-p+3/2*η-η^2 := by nlinarith
      linarith [mul_nonneg h (Nat.cast_nonneg (α := ℝ) n)]
    have v : 9*n ≤ 10*G.degree x := by exact_mod_cast u
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_neighborFinset_eq_degree]
    omega
  obtain ⟨t,tp,td,big⟩ := threshold d hd hn
  obtain ⟨C,hC,dis,loads⟩ := pack (d := d) T (front S n m) (by
    intro i hi
    obtain ⟨h,z⟩ := mem_filter.mp hi
    exact ⟨(data i h).1,(data i h).2,le i h,by omega⟩) B flip (n/10+r) bd (by omega)
    sz t tp td big
  refine ⟨C,?_,dis,fun x => (loads x).trans count,?_⟩
  · intro i hi
    refine ⟨(hC i hi).1,?_,fun x y e w => (hC i hi).2 x y e (mem_union_right _ w)⟩
    intro x y e
    by_contra bad
    exact (hC i hi).2 x y e (mem_union_left _ (mem_sdiff.mpr
      ⟨mem_univ _,by simpa [adj_comm] using bad⟩))
  intro i hi no
  have : ¬ n-m < i := fun z => no (mem_filter.mpr ⟨hi,z⟩)
  omega
end
end StarEarly

namespace StarRoom
open Finset
open scoped Classical
noncomputable section
variable {n k : ℕ}

def virtuals (I : Finset ℕ) (h : ℕ → ℕ) :=
  I.biUnion fun i => ({i} : Finset ℕ) ×ˢ range (h i+2)

theorem count (I : Finset ℕ) (h : ℕ → ℕ) :
    (virtuals I h).card = ∑ i ∈ I, (h i+2) := by
  unfold virtuals
  rw [card_biUnion]
  · simp
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro x a b
  simp only [mem_product,mem_singleton] at a b
  exact ne (a.1.symm.trans b.1)

theorem volume (I : Finset ℕ) (h : ℕ → ℕ) (B : ℕ → Finset (Fin n))
    (dis : (I : Set ℕ).PairwiseDisjoint B)
    (g : Fin k → Fin n ⊕ ℕ × ℕ) (inj : Function.Injective g)
    (rule : ∀ v i j, g v = .inr (i,j) → i ∈ I ∧ j < h i + 2)
    (avoid : ∀ i ∈ I, ∀ v x, g v = .inl x → x ∉ B i) :
    k + (∑ i ∈ I, (B i).card) ≤ n + ∑ i ∈ I, (h i + 2) := by
  let U := I.biUnion B
  let P := univ \ U
  have sub : univ.image g ⊆ P.disjSum (virtuals I h) := by
    intro y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    cases e : g v with
    | inl x =>
      have no : x ∉ U := by
        intro z
        obtain ⟨i,hi,hx⟩ := mem_biUnion.mp z
        exact avoid i hi v x e hx
      simp [P,no]
    | inr a =>
      obtain ⟨i,j⟩ := a
      obtain ⟨hi,hj⟩ := rule v i j e
      have mem : (i,j) ∈ virtuals I h := mem_biUnion.mpr ⟨i,hi,by simp [hj]⟩
      simpa using mem
  have a := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,card_disjSum,count] at a
  have z : P.card + U.card = n := by
    rw [show P = univ \ U from rfl,card_sdiff_add_card_eq_card (subset_univ _)]
    simp
  rw [← card_biUnion dis]
  unfold U at z
  omega

theorem exclusion (I : Finset ℕ) (h : ℕ → ℕ) (B : ℕ → Finset (Fin n))
    (L d : ℕ) (ld : d < L)
    (sizes : ∀ i ∈ I, L+2 ≤ (B i).card ∧ h i ≤ d)
    (cap : k + (∑ i ∈ I, (B i).card) ≤ n + ∑ i ∈ I, (h i + 2)) :
    k + I.card * (L-d) ≤ n ∧ (k = n → I = ∅) := by
  have hsum : ∑ i ∈ I, ((h i + 2) + (L-d)) ≤ ∑ i ∈ I, (B i).card := by
    apply sum_le_sum
    intro i hi
    obtain ⟨a,b⟩ := sizes i hi
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hsum
  refine ⟨by omega,?_⟩
  intro e
  by_contra ne
  have : 0 < I.card * (L-d) := Nat.mul_pos (card_pos.mpr (nonempty_iff_ne_empty.mpr ne))
    (by omega)
  omega

theorem slack (m q : ℕ) (B : Finset (Fin n)) (D : Finset (Fin k))
    (gap : k+m ≤ n) (reserve : B.card + q ≤ m) :
    D.card + q ≤ (univ \ B).card := by
  have h := card_le_univ D
  rw [Fintype.card_fin] at h
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega
end
end StarRoom
namespace StarRates
open Finset Real StarSurvival StarRun StarLocal StarPrefix
open scoped Classical
noncomputable section
variable {S H : Type} {W : S → Finset H} {s : S}

theorem ratio (x y L K : ℝ) (yp : 0 < y) (lp : 0 ≤ L) (cap : L ≤ K)
    (step : y = x-L) : (L/x)^2 ≤ K*(1/y-1/x) := by
  have xp : 0 < x := by linarith
  calc
    _ ≤ L*(1/y-1/x) := by
      field_simp
      rw [step]
      nlinarith [mul_nonneg (sq_nonneg L) lp,congrArg (fun z => L^2*z) step]
    _ ≤ _ := mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr
        (one_div_le_one_div_of_le yp (by linarith)))

def riskRate (A L m b : ℝ) := 8*b + 4*(2*A^2+1)*(L/m)^2
def costRate (D : ℝ) (l : ℕ) (F : ℝ) := 2*((l-1 : ℕ) : ℝ)/D + F

theorem localRisk (z : Move W s) (A b : ℝ)
    (half : 2*(z.L : ℝ) ≤ size (W s))
    (atom : z.w.r ≤ A / size (W s))
    (small : StarEdge.pairs z.L * z.w.r ≤ 1/2)
    (bill : z.w.bill z.o z.B ≤ b) (bp : 0 ≤ b) :
    overhead z ≤ riskRate A z.L (size (W s)) b := by
  let m := size (W s)
  let l := (z.L : ℝ)
  have rp : 0 < z.w.r := one_div_pos.mpr (mul_pos z.w.db z.w.pos)
  have sq : l^2*z.w.r^2 ≤ A^2*(l/m)^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le atom 2) (sq_nonneg l)).trans ?_
    exact le_of_eq (by unfold m; ring)
  have qr : l^2*z.w.r^2/(1-StarEdge.pairs z.L*z.w.r) ≤ 2*A^2*(l/m)^2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-StarEdge.pairs z.L*z.w.r)).mpr
    nlinarith [mul_le_mul_of_nonneg_left small (show 0 ≤ A^2*(l/m)^2 by positivity)]
  let d := 2*b + (2*A^2+1)*(l/m)^2
  have dd : 0 ≤ d := by unfold d; positivity
  have hd : risk z ≤ d := by
    unfold risk d
    apply add_le_add (by linarith)
    apply max_le
    · change l^2*z.w.r^2/(1-StarEdge.pairs z.L*z.w.r) ≤ _
      linarith [sq_nonneg (l/m)]
    · change (l*(1/m))^2 ≤ _
      rw [show l*(1/m) = l/m by ring]
      nlinarith [show 0 ≤ A^2*(l/m)^2 by positivity,show l*(1/m) = l/m by ring]
  refine (overheadBound z half d hd dd).trans ?_
  exact le_of_eq (by unfold d riskRate m l; ring)

theorem localCost (z : Turn W s) (D F : ℝ) (dp : 0 < D) (low : D ≤ z.m.w.D)
    (feeCap : fee z.m.w z.m.o * size (W s)^2 ≤ F) (fp : 0 ≤ F) :
    z.toll ≤ costRate D z.m.L F := by
  rw [tollFormula]
  unfold costRate
  exact max_le (by positivity) (add_le_add (div_le_div_of_nonneg_left (by positivity) dp low) feeCap)

theorem sumRisk (J : ℕ) (L M B : ℕ → ℝ) (A K : ℝ)
    (step : ∀ i < J, 0 < M (i+1) ∧ 0 ≤ L i ∧ L i ≤ K ∧ M (i+1) = M i - L i) :
    ∑ i ∈ range J, riskRate A (L i) (M i) (B i) ≤
      8*(∑ i ∈ range J, B i) + 4*(2*A^2+1)*K*(1/M J-1/M 0) := by
  have h : ∑ i ∈ range J, (L i/M i)^2 ≤ K*(1/M J-1/M 0) := by
    calc
      _ ≤ ∑ i ∈ range J, K*(1/M (i+1)-1/M i) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨a,b,c,d⟩ := step i (mem_range.mp hi)
        exact ratio _ _ _ _ a b c d
      _ = _ := by rw [← mul_sum,sum_range_sub (fun i => 1/M i)]
  unfold riskRate
  rw [sum_add_distrib,← mul_sum,← mul_sum,mul_assoc (4*(2*A^2+1)) K]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

theorem sumCost (J : ℕ) (L : ℕ → ℕ) (D : ℝ) (F : ℕ → ℝ) :
    ∑ i ∈ range J, costRate D (L i) (F i) =
      2*(∑ i ∈ range J, ((L i-1 : ℕ) : ℝ))/D + ∑ i ∈ range J, F i := by
  simp only [costRate,sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum]
end
end StarRates
namespace StarClock
open Finset StarState StarHost StarRun StarLocal StarSurvival StarRates StarPrefix StarWalk StarStop
open scoped Classical
noncomputable section
variable {H : Type} {k : ℕ}

/-- Static labels and oriented parent-child requirements. -/
structure Book (H : Type) (k : ℕ) where
  J : H → Finset H
  start : State k H
  zero : start.1.val = 0
  len : ℕ
  fit : len ≤ k
  past : ℕ → Finset (Fin k)
  empty : past 0 = ∅
  L : ℕ → ℕ
  b : ∀ j, Fin (L j) ↪ Fin k
  ord : ∀ j, Window.Order (L j)
  parent : ℕ → Option (Fin k)
  active : ∀ j < len, 0 < L j
  fresh : ∀ j < len, Disjoint (past j) (univ.image (b j))
  next : ∀ j < len, past (j+1) = past j ∪ univ.image (b j)
  ext : ∀ j < len, ∀ x, parent j = some x → x ∈ past j
  room : (past len).card < (pool start).card
  E : ℕ → Fin k → Fin k → Prop
  init : ∀ x y, ¬ E 0 x y
  cover : ∀ j < len, ∀ x y, E (j+1) x y →
    E j x y ∨ (∃ i l : Fin (L j), 0 < i.val ∧ (ord j).par i = l.val ∧
       x = b j l ∧ y = b j i) ∨
       (∃ i : Fin (L j), i.val = 0 ∧ parent j = some x ∧ y = b j i)
  ends : ∀ j ≤ len, ∀ x y, E j x y → x ∈ past j ∧ y ∈ past j

namespace Book
variable (p : Book H k)
def Valid (j : ℕ) (s : State k H) :=
  s.1.val = j ∧ Set.InjOn s.2.2 ↑(p.past j) ∧
  (∀ x ∈ p.past j, s.2.2 x ∉ pool s) ∧
  (pool s).card + (p.past j).card = (pool p.start).card ∧
  (pool s ⊆ pool p.start) ∧ (∀ x ∈ p.past j, s.2.2 x ∈ pool p.start) ∧
  ∀ x y, p.E j x y → s.2.2 y ∈ p.J (s.2.2 x)

theorem initial : p.Valid 0 p.start := by
  refine ⟨p.zero,?_,?_,?_,Subset.rfl,?_,fun x y e => (p.init x y e).elim⟩ <;> simp [p.empty]

theorem add (j : ℕ) (h : j < p.len) :
    (p.past (j+1)).card = (p.past j).card + p.L j := by
  rw [p.next j h,card_union_of_disjoint (p.fresh j h),
    card_image_of_injective _ (p.b j).injective,card_univ,Fintype.card_fin]

theorem monotone (i j : ℕ) (le : i ≤ j) (h : j ≤ p.len) :
    (p.past i).card ≤ (p.past j).card := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [p.add j h]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem spare {j : ℕ} {s : State k H} (hj : j < p.len) (v : p.Valid j s) :
    (p.L j : ℝ) < size (pool s) := by
  have z := (p.monotone (j+1) p.len hj le_rfl).trans_lt p.room
  rw [p.add j hj] at z
  have eq := v.2.2.2.1
  simp only [size,Fintype.card_coe]
  exact_mod_cast (show p.L j < (pool s).card by omega)

structure Cell (j : ℕ) (s : State k H) where
  w : Window (pool s)
  host : w.N = nearGraph (pool s) p.J
  root : pool s
  ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (p.J x)).card : ℝ)
  dp : 0 < w.D
  small : StarEdge.pairs (p.L j) * w.r < 1

variable {p} {j : ℕ} {s : State k H}

def turn (hj : j < p.len) (v : p.Valid j s) (a : p.Cell j s) : Turn pool s :=
  ⟨make s (v.1.trans_lt (hj.trans_le p.fit)) (p.b j) (p.ord j) p.J a.w (p.parent j)
    a.root a.ok a.small (p.spare hj v),p.active j hj,a.dp⟩

theorem preserve (hj : j < p.len) (v : p.Valid j s) (a : p.Cell j s)
    (u : Tape (p.L j) (pool s)) (hu : 0 < (turn hj v a).m.q.p u) :
    p.Valid (j+1) ((turn hj v a).m.next u) := by
  let z := turn hj v a
  have clk := v.1.trans_lt (hj.trans_le p.fit)
  obtain ⟨inj,edges,root⟩ := realizes s (p.b j) u clk (p.ord j) p.J a.w a.host
    (p.parent j) a.root a.ok a.small (p.spare hj v) hu
  obtain ⟨one,free⟩ := StarState.preserve s (p.b j) u (p.past j) v.2.1 v.2.2.1 (p.fresh j hj) inj
  have old (x) (hx : x ∈ p.past j) : place s (p.b j) u x = s.2.2 x :=
    oldLabel s (p.b j) u x (disjoint_left.mp (p.fresh j hj) hx)
  refine ⟨congrArg Nat.succ v.1,?_,?_,?_,?_,?_,?_⟩
  · rw [p.next j hj]; exact one
  · rw [p.next j hj]; exact free
  · have q := (StarLocal.deletion a.root univ u inj).1
    change (erase (pool s) u).card + _ = _
    rw [p.add j hj]
    have cnt : (erase (pool s) u).card + p.L j = (pool s).card := by
      simp only [StarHost.erase,card_image_of_injective _ Subtype.val_injective]
      simp only [size,Fintype.card_coe] at q
      exact_mod_cast (eq_sub_iff_add_eq.mp q)
    have := v.2.2.2.1
    omega
  · change erase (pool s) u ⊆ pool p.start
    rw [erase_eq]
    exact sdiff_subset.trans v.2.2.2.2.1
  · intro x hx
    change place s (p.b j) u x ∈ pool p.start
    rw [p.next j hj] at hx
    rcases mem_union.mp hx with h|h
    · rw [old x h]
      exact v.2.2.2.2.2.1 x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [newLabel]
    exact v.2.2.2.2.1 (u i).property
  intro x y e
  change place s (p.b j) u y ∈ p.J (place s (p.b j) u x)
  rcases p.cover j hj x y e with h|⟨i,l,hi,par,rfl,rfl⟩|⟨i,hi,ext,rfl⟩
  · obtain ⟨xx,yy⟩ := p.ends j hj.le x y h
    rw [old x xx,old y yy]
    exact v.2.2.2.2.2.2 x y h
  · have hl : l = ⟨(p.ord j).par i,((p.ord j).prior _ hi i.isLt).trans i.isLt⟩ :=
      Fin.ext par.symm
    rw [hl]
    exact edges i hi
  · have hi' : i = ⟨0,p.active j hj⟩ := Fin.ext hi
    rw [hi',old x (p.ext j hj x ext)]
    exact root x ext (p.active j hj)
end Book
end
end StarClock
namespace StarClock
open Finset StarState StarHost StarRun StarLocal StarSurvival StarRates StarPrefix StarWalk StarStop
open scoped Classical
noncomputable section
variable {H : Type} {k : ℕ}

structure Bounds where
  A : ℝ
  D : ℝ
  B : ℕ → ℝ
  F : ℕ → ℝ
  dp : 0 < D
  bp : ∀ j, 0 ≤ B j
  fp : ∀ j, 0 ≤ F j

namespace Book
variable (p : Book H k) (r : Bounds)
def left (j : ℕ) := ((pool p.start).card : ℝ) - (p.past j).card
def risk (j : ℕ) := riskRate r.A (p.L j) (p.left j) (r.B j)
def cost (j : ℕ) := costRate r.D (p.L j) (r.F j)

theorem riskTotal (K : ℕ) (bound : ∀ j < p.len, p.L j ≤ K) :
    ∑ j ∈ range p.len, p.risk r j ≤
      8*(∑ j ∈ range p.len, r.B j) +
        4*(2*r.A^2+1)*K*(1/p.left p.len-1/p.left 0) := by
  apply sumRisk p.len (fun i => (p.L i : ℝ)) p.left r.B r.A K
  intro i hi
  have z := (p.monotone (i+1) p.len hi le_rfl).trans_lt p.room
  refine ⟨sub_pos.mpr (by exact_mod_cast z),by positivity,by exact_mod_cast bound i hi,?_⟩
  simp only [left,p.add i hi,Nat.cast_add]
  ring

def Ready (j : ℕ) (s : State k H) (hj : j < p.len) (v : p.Valid j s) (a : p.Cell j s) :=
  2*(p.L j : ℝ) ≤ size (pool s) ∧ a.w.r ≤ r.A / size (pool s) ∧
  StarEdge.pairs (p.L j) * a.w.r ≤ 1/2 ∧
  a.w.bill (p.ord j) (turn hj v a).m.B ≤ r.B j ∧
  r.D ≤ a.w.D ∧ fee a.w (p.ord j) * size (pool s)^2 ≤ r.F j

def Enabled (j : ℕ) (s : State k H) :=
  ∃ (hj : j < p.len) (v : p.Valid j s) (a : p.Cell j s), p.Ready r j s hj v a

def runOne (j : ℕ) (s : State k H) : Option (Turn pool s) :=
  if h : p.Enabled r j s then
    some (turn h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose)
  else none

theorem opens {j : ℕ} {s : State k H} {t : Turn pool s}
    (e : p.runOne r j s = some t) :
    ∃ (hj : j < p.len) (v : p.Valid j s) (a : p.Cell j s),
      p.Ready r j s hj v a ∧ t = turn hj v a := by
  unfold runOne at e
  split at e
  · rename_i h
    exact ⟨_,_,_,h.choose_spec.choose_spec.choose_spec,(Option.some.inj e).symm⟩
  contradiction

theorem amount {j : ℕ} {s : State k H} (v : p.Valid j s) :
    p.left j = size (pool s) := by
  simp only [size,Fintype.card_coe,left]
  apply sub_eq_of_eq_add
  exact_mod_cast v.2.2.2.1.symm

def schedule [Fintype H] : Schedule (State k H) H where
  W := pool
  start := p.start
  turn := p.runOne r
  clock := fun s => min s.1.val p.len
  len := p.len
  r := p.risk r
  c := p.cost r
  rp := by
    intro j
    have := r.bp j
    unfold risk riskRate
    positivity
  cp := by
    intro j
    have := r.fp j
    have := r.dp
    unfold cost costRate
    positivity
  zero := by simp [p.zero]
  endAt := fun _ => min_le_right _ _
  progress := by
    intro j s t e u hu
    obtain ⟨hj,v,a,_,rfl⟩ := p.opens r e
    obtain ⟨z,_,rfl⟩ := preimage _ _ _ hu
    change min (s.1.val+1) p.len = min s.1.val p.len + 1
    rw [v.1]; omega
  riskCap := by
    intro j s t e
    obtain ⟨hj,v,a,⟨h,b,c,d,_⟩,rfl⟩ := p.opens r e
    rw [v.1,min_eq_left hj.le,risk,p.amount v]
    exact localRisk (turn hj v a).m r.A (r.B j) h b c d (r.bp j)
  costCap := by
    intro j s t e
    obtain ⟨hj,v,a,⟨_,_,_,_,low,feeCap⟩,rfl⟩ := p.opens r e
    rw [v.1,min_eq_left hj.le]
    exact localCost (turn hj v a) r.D (r.F j) r.dp low feeCap (r.fp j)

variable [Fintype H]
def Reach (j : ℕ) (s : State k H) :=
  ∃ g, 0 < ((p.schedule r).plan.paths j).p (s,g)

theorem support (j : ℕ) (s : State k H) (h : p.Reach r j s) :
    p.Valid j s ∨ ∃ i < j, p.Reach r i s ∧ p.Valid i s ∧ ¬p.Enabled r i s := by
  induction j generalizing s with
  | zero =>
    obtain ⟨g,h⟩ := h
    change 0 < (pureLaw ((p.start,fun _ => ∅) : Hist (State k H) H)).p (s,g) at h
    simp only [pureLaw] at h
    split at h
    · rename_i eq
      have : p.start = s := congrArg Prod.fst eq
      exact .inl (this ▸ p.initial)
    exact False.elim (lt_irrefl _ h)
  | succ j ih =>
    let q := (p.schedule r).plan
    obtain ⟨g,h⟩ := h
    change 0 < (advance (q.paths j) (q.K j) joinDraw).p (s,g) at h
    simp only [advance] at h
    obtain ⟨⟨u,D⟩,hx⟩ := positive_term _ h
    have hy := pos_of_mul_pos_right hx ((q.paths j).pos _)
    have hp := pos_of_mul_pos_left hx hy.le
    obtain ⟨y,hz⟩ := positive_term _ hy
    have ha := pos_of_mul_pos_right hz ((q.K j (u,D)).pos _)
    have hb := pos_of_mul_pos_left hz ha.le
    split at ha
    case isFalse => exact False.elim (lt_irrefl _ ha)
    rename_i eq
    have same : y.1 = s := congrArg Prod.fst eq
    have prev : p.Reach r j u := ⟨D,hp⟩
    by_cases on : p.Enabled r j u
    · let a := on.choose_spec.choose_spec.choose
      let t := turn on.choose on.choose_spec.choose a
      have key : q.turn j u = some t := dif_pos on
      unfold Plan.K at hb
      simp only [key] at hb
      obtain ⟨z,prob,ey⟩ := preimage _ _ _ hb
      have su : t.m.next z = s := (congrArg Prod.fst ey).trans same
      rw [← su]
      exact .inl (preserve on.choose on.choose_spec.choose a z prob)
    · have key : q.turn j u = none := dif_neg on
      unfold Plan.K at hb
      simp only [key,pureLaw] at hb
      split at hb
      · rename_i e
        have su : u = s := (congrArg Prod.fst e).trans same
        rw [← su]
        rcases ih u prev with good|⟨i,lt,hr,v,no⟩
        · exact .inr ⟨j,by omega,prev,good,on⟩
        exact .inr ⟨i,by omega,hr,v,no⟩
      exact False.elim (lt_irrefl _ hb)

theorem complete (s : State k H) (h : p.Reach r p.len s)
    (safe : ∀ i < p.len, p.Reach r i s → p.Valid i s → p.Enabled r i s) :
    p.Valid p.len s := by
  rcases p.support r p.len s h with v|⟨i,lt,hr,v,no⟩
  · exact v
  exact False.elim (no (safe i lt hr v))
end Book
end
end StarClock

namespace StarMargin
open StarSurvival StarStop Real Finset
open scoped Classical
noncomputable section

theorem numeric (T : ℕ) (I n c u : ℝ) (tp : 0 < T) (ip : 1 ≤ I) (np : 0 < n)
    (cp : 0 < c) (margin : c*√(2*T*log (8*I)) ≤ u) :
    let t := u/(T*c^2)
    I * (2 * exp (-t*u + T*((t*c)^2/2))) + n * exp (-log (4*n)) ≤ 1/2 := by
  have hp : 0 < (T : ℝ) := by exact_mod_cast tp
  have lp := log_nonneg (show 1 ≤ 8*I by linarith)
  have pos : 0 < 8*I := by linarith
  have h := pow_le_pow_left₀ (by positivity) margin 2
  rw [mul_pow,sq_sqrt (by positivity)] at h
  let t := u/(T*c^2)
  have ex : -t*u + T*((t*c)^2/2) ≤ -log (8*I) := by
    unfold t
    field_simp
    linarith
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ex) (by norm_num : (0:ℝ) ≤ 2))
      (show 0 ≤ I by linarith)) le_rfl).trans ?_
  rw [exp_neg,exp_log pos,exp_neg,exp_log (by positivity)]
  have ip' : 0 < I := by linarith
  exact le_of_eq (by field_simp; ring)

variable {U S H : Type} [Fintype U] [Fintype S] [Fintype H] [Nonempty H]
    [Fintype (Equiv.Perm H)] {b : ℕ}
    (P : ℕ → U → Serial S H b) (A : ∀ j s, Serial.Charges (P j s))
    (F : ℕ → U → Z S H (Fin b) → U) (s₀ : U) (V : H → U → ℝ)

theorem simultaneous (J : U → H → Finset H) (M : H × H → U → ℝ)
    (T : ℕ) (d γ : ℝ) (tp : 0 < T) (dp : 0 < d)
    (zero : ∀ i, M i s₀ = 0) (start : ∀ x, V x s₀ = 0)
    (upd : ∀ j < T, ∀ s, ¬bad M (fun _ => γ) s → ∀ i z,
      M i (F j s z) - M i s = (P j s).diff (J s) (Fintype.card H) i z)
    (deg : ∀ j < T, ∀ s, ¬bad M (fun _ => γ) s → ∀ z, 0 < (Serial.outer P j s).p z →
      ∀ x, ((unionAt z.2 x).card : ℝ) ≤ d)
    (track : Serial.Tracks P F M (fun _ => γ) V A T)
    (margin : (2*d/Fintype.card H)*√(2*T*log (8*(Fintype.card (H × H) : ℝ))) ≤ γ) :
    ∃ s, safeTrace (Serial.outer P) F M (fun _ => γ) s₀ T s ∧
      ∀ x, V x s < log (4*Fintype.card H) := by
  let n := (Fintype.card H : ℝ)
  have np : 0 < n := by unfold n; exact_mod_cast (Fintype.card_pos (α := H))
  let c := 2*d/n
  have cp : 0 < c := by unfold c; positivity
  have gp : 0 ≤ γ := le_trans (mul_nonneg cp.le (sqrt_nonneg _)) margin
  have ip : (1:ℝ) ≤ Fintype.card (H × H) := by
    exact_mod_cast (show 1 ≤ Fintype.card (H × H) from Fintype.card_pos)
  exact Serial.safeBoth P A F M (fun _ => γ) s₀ V T c γ (γ/(T*c^2)) (log (4*n)) cp
    (by positivity) (Serial.controlPairs P F J M T n d γ np upd deg)
    (fun i => by simp [zero]) start track
    ((numeric T _ n c γ tp ip np cp margin).trans_lt (by norm_num))

omit [Fintype H] [Nonempty H] [Fintype (Equiv.Perm H)] in
theorem intersection [DecidableEq H] (A B X Y : Finset H) (n a : ℕ)
    (size : (A ∪ B).card ≤ n) (da : 9*n + 10*a ≤ 10*A.card)
    (db : 9*n + 10*a ≤ 10*B.card) (dx : X.card ≤ a) (dy : Y.card ≤ a) :
    4*n ≤ 5*((A \ X) ∩ (B \ Y)).card := by
  have h := card_union_add_card_inter (A \ X) (B \ Y)
  have le := (card_le_card (union_subset_union (sdiff_subset (t := X)) (sdiff_subset (t := Y)))).trans size
  have l := le_card_sdiff (t := A) (s := X)
  have r := le_card_sdiff (t := B) (s := Y)
  omega
end
end StarMargin

namespace StarMargin
open Finset StarEarly SimpleGraph
open scoped Classical
noncomputable section
variable {n d : ℕ}

def loss (R : Fin n → Finset (Fin n)) (S : Finset ℕ)
    (C : ℕ → SimpleGraph (Fin n)) (x : Fin n) :=
  R x ∪ S.biUnion fun i => line (C i) x

def remRow (G : SimpleGraph (Fin n)) (R : Fin n → Finset (Fin n))
    (S : Finset ℕ) (C : ℕ → SimpleGraph (Fin n)) (x : Fin n) :=
  G.neighborFinset x \ loss R S C x

theorem residual (G : SimpleGraph (Fin n)) (T : (i : ℕ) → SimpleGraph (Fin i))
    (S : Finset ℕ) (sub : S ⊆ Icc 2 n)
    (data : ∀ i ∈ S, (T i).IsTree ∧ (T i).maxDegree ≤ d)
    (hd : 3 ≤ d) (hn : (200000*d)^2 ≤ n)
    (η p : ℝ) (ep : 0 < η) (eu : η ≤ 1/1000) (pu : p ≤ 1/10)
    (reg : ∀ x, |(G.degree x : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n)
    (R : Fin n → Finset (Fin n)) (sym : ∀ x y, x ∈ R y → y ∈ R x)
    (r m : ℕ) (bc : ∀ x, (R x).card ≤ r) (room : 10000*(r+m*d) ≤ n)
    (eps : ((r+m*d : ℕ) : ℝ) ≤ η*n) :
    ∃ C : ℕ → SimpleGraph (Fin n),
      (∀ i ∈ front S n m, (∃ f : Fin i ↪ Fin n, C i = (T i).map f) ∧
        C i ≤ G ∧ ∀ x y, (C i).Adj x y → x ∉ R y) ∧
      (∀ i ∈ front S n m, ∀ j ∈ front S n m, i ≠ j →
        Disjoint (C i).edgeSet (C j).edgeSet) ∧
      (∀ i ∈ S, i ∉ front S n m → i + m ≤ n) ∧
      (∀ x, (loss R (front S n m) C x).card ≤ r+m*d) ∧
      ∀ x y, 4/5 ≤ (((remRow G R (front S n m) C x ∩
        remRow G R (front S n m) C y).card : ℝ)/n) := by
  obtain ⟨C,pack,dis,cost,gap⟩ := frontPack G T S sub data hd hn η p ep eu pu reg
    R sym r m bc room
  have bd (x) : (loss R (front S n m) C x).card ≤ r+m*d :=
    (card_union_le _ _).trans (Nat.add_le_add (bc x) (cost x))
  have pos : 0 < n := by nlinarith
  have nn : (0:ℝ) < n := by exact_mod_cast pos
  have cap (x) : 9*n + 10*(r+m*d) ≤ 10*(G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]
    have h : 0 ≤ 1/10 - p + η/2 - η^2 := by nlinarith
    have g := mul_nonneg h nn.le
    have u := (abs_le.mp (reg x)).1
    exact_mod_cast (show 9*(n:ℝ) + 10*((r+m*d : ℕ) : ℝ) ≤ 10*G.degree x by linarith)
  refine ⟨C,pack,dis,gap,bd,?_⟩
  intro x y
  have h := intersection (G.neighborFinset x) (G.neighborFinset y) _ _ n _ (by simpa using card_le_univ (G.neighborFinset x ∪ G.neighborFinset y)) (cap x) (cap y) (bd x) (bd y)
  rw [le_div_iff₀ nn]
  unfold remRow
  have z := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at z
  linarith

theorem scale (q d n : ℕ) (hq : 20000 ≤ q) (hd : 3 ≤ d) (big : 2*(q*d) ≤ n)
    (η : ℝ) (ep : 2 ≤ η*q) (r : ℕ) (res : q*r ≤ n) :
    let m := n/(q*d)
    0 < m ∧ n ≤ 2*(q*d)*m ∧ 10000*(r+m*d) ≤ n ∧ ((r+m*d : ℕ) : ℝ) ≤ η*n := by
  let m := n/(q*d)
  have h : 0 < q*d := by positivity
  have up : q*(m*d) ≤ n := by
    rw [show q*(m*d) = m*(q*d) by ring]
    exact Nat.div_mul_le_self _ _
  have low : n < (m+1)*(q*d) := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at low
  have a : q*(r+m*d) ≤ 2*n := by rw [mul_add];omega
  have b := Nat.mul_le_mul_right (r+m*d) hq
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  change 0 < m ∧ n ≤ 2*(q*d)*m ∧ 10000*(r+m*d) ≤ n ∧ ((r+m*d : ℕ) : ℝ) ≤ η*n
  refine ⟨Nat.div_pos (by omega) h,by nlinarith,by omega,?_⟩
  apply le_of_mul_le_mul_left _ qp
  have zz : (q:ℝ)*((r+m*d : ℕ) : ℝ) ≤ 2*n := by exact_mod_cast a
  linarith [mul_le_mul_of_nonneg_right ep (Nat.cast_nonneg (α := ℝ) n)]
end
end StarMargin

namespace StarConvert
open Finset StarFive StarClock StarState
open scoped Classical
noncomputable section
variable {H : Type} {n d K l q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin n}
    (a : Calendar p d K (range l) (q+1)) (fi : Set.InjOn f ↑(range l))

theorem closed (j : ℕ) (hj : j ≤ q+1) (i : ℕ) (hi : i ∈ a.past j) (ne : i ≠ 0) :
    p i ∈ a.past j := by
  induction j with
  | zero => simp [a.start] at hi
  | succ j ih =>
    rw [a.advance j hj] at hi ⊢
    rcases mem_union.mp hi with h|h
    · exact mem_union_left _ (ih (by omega) h)
    by_cases e : i = a.root j
    · subst i; exact mem_union_left _ (((a.valid j hj).ext ne).1)
    exact mem_union_right _ (((a.valid j hj).inner i h e).1)

def block (j : ℕ) := a.block (min j q)
theorem piece (j : ℕ) : Piece p (a.past (min j q)) (block a j) (a.root (min j q)) :=
  a.valid _ (Nat.lt_succ_of_le (min_le_right _ _))

theorem sub (j : ℕ) : block a j ⊆ range l :=
  (a.enters (Nat.lt_succ_of_le (min_le_right j q))).trans (a.bound (by omega))

def label (j : ℕ) : Fin (block a j).card ↪ Fin n where
  toFun i := f (idx (block a j) i)
  inj' := by
    intro x y h
    exact Fin.ext (idx_inj _ (mem_range.mpr x.isLt) (mem_range.mpr y.isLt)
      (fi (sub a j (idx_mem _ x.isLt)) (sub a j (idx_mem _ y.isLt)) h))

theorem labels (j : ℕ) (hj : j < q+1) :
    univ.image (label a fi j) = (a.block j).image f := by
  rw [← show block a j = a.block j by simp [block,min_eq_left (show j ≤ q by omega)]]
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,idx_mem _ i.isLt,rfl⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨⟨_,rank_mem hi⟩,mem_univ _,congrArg f (undo hi)⟩

def realBook (J : H → Finset H) (W : Finset H) (x₀ : H)
    (fit : l ≤ n) (room : l < W.card) : Book H n where
  J := J
  start := (0,W,fun _ => x₀)
  zero := rfl
  len := q+1
  fit := a.steps.trans (by simpa using fit)
  past j := (a.past j).image f
  empty := by simp [a.start]
  L j := (block a j).card
  b := label a fi
  ord j := (piece a j).order
  parent j := if a.root j = 0 then none else some (f (p (a.root j)))
  active j _ := card_pos.mpr ⟨_,(piece a j).root⟩
  fresh := by
    intro j hj
    rw [labels a fi j hj]
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨i,hi,rfl⟩ := mem_image.mp u
    obtain ⟨l,hl,e⟩ := mem_image.mp v
    have h := fi (a.bound hj (a.enters hj hl)) (a.bound hj.le hi) e
    exact disjoint_left.mp (a.valid j hj).dis hi (h ▸ hl)
  next := by
    intro j hj
    rw [labels a fi j hj,a.advance j hj,image_union]
  ext := by
    intro j hj x e
    split at e
    · contradiction
    rename_i nz
    exact mem_image.mpr ⟨_,((a.valid j hj).ext nz).1,Option.some.inj e⟩
  room := by
    change ((a.past (q+1)).image f).card < W.card
    rw [a.finish,card_image_of_injOn fi,card_range]
    exact room
  E j x y := ∃ i ∈ a.past j, i ≠ 0 ∧ f (p i) = x ∧ f i = y
  init := by simp [a.start]
  ends := by
    rintro j hj x y ⟨i,hi,nz,rfl,rfl⟩
    exact ⟨mem_image_of_mem f (closed a j hj i hi nz),mem_image_of_mem f hi⟩
  cover := by
    rintro j hj x y ⟨i,hi,nz,rfl,rfl⟩
    rw [a.advance j hj] at hi
    rcases mem_union.mp hi with old|h
    · exact .inl ⟨i,old,nz,rfl,rfl⟩
    right
    have eq : min j q = j := min_eq_left (by omega)
    have hb : i ∈ block a j := by simpa [block,eq] using h
    let z : Fin (block a j).card := ⟨_,rank_mem hb⟩
    have iz : idx (block a j) z = i := undo hb
    have y : f i = label a fi j z := congrArg f iz.symm
    by_cases zero : z.val = 0
    · have fst := (piece a j).first
      rw [eq] at fst
      have e : i = a.root j := iz.symm.trans (by rw [zero,fst])
      refine .inr ⟨z,zero,?_,y⟩
      simp [← e,nz]
    have pos := Nat.pos_of_ne_zero zero
    obtain ⟨le,pa⟩ := (piece a j).parent _ pos z.isLt
    rw [iz] at pa
    exact .inl ⟨z,⟨_,le.trans z.isLt⟩,pos,rfl,congrArg f pa.symm,y⟩

end
end StarConvert

namespace StarConvert
open Finset StarFive StarClock StarState StarSurvival StarStop
open scoped Classical
noncomputable section
variable {H : Type} [Fintype H] {n d K l q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin n}
    (a : Calendar p d K (range l) (q+1)) (fi : Set.InjOn f ↑(range l))
    (J : H → Finset H) (W : Finset H) (x₀ : H) (fit : l ≤ n) (room : l < W.card)

theorem runTree (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (u : Listing G B l f p) (full : (range l).image f = B)
    (sym : ∀ x y, x ∈ J y → y ∈ J x)
    (r : Bounds) :
    let c := realBook a fi J W x₀ fit room
    ∀ s, c.Reach r (q+1) s →
    (∃ i < q+1, c.Reach r i s ∧ c.Valid i s ∧ ¬ c.Enabled r i s) ∨
    (Set.InjOn s.2.2 ↑B ∧ (∀ x ∈ B, s.2.2 x ∈ W) ∧ (pool s).card + l = W.card ∧
      ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → s.2.2 y ∈ J (s.2.2 x)) := by
  intro c s h
  rcases c.support r (q+1) s h with v|bad
  · right
    have eq : c.past (q+1) = B := by
      change (a.past (q+1)).image f = B
      rwa [a.finish]
    have size : B.card = l := by rw [← full,card_image_of_injOn fi,card_range]
    refine ⟨by rw [← eq]; exact v.2.1,?_,?_,?_⟩
    · rw [← eq]; exact v.2.2.2.2.2.1
    · have cnt := v.2.2.2.1
      rw [eq,size] at cnt
      exact cnt
    have edge (i j : ℕ) (ij : i < j) (jl : j < l) (e : G.Adj (f i) (f j)) :
        s.2.2 (f j) ∈ J (s.2.2 (f i)) := by
      have z := ((u.parent j jl (by omega)).2 i ij).mp e
      exact v.2.2.2.2.2.2 (f i) (f j)
        ⟨j,by rw [a.finish];exact mem_range.mpr jl,by omega,congrArg f z.symm,rfl⟩
    intro x hx y hy hxy
    rw [← full] at hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rcases lt_trichotomy i j with lt|e|lt
    · exact edge i j lt (mem_range.mp hj) hxy
    · exact (hxy.ne (congrArg f e)).elim
    exact sym _ _ (edge j i lt (mem_range.mp hi) hxy.symm)
  exact .inl bad

theorem compileTree (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (tree : G.IsTree) (linked : Linked G B) (ne : B.Nonempty) (deg : G.maxDegree ≤ d)
    (K : ℕ) (space : B.card < W.card)
    (sym : ∀ x y, x ∈ J y → y ∈ J x) :
    ∃ c : Book H n, c.J = J ∧ pool c.start = W ∧ (c.len-1)*K < B.card ∧ c.past c.len = B ∧ (∀ i < c.len, c.L i ≤ 1+d*K) ∧
      (∀ r s, c.Reach r c.len s →
        (∃ i < c.len, c.Reach r i s ∧ c.Valid i s ∧ ¬ c.Enabled r i s) ∨
        (Set.InjOn s.2.2 ↑B ∧ (∀ x ∈ B, s.2.2 x ∈ W) ∧ (pool s).card + B.card = W.card ∧
          ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → s.2.2 y ∈ J (s.2.2 x))) := by
  obtain ⟨f,p,q,u,full,⟨a⟩,steps⟩ := program tree linked ne deg K
  have size : B.card ≤ n := by simpa using card_le_univ B
  let c := realBook a u.inj J W (Classical.choose (card_pos.mp (Nat.zero_lt_of_lt space))) size space
  refine ⟨c,rfl,rfl,steps,?_,?_,?_⟩
  · change (a.past (q+1)).image f = B
    rwa [a.finish]
  · intro j _
    exact a.high (min j q) (Nat.lt_succ_of_le (min_le_right _ _))
  · exact fun r => runTree a u.inj J W _ size space G B u full sym r

end
end StarConvert

namespace StarGate
open StarSurvival StarState StarLocal StarHost StarPrefix StarClock Finset Real
open scoped Classical
noncomputable section
/-- The old uniform scalar barrier cannot use a width as large as the free fraction. -/
theorem barrier (β α u a e : ℝ) (hp : 0 < β) (hb : β ≤ 1)
    (ha : 0 < α) (wide : α ≤ u) (pa : 0 ≤ a) (pe : 0 ≤ e) :
    2 ≤ exp (2/(β*α)) * (a + (e+2*u)/(β*α)) := by
  have p := mul_pos hp ha
  have z : 2 ≤ (e+2*u)/(β*α) := (le_div_iff₀ p).mpr (by nlinarith)
  have r : 1 ≤ exp (2/(β*α)) := one_le_exp_iff.mpr (by positivity)
  exact (show 2 ≤ a + (e+2*u)/(β*α) by linarith).trans
    (le_mul_of_one_le_left (by linarith) r)

variable {H S U : Type} [Fintype S] [Fintype H] [Fintype (Equiv.Perm H)] {b l : ℕ}

theorem enable (m d : ℕ) (n γ Bm C : ℝ) (hn : 0 < n)
    (J : ℕ → H → Finset H) (p : ℕ → Serial S H b)
    (z : ℕ → Z S H (Fin b)) (x r : ℕ → ℝ) (M : H × H → ℕ → ℝ)
    (irr : ∀ j < m, ∀ a, a ∉ J j a)
    (rateEq : ∀ j < m, x j = (p j).rate)
    (rate : ∀ j < m, 0 ≤ x j ∧ 2*x j ≤ 1)
    (one : r 0 = 1) (upd : ∀ j < m, r (j+1) = r j*(1-x j))
    (P : ℕ → Fin b → Finset U) (g : ℕ → Fin b → U → H)
    (E : ℕ → Fin b → U → Finset U) (res : ℕ → H → Finset H)
    (inj : ∀ j < m, ∀ t, Set.InjOn (g j t) ↑(P j t))
    (deg : ∀ j < m, ∀ t i, i ∈ P j t → (E j t i).card ≤ d)
    (cover : ∀ a, ∀ j < m, ((J j a \ unionAt (z j).2 a) \ J (j+1) a) ⊆
      (res j a ∪ univ.biUnion fun t => links (P j t) (g j t) (E j t) a))
    (hits : ∀ a, ∑ j ∈ range m, ∑ t, flagged (P j t) (g j t) a ≤ Bm)
    (other : ∀ a, ∑ j ∈ range m, ((res j a).card : ℝ) ≤ C)
    (track : ∀ i j, j < m → M i (j+1) - M i j = (p j).diff (J j) n i (z j))
    (noise : ∀ i j, j ≤ m → |M i j| ≤ γ)
    (start : ∀ a y, 4/5 ≤ ((J 0 a ∩ J 0 y).card : ℝ)/n)
    (c : Book H l) (a : Bounds) (j : ℕ) (s : State l H)
    (hj : j < c.len) (v : c.Valid j s) (eq : c.J = J m)
    (sym : ∀ x y, y ∈ J m x ↔ x ∈ J m y)
    (D β u B : ℝ) (k : ℕ) (db : 0 < β) (low : β ≤ D-(u+B))
    (base : H → ℝ) (degree : ∀ i, |base i - D| ≤ u)
    (budget : (k : ℝ) ≤ (4/5*(r m)^2 - ∑ i ∈ range m, (x i)^2 -
      2*(C+d*Bm)/n - 2*γ - B)*(pool s).card)
    (single : ∀ i, |frac (pool s) (J m i) - base i| ≤ B)
    (pair : ∀ i y, |frac (pool s) (J m i ∩ J m y) -
      ((J m i ∩ J m y).card : ℝ)/n| ≤ B)
    (half : 2*(c.L j : ℝ) ≤ size (pool s))
    (atom : 1/β ≤ a.A) (dens : a.D ≤ D)
    (small : StarEdge.pairs (c.L j)*(1/(β*size (pool s))) ≤ 1/2)
    (costs : ∀ w : Window (pool s), w.N = nearGraph (pool s) (J m) →
      w.D = D → w.θ = u+B → w.β = β → w.k = k →
      w.bill (c.ord j) (if c.parent j = none then 0 else 1/w.β^2) ≤ a.B j ∧
      fee w (c.ord j)*size (pool s)^2 ≤ a.F j) :
    c.Enabled a j s := by
  have total (y) := connectorTotal m d J z P g E res y Bm C inj deg
    (cover y) (hits y) (other y)
  have pp := lt_of_le_of_lt (Nat.cast_nonneg (α := ℝ) _) (c.spare hj v)
  have pos : 0 < ((pool s).card : ℝ) := by simpa [size] using pp
  obtain ⟨⟨w,nw,dw,tw,bw,kw⟩,ok⟩ := Serial.window m n γ (C+d*Bm) hn J p z x r M
    irr rateEq rate one upd total track noise start (pool s) sym D β u B k pos db low
    base degree budget single pair
  have zsmall : StarEdge.pairs (c.L j)*w.r ≤ 1/2 := by rw [Window.r,bw]; exact small
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (pool s).card by exact_mod_cast pos)
  let y : c.Cell j s := ⟨w,by rw [eq,nw],⟨i,hi⟩,by rw [bw,eq];exact ok,
    dw.symm ▸ a.dp.trans_le dens,zsmall.trans_lt (by norm_num)⟩
  have cap := costs w nw dw tw bw kw
  refine ⟨hj,v,y,half,?_,zsmall,cap.1,?_,cap.2⟩
  · change w.r ≤ _
    rw [Window.r,bw,← div_div]
    exact div_le_div_of_nonneg_right atom pp.le
  · change a.D ≤ w.D
    rwa [dw]
end
end StarGate
