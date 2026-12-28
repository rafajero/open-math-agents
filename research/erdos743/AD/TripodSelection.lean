import FormalConjectures.ErdosProblems.«743»

/-!
# Tripod packings with a common leaf — row selection and edge accounting

Rafael Jerônimo de Lima e Silva and OpenAI Codex.
In the setting of the Gyárfás–Lehel tree packing problem, these lemmas
verify separation bounds, six finite route identities, median cuts, and a
joint choice of center, cut endpoint and donor. The final packing criterion
in AD81 assumes injections and an owner for each used edge. The geometric
construction and its realization are separate obligations.

Background: Zaks, the path construction in open-math-agents PR 381951
(@Brian-Otten), @mariabitsch, Claude Opus 5.5 and PR 38891. The edge owner
criterion uses the formal-conjectures definition of Erdos743.IsPacking.
-/

namespace E743.AD79

-- A label is dangerous if its distance from the target interval is small.
def Hits (s t : ℕ) : Prop := t ≤ s+6 ∧ s ≤ t+13

theorem smallSafe {s t : ℕ} (hs : s≤31) (ht : 40≤t) : ¬ Hits s t := by
  unfold Hits
  omega

theorem uniqueSide {s x y : ℕ} (gap : x+20≤y)
    (hx : Hits s x) (hy : Hits s y) : False := by
  unfold Hits at *
  omega

theorem crossSide {s m a k : ℕ} (gap : a+k+35 ≤ m)
    (ha : Hits s (m-a)) (hk : Hits s k) : False := by
  unfold Hits at *
  omega

def Blocked (m s t : ℕ) : Prop := Hits s t ∨ Hits s (m-t)

theorem atMostOne {s m x y : ℕ} (sep : x+20≤y) (room : x+y+35 ≤ m)
    (hx : Blocked m s x) (hy : Blocked m s y) : False := by
  unfold Blocked Hits at *
  omega

theorem oneOutside {x y z : ℕ} (s : ℕ)
    (hx : 35≤x) (hxy : x+20≤y) (hyz : y+20≤z) :
    let M := x+y+z
    (¬ Blocked M s x ∧ ¬ Blocked M s y) ∨
    (¬ Blocked M s x ∧ ¬ Blocked M s z) ∨
    (¬ Blocked M s y ∧ ¬ Blocked M s z) := by
  let M := x+y+z
  have h1 := atMostOne (s:=s) (m:=M) hxy (by unfold M; omega)
  have h2 := atMostOne (s:=s) (m:=M) hyz (by unfold M; omega)
  have h3 := atMostOne (s:=s) (m:=M) (x:=x) (y:=z)
      (by omega) (by unfold M; omega)
  change (¬ Blocked M s x ∧ ¬ Blocked M s y) ∨
    (¬ Blocked M s x ∧ ¬ Blocked M s z) ∨
    (¬ Blocked M s y ∧ ¬ Blocked M s z)
  tauto

def Rank (n z j : ℕ) : Prop :=
  z/2+1≤j ∧ j≤z/2+3 ∨ n+1≤j+z/2 ∧ j+z/2≤n+2

theorem routeOutside {n z j : ℕ} (lo : 34≤z) (hi : z+31≤n)
    (hj : Rank n z j) : 18≤j ∧ j+15≤n := by
  unfold Rank at hj
  omega

theorem clash {n s z j t : ℕ} (hs : s<n) (hi : z+31≤n)
    (ht : t≤z+1) (hu : z≤t+8) (hj : Rank n z j) (hsj : Rank n s j) :
    Hits s t := by
  unfold Rank at *
  unfold Hits
  omega

def SimpleRank (n z j : ℕ) : Prop := j=z/2+2 ∨ j+z/2=n+1

theorem extendedClash {n s z j t : ℕ} (hs : s<n) (hi : z+31≤n)
    (ht : t≤z+2) (hu : z≤t+8) (hj : SimpleRank n z j)
    (hsj : SimpleRank n s j) : Hits s t := by
  unfold SimpleRank at *
  unfold Hits
  omega

theorem longerList {a b k n r : ℕ} (hs : a+b+k+4=n)
    (hk : 40≤k) (hr : r≤1) :
    n-3+r-(a+b+1+r)=k ∧ a+b+1+r < n-3+r-18 := by omega

theorem disjoint {b k v u : ℕ} (hb : 40≤b)
    (hv : b+k≤v) (hu : u≤k+8) : u+32≤v := by omega

theorem cutStable {n a b k d : ℕ} (sum : a+b+k+4=n) (hk : 35≤k)
    (hd : d≤18) : a+b+1<n-3-d ∧ (n-3)-(a+b+1)=k := by omega













end E743.AD79

namespace E743.AD80

def idx (c : ℕ) : ℕ := if c ≤ 8 then 0 else max 1 ((c - 2) / 8)
def gate (r : ℕ) : ℕ := if r = 0 then 12 else 11 + 8 * r

theorem slack {a c b n d : ℕ} (ha : 1 ≤ a) (hcb : c ≤ b)
    (hs : a + c + b = n) (hn : n = 3 * d + 4) (hd : 61 ≤ d)
    (oddD : d % 2 = 1) : 12 * idx c + 55 ≤ n := by
  have bound : 16 * idx c + 5 ≤ n := by
    unfold idx
    rw [max_def]
    split_ifs <;> omega
  have casesN : n = 187 ∨ n = 193 ∨ n = 199 ∨ n ≥ 205 := by omega
  rcases casesN with e | e | e | e <;> omega

theorem descent {n r h : ℕ} (he : 12 * r + 55 ≤ n)
    (hh : 7 ≤ h) (large : n < 24 * r + 6) :
    (3 ≤ r ∧ 19 ≤ h ∧ 12 * (r - 2) + 55 ≤ n - 24 ∧ 7 ≤ h - 12) ∨
    (2 ≤ r ∧ h + 7 ≤ 6 * r ∧ 12 * (r - 1) + 55 ≤ n - 12) := by
  omega

theorem gates {a c b d : ℕ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcb : c ≤ b) (hs : a + c + b = 3 * d + 4) (hd : 41 ≤ d) :
    gate (idx c) ≤ c + b ∧ (gate (idx c) ≤ c + a ∨ a ≤ 8 ∨ (a = 9 ∧ c = 9)) := by
  unfold gate idx
  simp only [max_def]
  split_ifs <;> omega

theorem tailBound {a d v : ℕ} (ha : a ≤ 9) (hd : 47 ≤ d)
    (h : 3 * d + 3 ≤ v + 5 * (a - 1)) : 2 * d + 8 < v := by
  omega

theorem medianCut {a c b d : ℕ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcb : c ≤ b) (hs : a + c + b = 3 * d + 4) (hd : 41 ≤ d)
    (W : ℕ → ℕ) (inj : Set.InjOn W (Set.Iio (3 * d + 4)))
    (tail : (a ≤ 8 ∨ (a = 9 ∧ c = 9)) → 2 * d + 8 < W (c + b)) :
    ∃ i, (i = c + b ∨ i = c + a) ∧ gate (idx c) ≤ i ∧
      i < 3 * d + 4 ∧ W i ≠ 2 * d + 8 := by
  obtain ⟨g, alt⟩ := gates ha hac hcb hs hd
  by_cases hit : W (c + b) = 2 * d + 8
  · have big : ¬ (a ≤ 8 ∨ (a = 9 ∧ c = 9)) := by
      intro h
      have ht := tail h
      omega
    refine ⟨c + a, Or.inr rfl, by omega, by omega, ?_⟩
    intro e
    have he : c + a = c + b :=
      inj (show c + a < 3 * d + 4 by omega)
        (show c + b < 3 * d + 4 by omega) (e.trans hit.symm)
    omega
  · exact ⟨c + b, Or.inl rfl, g, by omega, hit⟩

def pos (t : ℕ) : ℕ := if t % 2 = 0 then t + 8 else t

theorem posInj : Function.Injective pos := by
  intro a b h
  unfold pos at h
  split_ifs at h <;> omega

theorem chooseTip (k V : ℕ) (hk : 1 ≤ k) :
    pos k ≠ V ∨ pos (k - 1) ≠ V := by
  by_cases h : pos k = V
  · right
    intro e
    have z := posInj (h.trans e.symm)
    omega
  · exact Or.inl h

end E743.AD80

namespace E743.AD81

def pairs (P : List ℕ) : List (ℕ × ℕ) :=
  (P.zip P.tail).map fun e => (min e.1 e.2, max e.1 e.2)

def trade (v : ℕ) (before after : List (List ℕ)) : Prop :=
  List.Perm ((0, 1) :: before.flatMap pairs) ((0, v) :: after.flatMap pairs)

instance (v : ℕ) (a b : List (List ℕ)) : Decidable (trade v a b) := by
  unfold trade
  infer_instance


set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem route129_1 : trade 129
    [[127,3,129,1,131],[135,2,133,0,131],[131,2,129,0,127]]
    [[127,0,133,2,129],[135,2,131,0,1],[131,1,129,3,127]] := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem route129_2 : trade 129
    [[123,3,125,1,127],[131,2,129,0,127],[127,2,125,0,123]]
    [[123,3,125,2,129],[131,2,127,0,1],[127,1,125,0,123]] := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem route129_3 : trade 129
    [[127,7,129,5,131,3,133,1,135],[143,6,141,4,139,2,137,0,135],[135,6,133,4,131,2,129,0,127]]
    [[127,0,135,1,133,3,131,5,129],[143,6,141,4,139,2,137,0,1],[135,6,133,4,131,2,129,7,127]] := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem route130_1 : trade 130
    [[128,2,130,0,132],[136,3,134,1,132],[132,3,130,1,128]]
    [[128,1,134,3,130],[136,3,132,0,1],[132,1,130,2,128]] := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem route130_2 : trade 130
    [[128,2,130,0,132],[132,2,134,0,136],[136,3,134,1,132]]
    [[128,2,134,0,1],[132,1,134,3,136],[136,0,132,2,130]] := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem route130_3 : trade 130
    [[116,6,118,4,120,2,122,0,124],[124,6,126,4,128,2,130,0,132],[132,7,130,5,128,3,126,1,124]]
    [[116,6,118,4,120,2,122,0,1],[124,6,126,4,128,2,130,7,132],[132,0,124,1,126,3,128,5,130]] := by decide

theorem transport {v : ℕ} {a b : List (List ℕ)} (h : trade v a b)
    {α : Type} (f : ℕ × ℕ → α) :
    List.Perm (f (0, 1) :: (a.flatMap pairs).map f)
      (f (0, v) :: (b.flatMap pairs).map f) := by
  unfold trade at h
  exact h.map f

theorem contact {t q g r : ℕ}
    (h₁ : t / 2 ≤ g) (h₂ : g ≤ t / 2 + 7)
    (h₃ : q ≤ g + 1) (h₄ : g ≤ q + 5) (hr : r / 2 = q) :
    t ≤ r + 11 ∧ r ≤ t + 17 := by omega

theorem close {t s q : ℕ}
    (ht : t / 2 ≤ q + 5) (ht' : q ≤ t / 2 + 8)
    (hs : s / 2 ≤ q + 5) (hs' : q ≤ s / 2 + 8) :
    t ≤ s + 27 ∧ s ≤ t + 27 := by omega

theorem donorGap {u v : ℕ} (h : u ≤ 29) (w : v ≤ u + 8) :
    v / 2 + 2 < 21 := by omega

theorem tinyGap {n v u : ℕ} (evenN : n % 2 = 0)
    (hv : v + 34 ≤ n) (hu : n ≤ u + 30) :
    v / 2 + 3 < u / 2 + 2 := by omega

def doubleBlock {ι : Type} (used : ι → ℕ → Prop) (r : ℕ) : Prop :=
  ∀ i, used i (2 * r) ∧ used i (2 * r + 1)

theorem chooseJoint {ι : Type} (used : ι → ℕ → Prop)
    (unique : ∀ a b, doubleBlock used a → doubleBlock used b → a = b)
    {p q : ℕ} (ne : p ≠ q) :
    ∃ i r, (r = p ∨ r = q) ∧ (¬ used i (2 * r) ∨ ¬ used i (2 * r + 1)) := by
  classical
  by_contra hn
  have aux : ∀ r, r = p ∨ r = q → doubleBlock used r := by
    intro r hr i
    constructor
    · by_contra h
      exact hn ⟨i, r, hr, Or.inl h⟩
    · by_contra h
      exact hn ⟨i, r, hr, Or.inr h⟩
  exact ne (unique p q (aux p (Or.inl rfl)) (aux q (Or.inr rfl)))

theorem constantOnReach {α : Type} (R : α → α → Prop) (b : α → Bool)
    (eqn : ∀ x y, R x y → b x = b y)
    {x y : α} (h : Relation.ReflTransGen R x y) : b x = b y := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (eqn _ _ step)


theorem freeComponent {α : Type} (R : α → α → Prop)
    (sym : ∀ x y, R x y → R y x) (Z : α → Prop) (x : α) :
    (∃ b : α → Bool, b x = true ∧ (∀ y, Z y → b y = false) ∧
      ∀ i j, R i j → b i = b j) ↔
      ∀ y, Relation.ReflTransGen R x y → ¬ Z y := by
  classical
  constructor
  · rintro ⟨b, hx, hz, he⟩ y h hzy
    have bad := constantOnReach R b he h
    simp [hx, hz y hzy] at bad
  · intro h
    refine ⟨fun y => decide (Relation.ReflTransGen R x y), ?_, ?_, ?_⟩
    · exact decide_eq_true Relation.ReflTransGen.refl
    · intro y hy
      exact decide_eq_false fun r => h y r hy
    · intro i j hij
      have eqv : Relation.ReflTransGen R x i ↔ Relation.ReflTransGen R x j :=
        ⟨fun a => a.tail hij, fun a => a.tail (sym i j hij)⟩
      simp only [eqv]

open SimpleGraph Erdos743

theorem packingOfOwners {n : ℕ} (T : (k : ℕ) → SimpleGraph (Fin k))
    (f : (k : Set.Icc 2 n) → Fin k → Fin n)
    (inj : ∀ k, Function.Injective (f k))
    (owner : Sym2 (Fin n) → ℕ)
    (owns : ∀ (k : Set.Icc 2 n) (e : Sym2 (Fin n)),
      e ∈ ((T k).map (f k)).edgeSet → owner e = k.val) :
    IsPacking n (Set.Icc 2 n) T := by
  refine ⟨f, inj, ?_⟩
  intro k l hkl
  rw [Set.disjoint_left]
  intro e hk hl
  exact (Nat.ne_of_lt hkl) ((owns k e hk).symm.trans (owns l e hl))

end E743.AD81

namespace E743.AD82

theorem margin {r n : ℕ} (hn : 215 ≤ n) (hr : 16 * r + 5 ≤ n) :
    12 * r + 55 ≤ n := by omega

theorem localCut {r c i t : ℕ} (hr : 4 ≤ r) (hc : c ≤ 36)
    (hi : 16 * r + 2 ≤ i) (ht : 10 ≤ t)
    (he : i + t ≤ 8 * r + 5 + c) : False := by omega

def reflected (n t : ℕ) : ℕ :=
  if t % 2 = 1 then t else if t + 8 < n then t + 8 else 2 * n - 1 - (t + 8)

theorem far {n t : ℕ} (ht : 38 ≤ t) (hm : t + 5 ≤ n) :
    38 ≤ reflected n t ∧ reflected n t < n := by
  unfold reflected
  split_ifs <;> omega

theorem reflectedType {n t : ℕ} (hn : n % 2 = 1)
    (ht : t + 5 ≤ n) :
    (reflected n t % 4 < 2 ↔ t % 4 < 2) := by
  unfold reflected
  split_ifs <;> omega

theorem outside {n v j : ℕ} (hn : 81 ≤ n) (hv : 38 ≤ v) (hs : v < n)
    (hj : j = v / 2 + 2 ∨ j + v / 2 = n + 1) :
    21 ≤ j ∧ j + 18 ≤ n := by omega

theorem avoidFour {α : Type} [DecidableEq α] (D : Finset α)
    (hc : 4 ≤ D.card) (V v u : α) :
    ∃ d ∈ D, d ≠ V ∧ d ≠ v ∧ d ≠ u := by
  classical
  by_contra! h
  have sub : D ⊆ ({V, v, u} : Finset α) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases a : d = V
    · exact Or.inl a
    by_cases b : d = v
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (h d hd a b))
  have h₁ := Finset.card_le_card sub
  have h₂ := Finset.card_insert_le V ({v, u} : Finset α)
  have h₃ := Finset.card_insert_le v ({u} : Finset α)
  rw [Finset.card_singleton] at h₃
  omega

theorem joint {n x y : ℕ} (H : ℕ → ℕ)
    (hi : Set.InjOn H (Set.Iio n)) (hx : 1 ≤ x) (hy : x ≤ y)
    (hs : x + y + 1 < n) (V : ℕ) (good : x < y ∨ H x ≠ V)
    (D : Finset ℕ) (hd : 4 ≤ D.card) :
    ∃ a i d, (a = x ∨ a = y) ∧ (i = x + y ∨ i = x + y + 1) ∧
      H a ≠ V ∧ H i ≠ V ∧ H a ≠ H i ∧ d ∈ D ∧ d ≠ V ∧ d ≠ H a ∧ d ≠ H i := by
  have diff : ∀ a b : ℕ, a < b → b < n → H a ≠ H b := by
    intro a b hab hbn e
    exact (Nat.ne_of_lt hab) (hi (show a < n by omega) (show b < n by omega) e)
  have center : ∃ a, (a = x ∨ a = y) ∧ H a ≠ V := by
    by_cases e : H x = V
    · have lt : x < y := good.resolve_right (not_not.mpr e)
      exact ⟨y, Or.inr rfl, fun f => diff x y lt (by omega) (e.trans f.symm)⟩
    exact ⟨x, Or.inl rfl, e⟩
  have tip : ∃ i, (i = x + y ∨ i = x + y + 1) ∧ H i ≠ V := by
    by_cases e : H (x + y) = V
    · exact ⟨x + y + 1, Or.inr rfl, fun f =>
        diff (x + y) (x + y + 1) (by omega) hs (e.trans f.symm)⟩
    exact ⟨x + y, Or.inl rfl, e⟩
  obtain ⟨a, ha, ea⟩ := center
  obtain ⟨i, hi', ei⟩ := tip
  obtain ⟨d, hmem, e₁, e₂, e₃⟩ := avoidFour D hd V (H a) (H i)
  exact ⟨a, i, d, ha, hi', ea, ei, diff a i (by omega) (by omega), hmem, e₁, e₂, e₃⟩

end E743.AD82
