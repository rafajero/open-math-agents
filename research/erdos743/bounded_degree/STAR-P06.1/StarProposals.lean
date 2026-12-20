import StarBatch
/-! STAR-P06.1. Rafael Jerônimo de Lima e Silva with Codex.
Conditional internal edges of a block with a prescribed external parent. -/
namespace StarPrefix
open StarWalk StarLocal StarTree StarBatch Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ}
    (w : Window V) (o : Window.Order L) (v : V)
    (ρ : Law V) (rc : ∀ x, ρ.p x ≤ w.r) (small : StarEdge.pairs L*w.r < 1)

def cost (i : ℕ) :=
  w.r^2*(StarEdge.pairs L*w.r)/(1-StarEdge.pairs L*w.r) +
    (w.rel o (1/w.β^2) (o.par i) + w.θ/w.D)/vol w.N

def rate {L : ℕ} := 2*((L-1 : ℕ) : ℝ)/(w.D*size V^2)
def fee := 2*(∑ i ∈ indices L, cost w o i)

theorem anchored (hd : 0 < w.D) (hl : 0 < L) (x y : V)
    (ne : x ≠ y) (edge : y ∈ w.N x) :
    |StarEdge.mass (w.sample o v ρ rc small).p
      (fun a => ∃ i ∈ indices L, present o v x y i a) -
      rate (L := L) w| ≤ fee w o := by
  have d (u z : V) (h : u ≠ z) (t : z ∈ w.N u) (i : ℕ) (hi : i ∈ indices L) :
      |StarEdge.mass (w.sample o v ρ rc small).p (arc o v u z i) -
        1/(w.D * size V^2)| ≤ cost w o i :=
    StarBudget.directed w o v ρ (1/w.β^2) (w.seed ρ rc) rc small hd u z h t i
      (mem_range.mp (mem_erase.mp hi).2) (Nat.pos_of_ne_zero (mem_erase.mp hi).1)
  rw [exclusive o v x y _ ne (fun a ha => (w.support o v ρ rc small a ha).1)]
  have r := StarEdge.tree_total (indices L) _ _ (cost w o) w.D (size V) 0
    (d x y ne edge) (d y x ne.symm ((w.sym x y).mp edge)) le_rfl
  have n : (indices L).card = L-1 := by rw [indices,card_erase_of_mem (mem_range.mpr hl),card_range]
  rw [sub_zero,add_zero,n] at r
  exact r

def hit (x : V) (I : Finset V) (a : Tape L V) :=
  I.filter fun y => ∃ i ∈ indices L, present o v x y i a

theorem conditionedRow (hd : 0 < w.D) (hl : 0 < L) (x : V)
    (I : Finset V) (hx : x ∉ I) (sub : I ⊆ w.N x) :
    mean (w.sample o v ρ rc small) (fun a => charge I (hit o v x I a)) ≤
      I.card * (rate (L := L) w + fee w o) := by
  rw [row,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have hxy : x ≠ y := by rintro rfl; contradiction
  have b := (abs_le.mp (anchored w o v ρ rc small hd hl x y hxy (sub hy))).2
  have h : (fun a => y ∈ hit o v x I a) = (fun a => ∃ i ∈ indices L, present o v x y i a) := by
    funext a
    simp [hit,hy]
  rw [h,add_comm]
  exact sub_le_iff_le_add.mp b
end
end StarPrefix
/-! A parallel proposal round with different free sets and one common shuffle.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarPrefix
open StarWalk StarLocal StarTree StarBatch StarRun Finset
open scoped Classical
noncomputable section
variable {T S H : Type} [Fintype T] [Fintype S]

def independent (p : T → Law S) : Law (T → S) where
  p f := ∏ t, (p t).p (f t)
  pos f := prod_nonneg fun t _ => (p t).pos _
  total := by
    rw [← Fintype.prod_sum (fun t => (p t).p)]
    simp [Law.total]

theorem project (p : T → Law S) (i : T) (g : S → ℝ) :
    mean (independent p) (fun f => g (f i)) = mean (p i) g := by
  let F := fun t s => (p t).p s * (if t = i then g s else 1)
  calc
    _ = ∑ f : T → S, ∏ t, F t (f t) := by
      unfold mean
      refine sum_congr rfl fun f _ => ?_
      simp only [F,prod_mul_distrib,independent]
      simp
    _ = _ := by
      rw [← Fintype.prod_sum F,prod_eq_single i]
      · simp [F,mean]
      · intro t _ h
        simp [F,h,Law.total]
      · simp

variable [Fintype H]

structure Piece (H : Type) where
  W : Finset H
  L : ℕ
  hl : 0 < L
  w : Window W
  hd : 0 < w.D
  o : Window.Order L
  v : W
  ρ : Law W
  cap : ∀ x, ρ.p x ≤ w.r
  small : StarEdge.pairs L*w.r < 1

namespace Piece
variable (b : Piece H)
def law := b.w.sample b.o b.v b.ρ b.cap b.small
def ceiling := max 0 (rate (L := b.L) b.w + fee b.w b.o)

def graph (a : Tape b.L b.W) (x : H) : Finset H :=
  univ.filter fun y => ∃ hx : x ∈ b.W, ∃ hy : y ∈ b.W,
    (⟨y,hy⟩ : b.W) ∈ b.w.N ⟨x,hx⟩ ∧
      ∃ i ∈ indices b.L, present b.o b.v ⟨x,hx⟩ ⟨y,hy⟩ i a

def proposal := push b.law b.graph

theorem marginal (x y : H) (ne : x ≠ y) :
    StarEdge.mass b.proposal.p (fun G => y ∈ G x) ≤
      if x ∈ b.W ∧ y ∈ b.W then b.ceiling else 0 := by
  rw [mass_mean,proposal,pushmean,← mass_mean]
  by_cases h : x ∈ b.W ∧ y ∈ b.W
  · rw [if_pos h]
    let u : b.W := ⟨x,h.1⟩
    let z : b.W := ⟨y,h.2⟩
    by_cases e : z ∈ b.w.N u
    · have r := (abs_le.mp (anchored b.w b.o b.v b.ρ b.cap b.small b.hd b.hl u z
        (fun eq => ne (congrArg Subtype.val eq)) e)).2
      refine le_trans (StarEdge.mono b.law.pos ?_) (le_trans
        (sub_le_iff_le_add.mp r) ?_)
      · intro a ha
        obtain ⟨_,_,_,t⟩ := (mem_filter.mp ha).2
        exact t
      · rw [add_comm]; exact le_max_right _ _
    · have no (a : Tape b.L b.W) : y ∉ b.graph a x := by
        intro ha
        obtain ⟨_,_,t,_⟩ := (mem_filter.mp ha).2
        exact e t
      simp [StarEdge.mass,no,ceiling]
  · have no (a : Tape b.L b.W) : y ∉ b.graph a x := by
      intro ha
      obtain ⟨hx,hy,_⟩ := (mem_filter.mp ha).2
      exact h ⟨hx,hy⟩
    simp [StarEdge.mass,no,h]
end Piece

variable [Fintype (Equiv.Perm H)]
abbrev Draw (T H : Type) := T → H → Finset H
def kernelOf (b : T → Equiv.Perm H → Piece H) (σ : Equiv.Perm H) :=
  independent (fun t => (b t σ).proposal)
def removed (f : Draw T H) (x : H) := univ.biUnion (fun t => f t x)

omit [Fintype H] [Fintype (Equiv.Perm H)] in
theorem covered (f : Draw T H) (x y : H) :
    y ∈ removed f x ↔ ∃ t, y ∈ f t x := by simp [removed]

theorem proposals (b : T → Equiv.Perm H → Piece H) (A : T → Finset H)
    (c : T → ℝ) (inside : ∀ t σ x, x ∈ (b t σ).W → σ x ∈ A t)
    (cap : ∀ t σ, (b t σ).ceiling ≤ c t)
    (I : Finset H) (x : H) (hx : x ∉ I) :
    mean (StarMasks.permLaw H) (fun σ => mean (kernelOf b σ)
      (fun f => charge I (removed f x))) ≤
      I.card * (∑ t, weight (A t) (A t) * c t) := by
  have u := batch univ A A I x hx (kernelOf b) (fun _ f => removed f x)
    (fun t _ f => f t x) c (fun _ _ _ => 0)
    (by intro σ f y _ hy; obtain ⟨t,h⟩ := (covered f x y).mp hy; exact ⟨t,mem_univ _,h⟩)
  have h : ∀ t ∈ (univ : Finset T), ∀ σ y, y ∈ I →
      StarEdge.mass (kernelOf b σ).p (fun f => y ∈ f t x) ≤
        (if σ x ∈ A t ∧ σ y ∈ A t then c t else 0) + (0:ℝ) := by
    intro t _ σ y hy
    have ne : x ≠ y := by rintro rfl; contradiction
    rw [add_zero,mass_mean,kernelOf]
    refine le_trans (project (fun t => (b t σ).proposal) t (fun G => @ite ℝ (y ∈ G x) (Classical.propDecidable _) 1 0)).le ?_
    rw [← mass_mean]
    refine ((b t σ).marginal x y ne).trans ?_
    split
    · next a => rw [if_pos ⟨inside t σ x a.1,inside t σ y a.2⟩]; exact cap t σ
    · split
      · exact le_trans (le_max_left _ _) (cap t σ)
      · exact le_rfl
  simpa [mean] using u h

theorem paired (b : T → Equiv.Perm H → Piece H) (A : T → Finset H)
    (c : T → ℝ) (inside : ∀ t σ x, x ∈ (b t σ).W → σ x ∈ A t)
    (cap : ∀ t σ, (b t σ).ceiling ≤ c t)
    (J : H → Finset H) (a d : H) (irr : ∀ x, x ∉ J x) (n : ℝ) (hn : 0 < n) :
    let I := J a ∩ J d
    let r := ∑ t, weight (A t) (A t) * c t
    let p := joint (kernelOf b)
    let Z := fun z : Equiv.Perm H × Draw T H =>
      (charge I (removed z.2 a) + charge I (removed z.2 d))/n
    (mean p (fun z => Z z - mean p Z) = 0) ∧
    ∀ z : Equiv.Perm H × Draw T H, (I.card : ℝ)/n -
      (((J a \ removed z.2 a) ∩ (J d \ removed z.2 d)).card : ℝ)/n ≤
      2*r*((I.card : ℝ)/n) + (Z z - mean p Z) := by
  have left := proposals b A c inside cap (J a ∩ J d) a (fun h => irr a (mem_inter.mp h).1)
  have right := proposals b A c inside cap (J a ∩ J d) d (fun h => irr d (mem_inter.mp h).2)
  have h := StarBatch.step (kernelOf b) (J a) (J d)
    (fun _ f => removed f a) (fun _ f => removed f d) n
    (∑ t, weight (A t) (A t) * c t) 0 0 hn (by simpa using left) (by simpa using right)
  simpa only [add_zero,zero_div] using h
end
end StarPrefix
/-! Joint fluctuations of common neighborhoods for parallel internal proposals.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarPrefix
open StarWalk StarLocal StarBatch StarStop Finset
open scoped Classical
noncomputable section
variable {H S T : Type} [Fintype H] [Fintype S] [Fintype T] [Fintype (Equiv.Perm H)]

abbrev Outcome (T H : Type) := Equiv.Perm H × Draw T H

def bill (J : H → Finset H) (n : ℝ) (i : H × H) (z : Outcome T H) :=
  (charge (J i.1 ∩ J i.2) (removed z.2 i.1) +
   charge (J i.1 ∩ J i.2) (removed z.2 i.2))/n

omit [Fintype H] [Fintype (Equiv.Perm H)] in
theorem jump (J : H → Finset H) (n d : ℝ) (hn : 0 < n)
    (i : H × H) (z : Outcome T H)
    (deg : ∀ x, ((removed z.2 x).card : ℝ) ≤ d) :
    0 ≤ bill J n i z ∧ bill J n i z ≤ 2*d/n := by
  unfold bill charge
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hn.le⟩
  have h (x : H) : (((J i.1 ∩ J i.2) ∩ removed z.2 x).card : ℝ) ≤ d :=
    le_trans (by exact_mod_cast card_le_card (inter_subset_right :
      (J i.1 ∩ J i.2) ∩ removed z.2 x ⊆ removed z.2 x)) (deg x)
  rw [two_mul]
  exact add_le_add (h _) (h _)

omit [Fintype H] [Fintype (Equiv.Perm H)] in
theorem centerBound (p : Law S) (F : S → ℝ) (c : ℝ)
    (bounds : ∀ s, 0 < p.p s → 0 ≤ F s ∧ F s ≤ c) :
    ∀ s, 0 < p.p s → |F s - mean p F| ≤ c := by
  have lo : 0 ≤ mean p F := by
    apply sum_nonneg
    intro s _
    rcases (p.pos s).eq_or_lt with h|h
    · simp [← h]
    exact mul_nonneg h.le (bounds s h).1
  have hi : mean p F ≤ c := by
    refine le_trans ?_ (mean_const p c).le
    apply sum_le_sum
    intro s _
    rcases (p.pos s).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (bounds s h).2 h.le
  intro s hs
  obtain ⟨a,b⟩ := bounds s hs
  rw [abs_le]
  constructor <;> linarith

def kernelAt (B : ℕ → S → T → Equiv.Perm H → Piece H) (j : ℕ) (s : S) :=
  joint (kernelOf (B j s))

theorem simultaneous (B : ℕ → S → T → Equiv.Perm H → Piece H)
    (U : ℕ → S → Outcome T H → S) (J : S → H → Finset H)
    (M : H × H → S → ℝ) (s₀ : S) (m : ℕ) (n d γ : ℝ)
    (hm : 0 < m) (hn : 0 < n) (hd : 0 < d) (hg : 0 < γ)
    (init : ∀ i, M i s₀ = 0)
    (upd : ∀ j < m, ∀ s, ¬bad M (fun _ => γ) s → ∀ i z,
      M i (U j s z) - M i s =
        bill (J s) n i z - mean (kernelAt B j s) (bill (J s) n i))
    (deg : ∀ j < m, ∀ s, ¬bad M (fun _ => γ) s → ∀ z, 0 < (kernelAt B j s).p z →
      ∀ x, ((removed z.2 x).card : ℝ) ≤ d)
    (small : (Fintype.card H : ℝ)^2 *
      (2 * Real.exp (-(γ^2)/(2*m*(2*d/n)^2))) < 1) :
    ∃ s, safeTrace (kernelAt B) U M (fun _ => γ) s₀ m s := by
  apply safe_exists (kernelAt B) U M (fun _ => γ) s₀ (2*d/n) γ m
    (by positivity) hg hm
  · have zero (j) (hj : j < m) (s) (hs : ¬bad M (fun _ => γ) s) (i) :
        mean (kernelAt B j s) (change U (M i) j s) = 0 := by
      let p := kernelAt B j s
      let F := bill (T := T) (J s) n i
      have h := mean_const p (mean p F)
      change mean p (change U (M i) j s) = 0
      have eq : change U (M i) j s = fun z => F z - mean p F :=
        funext (upd j hj s hs i)
      rw [eq]
      unfold mean at h ⊢
      simp only [mul_sub,sum_sub_distrib]
      exact sub_eq_zero.mpr h.symm
    constructor
    · intro j hj s hs i z _
      rw [zero j hj s hs i, abs_zero,sub_self]
    · intro j hj s hs i z hz
      rw [zero j hj s hs i, sub_zero,change,upd j hj s hs i z]
      exact centerBound _ _ _ (fun u hu => jump _ _ _ hn i u (deg j hj s hs u hu)) z hz
  · intro i
    simp [init]
  · simpa [Fintype.card_prod,pow_two] using small
end
end StarPrefix
/-! From internal proposals to a residual floor with a pathwise repair budget.
Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarPrefix
open StarWalk StarLocal StarBatch StarRun Finset
open scoped Classical
noncomputable section
variable {H S T : Type}

def pieceOf {W : S → Finset H} {s : S} (m : Move W s)
    (hl : 0 < m.L) (hd : 0 < m.w.D) : Piece H :=
  ⟨W s,m.L,hl,m.w,hd,m.o,m.v,m.ρ,m.cap,m.small⟩

theorem connector (b : Piece H) (x : b.W) :
    |StarEdge.mass b.law.p (fun a => read b.v 0 a = x) - b.ρ.p x| ≤
      b.w.r * (StarEdge.pairs b.L * b.w.r) / (1-StarEdge.pairs b.L*b.w.r) := by
  have h := StarEdge.one_after_rejection (b.w.raw b.o b.v b.ρ).pos
    (b.w.raw b.o b.v b.ρ).total (one_div_pos.mpr (mul_pos b.w.db b.w.pos)).le
    (b.w.limit b.o b.v b.ρ b.cap) b.small 0 b.hl x
  have r : StarEdge.mass (b.w.raw b.o b.v b.ρ).p (fun a => read b.v 0 a = x) = b.ρ.p x :=
    StarWalk.root b.v b.o.par b.ρ b.w.P b.hl x
  rw [r] at h
  rw [Piece.law, Window.sample,accepted_law]
  exact h

theorem repair (A B C D : Finset H) :
    ((A ∩ B).card : ℝ) ≤ ((C ∩ D).card : ℝ) + (A \ C).card + (B \ D).card := by
  have s : A ∩ B ⊆ ((C ∩ D) ∪ (A \ C)) ∪ (B \ D) := by
    intro x hx
    simp only [mem_inter,mem_union,mem_sdiff] at *
    tauto
  have a := (card_le_card s).trans (card_union_le _ _)
  exact_mod_cast a.trans (Nat.add_le_add_right (card_union_le _ _) _)

variable [Fintype T] [Fintype H] [Fintype (Equiv.Perm H)]

def drift (b : T → Equiv.Perm H → Piece H) (J : H → Finset H)
    (n : ℝ) (i : H × H) (z : Outcome T H) :=
  bill J n i z - mean (joint (kernelOf b)) (bill J n i)

theorem floor (m : ℕ) (n γ : ℝ) (hn : 0 < n)
    (J : ℕ → H → Finset H) (b : ℕ → T → Equiv.Perm H → Piece H)
    (A : ℕ → T → Finset H) (c : ℕ → T → ℝ)
    (z : ℕ → Outcome T H) (x r e : ℕ → ℝ) (M : H × H → ℕ → ℝ)
    (irr : ∀ j < m, ∀ a, a ∉ J j a)
    (inside : ∀ j < m, ∀ t σ u, u ∈ (b j t σ).W → σ u ∈ A j t)
    (cap : ∀ j < m, ∀ t σ, (b j t σ).ceiling ≤ c j t)
    (rateEq : ∀ j < m, x j = ∑ t, weight (A j t) (A j t) * c j t)
    (rate : ∀ j < m, 0 ≤ x j ∧ 2*x j ≤ 1)
    (one : r 0 = 1) (upd : ∀ j < m, r (j+1) = r j*(1-x j))
    (err : ∀ j < m, 0 ≤ e j)
    (extra : ∀ j < m, ∀ a,
      (((J j a \ removed (z j).2 a) \ J (j+1) a).card : ℝ) ≤ e j*n/2)
    (track : ∀ i j, j < m → M i (j+1) - M i j = drift (b j) (J j) n i (z j))
    (noise : ∀ i j, j ≤ m → |M i j| ≤ γ)
    (start : ∀ a d, 4/5 ≤ ((J 0 a ∩ J 0 d).card : ℝ)/n) :
    ∀ a d j, j ≤ m → 4/5*(r j)^2 - ∑ i ∈ range j, (e i + (x i)^2) - 2*γ ≤
      ((J j a ∩ J j d).card : ℝ)/n := by
  intro a d
  apply StarFive.compensated m (fun j => ((J j a ∩ J j d).card : ℝ)/n)
    x r e (M (a,d)) γ (start a d) one rate upd err (noise (a,d))
  intro j hj
  have h := (paired (b j) (A j) (c j) (inside j hj) (cap j hj) (J j) a d
    (irr j hj) n hn).2 (z j)
  let P := fun u => J j u \ removed (z j).2 u
  have h' : ((P a ∩ P d).card : ℝ)/n - ((J (j+1) a ∩ J (j+1) d).card : ℝ)/n ≤ e j := by
    rw [← sub_div,div_le_iff₀ hn]
    have g (u) : ((P u \ J (j+1) u).card : ℝ) ≤ e j*n/2 := extra j hj u
    linarith [repair (P a) (P d) (J (j+1) a) (J (j+1) d),g a,g d]
  rw [track _ j hj,rateEq j hj]
  unfold drift bill
  unfold P at h'
  dsimp only at *
  linarith
end
end StarPrefix
