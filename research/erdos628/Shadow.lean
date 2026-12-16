import Stable

/- Erdős 628 P21. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results for replacing one side of a separation.
   Uses @rautej1's colouring interface from R3.H2. -/
namespace E628.Shadow
open Finset E628.Block E628.Rain E628.StableCut
open TihanySeparator (paint)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B S Y : Finset V} {t : V} {k : ℕ}

/-- Every deletion from S has a common neighbour in A. -/
def Witness (A S : Finset V) : Prop :=
  ∀ t ∈ S, ∃ r ∈ A, ∀ u ∈ S, u ≠ t → G.Adj r u

omit [Fintype V] in
/-- Colour the bipartition class of t by t itself. On the other class
choose any non-neighbour in S other than t. -/
theorem assign (ts : t ∈ S) {h : V → Fin 2}
    (ph : TihanySeparator.Proper G (A ∪ S) h)
    (fail : ∀ r ∈ A, ∃ u ∈ S, u ≠ t ∧ ¬ G.Adj r u) :
    ∃ r : V → V, TihanySeparator.Proper G A r ∧
      ∀ x ∈ A, r x ∈ S ∧ ¬ G.Adj x (r x) := by
  classical
  let : Nonempty V := ⟨t⟩
  choose! n sn nt good using fail
  let r := fun x => if h x = h t then t else n x
  have same {x : V} (xa : x ∈ A) : r x = t ↔ h x = h t := by
    by_cases eq : h x = h t
    · simp [r,eq]
    · simp [r,eq,nt x xa]
  refine ⟨r,?_,?_⟩
  · intro x hx y hy e eq
    have ne := ph x (mem_union_left _ hx) y (mem_union_left _ hy) e
    have iff : h x = h t ↔ h y = h t := by rw [← same hx,← same hy,eq]
    omega
  · intro x hx
    by_cases eq : h x = h t
    · rw [(same hx).mpr eq]
      exact ⟨ts,fun e => ph x (mem_union_left _ hx) t (mem_union_right _ ts) e eq⟩
    · simp only [r,if_neg eq]
      exact ⟨sn x hx,good x hx⟩

omit [Fintype V] in
/-- Reuse the label of each assigned point. Injectivity on S rules out
all other conflicts across the boundary. -/
theorem reuse (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) {f : V → Fin k}
    (hf : TihanySeparator.Proper G (W \ A) f)
    (rain : TihanySeparator.Rainbow (W \ (A ∪ B)) f)
    {r : V → V} (pr : TihanySeparator.Proper G A r)
    (avoid : ∀ x ∈ A, r x ∈ W \ (A ∪ B) ∧ ¬ G.Adj x (r x)) :
    rk G W ≤ k := by
  have cross {x y : V} (xa : x ∈ A) (yw : y ∈ W) (ya : y ∉ A)
      (e : G.Adj x y) : f (r x) ≠ f y := by
    have ys : y ∈ W \ (A ∪ B) := mem_sdiff.mpr ⟨yw,
      fun m => (mem_union.mp m).elim ya (fun yb => anti x xa y yb e)⟩
    intro eq
    have xy := rain (avoid x xa).1 ys eq
    exact (avoid x xa).2 (xy.symm ▸ e)
  apply TihanySeparator.lower G (f := fun x => if x ∈ A then f (r x) else f x)
  intro x hx y hy e
  by_cases xa : x ∈ A <;> by_cases ya : y ∈ A
  · simp only [if_pos xa,if_pos ya]
    exact fun eq => pr x xa y ya e (rain (avoid x xa).1 (avoid y ya).1 eq)
  · simpa only [if_pos xa,if_neg ya] using cross xa hy ya e
  · simpa only [if_neg xa,if_pos ya] using (cross ya hx xa e.symm).symm
  · simpa only [if_neg xa,if_neg ya] using
      hf x (mem_sdiff.mpr ⟨hx,xa⟩) y (mem_sdiff.mpr ⟨hy,ya⟩) e

/-- Only one rainbow colouring and one bipartition are needed. -/
theorem fromRainbow (hard : k < rk G W)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {f : V → Fin k} (hf : TihanySeparator.Proper G (W \ A) f)
    (rain : TihanySeparator.Rainbow (W \ (A ∪ B)) f)
    (small : rk G (A ∪ (W \ (A ∪ B))) ≤ 2) : Witness G A (W \ (A ∪ B)) := by
  obtain ⟨h,ph,_,_⟩ := paint G (by decide : 0 < 2) univ
    (S := A ∪ (W \ (A ∪ B))) (by simpa [rk] using small)
  intro t ts
  by_contra! bad
  obtain ⟨r,pr,avoid⟩ := assign G ts ph bad
  exact hard.not_ge (reuse G anti hf rain pr avoid)

theorem witnesses (rank : rk G W = 8) (drop : rk G (W \ A) < 8)
    (ns : ¬ Split G W 6 3) (aw : A ⊆ W) (bw : B ⊆ W)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card = 7) (lo : rk G A ≤ 2)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) :
    Witness G A (W \ (A ∪ B)) := by
  obtain ⟨full,rain⟩ := lowRainbow G rank drop ns aw dis anti sz lo cap
  have small := (lowSide G rank drop ns aw bw dis anti sz lo cap).2.2
  obtain ⟨f,hf,_,_⟩ := paint G (by decide : 0 < 7) univ
    (S := W \ A) (by simpa [rk] using full.le)
  exact fromRainbow G (by omega) anti hf (rain f hf) small

#print axioms Witness
#print axioms assign
#print axioms reuse
#print axioms fromRainbow
#print axioms witnesses

omit [Fintype V] in
/-- Choose a boundary representative of each label occurring in A.
With fewer labels than boundary points, one witness sees all of them.
Thus some colour actually used on A must be absent from the trace. -/
theorem missingUsed (witness : Witness G A S) {α : Type} [DecidableEq α] {g : V → α}
    (small : (A.image g).card < S.card) (hg : TihanySeparator.Proper G (Y ∪ A) g) :
    ∃ r ∈ A, g r ∉ (Y ∩ S).image g := by
  by_contra! bad
  have reps : ∀ c ∈ A.image g, ∃ y ∈ Y ∩ S, g y = c := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact mem_image.mp (bad x hx)
  obtain ⟨v,_⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) small)
  let : Nonempty V := ⟨v⟩
  choose! rep mem eq using reps
  have few : ((A.image g).image rep).card < S.card := card_image_le.trans_lt small
  obtain ⟨t,ts,out⟩ := exists_mem_notMem_of_card_lt_card few
  obtain ⟨r,ra,all⟩ := witness t ts
  have gr := mem_image_of_mem g ra
  obtain ⟨uy,us⟩ := mem_inter.mp (mem _ gr)
  have ne : rep (g r) ≠ t := fun e => out (mem_image.mpr ⟨g r,gr,e⟩)
  exact hg r (mem_union_right _ ra) _ (mem_union_left _ uy) (all _ us ne) (eq _ gr).symm

omit [Fintype V] in
theorem missingColor (witness : Witness G A S) (small : k < S.card)
    {g : V → Fin k} (hg : TihanySeparator.Proper G (Y ∪ A) g) :
    ∃ c : Fin k, c ∉ (Y ∩ S).image g := by
  have size := card_le_univ (A.image g)
  rw [Fintype.card_fin] at size
  obtain ⟨r,_,out⟩ := missingUsed G witness (size.trans_lt small) hg
  exact ⟨g r,out⟩

#print axioms missingUsed
#print axioms missingColor
end E628.Shadow
