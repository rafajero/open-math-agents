import Shadow

/- Erdős 628 P22. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary monochromatic-trace restriction, using @rautej1's
   colour palette interface from R3.H2. -/
namespace E628.UniformCut
open Finset E628.Block E628.Partners E628.Rain E628.Shadow
open TihanySeparator (paint)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B X S K : Finset V} {k m : ℕ}

/-- Bipartite subsets containing at least three boundary vertices admit
a bipartition putting all those boundary vertices in the first part. -/
def Uniform (X S : Finset V) : Prop :=
  ∀ K ⊆ X, rk G K ≤ 2 → 3 ≤ (S ∩ K).card →
    ∃ f : V → Fin 2, TihanySeparator.Proper G K f ∧ ∀ x ∈ S ∩ K, f x = 0

/-- A forced rainbow set cannot meet the first block in more points
than its assigned palette when both blocks fit disjoint palettes. -/
theorem traceBound (hk : 0 < k) (mk : m ≤ k)
    (rain : ∀ f : V → Fin k, TihanySeparator.Proper G X f → TihanySeparator.Rainbow S f)
    (low : rk G K ≤ m) (rest : rk G (X \ K) ≤ k - m) : (S ∩ K).card ≤ m := by
  obtain ⟨P,pu,pc⟩ := exists_subset_card_eq (s:= (univ : Finset (Fin k))) (n:=m)
    (by simpa using mk)
  obtain ⟨f,hf,fp,_⟩ := paint G hk P (S:=K) (low.trans pc.ge)
  obtain ⟨g,hg,gp,_⟩ := paint G hk (univ \ P) (S:=X \ K)
    (by rw [card_sdiff_of_subset pu,card_univ,Fintype.card_fin,pc]; exact rest)
  let h := fun x => if x ∈ K then f x else g x
  have diff {x y : V} (xk : x ∈ K) (yx : y ∈ X) (yk : y ∉ K) : f x ≠ g y := by
    intro e
    exact (mem_sdiff.mp (gp (mem_image_of_mem g (mem_sdiff.mpr ⟨yx,yk⟩)))).2
      (e ▸ fp (mem_image_of_mem f xk))
  have ph : TihanySeparator.Proper G X h := by
    intro x hx y hy e
    by_cases xk : x ∈ K <;> by_cases yk : y ∈ K
    · simpa only [h,if_pos xk,if_pos yk] using hf x xk y yk e
    · simpa only [h,if_pos xk,if_neg yk] using diff xk hy yk
    · simpa only [h,if_neg xk,if_pos yk] using (diff yk hx xk).symm
    · simpa only [h,if_neg xk,if_neg yk] using
        hg x (mem_sdiff.mpr ⟨hx,xk⟩) y (mem_sdiff.mpr ⟨hy,yk⟩) e
  have inj : Set.InjOn f (↑(S ∩ K) : Set V) := by
    intro x hx y hy e
    obtain ⟨xs,xk⟩ := mem_inter.mp hx
    obtain ⟨ys,yk⟩ := mem_inter.mp hy
    exact rain h ph xs ys (by simp only [h,if_pos xk,if_pos yk,e])
  have sub : (S ∩ K).image f ⊆ P := (image_subset_image inter_subset_right).trans fp
  have count := card_le_card sub
  rw [card_image_of_injOn inj,pc] at count
  exact count

/-- Each bipartite K meeting the boundary three times stays bipartite
after we put back A, or its complement supplies a split. -/
theorem restore (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (rain : ∀ f : V → Fin 7, TihanySeparator.Proper G (W \ A) f →
      TihanySeparator.Rainbow S f)
    (kx : K ⊆ W \ A) (low : rk G K ≤ 2) (many : 3 ≤ (S ∩ K).card) :
    rk G (K ∪ A) ≤ 2 := by
  by_contra! big
  have bad := lowOutside G ns (union_subset (kx.trans sdiff_subset) aw) big
  have eq : (W \ A) \ K = W \ (K ∪ A) := by
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  have tiny := traceBound G (by decide : 0 < 7) (by decide : 2 ≤ 7)
    rain low (by rw [eq]; exact Nat.le_of_lt_succ bad)
  omega

theorem uniform (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (rain : ∀ f : V → Fin 7, TihanySeparator.Proper G (W \ A) f →
      TihanySeparator.Rainbow S f)
    (witness : Witness G A S) : Uniform G (W \ A) S := by
  intro K kx low many
  have bound := restore G ns aw rain kx low many
  obtain ⟨g,hg,_,_⟩ := paint G (by decide : 0 < 2) univ
    (S:=K ∪ A) (by simpa [rk] using bound)
  have size : 2 < S.card := Nat.lt_of_succ_le
    (many.trans (card_le_card inter_subset_left))
  obtain ⟨c,absent⟩ := missingColor G witness size hg
  let f : V → Fin 2 := fun x => if g x = c then 1 else 0
  refine ⟨f,?_,?_⟩
  · intro x hx y hy e
    have ne := hg x (mem_union_left _ hx) y (mem_union_left _ hy) e
    unfold f
    split_ifs <;> omega
  · intro x hx
    obtain ⟨xs,xk⟩ := mem_inter.mp hx
    exact if_neg (fun eq => absent (mem_image.mpr ⟨x,mem_inter.mpr ⟨xk,xs⟩,eq⟩))

theorem lowUniform (rank : rk G W = 8) (drop : rk G (W \ A) < 8)
    (ns : ¬ Split G W 6 3) (aw : A ⊆ W) (bw : B ⊆ W)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card = 7) (lo : rk G A ≤ 2)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) :
    Uniform G (W \ A) (W \ (A ∪ B)) :=
  uniform G ns aw (lowRainbow G rank drop ns aw dis anti sz lo cap).2
    (witnesses G rank drop ns aw bw dis anti sz lo cap)

#print axioms Uniform
#print axioms traceBound
#print axioms restore
#print axioms uniform
#print axioms lowUniform
end E628.UniformCut
