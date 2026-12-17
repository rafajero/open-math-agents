import FaceReturns
/- P74. Exchange of four-clique incidences for the (6,3) branch. -/
namespace E628.AllTurns
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Sieve E628.Saturate
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K R Y D A B T Q H X L Z : Finset V} {u v x y z a b : V}
variable {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable [Fintype V]


def merit (D : Finset V) := D.card*(4-D.card)
noncomputable def energy (W : Finset V) (F : Finset V → Finset V) :=
  ∑ D ∈ fours G W, merit (marked F D)
def swapRep (F : Finset V → Finset V) (T : Finset V) (y z : V) :=
  fun U => if U = T then insert z ((F T).erase y) else F U

theorem sameColours (sys : System G W 5 3 P B₀) (t : Target G W 3 T)
    (ys : y ∈ B₀ T) (zc : z ∈ common G W T) (zn : z ∉ B₀ T) (e : P T y = P T z) :
    System G W 5 3 P (swapRep B₀ T y z) := by
  refine ⟨sys.proper,sys.size,?_,?_,?_⟩
  · intro U u
    by_cases m : U = T
    · subst U
      simpa only [swapRep,if_true] using insert_subset zc
        ((erase_subset y (B₀ T)).trans (sys.inside _ t))
    simpa only [swapRep,if_neg m] using sys.inside U u
  · intro U u
    by_cases m : U = T
    · subst U
      rw [swapRep,if_pos rfl,card_insert_of_notMem (fun i => zn (mem_erase.mp i).2),
        card_erase_of_mem ys,sys.count T t]
    simpa only [swapRep,if_neg m] using sys.count U u
  · intro U u
    by_cases m : U = T
    · subst U
      rw [swapRep,if_pos rfl,image_insert,← e,← image_insert,insert_erase ys,sys.full _ t]
    simpa only [swapRep,if_neg m] using sys.full U u

theorem switchCost (sys : System G W 5 3 P B₀) (t : Target G W 3 T)
    (ys : y ∈ B₀ T) (zc : z ∈ common G W T) (zn : z ∉ B₀ T) (e : P T y = P T z)
    (mx : ∀ F, System G W 5 3 P F → energy G W F ≤ energy G W B₀) :
    3 ≤ 4-(marked B₀ (insert y T)).card + (marked B₀ (insert z T)).card := by
  let Y := insert y T
  let Z := insert z T
  let F := swapRep B₀ T y z
  have yc := sys.inside _ t ys
  have yn := (mem_sdiff.mp ((commonMem G).mp yc).1).2
  have nz := (mem_sdiff.mp ((commonMem G).mp zc).1).2
  have ne : y ≠ z := fun h => zn (h ▸ ys)
  have dy : Y ∈ fours G W := (fourMem G).mpr (complete G t yc)
  have dz : Z ∈ fours G W := (fourMem G).mpr (complete G t zc)
  have n : Y ≠ Z := fun h => yn ((mem_insert.mp (show y ∈ Z by
    rw [← h];exact mem_insert_self _ _)).resolve_left ne)
  have outside (D : Finset V) (i : D ≠ Y) (j : D ≠ Z) : marked F D = marked B₀ D := by
    ext w
    simp only [marked,mem_filter,F,swapRep]
    by_cases l : D.erase w = T
    · rw [if_pos l]
      by_cases wd : w ∈ D
      · have h : insert w T = D := by rw [← l,insert_erase wd]
        have a : w ≠ y := fun r => i (h.symm.trans (by rw [r]))
        have b : w ≠ z := fun r => j (h.symm.trans (by rw [r]))
        simp [a,b,l]
      simp [wd]
    rw [if_neg l]
  have eq (v : V) (vn : v ∉ T) (w : V) (l : w ≠ v) :
      (insert v T).erase w ≠ T := fun r => vn (r ▸ mem_erase.mpr ⟨l.symm,mem_insert_self _ _⟩)
  have f : marked F Y = (marked B₀ Y).erase y := by
    ext w
    rcases eq_or_ne w y with rfl|l
    · simp [marked,F,swapRep,Y,erase_insert yn,ne]
    simp [marked,F,swapRep,Y,eq y yn w l,l]
  have g : marked F Z = insert z (marked B₀ Z) := by
    ext w
    rcases eq_or_ne w z with rfl|l
    · simp [marked,F,swapRep,Z,erase_insert nz]
    simp [marked,F,swapRep,Z,eq z nz w l,l]
  have a : y ∈ marked B₀ Y := by simp [marked,Y,erase_insert yn,ys]
  have b : z ∉ marked B₀ Z := by simp [marked,Z,erase_insert nz,zn]
  have r := mx F (sameColours G sys t ys zc zn e)
  unfold energy at r
  have m : Z ∈ (fours G W).erase Y := mem_erase.mpr ⟨n.symm,dz⟩
  have same : ∑ D ∈ ((fours G W).erase Y).erase Z, merit (marked F D) =
      ∑ D ∈ ((fours G W).erase Y).erase Z, merit (marked B₀ D) := by
    apply sum_congr rfl
    intro D i
    rw [outside D (mem_erase.mp (mem_erase.mp i).2).1 (mem_erase.mp i).1]
  rw [← add_sum_erase _ _ dy,← add_sum_erase _ (fun D => merit (marked B₀ D)) dy] at r
  rw [← add_sum_erase _ _ m,← add_sum_erase _ (fun D => merit (marked B₀ D)) m,same,f,g,
    ← add_assoc,← add_assoc,add_le_add_iff_right] at r
  unfold merit at r
  rw [card_erase_of_mem a,card_insert_of_notMem b] at r
  have j := card_le_card (show marked B₀ Y ⊆ Y from filter_subset _ _)
  have k := card_le_card (show insert z (marked B₀ Z) ⊆ Z from
    insert_subset (mem_insert_self _ _) (filter_subset _ _))
  rw [card_insert_of_notMem b,((fourMem G).mp dz).2.2] at k
  rw [((fourMem G).mp dy).2.2] at j
  exact exchange (marked B₀ Y).card (marked B₀ Z).card (card_pos.mpr ⟨y,a⟩) j (by omega) r

open E628.Global E628.Shared
noncomputable def spares (W : Finset V) (p : Finset V → V → ℕ) (F : Finset V → Finset V) :=
  (triangles G W).sigma fun T => (common G W T \ F T).image (p T)

theorem surplusBound (sys : System G W 5 3 P B₀)
    (mx : ∀ F, System G W 5 3 P F → energy G W F ≤ energy G W B₀) :
    3*(spares G W P B₀).card ≤ 2*energy G W B₀ := by
  classical
  let I := spares G W P B₀
  have pairs (i : Σ _ : Finset V, ℕ) (h : i ∈ I) :
      ∃ y z : V, y ∈ B₀ i.1 ∧ P i.1 y = i.2 ∧
        z ∈ common G W i.1 ∧ z ∉ B₀ i.1 ∧ P i.1 z = i.2 := by
    obtain ⟨t,a⟩ := mem_sigma.mp h
    obtain ⟨z,b,e⟩ := mem_image.mp a
    obtain ⟨c,d⟩ := mem_sdiff.mp b
    have m : i.2 ∈ (B₀ i.1).image (P i.1) := by
      rw [sys.full _ ((triangleMem G).mp t)]
      exact mem_image.mpr ⟨z,((commonMem G).mp c).1,e⟩
    obtain ⟨y,f,g⟩ := mem_image.mp m
    exact ⟨y,z,f,g,c,d,e⟩
  have tri (i) (h : i ∈ I) : Target G W 3 i.1 := (triangleMem G).mp (mem_sigma.mp h).1
  by_cases small : I = ∅
  · change 3*I.card ≤ _
    simp [small]
  obtain ⟨i₀,h₀⟩ := nonempty_iff_ne_empty.mpr small
  obtain ⟨v₀,_⟩ := pairs i₀ h₀
  have : Nonempty V := ⟨v₀⟩
  choose! y z hy he hz hn hf using pairs
  let s := fun i => insert (y i) i.1
  let m := fun i => insert (z i) i.1
  have yc (i) (h : i ∈ I) := sys.inside _ (tri i h) (hy i h)
  have fiber (f : (Σ _ : Finset V, ℕ) → V) (D A : Finset V)
      (hc : ∀ i ∈ I, f i ∈ common G W i.1) (ec : ∀ i ∈ I, P i.1 (f i) = i.2)
      (mem : ∀ i ∈ I, insert (f i) i.1 = D → f i ∈ A) :
      (I.filter fun i => insert (f i) i.1 = D).card ≤ A.card := by
    let g := fun v => (⟨D.erase v,P (D.erase v) v⟩ : Σ _ : Finset V, ℕ)
    have sub : (I.filter fun i => insert (f i) i.1 = D) ⊆ A.image g := by
      intro i l
      obtain ⟨h,k⟩ := mem_filter.mp l
      have n := (mem_sdiff.mp ((commonMem G).mp (hc i h)).1).2
      refine mem_image.mpr ⟨f i,mem i h k,?_⟩
      simp only [g,← k,erase_insert n,ec i h]
    exact (card_le_card sub).trans card_image_le
  apply exchangeSum I (fours G W) s m (fun D => (marked B₀ D).card)
  · exact fun i h => (fourMem G).mpr (complete G (tri i h) (yc i h))
  · exact fun i h => (fourMem G).mpr (complete G (tri i h) (hz i h))
  · intro D _
    apply fiber y D _ yc he
    intro i h k
    have n := (mem_sdiff.mp ((commonMem G).mp (yc i h)).1).2
    simp [← k,marked,erase_insert n,hy i h]
  · intro D d
    have sub : marked B₀ D ⊆ D := filter_subset _ _
    rw [← ((fourMem G).mp d).2.2,← card_sdiff_of_subset sub]
    apply fiber z D _ hz hf
    intro i h k
    have n := (mem_sdiff.mp ((commonMem G).mp (hz i h)).1).2
    simp [← k,marked,erase_insert n,hn i h]
  exact fun i h => switchCost G sys (tri i h) (hy i h) (hz i h) (hn i h)
    ((he i h).trans (hf i h).symm) mx

theorem optimum (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (sys : System G W 5 3 P B₀) :
    ∃ F, System G W 5 3 P F ∧
      18*(spares G W P F).card ≤ ∑ D ∈ fours G W, (units G W D (marked F D)).card := by
  classical
  let U := univ.filter fun F => System G W 5 3 P F
  have i : B₀ ∈ U := mem_filter.mpr ⟨mem_univ _,sys⟩
  obtain ⟨F,h,m⟩ := exists_max_image U (energy G W) ⟨B₀,i⟩
  have r := (mem_filter.mp h).2
  have a := surplusBound G r (fun f j => m f (mem_filter.mpr ⟨mem_univ _,j⟩))
  have b := globalSingles G rank ns cap r
  change 12*energy G W F ≤ _ at b
  exact ⟨F,r,by omega⟩

open E628.Spread E628.Coherent E628.Plateau E628.Mixed E628.Fibre
variable {h : V} {f : V → Fin 5} {S : Finset (Fin 5)} {J L₀ : Finset (Finset V)}

def RepeatedAway (W Q : Finset V) (h : V) (g : V → ℕ) :=
  ∃ x ∈ common G W Q, ∃ y ∈ common G W Q, x ≠ y ∧ g x = g y ∧ g x ≠ g h

theorem pinTwice (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (sys : System G W 5 3 P B₀) (q : Target G W 3 Q) (hc : h ∈ common G W Q)
    (dup : RepeatedAway G W Q h (P Q)) :
    2 ≤ (pins G W Q h).card := by
  obtain ⟨B,w,i,j⟩ := repin G rank cap q hc (sys.proper _ q) (sys.size _ q).le
  have m : B ∈ pins G W Q h := mem_filter.mpr ⟨j,i⟩
  by_contra! small
  have e := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
    (by rw [card_singleton];omega)).symm
  have l := (fixed G rank cap q e _ ⟨sys.proper _ q,(sys.size _ q).le⟩).2
  obtain ⟨x,c,y,d,n,a,b⟩ := dup
  have xb : x ∈ B := Classical.byContradiction fun z => b (l x c z)
  have yb : y ∈ B := Classical.byContradiction fun z => b (a.trans (l y d z))
  exact n (Plateau.injective G w xb yb a)

theorem colourDeficit (d : Scene G W h b u f S L₀) (rank : rk G W = 8)
    (sys : System G W 5 3 P B₀) (j : J ⊆ L₀)
    (tr : ∀ Q ∈ J, RepeatedAway G W Q h (P Q))
    (low : ceilingSum G W h b u f S L₀ (powersetCard 3 (region G W h L₀)) < 4*L₀.card + 3*J.card ∨
      ceilingSum G W h b u f S L₀ (quiet G W h b u f S L₀) < 3*L₀.card + 2*J.card ∨
      ceilingSum G W h b u f S L₀
        (quiet G W h b u f S L₀ ∩ quiet G W h u b f S L₀) < 2*L₀.card + J.card) :
    ∃ Q ∈ L₀, ¬ (feasible G W Q).Nonempty := by
  by_contra! ok
  have r := ready G d rank ok
  obtain ⟨t,a₁,_,c⟩ := stronger G d r
  have k := card_le_card (show J ⊆ multiple G W h L₀ from fun Q q =>
    mem_filter.mpr ⟨j q,pinTwice G rank d.cap sys (d.sd Q (j q)).1 (anchorMem G d (j q)) (tr Q q)⟩)
  have v : quiet G W h b u f S L₀ ⊆ powersetCard 3 (region G W h L₀) := filter_subset _ _
  rcases low with a|a|a
  · exact (not_lt_of_ge (show 4*L₀.card + 3*J.card ≤ total G W h L₀ by omega))
      (lt_of_le_of_lt (Mixed.upper G d (Subset.refl _)) a)
  · exact (not_lt_of_ge (show 3*L₀.card + 2*J.card ≤ reserve G W h b u f S L₀ by omega))
      (lt_of_le_of_lt (Mixed.upper G d v) a)
  exact (not_lt_of_ge (show 2*L₀.card + J.card ≤ refuge G W h b u f S L₀ by omega))
    (lt_of_le_of_lt (Mixed.upper G d (inter_subset_left.trans v)) a)
#print axioms sameColours
#print axioms switchCost
#print axioms surplusBound
#print axioms optimum
#print axioms pinTwice
#print axioms colourDeficit
end E628.AllTurns
