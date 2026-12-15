import AUOrder
namespace BurrP1.Twin.Spine.Secure
open Finset SimpleGraph Wide Tier Notch
open scoped Classical
variable {V : Type} [Fintype V] {c d m n q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {r : Fin c} {u : Fin d → Wide.Base c}
variable {f : V → ℕ} {p : Fin c → V} {w : V} {i : Fin c}
set_option maxHeartbeats 2400000

/-- All the vertices below a cut in the path, and the tip. -/
noncomputable def segment (p : Fin c → V) (w : V) (n : ℕ) :=
  insert w ((univ.filter fun j : Fin c => j.val<n).image p)

/-- The upper arm, number of leaves and chromatic budget have disappeared
    from these necessary inequalities. -/
def Tight (A : V → V → Prop) [DecidableRel A] (f : V → ℕ) (x : V)
    (B : Finset V) (q n : ℕ) :=
  let S := (inc A (pool f q) x ∩ B).card
  let T := (inc A univ x ∩ B).card
  let O := out A (Rich.Low f q) x
  2*n+1≤2*S+q ∧ 2*n+1≤S+T+(O.image f).card ∧ 2*n+3≤S+T+O.card

theorem localize (budget : c+d=m+2) (lim : n≤c)
    (bad : (inc A univ (p i) \ insert w (univ.image p)).card+1<d)
    (pos : 0<q) (cert : Rich.FullCert A m f (p i) q) :
    Tight A f (p i) (segment p w n) q n := by
  let B := insert w (univ.image p)
  let U := univ.filter fun j : Fin c => n≤j.val
  have count : U.card≤c-n := Ascent.width U n c (fun j h => ⟨(mem_filter.mp h).2,j.isLt⟩)
  have cap : (U.image p).card ≤ c-n := card_image_le.trans count
  let I := inc A univ (p i)
  let P := inc A (pool f q) (p i)
  have bound (R : Finset V) (sub : R ⊆ I) : R.card+n ≤ m+(R ∩ segment p w n).card := by
    have cover : R \ segment p w n ⊆ I \ B ∪ U.image p := by
      intro v hv
      obtain ⟨mem,outside⟩ := mem_sdiff.mp hv
      by_cases inside : v∈B
      · apply mem_union_right
        rcases mem_insert.mp inside with eq|k
        · exact False.elim (outside (mem_insert.mpr (.inl eq)))
        obtain ⟨j,_,rfl⟩ := mem_image.mp k
        exact mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun l =>
          outside (mem_insert_of_mem (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,l⟩)))⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨sub mem,inside⟩)
    change (I \ B).card+1<d at bad
    have := (card_le_card cover).trans (card_union_le _ _)
    have := card_sdiff_add_card_inter R (segment p w n)
    omega
  have all := bound I Subset.rfl
  have high := bound P (filter_subset_filter _ (subset_univ _))
  have eq : P.card+(inc A (Rich.Low f q) (p i)).card=I.card := Rich.split A _ _ _
  obtain ⟨⟨a,b⟩,g⟩ := cert
  specialize b pos
  specialize g pos
  unfold I P at *
  unfold Tight
  dsimp only
  omega
#print axioms localize

/-- One and the same cut q is tight for EVERY prefix. -/
theorem obstruction (ori : ∀ x y, A x y → ¬ A y x)
    (budget : c+d=m+2) (full : Rich.Full A m f) (b : Frame A f r p w)
    (bad : (inc A univ (p i) \ insert w (univ.image p)).card+1<d) :
    ∃ q, 0<q ∧ q<f (p i) ∧ ∀ n≤c, Tight A f (p i) (segment p w n) q n := by
  let B := insert w (univ.image p)
  let I := inc A univ (p i)
  have sub : I ∩ B ⊆ B.erase (p i) := by
    intro x hx
    obtain ⟨h,g⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨by rintro rfl;have a := (mem_filter.mp h).2;exact ori _ _ a a,g⟩
  have card : B.card≤c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
  have er := card_erase_add_one (show p i ∈ B from mem_insert_of_mem (mem_image_of_mem p (mem_univ i)))
  have eq := card_sdiff_add_card_inter I B
  have := card_le_card sub
  change (I \ B).card+1<d at bad
  obtain ⟨q,pos,l,cert,_⟩ := Rich.distinct A full (b.pos i) (s:=0) (by change I.card+0≤m;omega)
  exact ⟨q,pos,l,fun n lim => localize budget lim bad pos cert⟩
#print axioms obstruction
end BurrP1.Twin.Spine.Secure
