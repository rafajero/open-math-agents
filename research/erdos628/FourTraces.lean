import Corner
/- Erdős 628 P56. Rafael Jerônimo (@rafajero) with Codex.
   Four colour partitions on the same residual set. -/
namespace E628.FourTraces
open Finset E628.Block E628.Partners E628.Second E628.Corner
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B X T Y U : Finset V} {z : V} {a : ℕ} {f g : V → ℕ}

/-- A pair whose equality of colours changes, independently of names of colours. -/
def Separates (U : Finset V) (f g : V → ℕ) : Prop :=
  ∃ u ∈ U, ∃ v ∈ U, f u ≠ f v ∧ g u = g v

omit [Fintype V] [DecidableEq V] in
theorem distinguish (full : (U.image f).card = U.card)
    (less : (U.image g).card < U.card) : Separates U f g := by
  by_contra bad
  have mono : Set.InjOn g (U : Set V) := by
    intro x hx y hy e
    apply card_image_iff.mp full hx hy
    exact Classical.byContradiction (fun ne => bad ⟨x,hx,y,hy,ne,e⟩)
  exact less.ne (card_image_iff.mpr mono)

/-- Four pairwise distinct partitions. For each corner the corresponding
colouring extends that corner. The remaining colouring comes from W minus T. -/
def Profiles (X T : Finset V) (a : ℕ) : Prop :=
  ∃ (g : V → ℕ) (E : Finset V) (f : V → V → ℕ) (U : V → Finset V),
    E ⊆ common G X T ∧ E.card = a - 1 ∧
    Proper G (X \ T) g ∧ ((X \ T).image g).card = a - 1 ∧
    (E.image g).card = a - 1 ∧
    (∀ z ∈ T, Stamp G X T (U z) z a (f z)) ∧
    (∀ z ∈ T, Separates E g (f z)) ∧
    (∀ z ∈ T, ∀ t ∈ T, z ≠ t → Separates (U z) (f z) (f t))

theorem profiles (rank : rk G W = a + 2) (ha : 2 ≤ a) (ns : ¬ Split G W a 3)
    (aw : A ⊆ W) (bw : B ⊆ W) (sa : Stable G A) (sb : Stable G B)
    (he : X = W \ (A ∪ B)) (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t)
    (sync : Aligned.Sync G A B X) (tl : T ⊆ layer G B X)
    (cl : G.IsClique (T : Set V)) (three : T.card = 3)
    (no : ∀ s ∈ B, ¬ (∀ t ∈ T, G.Adj s t)) : Profiles G X T a := by
  classical
  have tx : T ⊆ X := fun _ h => ((Second.mem G).mp (tl h)).1
  have hw : X ⊆ W := he ▸ sdiff_subset
  have tw := tx.trans hw
  have low := lowOutside G ns tw (show 3 ≤ rk G T by rw [clRank G cl,three])
  obtain ⟨g,E,sub,hg,k,m,b⟩ := Ink.rainbow G rank ha tw cl three low
  have ey := sub.trans (BridgePair.inside G he anti tx (card_pos.mp (by omega)) no)
  have ex : E ⊆ common G X T := fun _ h =>
    (commonMem G).mpr ⟨ey h,((commonMem G).mp (sub h)).2⟩
  have yw : X \ T ⊆ W \ T := sdiff_subset_sdiff hw (Subset.refl _)
  have up := card_le_card (image_subset_image (f:=g) yw)
  have dn := card_le_card (image_subset_image (f:=g) ey)
  have pick := fun z (zt : z ∈ T) =>
    per G rank ha ns aw bw sa sb he anti sync tl cl three no zt
  choose! f U st using pick
  refine ⟨g,E,f,U,ex,m,fun _ h _ j => hg _ (yw h) _ (yw j),by omega,b,st,?_,?_⟩
  · intro z zt
    have h := st z zt
    apply distinguish (b.trans m.symm)
    rw [m]
    exact Ink.fewer G h.2.2.2.1 h.2.2.2.2.1 ey
      (fun u hu => (((commonMem G).mp (ex hu)).2 z zt).symm)
  · intro z zt t tt ne
    have h := st z zt
    have j := st t tt
    apply distinguish (h.2.2.1.trans h.2.1.symm)
    rw [h.2.1]
    exact Ink.fewer G j.2.2.2.1 j.2.2.2.2.1 h.1 (h.2.2.2.2.2 t tt ne.symm)

/-- Sufficient condition for a high-rank edge deletion on the original X. -/
theorem rigid (zt : z ∈ T) (tx : T ⊆ X) (ey : U ⊆ X \ T)
    (see : ∀ u ∈ U, G.Adj z u)
    (force : ∀ h : V → ℕ, Proper G (X \ T) h → ((X \ T).image h).card ≤ a - 1 →
      a - 1 ≤ (U.image h).card) : a ≤ rk G (X \ T.erase z) := by
  have eq : X \ T.erase z = insert z (X \ T) := by
    ext u
    simp only [mem_sdiff,mem_erase,mem_insert]
    have zx := tx zt
    by_cases e : u = z
    · subst u; tauto
    tauto
  rw [eq]
  by_contra! low
  obtain ⟨h,hh,k⟩ := (OMA.R_Erdos628_erdos_628_R2.color_minimum G (insert z (X \ T))).1
  change ((insert z (X \ T)).image h).card = rk G (insert z (X \ T)) at k
  have sz : ((insert z (X \ T)).image h).card ≤ a - 1 := by omega
  have sub : X \ T ⊆ insert z (X \ T) := subset_insert _ _
  have up := (card_le_card (image_subset_image (f:=h) sub)).trans sz
  exact (Ink.fewer G hh sz ey see).not_ge (force h (fun _ p _ q => hh _ (sub p) _ (sub q)) up)
#print axioms distinguish
#print axioms profiles
#print axioms rigid
end E628.FourTraces
