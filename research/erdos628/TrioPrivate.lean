import TrioStar
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]


omit [Fintype V] in
theorem movePalette (eq : trace D g = trace D h)
    (p : (A ∩ D).image g = (B ∩ D).image g) :
    (A ∩ D).image h ⊆ (B ∩ D).image h := by
  intro c i
  obtain ⟨x,j,rfl⟩ := mem_image.mp i
  obtain ⟨y,l,e⟩ := mem_image.mp (p ▸ mem_image_of_mem g j : g x ∈ (B ∩ D).image g)
  exact mem_image.mpr ⟨y,l,transport eq (mem_inter.mp l).2 (mem_inter.mp j).2 e⟩

theorem fourVisible (sys : System G W 5 3 P B₀) (hT : Target G W 3 T)
    (small : (B₀ T \ D).card ≤ 1) (eq : trace D (P T) = trace D g) :
    4 ≤ ((B₀ T ∩ D).image g).card := by
  have l := traceBound eq.symm (show B₀ T ∩ D ⊆ D from inter_subset_right)
  have inj : Set.InjOn (P T) (↑(B₀ T ∩ D) : Set V) :=
    fun _ i _ j => Sync.inject G sys hT (mem_inter.mp i).1 (mem_inter.mp j).1
  rw [card_image_iff.mpr inj] at l
  have n := card_sdiff_add_card_inter (B₀ T) D
  rw [sys.count T hT] at n
  omega

/-- Two different targets sharing a trace cannot keep all five labels
on the visible part of either witness. -/
theorem fourExact (sys : System G W 5 3 P B₀) (hT : Target G W 3 T)
    (hU : Target G W 3 U) (small : (B₀ T \ D).card ≤ 1)
    (du : D ⊆ W \ U) (eq : trace D (P T) = trace D (P U))
    (eg : trace D (P T) = trace D g) (ne : T ≠ U) :
    (B₀ T \ D).card = 1 ∧ ((B₀ T ∩ D).image g).card = 4 := by
  have pos : (B₀ T \ D).card ≠ 0 := fun e => ne
    (visible G sys hT hU du eq (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp e)))
  have l := traceBound eg (show B₀ T ∩ D ⊆ D from inter_subset_right)
  have n := card_sdiff_add_card_inter (B₀ T) D
  rw [sys.count T hT] at n
  have k := l.trans card_image_le
  have a := fourVisible G sys hT small eg
  omega

/-- If two targets also omit the same colour on their visible witnesses,
the hidden representative for T gets the colour of the returning U vertex. -/
theorem forced (sys : System G W 5 3 P B₀) (hT : Target G W 3 T)
    (hU : Target G W 3 U) (sm : (B₀ T \ D).card ≤ 1)
    (dt : D ⊆ W \ T) (eg : trace D (P T) = trace D g)
    (pal : (B₀ T ∩ D).image g = (B₀ U ∩ D).image g)
    (xb : x ∈ B₀ T \ D) (yu : y ∈ U \ T) : P T x = P T y := by
  have yt := sdiff_subset_sdiff hU.1 (Subset.refl T) yu
  obtain ⟨w,wb,e⟩ := mem_image.mp (show P T y ∈ (B₀ T).image (P T) by
    rw [sys.full T hT];exact mem_image_of_mem _ yt)
  have wd : w ∉ D := by
    intro i
    have j := movePalette eg.symm pal
      (mem_image_of_mem (P T) (mem_inter.mpr ⟨wb,i⟩))
    obtain ⟨z,k,l⟩ := mem_image.mp j
    exact sys.proper T hT _ (dt (mem_inter.mp k).2) _ yt
      (((commonMem G).mp (sys.inside U hU (mem_inter.mp k).1)).2 _ (mem_sdiff.mp yu).1)
      (l.trans e)
  exact (congrArg (P T) (card_le_one.mp sm x xb w (mem_sdiff.mpr ⟨wb,wd⟩))).trans e

#print axioms movePalette
#print axioms fourVisible
#print axioms fourExact
#print axioms forced
end E628.Trio
