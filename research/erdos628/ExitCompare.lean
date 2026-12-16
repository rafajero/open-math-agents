import FirstExit
/- Erdős 628 P58. Reuse of an exit edge under different relabellings.
   Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.ExitCompare
open Finset E628.Block E628.Partners E628.EdgeHull E628.FirstExit
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K J R : Finset V} {k : ℕ} {f g : V → Fin k} {u v y z : V}
variable {p q : Equiv.Perm (Fin k)}

noncomputable def palette (R : Finset V) (u v : V) (f g : V → Fin k)
    (p : Equiv.Perm (Fin k)) : Finset (Fin k) := by
  classical
  exact (R.filter (Reach G R u v f (p ∘ g))).image (p ∘ g)

def Uses (J R : Finset V) (u v : V) (f g : V → Fin k) (p : Equiv.Perm (Fin k))
    (y z : V) : Prop :=
  y ∈ front G J R u v f (p ∘ g) ∧ z ∈ front G J R u v f (p ∘ g) ∧ G.Adj y z

theorem labels (ur : u ∈ R) (vr : v ∈ R)
    (e : y ∈ front G J R u v f (p ∘ g)) :
    f y ∈ palette G R u v f g p ∧ p.symm (f y) ≠ g y := by
  classical
  obtain ⟨_,ne,x,r,_,a⟩ := info G vr e
  have xr : x ∈ R := by
    unfold Reach at r
    cases r with
    | refl => exact ur
    | tail _ last => exact last.2.1
  exact ⟨mem_image.mpr ⟨x,mem_filter.mpr ⟨xr,r⟩,a⟩, fun eq => ne (p.symm_apply_eq.mp eq)⟩

theorem obtainEdge (rank : rk G W = k + 3) (two : K.card = 2)
    (ur : u ∈ common G W K)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (hg : TihanySeparator.Proper G ((W \ K).erase v) g)
    (fail : ¬ Reach G (common G W K) u v f (p ∘ g) v) :
    ∃ y z, Uses G (W \ K) (common G W K) u v f g p y z := by
  obtain ⟨a,b,c,d,e⟩ := FirstExit.edge G rank two ur hf
    (g:=p ∘ g) (fun _ i _ j l => p.injective.ne (hg _ i _ j l)) fail
  exact ⟨a,c,b,d,e⟩

theorem support (ur : u ∈ R) (vr : v ∈ R)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (e : Uses G J R u v f g p y z) :
    f y ≠ f z ∧ g y ≠ g z ∧ {f y,f z} ⊆ palette G R u v f g p ∧
      p.symm (f y) ≠ g y ∧ p.symm (f z) ≠ g z := by
  obtain ⟨a,b,adj⟩ := e
  have i := labels G ur vr a
  have j := labels G ur vr b
  have sub : ∀ t ∈ R, J \ R ⊆ J.erase t :=
    fun t tr _ h => mem_erase.mpr ⟨fun q => (mem_sdiff.mp h).2 (q.symm ▸ tr),(mem_sdiff.mp h).1⟩
  have l := FirstExit.outside G a
  have r := FirstExit.outside G b
  exact ⟨hf _ (sub _ ur l) _ (sub _ ur r) adj,hg _ (sub _ vr l) _ (sub _ vr r) adj,
    insert_subset i.1 (singleton_subset_iff.mpr j.1),i.2,j.2⟩

theorem shared (ur : u ∈ R) (vr : v ∈ R)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (a : Uses G J R u v f g p y z) (b : Uses G J R u v f g q y z) :
    2 ≤ (palette G R u v f g p ∩ palette G R u v f g q).card := by
  have h := support G ur vr hf hg a
  have i := support G ur vr hf hg b
  have n := card_le_card (subset_inter h.2.2.1 i.2.2.1)
  rwa [card_pair h.1] at n

theorem exhausted (ur : u ∈ R) (vr : v ∈ R)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    {P : Finset (Equiv.Perm (Fin k))} (many : P.Nonempty)
    (reuse : ∀ t ∈ P, Uses G J R u v f g t y z) :
    ∃ a b : Fin k, a ≠ b ∧ a ∉ P.image (fun t => t.symm (f y)) ∧
      b ∉ P.image (fun t => t.symm (f z)) := by
  obtain ⟨t,m⟩ := many
  refine ⟨g y,g z,(support G ur vr hf hg (reuse t m)).2.1,?_,?_⟩
  · intro l
    obtain ⟨p,h,e⟩ := mem_image.mp l
    exact (support G ur vr hf hg (reuse p h)).2.2.2.1 e
  · intro l
    obtain ⟨p,h,e⟩ := mem_image.mp l
    exact (support G ur vr hf hg (reuse p h)).2.2.2.2 e
#print axioms labels
#print axioms obtainEdge
#print axioms support
#print axioms shared
#print axioms exhausted
end E628.ExitCompare
