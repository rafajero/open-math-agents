import ExitCount
/- Erdős 628 P58. Necessary conditions on a common family of unoriented
   edges. One ordered representative per undirected edge suffices.
   Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.ExitPool
open Finset E628.Block E628.Partners E628.FirstExit E628.ExitCompare
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {J R : Finset V} {k : ℕ} {f g : V → Fin k} {u v : V}
variable {P : Finset (Equiv.Perm (Fin k))} {L : Finset (V × V)}

def Covers (J R : Finset V) (u v : V) (f g : V → Fin k)
    (P : Finset (Equiv.Perm (Fin k))) (L : Finset (V × V)) : Prop :=
  ∀ p ∈ P, ∃ e ∈ L, Uses G J R u v f g p e.1 e.2

def records (L : Finset (V × V)) (f : V → Fin k) :=
  L.image fun e => ({f e.1,f e.2} : Finset (Fin k))

omit [Fintype V] [DecidableEq V] in
theorem size (L : Finset (V × V)) (f : V → Fin k) :
    (records L f).card ≤ L.card := card_image_le

theorem projection (ur : u ∈ R) (vr : v ∈ R)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (all : Covers G J R u v f g P L) :
    ∀ p ∈ P, ∃ B ∈ records L f, B.card = 2 ∧ B ⊆ palette G R u v f g p := by
  intro p hp
  obtain ⟨e,m,s⟩ := all p hp
  have a := support G ur vr hf hg s
  exact ⟨{f e.1,f e.2},mem_image.mpr ⟨e,m,rfl⟩,card_pair a.1,a.2.2.1⟩

theorem distinct (ur : u ∈ R) (vr : v ∈ R)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (all : Covers G J R u v f g P L)
    (apart : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (palette G R u v f g p ∩ palette G R u v f g q).card ≤ 1) :
    P.card ≤ L.card := by
  classical
  by_cases h : L.Nonempty
  · obtain ⟨e,_⟩ := h
    let _ : Nonempty (V × V) := ⟨e⟩
    unfold Covers at all
    choose! c m s using all
    apply card_le_card_of_injOn c (fun _ i => m _ i)
    intro p hp q hq eq
    by_contra ne
    have b := s q hq
    rw [← eq] at b
    have a := shared G ur vr hf hg (s p hp) b
    have d := apart p hp q hq ne
    omega
  · have e : P = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨x,t,_⟩ := all p hp
      exact h ⟨x,t⟩)
    simp [e]

theorem simultaneous {F : V → V → Fin k} {D : Finset V}
    {A : V → V → Finset (Equiv.Perm (Fin k))}
    (dr : D ⊆ R) (good : ∀ x ∈ D, TihanySeparator.Proper G (J.erase x) (F x))
    (all : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Covers G J R x y (F x) (F y) (A x y) L) :
    ∀ x ∈ D, ∃ M : Finset (Finset (Fin k)), M.card ≤ L.card ∧
      ∀ y ∈ D, x ≠ y → ∀ p ∈ A x y,
        ∃ B ∈ M, B.card = 2 ∧ B ⊆ palette G R x y (F x) (F y) p := by
  intro x hx
  exact ⟨records L (F x),size _ _,fun y hy ne =>
    projection G (dr hx) (dr hy) (good x hx) (good y hy) (all x hx y hy ne)⟩
#print axioms size
#print axioms projection
#print axioms distinct
#print axioms simultaneous
end E628.ExitPool
