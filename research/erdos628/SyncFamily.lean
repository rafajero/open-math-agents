import CrossExact
/- Erdős 628 P61. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Sync
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable [Fintype V] {U : Finset V} {s t : ℕ}
variable {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}

def Target (W : Finset V) (t : ℕ) (T : Finset V) : Prop :=
  T ⊆ W ∧ G.IsClique (T : Set V) ∧ T.card = t

structure System (W : Finset V) (s t : ℕ) (P : Finset V → V → ℕ)
    (B₀ : Finset V → Finset V) : Prop where
  proper : ∀ T, Target G W t T → Proper G (W \ T) (P T)
  size : ∀ T, Target G W t T → ((W \ T).image (P T)).card = s
  inside : ∀ T, Target G W t T → B₀ T ⊆ common G W T
  count : ∀ T, Target G W t T → (B₀ T).card = s
  full : ∀ T, Target G W t T → (B₀ T).image (P T) = (W \ T).image (P T)

/-- One choice per deleted clique for the entire problem. -/
theorem chooseSystem (rank : rk G W = s + t) (ns : ¬ Split G W (s+1) t)
    (pos : 0 < s) : ∃ P B₀, System G W s t P B₀ := by
  classical
  have one : ∀ T, Target G W t T → ∃ g : V → ℕ, ∃ B : Finset V,
      Proper G (W \ T) g ∧ ((W \ T).image g).card = s ∧ B ⊆ common G W T ∧
      B.card = s ∧ B.image g = (W \ T).image g := by
    rintro T ⟨tw,ct,n⟩
    have low := lowOutside G ns tw (show t ≤ rk G T by rw [clRank G ct,n])
    obtain ⟨g,hg,sz⟩ := (color_minimum G (W \ T)).1
    change ((W \ T).image g).card = rk G (W \ T) at sz
    obtain ⟨c,all⟩ := allLabels G rank tw ct n hg (by omega)
    obtain ⟨B,b,m,e⟩ := Ink.select (show ((common G W T).image g).Nonempty by
      rw [← card_pos,all,c];exact pos)
    rw [all] at e m
    exact ⟨g,B,hg,c,b,m.trans c,e⟩
  choose! P B₀ ok using one
  exact ⟨P,B₀,fun _ h => (ok _ h).1,fun _ h => (ok _ h).2.1,
    fun _ h => (ok _ h).2.2.1,fun _ h => (ok _ h).2.2.2.1,fun _ h => (ok _ h).2.2.2.2⟩

theorem inject (sys : System G W s t P B₀) (h : Target G W t T) :
    Set.InjOn (P T) (↑(B₀ T) : Set V) :=
  card_image_iff.mp (by rw [sys.full _ h,sys.count _ h,sys.size _ h])

theorem simultaneous (sys : System G W s t P B₀) (h : Target G W t T)
    (j : Target G W t U) :
    common G W (B₀ T) = T ∧ (U \ T).card ≤ (B₀ T \ B₀ U).card :=
  ⟨recover G h.1 (sys.inside _ h) (sys.proper _ h) (sys.full _ h),
   distance G (sys.inside _ h) (sys.proper _ h) (sys.full _ h) (inject G sys h)
    j.1 j.2.1 (sys.inside _ j)⟩

#print axioms chooseSystem
#print axioms inject
#print axioms simultaneous
end E628.Sync
