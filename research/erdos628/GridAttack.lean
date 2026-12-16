import SwapGrid
/- Erdős 628 P56. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.GridAttack
open Finset E628.Block E628.Partners E628.Second E628.Escape E628.SwapGrid E628.FourTraces
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W T U : Finset V} {x z b c : V} {f g : V → ℕ}

theorem five (rank : rk G W = 8) (tw : T ⊆ W) (cl : G.IsClique (T : Set V))
    (three : T.card = 3) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (low : rk G (W \ T) < 6) : rk G (rest G W T) = 5 := by
  have u := (rmono G (show rest G W T ⊆ W \ T from sdiff_subset)).trans_lt low
  let E := common G W T
  have w : E ⊆ W := fun _ h => (mem_sdiff.mp ((commonMem G).mp h).1).1
  have t : T ⊆ W \ E := fun _ h => mem_sdiff.mpr ⟨tw h,
    fun i => (mem_sdiff.mp ((commonMem G).mp i).1).2 h⟩
  have e : (W \ E) \ T = rest G W T := by
    ext v
    simp only [mem_sdiff,rest,E]
    tauto
  have j := runion G E (W \ E)
  rw [union_sdiff_of_subset w] at j
  have l : rk G E ≤ 1 := stableLow G (Ink.stable G tw cl three cap)
  have k := runion G T ((W \ E) \ T)
  rw [union_sdiff_of_subset t,e,clRank G cl,three] at k
  by_contra bad
  have low' : rk G ((W \ E) \ T) < 5 := by rw [e]; omega
  have dg := faceDegree G (a:=5) (b:=3) (by omega) (by decide) t cl three low'
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (common G (W \ E) T).card by omega)
  obtain ⟨h,i⟩ := (commonMem G).mp hy
  obtain ⟨m,n⟩ := mem_sdiff.mp h
  exact (mem_sdiff.mp m).2 ((commonMem G).mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,n⟩,i⟩)

theorem hit (tw : T ⊆ W) (cl : G.IsClique (T : Set V)) (three : T.card = 3)
    (zt : z ∈ T) (hb : b ∈ common G W T) (high : 6 ≤ rk G (W \ face T z b)) :
    Split G W 6 3 := by
  obtain ⟨p,q,k⟩ := data G tw cl three zt hb
  exact ⟨_,sdiff_subset,high,by rw [Finset.sdiff_sdiff_eq_self p,clRank G q,k]⟩

theorem success (tw : T ⊆ W) (xt : x ∈ T) (hb : b ∈ common G W T)
    (hc : c ∈ common G W T) (ne : b ≠ c) (ud : U ⊆ rest G W T)
    (bu : ∀ u ∈ U, G.Adj b u) (xu : ∀ u ∈ U, G.Adj x u)
    (rigid : ∀ h : V → ℕ, Proper G (rest G W T) h → ((rest G W T).image h).card ≤ 5 →
        4 ≤ (U.image h).card) : 6 ≤ rk G (W \ face T x c) := by
  by_contra! low
  obtain ⟨h,hh,k⟩ := (color_minimum G (W \ face T x c)).1
  change ((W \ face T x c).image h).card = rk G (W \ face T x c) at k
  have sz : ((W \ face T x c).image h).card ≤ 5 := by omega
  have sub := keep G (z:=x) hc
  have sm := cross G tw xt hb hc ne ud bu xu hh sz
  have big := rigid h (fun _ p _ q => hh _ (sub p) _ (sub q))
    ((card_le_card (image_subset_image sub)).trans sz)
  omega

theorem clash (tw : T ⊆ W) (xt : x ∈ T) (hb : b ∈ common G W T)
    (hc : c ∈ common G W T) (ne : b ≠ c) (nx : x ≠ z)
    (k : Cell G W T z b f U) (h : Proper G (W \ face T x c) g)
    (sz : ((W \ face T x c).image g).card ≤ 5) : Separates U f g := by
  obtain ⟨d,m,im,_,_,bu,xu⟩ := k
  have sm := cross G tw xt hb hc ne d bu (xu x xt nx) h sz
  exact distinguish (im.trans m.symm) (by omega)

/-- Only triangles on an edge joining T to one of its extensions. -/
def Blocked (W T : Finset V) : Prop :=
  ∀ z ∈ T, ∀ b ∈ common G W T, ∀ Q ⊆ W, G.IsClique (Q : Set V) →
    Q.card = 3 → z ∈ Q → b ∈ Q → rk G (W \ Q) < 6

theorem grid (rank : rk G W = 8) (low : rk G (W \ T) < 6) (blocked : Blocked G W T)
    (tw : T ⊆ W) (cl : G.IsClique (T : Set V)) (three : T.card = 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) :
    5 ≤ (common G W T).card ∧ rk G (rest G W T) = 5 ∧
    ∃ (F : V → V → V → ℕ) (S : V → V → Finset V),
      ∀ z ∈ T, ∀ b ∈ common G W T, Cell G W T z b (F z b) (S z b) := by
  classical
  have h := faceDegree G (a:=6) (b:=3) (by omega) (by decide) tw cl three low
  have each : ∀ z ∈ T, ∀ b ∈ common G W T, ∃ f U, Cell G W T z b f U := by
    intro z zt b hb
    obtain ⟨pw,cp,np⟩ := data G tw cl three zt hb
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T.erase z).card by
      rw [card_erase_of_mem zt,three]; decide)
    exact selectCell G rank tw cl three cap zt hb
      (blocked x (mem_erase.mp hx).2 b hb _ pw cp np (mem_insert_of_mem hx) (mem_insert_self _ _))
  choose! F S k using each
  exact ⟨h,five G rank tw cl three cap low,F,S,k⟩
#print axioms five
#print axioms hit
#print axioms success
#print axioms clash
#print axioms grid
end E628.GridAttack
