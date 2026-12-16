import TurnGap
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

open OMA.R_Erdos628_erdos_628_R2 (color_minimum)

theorem liftOne (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (lo : rk G ((W \ K) \ D) ≤ 3)
    (h : Hit G W K u T) (dt : D ⊆ W \ T)
    (zT : z ∈ common G W T \ D) (at' : a ∈ T) (ak : a ∈ K) :
    Base G W {a,z} ∧ Target G W 3 (rotate K T z) ∧ D ⊆ W \ rotate K T z ∧
      (B₀ (rotate K T z) \ D).card ≤ 1 ∧ 4 ≤ (B₀ (rotate K T z) ∩ D).card ∧
      rotate K T z ∈ signatures G W (W \ ((W \ K) \ D)) := by
  obtain ⟨zt,zd⟩ := mem_sdiff.mp zT
  obtain ⟨b,q,c,_⟩ := switched G two h zt at' ak
  have sub : rotate K T z ⊆ (W \ K) \ D := by
    apply insert_subset (mem_sdiff.mpr ⟨offBase G h two zt,zd⟩)
    exact fun _ m => mem_sdiff.mpr ⟨sdiff_subset_sdiff h.1.1 (Subset.refl _) m,
      fun i => (mem_sdiff.mp (dt i)).2 (mem_sdiff.mp m).1⟩
  obtain ⟨l,n⟩ := smallLoss G sys q sub lo c
  exact ⟨b,q,fun _ d => mem_sdiff.mpr ⟨(mem_sdiff.mp (dt d)).1,fun i =>
    (mem_sdiff.mp (sub i)).2 d⟩,(card_le_card l).trans (card_singleton _).le,n,
    (exactCatalogue G sys lo).mpr ⟨q,sub⟩⟩

/-- A many-to-one restriction with a fixed visible palette produces
one distinct new trace per member after the change of edge. -/
theorem liftFamily (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (lo : rk G ((W \ K) \ D) ≤ 3)
    (big : 3 ≤ M.card) (fix : FixedEdge K M)
    (all : ∀ T ∈ M, Hit G W K u T ∧ D ⊆ W \ T ∧ (B₀ T \ D).card ≤ 1)
    (same : ∀ T ∈ M, trace D (P T) = trace D g)
    (pal : ∀ T ∈ M, ∀ U ∈ M, (B₀ T ∩ D).image g = (B₀ U ∩ D).image g) :
    ∃ a ∈ K, ∃ r : Finset V → V, Set.InjOn r (↑M : Set (Finset V)) ∧
      (∀ T ∈ M, r T ∈ common G W T \ D ∧
        (∀ U ∈ M, U ≠ T → ∀ x ∈ U \ T, ¬ G.Adj (r T) x) ∧
        Base G W {a,r T} ∧ Target G W 3 (rotate K T (r T)) ∧
        D ⊆ W \ rotate K T (r T) ∧ (B₀ (rotate K T (r T)) \ D).card ≤ 1 ∧
        trace D (P (rotate K T (r T))) ≠ trace D g) ∧
      Set.InjOn (fun T => trace D (P (rotate K T (r T)))) (↑M : Set (Finset V)) := by
  have base : ∀ T ∈ M, Target G W 3 T ∧ D ⊆ W \ T ∧ (B₀ T \ D).card ≤ 1 :=
    fun _ m => ⟨(all _ m).1.1,(all _ m).2⟩
  obtain ⟨r,inj,p⟩ := uniqueWitness G sys (by omega) base same pal
  have st {T U} (i : T ∈ M) (j : U ∈ M) x (m : x ∈ T \ U) y (l : y ∈ U \ T) :=
    stableLeaves G sys big fix base same pal i j m l
  obtain ⟨a,ak,b,_,m⟩ := fix
  have e T (i : T ∈ M) := liftOne G sys two lo (all T i).1 (all T i).2.1
    (p T i).1 (m T i).1 ak
  have far T (i : T ∈ M) U (j : U ∈ M) (ne : T ≠ U) :=
    gap G (all T i).1 (all U j).1 ak (m T i).1 (m U j).1 ne (st i j)
      (mem_sdiff.mp (p T i).1).1 (mem_sdiff.mp (p U j).1).1 (fun h => ne (inj i j h))
  refine ⟨a,ak,r,inj,?_,?_⟩
  · intro T i
    obtain ⟨l,h,d,b',_⟩ := e T i
    refine ⟨(p T i).1,(p T i).2,l,h,d,b',?_⟩
    intro eq
    obtain ⟨U,j,n⟩ := exists_mem_ne (show 1 < M.card by omega) T
    have k := (lossBound G sys (base U j).1 h d ((same U j).trans eq.symm)).trans (base U j).2.2
    exact (show ¬ (2:ℕ) ≤ 1 by decide) ((far U j T i n).2.trans k)
  intro T i U j eq
  by_contra ne
  have k := (lossBound G sys (e T i).2.1 (e U j).2.1 (e U j).2.2.1 eq).trans
    (e T i).2.2.2.1
  exact (show ¬ (2:ℕ) ≤ 1 by decide) ((far T i U j ne).1.trans k)

#print axioms liftOne
#print axioms liftFamily
end E628.Turn
