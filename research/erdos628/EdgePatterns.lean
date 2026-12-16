import AllCores
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   Independent simultaneous deletions leave distinguishable partitions
   even on the bipartite remainder of the common neighbourhood. -/
namespace E628.EdgePatterns
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.PinnedEdge E628.AllCores
open E628.SameRow E628.FourTraces
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K I D R : Finset V} {u v : V} {f g : V → Fin 5}

theorem large (low : rk G R ≤ 3) : ∃ I ⊆ R, Stable G I ∧
    R.card ≤ 3 * I.card ∧ rk G (R \ I) ≤ 2 := by
  classical
  obtain ⟨c,hc,_,_⟩ := TihanySeparator.paint G (k:=3) (by decide) univ (S:=R)
    (by rw [card_univ,Fintype.card_fin]; exact low)
  let A := fun i => R.filter fun x => c x = i
  obtain ⟨i,_,m⟩ := exists_max_image univ (fun i => (A i).card)
    (show (univ : Finset (Fin 3)).Nonempty from ⟨0,mem_univ _⟩)
  refine ⟨A i,filter_subset _ _,?_,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨xr,cx⟩ := mem_filter.mp hx
    obtain ⟨yr,cy⟩ := mem_filter.mp hy
    exact hc _ xr _ yr e (cx.trans cy.symm)
  · have s := sum_le_sum m
    simp only [A,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
      sum_card_fiberwise_eq_card_filter,mem_univ,filter_true] at s
    exact s
  · have sub : (R \ A i).image c ⊆ univ.erase i := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      obtain ⟨r,n⟩ := mem_sdiff.mp hx
      exact mem_erase.mpr ⟨fun e => n (mem_filter.mpr ⟨r,e⟩),mem_univ _⟩
    have b : rk G (R \ A i) ≤ ((R \ A i).image c).card :=
      TihanyCompression.lower G (fun _ h _ j => hc _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp j).1)
    exact b.trans ((card_le_card sub).trans (by simp))

/-- A change of deleted vertex forces a merger inside the first
vertex's own neighbourhood, all within the same comparison domain. -/
theorem merge (rank : rk G W = 8) (kw : K ⊆ W)
    (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (ui : u ∈ I) (vi : v ∈ I) (si : Stable G I)
    (ne : u ≠ v) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (hg : TihanySeparator.Proper G ((W \ K).erase v) g) :
    ∃ x ∈ common G W K \ I, ∃ y ∈ common G W K \ I,
      G.Adj u x ∧ G.Adj u y ∧ f x ≠ f y ∧ g x = g y := by
  classical
  have h := AllCores.force G rank kw ck two ur hf
  choose t r e c using h
  have y : ∀ i, t i ∈ common G W K \ I := fun i =>
    mem_sdiff.mpr ⟨r i,fun x => si u ui _ x (e i)⟩
  have u0 := mem_erase.mpr ⟨ne,((commonMem G).mp ur).1⟩
  have miss : ∀ i, g (t i) ≠ g u := by
    intro i
    have x : t i ≠ v := fun eq => (mem_sdiff.mp (y i)).2 (eq.symm ▸ vi)
    exact hg _ (mem_erase.mpr ⟨x,((commonMem G).mp (r i)).1⟩) _ u0 (e i).symm
  by_contra! bad
  have inj : Function.Injective (fun i => g (t i)) := by
    intro i j eq
    by_contra n
    have d : f (t i) ≠ f (t j) := by rw [c,c]; exact n
    exact bad _ (y i) _ (y j) (e i) (e j) d eq
  obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp inj) (g u)
  exact miss i hi

theorem distinct (rank : rk G W = 8) (kw : K ⊆ W)
    (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ir : I ⊆ common G W K) (si : Stable G I)
    {F : V → V → Fin 5}
    (good : ∀ x ∈ common G W K, TihanySeparator.Proper G ((W \ K).erase x) (F x)) :
    Set.InjOn (fun x => trace (common G W K \ I) (fun z => (F x z).val)) (I : Set V) := by
  intro u ui v vi eq
  by_contra ne
  obtain ⟨x,hx,y,hy,_,_,d,s⟩ := merge G rank kw ck two (ir ui) ui vi si ne
    (good _ (ir ui)) (good _ (ir vi))
  exact d (Fin.ext (transport (f:=fun t => (F v t).val) (g:=fun t => (F u t).val) eq.symm hx hy (congrArg Fin.val s)))

theorem simultaneous (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2) :
    ∃ I ⊆ common G W K, Stable G I ∧ (common G W K).card ≤ 3 * I.card ∧
      rk G (common G W K \ I) ≤ 2 ∧
      ∀ F : V → V → Fin 5,
        (∀ x ∈ common G W K, TihanySeparator.Proper G ((W \ K).erase x) (F x)) →
        Set.InjOn (fun x => trace (common G W K \ I) (fun z => (F x z).val)) (I : Set V) := by
  obtain ⟨I,ir,si,b,s⟩ := large G (EdgeThree.three G rank ns cap kw ck two).1
  exact ⟨I,ir,si,b,s,fun _ h => distinct G rank kw ck two ir si h⟩
#print axioms large
#print axioms merge
#print axioms distinct
#print axioms simultaneous
end E628.EdgePatterns
