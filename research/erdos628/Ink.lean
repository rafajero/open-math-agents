import ThreeCase
/- Erdős 628 P56. Rafael Jerônimo (@rafajero) with Codex.
   A palette certificate for an arbitrary triangle with an (a-1)-colourable
   complement. Uses the R2 colour interface of @aptimass. -/
namespace E628.Ink
open Finset E628.Block E628.Partners E628.Second E628.Escape
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W T R Y U : Finset V} {a : ℕ} {x : V} {f : V → ℕ}

omit [Fintype V] in
theorem select (r : (R.image f).Nonempty) :
    ∃ U ⊆ R, U.card = (R.image f).card ∧ U.image f = R.image f := by
  classical
  obtain ⟨i,hi⟩ := r
  obtain ⟨v,_,_⟩ := mem_image.mp hi
  let _ : Nonempty V := ⟨v⟩
  have all : ∀ j ∈ R.image f, ∃ u ∈ R, f u = j := fun _ h => mem_image.mp h
  choose! p hp ep using all
  let U := (R.image f).image p
  have h : U ⊆ R := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact hp _ hj
  have im : U.image f = R.image f := by
    apply Subset.antisymm (image_subset_image h)
    intro j hj
    exact mem_image.mpr ⟨_,mem_image_of_mem p hj,ep j hj⟩
  exact ⟨U,h,le_antisymm card_image_le (im ▸ (card_image_le (s:=U) (f:=f))),im⟩

theorem rainbow (rank : rk G W = a + 2) (ha : 2 ≤ a) (tw : T ⊆ W)
    (cl : G.IsClique (T : Set V)) (three : T.card = 3) (low : rk G (W \ T) < a) :
    ∃ f : V → ℕ, ∃ U ⊆ common G W T, Proper G (W \ T) f ∧
      ((W \ T).image f).card = a - 1 ∧ U.card = a - 1 ∧ (U.image f).card = a - 1 := by
  obtain ⟨f,hf,eq⟩ := (color_minimum G (W \ T)).1
  change ((W \ T).image f).card = rk G (W \ T) at eq
  have b := runion G T (W \ T)
  rw [union_sdiff_of_subset tw,clRank G cl,three] at b
  have sz : ((W \ T).image f).card = a - 1 := by omega
  have all : (W \ T).image f ⊆ (common G W T).image f := by
    intro i hi
    let I := (W \ T).filter (fun t => f t = i)
    have cls : Class G (W \ T) I a := colorClass G hf (by omega) hi
    obtain ⟨g,hg,k⟩ := (color_minimum G T).1
    change (T.image g).card = rk G T at k
    rw [clRank G cl,three] at k
    have dis : Disjoint T I := disjoint_left.mpr
      (fun _ ht h => (mem_sdiff.mp (cls.1 h)).2 ht)
    have add := absorb G (g:=g) hg cls.2.1 dis
    by_contra bad
    have no : sig G T I g = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨h,m⟩ := (sigMem G).mp hu
      apply bad
      refine mem_image.mpr ⟨u,?_,(mem_filter.mp h).2⟩
      rw [← (cliquePalette G (W:=W) cl rfl (g:=g) hg).1]
      exact (sigMem G).mpr ⟨cls.1 h,m⟩
    rw [no,sdiff_empty] at add
    have cov : W ⊆ (T ∪ I) ∪ ((W \ T) \ I) := by
      intro u hu
      simp only [mem_union,mem_sdiff]
      tauto
    have d := (rmono G cov).trans (runion G _ _)
    have := cls.2.2
    omega
  have both : (common G W T).image f = (W \ T).image f :=
    Subset.antisymm (image_subset_image (fun _ h => ((commonMem G).mp h).1)) all
  have n : ((common G W T).image f).card = a - 1 := by rw [both,sz]
  obtain ⟨U,sub,szU,im⟩ := select (R:=common G W T) (f:=f) (card_pos.mp (by omega))
  exact ⟨f,U,sub,hf,sz,szU.trans n,by rw [im,n]⟩

omit [Fintype V] in
theorem fewer (hf : Proper G (insert x Y) f)
    (sz : ((insert x Y).image f).card ≤ a - 1)
    (uy : U ⊆ Y) (touch : ∀ u ∈ U, G.Adj x u) : (U.image f).card < a - 1 := by
  have sub : U.image f ⊆ ((insert x Y).image f).erase (f x) := by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    exact mem_erase.mpr ⟨hf u (mem_insert_of_mem (uy hu)) x (mem_insert_self _ _)
      (touch u hu).symm,mem_image_of_mem _ (mem_insert_of_mem (uy hu))⟩
  exact (card_le_card sub).trans_lt ((card_erase_lt_of_mem
    (mem_image_of_mem f (mem_insert_self x Y))).trans_le sz)

theorem stable (tw : T ⊆ W) (cl : G.IsClique (T : Set V)) (three : T.card = 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) :
    Stable G (common G W T) := by
  intro u hu v hv uv
  have cuv : G.IsClique (↑({u,v} : Finset V) : Set V) := by
    intro p hp q hq ne
    simp only [mem_coe,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
      first | assumption | exact False.elim (ne rfl) | exact uv.symm
  have sub := insert_subset hu (singleton_subset_iff.mpr hv)
  have cq := enlargeClique G cl sub cuv
  have sw : ({u,v} : Finset V) ⊆ W := fun _ h =>
    (mem_sdiff.mp ((commonMem G).mp (sub h)).1).1
  have dis : Disjoint T ({u,v} : Finset V) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp ((commonMem G).mp (sub k)).1).2 h
  have lim := cap _ (union_subset tw sw) cq
  rw [card_union_of_disjoint dis,three,card_pair uv.ne] at lim
  omega
#print axioms select
#print axioms rainbow
#print axioms fewer
#print axioms stable
end E628.Ink
