import Seven

/- Erdős 628 P19. Rafael Jerônimo (@rafajero) with Codex.
   Uses the R3.H2 separator interface of @rautej1 and generalizes
   the pinning argument in P17 to a boundary clique. -/
namespace E628.Rain
open Finset E628.Block E628.Partners E628.Cut E628.Border
open TihanySeparator (paint)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B S U T : Finset V} {p q : V} {k : ℕ}

/-- If a trace outside a clique fits in five colours, the clique can
supply the missing rank on the A side. The trace need not be injective. -/
theorem pinBlock (rank : rk G W = 8)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {f : V → Fin 7} (hf : TihanySeparator.Proper G (W \ A) f)
    (cl : G.IsClique (U : Set V))
    (few : (((W \ (A ∪ B)) \ U).image f).card ≤ 5) :
    3 ≤ rk G (A ∪ U) := by
  obtain ⟨P,sub,pu,pc⟩ := exists_subsuperset_card_eq (subset_univ _) few (by simp)
  let T := (W \ A).filter fun x => f x ∈ P
  let H := W \ T
  have small : rk G T ≤ P.card := by
    apply palette G (TihanySeparator.restrict G hf (filter_subset _ _))
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hu).2
  have bound := runion G (W \ T) T
  have tw : T ⊆ W := (filter_subset _ _).trans sdiff_subset
  rw [sdiff_union_of_subset tw] at bound
  have high : 3 ≤ rk G H := by unfold H; omega
  have inc : H \ A ⊆ W \ A := fun _ hu =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hu).1).1,(mem_sdiff.mp hu).2⟩
  have low : rk G (H \ A) < 3 := by
    have used : (H \ A).image f ⊆ univ \ P := by
      intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      exact mem_sdiff.mpr ⟨mem_univ _,fun m =>
        (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (mem_filter.mpr ⟨inc hu,m⟩)⟩
    have d := palette G (TihanySeparator.restrict G hf inc) used
    rw [card_sdiff_of_subset pu,card_univ,Fintype.card_fin,pc] at d
    omega
  have rem : H \ (A ∪ B) ⊆ U := by
    intro x hx
    obtain ⟨xh,xab⟩ := mem_sdiff.mp hx
    obtain ⟨xw,no⟩ := mem_sdiff.mp xh
    by_contra xu
    have xs : x ∈ (W \ (A ∪ B)) \ U :=
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xw,xab⟩,xu⟩
    exact no (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xw,fun h => xab (mem_union_left _ h)⟩,
      sub (mem_image_of_mem f xs)⟩)
  have left : H \ B ⊆ A ∪ U := by
    intro x hx
    obtain ⟨xh,xb⟩ := mem_sdiff.mp hx
    by_cases xa : x ∈ A
    · exact mem_union_left _ xa
    exact mem_union_right _ (rem (mem_sdiff.mpr ⟨xh,fun h => (mem_union.mp h).elim xa xb⟩))
  have clique : G.IsClique (↑(H \ (A ∪ B)) : Set V) :=
    fun _ hu _ hv => cl (rem hu) (rem hv)
  exact ((cliqueSide G (by decide) high dis anti clique).resolve_right
    (not_le.mpr low)).trans (rmono G left)

/-- At least six colours must occur on the boundary. -/
theorem sixUsed (rank : rk G W = 8)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) (lo : rk G A ≤ 2)
    {f : V → Fin 7} (hf : TihanySeparator.Proper G (W \ A) f) :
    6 ≤ ((W \ (A ∪ B)).image f).card := by
  by_contra! bad
  have fit : rk G A + ((W \ (A ∪ B)).image f).card ≤ 7 := by omega
  have bound : rk G W ≤ 7 := TihanySeparator.fresh_boundary G (by decide) hf anti fit
  omega

omit [Fintype V] in
/-- Giving a fresh colour to a nonedge preserves properness. -/
theorem recolor {f : V → Fin k} (hf : TihanySeparator.Proper G T f)
    {c : Fin k} (fresh : c ∉ T.image f) (anti : ¬ G.Adj p q) :
    TihanySeparator.Proper G T (fun u => if u ∈ ({p,q} : Finset V) then c else f u) := by
  have st : Stable G {p,q} := by
    intro u hu v hv e
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact e.ne rfl
    · exact anti e
    · exact anti e.symm
    · exact e.ne rfl
  have other {u : V} (hu : u ∈ T) : f u ≠ c :=
    fun eq => fresh (mem_image.mpr ⟨u,hu,eq⟩)
  intro u hu v hv e
  by_cases up : u ∈ ({p,q} : Finset V) <;> by_cases vp : v ∈ ({p,q} : Finset V)
  · exact False.elim (st u up v vp e)
  · simpa only [if_pos up,if_neg vp] using (other hv).symm
  · simpa only [if_neg up,if_pos vp] using other hu
  · simpa only [if_neg up,if_neg vp] using hf _ hu _ hv e

#print axioms pinBlock
#print axioms sixUsed
#print axioms recolor

/-- A six-colouring of T already repeats a colour on seven boundary
points. Unless the five others form a clique, a seventh colour creates
a second disjoint repetition. Only the boundary clique number matters. -/
theorem fullRank (sz : S.card = 7)
    (cap : ∀ D ⊆ S, G.IsClique (D : Set V) → D.card ≤ 4)
    (used : ∀ f : V → Fin 7, TihanySeparator.Proper G T f → 6 ≤ (S.image f).card)
    (st : S ⊆ T) : 7 ≤ rk G T := by
  by_contra! low
  let c : Fin 7 := 0
  have fit : rk G T ≤ ((univ : Finset (Fin 7)).erase c).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨f,hf,sub,_⟩ := paint G (by decide : 0 < 7) _ fit
  have fresh : c ∉ T.image f := fun m => notMem_erase _ _ (sub m)
  have fail : ¬ Set.InjOn f (S : Set V) := by
    intro inj
    have h := card_le_card ((image_subset_image st).trans sub)
    rw [card_image_of_injOn inj,sz,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    omega
  unfold Set.InjOn at fail
  push Not at fail
  obtain ⟨x,hx,y,hy,eq,ne⟩ := fail
  let U := S \ {x,y}
  have us : U ⊆ S := sdiff_subset
  have size : U.card = 5 := by
    have xy : ({x,y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    unfold U
    rw [card_sdiff_of_subset xy,card_pair ne,sz]
  have nc : ¬ G.IsClique (U : Set V) := fun cl => by
    have z := cap U us cl
    omega
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,uv,miss⟩ := (SimpleGraph.not_isClique_iff G).mp nc
  let g := fun z => if z ∈ ({u,v} : Finset V) then c else f z
  have hg : TihanySeparator.Proper G T g := recolor G hf fresh miss
  have tiny : (U.image g).card < U.card := by
    refine lt_of_le_of_ne card_image_le ?_
    intro ce
    exact uv (Subtype.ext ((card_image_iff.mp ce) hu hv (by simp [g])))
  have out {z : V} (h : z ∈ ({x,y} : Finset V)) : g z = f x := by
    have zz : z ∉ ({u,v} : Finset V) := by
      intro m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact (mem_sdiff.mp hu).2 h
      · exact (mem_sdiff.mp hv).2 h
    simp only [g,if_neg zz]
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · rfl
    · exact eq.symm
  have inc : S.image g ⊆ insert (f x) (U.image g) := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    by_cases zxy : z ∈ ({x,y} : Finset V)
    · exact mem_insert.mpr (Or.inl (out zxy))
    · exact mem_insert_of_mem (mem_image_of_mem g (mem_sdiff.mpr ⟨hz,zxy⟩))
  have up := (card_le_card inc).trans (card_insert_le _ _)
  have bottom := used g hg
  omega

/-- Once the complementary rank is seven, a single repeated boundary
colour permits a split. The deletion vertex can be any third point. -/
theorem rainbowOfRank (rank : rk G W = 8) (full : 7 ≤ rk G (W \ A))
    (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card = 7)
    (f : V → Fin 7) (hf : TihanySeparator.Proper G (W \ A) f) :
    TihanySeparator.Rainbow (W \ (A ∪ B)) f := by
  let S := W \ (A ∪ B)
  change S.card = 7 at sz
  intro x hx y hy eq
  by_contra ne
  have xy : ({x,y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
  have pos : 0 < (S \ {x,y}).card := by rw [card_sdiff_of_subset xy,card_pair ne,sz]; decide
  obtain ⟨t,ht⟩ := card_pos.mp pos
  obtain ⟨ts,nxy⟩ := mem_sdiff.mp ht
  have few : ((S \ {t}).image f).card ≤ 5 := by
    have bad : ¬ Set.InjOn f (↑(S \ {t}) : Set V) := by
      intro inj
      have xt : x ∉ ({t} : Finset V) := fun h =>
        nxy (mem_insert.mpr (Or.inl (mem_singleton.mp h).symm))
      have yt : y ∉ ({t} : Finset V) := fun h =>
        nxy (mem_insert.mpr (Or.inr (mem_singleton.mpr (mem_singleton.mp h).symm)))
      exact ne (inj (mem_sdiff.mpr ⟨hx,xt⟩) (mem_sdiff.mpr ⟨hy,yt⟩) eq)
    have strict := lt_of_le_of_ne (card_image_le (f:=f) (s:=S \ {t}))
      (fun e => bad (card_image_iff.mp e))
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr ts),sz,card_singleton] at strict
    omega
  have cl : G.IsClique (↑({t} : Finset V) : Set V) :=
    fun _ hu _ hv no => False.elim (no ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
  have big := pinBlock G rank dis anti hf cl few
  have sub : A ∪ {t} ⊆ W := union_subset aw (singleton_subset_iff.mpr (mem_sdiff.mp ts).1)
  have low := lowOutside G ns sub big
  have cover : W \ A ⊆ (W \ (A ∪ {t})) ∪ {t} := by
    intro z hz
    simp only [mem_sdiff,mem_union] at hz ⊢
    tauto
  have bound := (rmono G cover).trans (runion G _ _)
  have one := clRank G cl
  rw [card_singleton] at one
  omega

#print axioms fullRank
#print axioms rainbowOfRank

/-- The low side of a seven-point separation. A strict deletion suffices
in place of full criticality. The clique bound is used only on the separator. -/
theorem lowRainbow (rank : rk G W = 8) (drop : rk G (W \ A) < 8)
    (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card = 7) (lo : rk G A ≤ 2)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) :
    rk G (W \ A) = 7 ∧ ∀ f : V → Fin 7, TihanySeparator.Proper G (W \ A) f →
      TihanySeparator.Rainbow (W \ (A ∪ B)) f := by
  have st : W \ (A ∪ B) ⊆ W \ A := by
    intro z hz
    simp only [mem_sdiff,mem_union] at hz ⊢
    tauto
  have full := fullRank G sz (fun D ds => cap D (ds.trans sdiff_subset))
    (fun _ hf => sixUsed G rank anti lo hf) st
  exact ⟨by omega,rainbowOfRank G rank full ns aw dis anti sz⟩

#print axioms lowRainbow
end E628.Rain
