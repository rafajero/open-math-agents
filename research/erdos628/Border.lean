import Cut

/- Erdős 628 P17. Rafael Jerônimo (@rafajero) with Codex.
   The separator colouring interface is from @rautej1 (R3.H2) and
   the chromatic minimum is the R2 interface of @aptimass. -/
namespace E628.Border

open Finset E628.Block E628.Partners E628.Cut OMA.R_Erdos628_erdos_628_R2

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B S T : Finset V} {a b k : ℕ} {t p q : V}

omit [DecidableEq V] in
/-- A palette bound for a natural-number rank with finite colour labels. -/
theorem palette {f : V → Fin k} {P : Finset (Fin k)}
    (hf : TihanySeparator.Proper G T f) (used : T.image f ⊆ P) : rk G T ≤ P.card := by
  have proper : Proper G T (fun x => (f x).val) :=
    fun x hx y hy e eq => hf x hx y hy e (Fin.ext eq)
  have bound : rk G T ≤ (T.image fun x => (f x).val).card :=
    (color_minimum G _).2 ⟨_,proper,rfl⟩
  have sub : (T.image fun x => (f x).val) ⊆ P.image Fin.val := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem Fin.val (used (mem_image_of_mem f hx))
  exact bound.trans ((card_le_card sub).trans card_image_le)

/-- Keep the colour of t, discarding the colours of the other boundary
vertices. The two sides now meet in at most one vertex. -/
theorem pin (rank : rk G W = a + b - 1) (hb : 2 ≤ b)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card = a) (ht : t ∈ W \ (A ∪ B))
    {f : V → Fin (a + b - 2)} (hf : TihanySeparator.Proper G (W \ A) f)
    (rain : TihanySeparator.Rainbow (W \ (A ∪ B)) f) :
    b ≤ rk G (insert t A) := by
  let S := W \ (A ∪ B)
  let P := (S.erase t).image f
  let T := (W \ A).filter fun x => f x ∈ P
  let H := W \ T
  change S.card = a at sz
  change t ∈ S at ht
  have pos := card_pos.mpr (show S.Nonempty from ⟨t,ht⟩)
  have card : P.card = a - 1 := by
    have inj : Set.InjOn f (↑(S.erase t) : Set V) :=
      fun _ hu _ hv e => rain (mem_erase.mp hu).2 (mem_erase.mp hv).2 e
    rw [show P = (S.erase t).image f from rfl,card_image_of_injOn inj,card_erase_of_mem ht,sz]
  have small : rk G T ≤ P.card := by
    apply palette G (TihanySeparator.restrict G hf (filter_subset _ _))
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hu).2
  have bound := runion G (W \ T) T
  have tw : T ⊆ W := (filter_subset _ _).trans sdiff_subset
  rw [sdiff_union_of_subset tw] at bound
  have high : b ≤ rk G H := by unfold H; omega
  have sub : H \ A ⊆ W \ A := fun _ hu =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hu).1).1,(mem_sdiff.mp hu).2⟩
  have low : rk G (H \ A) < b := by
    have used : (H \ A).image f ⊆ univ \ P := by
      intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      exact mem_sdiff.mpr ⟨mem_univ _,fun m =>
        (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (mem_filter.mpr ⟨sub hu,m⟩)⟩
    have d := palette G (TihanySeparator.restrict G hf sub) used
    rw [card_sdiff_of_subset (subset_univ P),card_univ,Fintype.card_fin] at d
    omega
  have left : H \ B ⊆ insert t A := by
    intro u hu
    obtain ⟨hh,nb⟩ := mem_sdiff.mp hu
    obtain ⟨uw,nt⟩ := mem_sdiff.mp hh
    by_cases ua : u ∈ A
    · exact mem_insert_of_mem ua
    apply mem_insert.mpr
    left
    by_contra ne
    have us : u ∈ S := mem_sdiff.mpr ⟨uw,fun m => (mem_union.mp m).elim ua nb⟩
    exact nt (mem_filter.mpr ⟨mem_sdiff.mpr ⟨uw,ua⟩,
      mem_image_of_mem f (show u ∈ S.erase t from mem_erase.mpr ⟨ne,us⟩)⟩)
  have only {u : V} (hu : u ∈ H \ (A ∪ B)) : u = t := by
    obtain ⟨hh,no⟩ := mem_sdiff.mp hu
    have m := left (mem_sdiff.mpr ⟨hh,fun z => no (mem_union_right _ z)⟩)
    exact (mem_insert.mp m).resolve_right (fun z => no (mem_union_left _ z))
  have cl : G.IsClique (↑(H \ (A ∪ B)) : Set V) :=
    fun _ hu _ hv ne => False.elim (ne ((only hu).trans (only hv).symm))
  exact ((cliqueSide G hb high dis anti cl).resolve_right (not_le.mpr low)).trans (rmono G left)

#print axioms palette
#print axioms pin

/-- A nonedge forced to use distinct colours in every k-colouring
can be removed without dropping the rank below k. -/
theorem forcedPair (hk : 0 < k) (anti : ¬ G.Adj p q)
    (forced : ∀ f : V → Fin k, TihanySeparator.Proper G T f → f p ≠ f q) :
    k ≤ rk G (T \ {p,q}) := by
  by_contra! low
  let c : Fin k := ⟨0,hk⟩
  have room : rk G (T \ {p,q}) ≤ ((univ : Finset (Fin k)).erase c).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨g,hg,used,_⟩ := TihanySeparator.paint G hk _ room
  have st : Stable G {p,q} := by
    intro u hu v hv e
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact e.ne rfl
    · exact anti e
    · exact anti e.symm
    · exact e.ne rfl
  have other {u : V} (hu : u ∈ T) (no : u ∉ ({p,q} : Finset V)) : g u ≠ c :=
    (mem_erase.mp (used (mem_image_of_mem g (mem_sdiff.mpr ⟨hu,no⟩)))).1
  let f := fun u => if u ∈ ({p,q} : Finset V) then c else g u
  have hf : TihanySeparator.Proper G T f := by
    intro u hu v hv e
    by_cases up : u ∈ ({p,q} : Finset V) <;> by_cases vp : v ∈ ({p,q} : Finset V)
    · exact False.elim (st u up v vp e)
    · simpa only [f,if_pos up,if_neg vp] using (other hv vp).symm
    · simpa only [f,if_neg up,if_pos vp] using other hu up
    · simpa only [f,if_neg up,if_neg vp] using
        hg _ (mem_sdiff.mpr ⟨hu,up⟩) _ (mem_sdiff.mpr ⟨hv,vp⟩) e
  exact forced f hf (by simp [f])

/-- A low side at the boundary |S|=a gives a stronger split when S
has a nonedge. Only the deletion of A is assumed to lower the rank. -/
theorem lowCut (rank : rk G W = a + b - 1) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (drop : rk G (W \ A) < rk G W) (aw : A ⊆ W)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card = a) (nc : ¬ G.IsClique (↑(W \ (A ∪ B)) : Set V))
    (lo : rk G A < b) : Split G W (a + b - 2) b := by
  let k := a + b - 2
  have pos : 0 < k := by unfold k; omega
  have hard : k < rk G W := by unfold k; omega
  have fit : TihanySeparator.rank G (W \ A) ≤ k := by
    change rk G (W \ A) ≤ k
    unfold k
    omega
  have low : rk G A + (W \ (A ∪ B)).card ≤ k + 1 := by unfold k; omega
  have rain : ∀ f : V → Fin k, TihanySeparator.Proper G (W \ A) f →
      TihanySeparator.Rainbow (W \ (A ∪ B)) f :=
    fun _ hf => TihanySeparator.forced G pos hard hf anti low
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,ne,miss⟩ := (SimpleGraph.not_isClique_iff G).mp nc
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G pos (univ : Finset (Fin k))
    (by simpa using fit)
  have big := pin G rank hb dis anti sz (t := u) hu hf (rain f hf)
  have rest : k ≤ rk G ((W \ A) \ {u,v}) := forcedPair G pos miss
    (fun g hg e => ne (Subtype.ext (rain g hg hu hv e)))
  have sub : (W \ A) \ {u,v} ⊆ W \ insert u A := by
    intro z hz
    obtain ⟨za,no⟩ := mem_sdiff.mp hz
    obtain ⟨zw,na⟩ := mem_sdiff.mp za
    exact mem_sdiff.mpr ⟨zw,fun m =>
      (mem_insert.mp m).elim (fun eq => no (mem_insert.mpr (Or.inl eq))) na⟩
  exact ⟨W \ insert u A,sdiff_subset,rest.trans (rmono G sub),by
    rw [Finset.sdiff_sdiff_eq_self (insert_subset (mem_sdiff.mp hu).1 aw)]
    exact big⟩

/-- The low-side branch for the six-vertex cut of a critical rank-eight graph. -/
theorem lowSix (rank : rk G W = 8) (crit : ∀ u ∈ W, rk G (W.erase u) < rk G W)
    (aw : A ⊆ W) (_bw : B ⊆ W) (an : A.Nonempty) (_bn : B.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card = 6) (nc : ¬ G.IsClique (↑(W \ (A ∪ B)) : Set V))
    (lo : rk G A ≤ 2) : Split G W 6 3 := by
  obtain ⟨x,hx⟩ := an
  have sub : W \ A ⊆ W.erase x := fun _ h => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp h).2 (e ▸ hx),(mem_sdiff.mp h).1⟩
  have drop := lt_of_le_of_lt (rmono G sub) (crit x (aw hx))
  obtain ⟨U,uw,high,r⟩ := lowCut G (a := 6) (b := 3) rank (by decide) (by decide)
    drop aw dis anti sz nc (Nat.lt_succ_of_le lo)
  exact ⟨U,uw,le_trans (by decide) high,r⟩

#print axioms forcedPair
#print axioms lowCut
#print axioms lowSix
end E628.Border
