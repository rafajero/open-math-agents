import HighCut
/-!
# Loebl–Komlós–Sós with minimum degree k-5 on the high vertices

LKS-05 · @rafajero with Codex · Lean 4.33.1 · partial toward the full conjecture.

LKS.Result.min_five proves the claim for all k and all host orders n
under one extra assumption on H = {x | k ≤ G.degree x}. Every vertex in H
has at least k-5 neighbors in H. The low vertices have no additional
degree constraint. LKS.Combine.split gives a separate sufficient condition
on two disjoint sets, with no median assumption.

Import HighCut.lean from rafajero/open-math-agents, research-notes,
research/aist-loebl-komlos-sos-conjecture/ at 78a2a219de25f24a8173d0b69cc91cd69c98d0d2.
See FourSpare.lean at 4ce14b36ad204db025ee9be787883e8f066f004c and its
header for dependencies, including R1 by @Jakeybakeypants and R1.H2 by
@PhantasticUniverse, PR 219990. Uses their path lemmas and leaf extension.
Mathematical background includes Bazgan, Li and Woźniak, and Piguet and
Stein. The occupancy argument adapts RI18 and RI19 from our earlier
work on partial embeddings. Problem statement by @Rickxscz.

For m nonleaves, the final dense case with average > m-2 in G[H]
and minimum at least m-3 is covered in ordinary mathematics by
Eaton and Tiner, Ars Combinatoria 95 (2010), 373–382, with the weaker
minimum m-4. See https://digitalcommons.uri.edu/math_facpubs/115/
and, for the special case of spiders, Fan and Sun, Discrete Math. 307
(2007), 3055–3062. Here we prove the needed bound directly via rotation.
No external extremal result is used as an axiom.
-/

section
/-!
# Frame lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Frame
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}

/-- A maximum partial embedding among all those satisfying a property. -/
lemma best (P : ∀ U, PartEmb T G U → Prop)
    {K} (f : PartEmb T G K) (start : P K f) :
    ∃ U, ∃ g : PartEmb T G U, P U g ∧ ∀ W, ∀ h : PartEmb T G W, P W h → W.card ≤ U.card := by
  classical
  let D := univ.filter fun W => ∃ h, P W h
  have exists_mem (W) (h : PartEmb T G W) (e : P W h) : W ∈ D :=
    mem_filter.mpr ⟨mem_univ _,h,e⟩
  obtain ⟨U,a,b⟩ := exists_max_image D card ⟨K,exists_mem _ f start⟩
  obtain ⟨g,c⟩ := (mem_filter.mp a).2
  exact ⟨U,g,c,fun W h e => b W (exists_mem W h e)⟩

lemma attach {p : Fin (k+1) → Fin (k+1)}
    (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {U : Finset (Fin (k+1))} (closed : ∀ x ∈ U, p x ∈ U)
    (f : PartEmb T G U) {u w : Fin (k+1)} (hu : u ∈ U) (hw : w ∉ U) (aw : T.Adj u w)
    {z : Fin n} (fresh : z ∉ U.image f.toFun) (adj : G.Adj z (f.toFun u)) :
    ∃ g : PartEmb T G (insert w U), (∀ x ∈ insert w U, p x ∈ insert w U) ∧
      g.toFun w = z ∧ ∀ x ∈ U, g.toFun x = f.toFun x := by
  have unique (x) (hx : x ∈ U) (ax : T.Adj w x) : p w = x :=
    (par w x ax).resolve_right (fun e => hw (e ▸ closed x hx))
  have pw := unique u hu aw.symm
  let g := f.extendOne hw fresh (fun t ht wt => by rw [← unique _ ht wt,pw]; exact adj)
  refine ⟨g,?_,?_,?_⟩
  · intro x a
    rcases mem_insert.mp a with e|h
    · rw [e,pw]; exact mem_insert_of_mem hu
    exact mem_insert_of_mem (closed x h)
  · change (if w = w then z else f.toFun w) = z
    rw [if_pos rfl]
  intro x h
  change (if x = w then z else f.toFun x) = f.toFun x
  rw [if_neg (show x ≠ w from fun e => hw (e ▸ h))]

variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Each nonleaf still outside the partial tree has its own unused
child on the opposite side. -/
lemma children {A C U : Finset (Fin (k+1))} {p : Fin (k+1) → Fin (k+1)}
    (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    (closed : ∀ x ∈ U, p x ∈ U)
    (side : ∀ y ∈ C, T.neighborFinset y ⊆ A)
    (branch : ∀ y ∈ C, 2 ≤ T.degree y) :
    (U ∩ A).card + C.card ≤ A.card + (U ∩ C).card := by
  have found (y) (hy : y ∈ C \ U) : ∃ x ∈ A \ U, p x = y := by
    obtain ⟨yc,yu⟩ := mem_sdiff.mp hy
    have h := branch y yc
    rw [← card_neighborFinset_eq_degree] at h
    have e : 0 < ((T.neighborFinset y).erase (p y)).card := by
      have := pred_card_le_card_erase (s := T.neighborFinset y) (a := p y)
      omega
    obtain ⟨x,hx⟩ := card_pos.mp e
    obtain ⟨ne,xn⟩ := mem_erase.mp hx
    have py := (par _ _ ((T.mem_neighborFinset _ _).mp xn)).resolve_left ne.symm
    exact ⟨x,mem_sdiff.mpr ⟨side y yc xn,fun g => yu (py ▸ closed x g)⟩,py⟩
  have sub : C \ U ⊆ (A \ U).image p := fun y h => mem_image.mpr (found _ h)
  have := (card_le_card sub).trans card_image_le
  have x := card_sdiff_add_card_inter A U
  have y := card_sdiff_add_card_inter C U
  rw [inter_comm A U] at x
  rw [inter_comm C U] at y
  omega

omit [DecidableRel T.Adj] in
/-- At most the earlier occupants of the target pool matter. An
internal step recovers one position, since a vertex is not its own neighbor. -/
lemma free {W U : Finset (Fin (k+1))} {X : Finset (Fin n)}
    (f : PartEmb T G U) (mem : ∀ i ∈ U, f.toFun i ∈ X → i ∈ W)
    {u : Fin (k+1)} (room : (U ∩ W).card < degIn G X (f.toFun u)) :
    ∃ z ∈ X, z ∉ U.image f.toFun ∧ G.Adj z (f.toFun u) := by
  by_contra! bad
  have sub : G.neighborFinset (f.toFun u) ∩ X ⊆ (U ∩ W).image f.toFun := by
    intro v h
    obtain ⟨a,b⟩ := mem_inter.mp h
    have vin : v ∈ U.image f.toFun := by
      by_contra no
      exact bad _ b no ((G.mem_neighborFinset _ _).mp a).symm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp vin
    exact mem_image_of_mem f.toFun (mem_inter.mpr ⟨ht,mem _ ht b⟩)
  exact room.not_ge ((card_le_card sub).trans card_image_le)

omit [DecidableRel T.Adj] in
lemma internal {W U : Finset (Fin (k+1))} {X : Finset (Fin n)}
    (f : PartEmb T G U) (mem : ∀ i ∈ U, f.toFun i ∈ X → i ∈ W)
    {u : Fin (k+1)} (hu : u ∈ U) (ux : f.toFun u ∈ X)
    (room : (U ∩ W).card ≤ degIn G X (f.toFun u)) :
    ∃ z ∈ X, z ∉ U.image f.toFun ∧ G.Adj z (f.toFun u) := by
  by_contra! bad
  have sub : G.neighborFinset (f.toFun u) ∩ X ⊆ ((U ∩ W).erase u).image f.toFun := by
    intro v h
    obtain ⟨a,b⟩ := mem_inter.mp h
    have vin : v ∈ U.image f.toFun := by
      by_contra no
      exact bad _ b no ((G.mem_neighborFinset _ _).mp a).symm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp vin
    have tu : t ≠ u := fun e => ((G.mem_neighborFinset _ _).mp a).ne (congrArg f.toFun e.symm)
    exact mem_image_of_mem f.toFun (mem_erase.mpr ⟨tu,mem_inter.mpr ⟨ht,mem _ ht b⟩⟩)
  have a := room.trans ((card_le_card sub).trans card_image_le)
  have := card_erase_add_one (mem_inter.mpr ⟨hu,mem _ hu ux⟩)
  omega

end LKS.Frame
end

section
/-!
# Blend lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame
namespace LKS.Blend
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Once every remaining incidence is from a high vertex, either
the partial embedding completes or a nonleaf lies on the boundary. -/
lemma barrier (ht : T.IsTree) (fail : ¬ Nonempty (T.Copy G))
    {U : Finset (Fin (k+1))} (ne : U.Nonempty) (f : PartEmb T G U)
    (good : ∀ x ∈ U, ∀ w, w ∉ U → T.Adj x w → k ≤ G.degree (f.toFun x)) :
    ∃ x ∈ U, ∃ w, w ∉ U ∧ T.Adj x w ∧ 2 ≤ T.degree w := by
  by_contra! bad
  have edge (w) (h : w ∉ U) : ∃ u ∈ U, T.Adj w u :=
    GrowCut.stop ht ne (fun i g j b a => by have := bad i g j b a; omega) w h
  choose! p mem adj using edge
  apply fail
  refine f.extendLeaves p mem ?_ (fun w h => good _ (mem w h) _ h (adj w h).symm)
  intro w h y wy
  have l : (T.neighborFinset w).card ≤ 1 := by
    rw [card_neighborFinset_eq_degree]
    have := bad _ (mem w h) _ h (adj w h).symm
    omega
  exact card_le_one.mp l _ ((T.mem_neighborFinset _ _).mpr wy)
    _ ((T.mem_neighborFinset _ _).mpr (adj w h))

/-- Freeze an arbitrary completed set S of low vertices. The rest of
the tree, apart from leaves, can be grown inside X alone. -/
theorem finish (ht : T.IsTree)
    {p : Fin (k+1) → Fin (k+1)} (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {K S D : Finset (Fin (k+1))} (kn : K.Nonempty) (sk : S ⊆ K) (kd : K ⊆ D)
    (closed : ∀ x ∈ K, p x ∈ K) (settled : ∀ x ∈ S, T.neighborFinset x ⊆ K)
    (nonleaf : ∀ x, 2 ≤ T.degree x → x ∈ D)
    {X : Finset (Fin n)} (high : ∀ v ∈ X, k ≤ G.degree v)
    (cap : ∀ v ∈ X, D.card ≤ degIn G X v + S.card + 1)
    (f : PartEmb T G K)
    (placed : ∀ i ∈ K, f.toFun i ∈ X ↔ i ∉ S) : Nonempty (T.Copy G) := by
  by_contra fail
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    K ⊆ U ∧ U ⊆ D ∧ (∀ i ∈ U, p i ∈ U) ∧
      (∀ i ∈ U, g.toFun i ∈ X ↔ i ∉ S) ∧ ∀ i ∈ K, g.toFun i = f.toFun i
  obtain ⟨U,g,⟨ku,ud,up,ok,fixed⟩,mx⟩ :=
    best P f ⟨Subset.refl _,kd,closed,placed,fun _ _ => rfl⟩
  have edge (u) (hu : u ∈ U) (w) (hw : w ∉ U) (uw : T.Adj u w) : g.toFun u ∈ X :=
    (ok u hu).mpr fun h => hw (ku (settled u h ((T.mem_neighborFinset _ _).mpr uw)))
  obtain ⟨u,hu,w,hw,uw,dw⟩ :=
    barrier ht fail (kn.mono ku) g (fun i h j a b => high _ (edge _ h _ a b))
  have ux := edge u hu w hw uw
  have wd := nonleaf w dw
  have su := sk.trans ku
  have smaller : U.card < D.card :=
    card_lt_card ⟨ud,fun du => hw (du wd)⟩
  have num : (U ∩ Sᶜ).card ≤ degIn G X (g.toFun u) := by
    have e : U ∩ Sᶜ = U \ S := by ext; simp
    rw [e]
    have := card_sdiff_add_card_eq_card su
    have := cap _ ux
    omega
  obtain ⟨z,zx,zu,az⟩ := internal g (fun i h a => mem_compl.mpr ((ok i h).mp a)) hu ux num
  obtain ⟨l,lp,lw,lu⟩ := attach par up g hu hw uw zu az
  have next : P (insert w U) l := by
    refine ⟨ku.trans (subset_insert _ _),insert_subset wd ud,lp,?_,
      fun i h => (lu _ (ku h)).trans (fixed i h)⟩
    intro i h
    rcases mem_insert.mp h with e|a
    · rw [e,lw]
      exact iff_of_true zx (fun h => hw (su h))
    rw [lu _ a]
    exact ok _ a
  have h := mx _ l next
  rw [card_insert_of_notMem hw] at h
  omega

end LKS.Blend
end

section
/-!
# Quota lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Blend
namespace LKS.Quota
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Use exactly s nonleaves of the second class in Y. The vertices
of Y can have small total degree. Expose all of their neighbors
before starting on the high-high edges. -/
theorem seed (ht : T.IsTree) (fail : ¬ Nonempty (T.Copy G))
    {A C : Finset (Fin (k+1))}
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (cdef : C = Aᶜ.filter fun t => 2 ≤ T.degree t) (an : A.Nonempty)
    {X Y : Finset (Fin n)} (dis : Disjoint X Y) (xn : X.Nonempty)
    (high : ∀ x ∈ X, k ≤ G.degree x)
    (s : ℕ)
    (dx : ∀ x ∈ X, s ≤ degIn G Y x)
    (dy : ∀ y ∈ Y, A.card+s ≤ degIn G X y + C.card) :
    ∃ (p : Fin (k+1) → Fin (k+1)) (U : Finset (Fin (k+1))) (f : PartEmb T G U),
      (∀ i j, T.Adj i j → p i = j ∨ p j = i) ∧
      U.Nonempty ∧ U ⊆ A ∪ C ∧ (∀ t ∈ U, p t ∈ U) ∧
      (U ∩ C).card = s ∧ (∀ i ∈ U ∩ C, T.neighborFinset i ⊆ U) ∧
      (∀ i ∈ U ∩ C, f.toFun i ∈ Y) ∧
      ∀ i ∈ U, f.toFun i ∈ X ↔ i ∉ U ∩ C := by
  classical
  obtain ⟨r,ra⟩ := an
  obtain ⟨x,hx⟩ := xn
  obtain ⟨p,pr,par⟩ := parents ht r
  have cb (i) : i ∈ C ↔ i ∉ A ∧ 2 ≤ T.degree i := by simp [cdef]
  have ca (i) (h : i ∈ C) : T.neighborFinset i ⊆ A :=
    fun j a => (part _ _ ((T.mem_neighborFinset _ _).mp a).symm).mpr ((cb i).mp h).1
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    r ∈ U ∧ (∀ i ∈ U, p i ∈ U) ∧ (U ∩ C).card ≤ s ∧
      ∀ i ∈ U, (i ∈ A ∧ g.toFun i ∈ X) ∨ (i ∈ C ∧ g.toFun i ∈ Y)
  let f : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := by
      intro a h b g _
      exact (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := by
      intro a h b g ab
      exact (ab.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  have init : P {r} f := by
    refine ⟨mem_singleton_self _,?_,?_,?_⟩
    · intro i h
      rw [mem_singleton.mp h,pr]
      exact mem_singleton_self _
    · have rc : r ∉ C := fun h => ((cb _).mp h).1 ra
      simp [rc]
    intro i h
    rw [mem_singleton.mp h]
    exact .inl ⟨ra,hx⟩
  obtain ⟨U,g,⟨ru,up,cnt,color⟩,mx⟩ := best P f init
  have xa (i) (h : i ∈ U) (ix : g.toFun i ∈ X) : i ∈ A :=
    ((color _ h).resolve_right fun e => disjoint_left.mp dis ix e.2).1
  have yc (i) (h : i ∈ U) (iy : g.toFun i ∈ Y) : i ∈ C :=
    ((color _ h).resolve_left fun e => disjoint_left.mp dis e.2 iy).1
  have ax (i) (h : i ∈ U) (ia : i ∈ A) : g.toFun i ∈ X :=
    ((color _ h).resolve_right fun e => ((cb _).mp e.1).1 ia).2
  have over (u) (hu : u ∈ U) (w) (hw : w ∉ U) (uw : T.Adj u w)
      (num : (insert w U ∩ C).card ≤ s) (z) (zu : z ∉ U.image g.toFun)
      (az : G.Adj z (g.toFun u)) (c : (w ∈ A ∧ z ∈ X) ∨ (w ∈ C ∧ z ∈ Y)) : False := by
    obtain ⟨l,lp,lw,lu⟩ := attach par up g hu hw uw zu az
    have le : P (insert w U) l := by
      refine ⟨mem_insert_of_mem ru,lp,num,?_⟩
      intro i h
      rcases mem_insert.mp h with e|a
      · rw [e,lw]; exact c
      rw [lu _ a]
      exact color _ a
    have := mx _ l le
    rw [card_insert_of_notMem hw] at this
    omega
  have limit (u) (hu : u ∈ U) (w) (hw : w ∉ U) (uw : T.Adj u w) : w ∉ A := by
    intro wa
    have nu : u ∉ A := fun a => ((part _ _ uw).mp a) wa
    have uy := ((color _ hu).resolve_left fun e => nu e.1).2
    have pc (i) (h : i ∈ insert w U) : p i ∈ insert w U := by
      rcases mem_insert.mp h with e|g'
      · have pw := (par _ _ uw.symm).resolve_right (fun z => hw (z ▸ up _ hu))
        rw [e,pw]
        exact mem_insert_of_mem hu
      exact mem_insert_of_mem (up i g')
    have wc : w ∉ C := fun e => ((cb w).mp e).1 wa
    have zc : insert w U ∩ C = U ∩ C := by
      ext i
      simp only [mem_inter,mem_insert]
      exact ⟨fun h => ⟨h.1.resolve_left (fun e => wc (e ▸ h.2)),h.2⟩,
        fun h => ⟨.inr h.1,h.2⟩⟩
    have za : insert w U ∩ A = insert w (U ∩ A) := by
      ext i
      by_cases h : i = w <;> simp [h,wa]
    have b := children par pc ca (fun i h => ((cb _).mp h).2)
    rw [zc,za,card_insert_of_notMem (show w ∉ U ∩ A from fun h => hw (mem_inter.mp h).1)] at b
    have : (U ∩ A).card < degIn G X (g.toFun u) := by
      have := dy _ uy
      omega
    obtain ⟨z,zx,zu,az⟩ := free g xa this
    exact over u hu w hw uw (zc ▸ cnt) z zu az (.inl ⟨wa,zx⟩)
  have edge (u) (hu : u ∈ U) (w) (hw : w ∉ U) (uw : T.Adj u w) : g.toFun u ∈ X :=
    ax _ hu ((part u w uw).mpr (limit _ hu _ hw uw))
  have full : (U ∩ C).card = s := by
    by_contra h
    obtain ⟨u,hu,w,hw,uw,dw⟩ := barrier ht fail ⟨r,ru⟩ g
      (fun i a j b c => high _ (edge i a j b c))
    have wc := (cb w).mpr ⟨limit u hu w hw uw,dw⟩
    have num : (insert w U ∩ C).card ≤ s := by
      have e : insert w U ∩ C = insert w (U ∩ C) := by
        ext i
        by_cases hi : i = w <;> simp [hi,wc]
      rw [e]
      have := card_insert_le w (U ∩ C)
      omega
    have room : (U ∩ C).card < degIn G Y (g.toFun u) := by
      have := dx _ (edge _ hu _ hw uw)
      omega
    obtain ⟨z,zy,zu,az⟩ := free g yc room
    exact over u hu w hw uw num z zu az (.inr ⟨wc,zy⟩)
  refine ⟨p,U,g,par,⟨r,ru⟩,?_,up,full,?_,?_,?_⟩
  · intro i h
    exact mem_union.mpr ((color i h).imp And.left And.left)
  · intro i h j a
    obtain ⟨iU,iC⟩ := mem_inter.mp h
    by_contra no
    exact limit i iU j no ((T.mem_neighborFinset _ _).mp a) (ca i iC a)
  · intro i h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact ((color _ a).resolve_left fun e => ((cb _).mp b).1 e.1).2
  intro i h
  exact ⟨fun ix g' => ((cb i).mp (mem_inter.mp g').2).1 (xa _ h ix),
    fun z => ((color _ h).resolve_right (fun v => z (mem_inter.mpr ⟨h,v.1⟩))).2⟩

end LKS.Quota
end

section
/-!
# Combine lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Quota
namespace LKS.Combine
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Mixed embedding with an explicit quota. The parameter s need
not depend on any labeling of the tree. At the pure cross endpoint
the internal minimum can be dropped entirely. -/
theorem nested (ht : T.IsTree)
    {A C : Finset (Fin (k+1))}
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (cdef : C = Aᶜ.filter fun t => 2 ≤ T.degree t) (an : A.Nonempty)
    {X Y : Finset (Fin n)} (dis : Disjoint X Y) {Z : Finset (Fin n)}
    (zx : Z ⊆ X) (zn : Z.Nonempty)
    (high : ∀ x ∈ X, k ≤ G.degree x)
    (s : ℕ) (quota : s ≤ C.card)
    (dx : ∀ x ∈ Z, s ≤ degIn G Y x)
    (dy : ∀ y ∈ Y, A.card+s ≤ degIn G Z y + C.card)
    (inner : s < C.card → ∀ x ∈ X, A.card+C.card ≤ degIn G X x + s + 1) :
    Nonempty (T.Copy G) := by
  by_cases eq : s = C.card
  · apply GrowCut.grow ht part cdef an (Disjoint.mono_left zx dis) zn (fun i h => high i (zx h)) (by rw [← eq]; exact dx)
    intro y hy
    have := dy _ hy
    omega
  by_contra fail
  obtain ⟨p,U,f,par,un,ud,up,count,settled,low,color⟩ :=
    seed ht fail part cdef an (Disjoint.mono_left zx dis) zn (fun i h => high i (zx h)) s dx dy
  apply fail
  apply Blend.finish ht par un inter_subset_left ud up settled _ high _ f
    (fun i h => ⟨fun ix a => disjoint_left.mp dis ix (low _ a),fun b => zx ((color _ h).mpr b)⟩)
  · intro i h
    by_cases ia : i ∈ A
    · exact mem_union_left _ ia
    exact mem_union_right _ (by rw [cdef]; exact mem_filter.mpr ⟨mem_compl.mpr ia,h⟩)
  intro x hx
  have := inner (by omega) x hx
  exact (card_union_le A C).trans (by rw [count]; assumption)

/-- Mixed embedding using the same high vertices at both stages. -/
theorem mixed (ht : T.IsTree)
    {A C : Finset (Fin (k+1))}
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (cdef : C = Aᶜ.filter fun t => 2 ≤ T.degree t) (an : A.Nonempty)
    {X Y : Finset (Fin n)} (dis : Disjoint X Y) (xn : X.Nonempty)
    (high : ∀ x ∈ X, k ≤ G.degree x)
    (s : ℕ) (quota : s ≤ C.card)
    (dx : ∀ x ∈ X, s ≤ degIn G Y x)
    (dy : ∀ y ∈ Y, A.card+s ≤ degIn G X y + C.card)
    (inner : s < C.card → ∀ x ∈ X, A.card+C.card ≤ degIn G X x + s + 1) :
    Nonempty (T.Copy G) := by
  exact nested ht part cdef an dis (Subset.refl X) xn high s quota dx dy inner

/-- Two independent tests on the forward and reverse cross degrees.
They allow the two directions to have different minimum degrees. -/
theorem wide (ht : T.IsTree)
    {A C : Finset (Fin (k+1))}
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (cdef : C = Aᶜ.filter fun t => 2 ≤ T.degree t) (an : A.Nonempty)
    {X Y : Finset (Fin n)} (dis : Disjoint X Y) {Z : Finset (Fin n)}
    (zx : Z ⊆ X) (zn : Z.Nonempty)
    (high : ∀ x ∈ X, k ≤ G.degree x)
    (t : ℕ) (inner : ∀ x ∈ X, t ≤ degIn G X x)
    (dx : ∀ x ∈ Z, C.card ≤ degIn G Y x ∨ A.card+C.card ≤ t+degIn G Y x+1)
    (dy : ∀ y ∈ Y, A.card ≤ degIn G Z y ∨ 2*A.card ≤ t+degIn G Z y+1) :
    Nonempty (T.Copy G) := by
  have xn := zn.mono zx
  by_cases core : A.card+C.card ≤ t+1
  · apply mixed ht part cdef an (Y := ∅) (by simp) xn high 0 (by omega)
      (fun _ _ => Nat.zero_le _) (by simp)
    intro _ x h
    have := inner x h
    omega
  let s := min C.card (A.card+C.card-(t+1))
  apply nested ht part cdef an dis zx zn high s (min_le_left _ _)
  · intro x h
    have := dx _ h
    unfold s
    omega
  · intro y h
    have := dy _ h
    unfold s
    omega
  intro hs x h
  have := inner _ h
  unfold s at *
  omega

/-- Uniform high pool version of wide. -/
theorem flexible (ht : T.IsTree)
    {A C : Finset (Fin (k+1))}
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (cdef : C = Aᶜ.filter fun t => 2 ≤ T.degree t) (an : A.Nonempty)
    {X Y : Finset (Fin n)} (dis : Disjoint X Y) (xn : X.Nonempty)
    (high : ∀ x ∈ X, k ≤ G.degree x)
    (t : ℕ) (inner : ∀ x ∈ X, t ≤ degIn G X x)
    (dx : ∀ x ∈ X, C.card ≤ degIn G Y x ∨ A.card+C.card ≤ t+degIn G Y x+1)
    (dy : ∀ y ∈ Y, A.card ≤ degIn G X y ∨ 2*A.card ≤ t+degIn G X y+1) :
    Nonempty (T.Copy G) := by
  exact wide ht part cdef an dis (Subset.refl X) xn high t inner dx dy

/-- Each nonleaf on one side has a distinct child on the other side,
different from the chosen root. -/
lemma fewer (ht : T.IsTree) {A C : Finset (Fin (k+1))}
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (cdef : C = Aᶜ.filter fun t => 2 ≤ T.degree t) (an : A.Nonempty) :
    C.card < A.card := by
  obtain ⟨r,ra⟩ := an
  obtain ⟨p,pr,par⟩ := parents ht r
  have rc : r ∉ C := by rw [cdef]; simp [ra]
  have b := children (U := {r}) (C := C) (A := A) par
    (by intro i h; rw [mem_singleton.mp h,pr]; exact mem_singleton_self _)
    (fun i h j a => (part _ _ ((T.mem_neighborFinset _ _).mp a).symm).mpr
      (mem_compl.mp (mem_filter.mp (show i ∈ Aᶜ.filter fun t => 2 ≤ T.degree t from cdef ▸ h)).1))
    (fun i h => by rw [cdef] at h; exact (mem_filter.mp h).2)
  have e : ({r} : Finset _) ∩ A = {r} := inter_eq_left.mpr (singleton_subset_iff.mpr ra)
  rw [e,card_singleton] at b
  have c : ({r} : Finset _) ∩ C = ∅ := by ext i; by_cases a : i = r <;> simp [a,rc]
  rw [c,card_empty] at b
  omega

omit [DecidableRel T.Adj] in
/-- Uniform condition. The two cross minima may differ by one.
This does not assume any proportion of high vertices. -/
theorem universal (ht : T.IsTree)
    {X Y : Finset (Fin n)} (dis : Disjoint X Y) (xn : X.Nonempty)
    (high : ∀ x ∈ X, k ≤ G.degree x)
    (t : ℕ) (inner : ∀ x ∈ X, t ≤ degIn G X x)
    (dx : ∀ x ∈ X, (k+1)/2 ≤ degIn G Y x + 1 ∨
      2*((k+1)/2) ≤ t+degIn G Y x+2)
    (dy : ∀ y ∈ Y, (k+1)/2 ≤ degIn G X y ∨
      2*((k+1)/2) ≤ t+degIn G X y+1) : Nonempty (T.Copy G) := by
  classical
  obtain ⟨A,sm,part⟩ := small_side ht
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  by_cases zero : k = 0
  · subst k
    have npos : 1 ≤ n := by
      have := card_le_univ X
      rw [Fintype.card_fin] at this
      have := card_pos.mpr xn
      omega
    exact lks_of_min_deg npos G (fun _ => Nat.zero_le _) T ht
  have an : A.Nonempty := by
    have : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Fintype.card_fin]; omega)
    obtain ⟨y,h⟩ := ht.connected.preconnected.exists_adj_of_nontrivial 0
    by_cases a : (0 : Fin (k+1)) ∈ A
    · exact ⟨0,a⟩
    exact ⟨y,(part _ _ h.symm).mpr a⟩
  let C := Aᶜ.filter fun t => 2 ≤ T.degree t
  have q := fewer ht part (C := C) rfl an
  apply flexible ht part (C := C) rfl an dis xn high t inner
  · intro x h
    have := dx x h
    omega
  intro y h
  have := dy y h
  omega

omit [DecidableRel T.Adj] in
/-- Simple form of the interpolation between all-cross and internal
growth. Internal minimum t, cross minimum r in both directions. -/
theorem split (ht : T.IsTree)
    {X Y : Finset (Fin n)} (dis : Disjoint X Y) (xn : X.Nonempty)
    (t r : ℕ) (sum : k ≤ t+r)
    (inner : ∀ x ∈ X, t ≤ degIn G X x)
    (dx : ∀ x ∈ X, r ≤ degIn G Y x)
    (dy : ∀ y ∈ Y, r ≤ degIn G X y) : Nonempty (T.Copy G) := by
  have high (x) (h : x ∈ X) : k ≤ G.degree x := by
    apply le_trans _ (degIn_le_degree G (X ∪ Y) x)
    rw [degIn_union_of_disjoint G dis]
    exact sum.trans (Nat.add_le_add (inner _ h) (dx _ h))
  apply universal ht dis xn high t inner
  · intro x h
    have := dx _ h
    omega
  intro y h
  have := dy _ h
  omega

end LKS.Combine
end

section
/-!
# Adaptive lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Five LKS.Combine LKS.Across
namespace LKS.Adaptive
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- A cut estimate with an internal minimum only in the larger high
pool. The subset returned by peeling is used only for the first stage. -/
theorem density (ht : T.IsTree) {A C : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x) (an : A.Nonempty)
    {X Y : Finset (Fin n)} (dis : Disjoint X Y) (high : ∀ x ∈ X, k ≤ G.degree x)
    (t : ℕ) (inner : ∀ x ∈ X, t ≤ degIn G X x)
    {p q : ℕ} (pa : A.card ≤ p+1 ∨ 2*A.card ≤ t+p+2)
    (qc : C.card ≤ q+1 ∨ A.card+C.card ≤ t+q+2) (px : p ≤ X.card)
    (many : q*X.card+p*Y.card < (∑ x ∈ X, degIn G Y x)+p*q) : Nonempty (T.Copy G) := by
  have qy : q ≤ Y.card := by
    by_contra! e
    have r := Peel.rectangle G X Y
    have l := Nat.mul_le_mul_left (X.card-p) e.le
    rw [Nat.sub_mul,Nat.sub_mul] at l
    have := Nat.mul_le_mul_right Y.card px
    have := Nat.mul_le_mul_right q px
    rw [Nat.mul_comm q X.card] at many
    omega
  obtain ⟨U,ux,V,vy,un,_,du,dv⟩ := Peel.core G p q X Y px qy many
  apply wide ht part cdef an (Disjoint.mono_right vy dis) ux un high t inner
  · intro x h
    have := du x h
    omega
  intro y h
  have := dv y h
  omega

/-- All trees on the median hypothesis with a variable cut bound.
Here p and q can be chosen as min P (2P-t) and min Q (P+Q-t),
where P = floor((k-1)/2) and Q = floor(k/2)-2. -/
theorem varying (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card)
    (t : ℕ) (inner : ∀ x ∈ H, t ≤ degIn G H x)
    (p q : ℕ) (upper : p ≤ (k-1)/2)
    (pa' : (k-1)/2 ≤ p ∨ 2*((k-1)/2) ≤ t+p)
    (qc' : k/2-2 ≤ q ∨ (k-1)/2+(k/2-2) ≤ t+q)
    (many : q*H.card+p*Hᶜ.card < (∑ x ∈ H, degIn G Hᶜ x)+p*q)
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defn ▸ med
  by_cases near : n ≤ k+5
  · exact Finish.up_to_five n k hn near G orig T ht
  by_contra fail
  by_cases zero : k = 0
  · subst k
    exact fail (lks_of_min_deg hn G (fun _ => Nat.zero_le _) T ht)
  obtain ⟨big,⟨t,branch⟩,_⟩ := Bridge.necessary hn (by omega : 1 ≤ k) G orig T ht fail
  have high (x) (hx : x ∈ H) : k ≤ G.degree x := by rw [defn] at hx; exact (mem_filter.mp hx).2
  have solve (A : Finset (Fin (k+1))) (small : A.card ≤ Aᶜ.card)
      (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
      (orient : A.card = Aᶜ.card → ∃ t ∈ Aᶜ, 3 ≤ T.degree t) : Nonempty (T.Copy G) := by
    have order := card_add_card_compl A
    rw [Fintype.card_fin] at order
    have hs : Fintype.card (Fin n) = Fintype.card (Fin (k+1))+(n-(k+1)) := by
      simp only [Fintype.card_fin]; omega
    have md : Fintype.card (Fin n) ≤ 2*(univ.filter fun x =>
        Fintype.card (Fin (k+1)) ≤ G.degree x + 1).card := by
      simpa only [Fintype.card_fin,Nat.succ_le_succ_iff] using orig
    obtain ⟨_,sum,_⟩ := setup ht part small (by omega) hs md
    obtain ⟨an,pa,qc⟩ := counts small orient big sum
    exact density ht part rfl an disjoint_compl_right high _ inner (p := p) (q := q)
      (by omega) (by omega) (by omega) many
  obtain ⟨A,sm,part⟩ := small_side ht
  apply fail
  by_cases good : A.card = Aᶜ.card ∧ t ∈ A
  · apply solve Aᶜ
    · rw [compl_compl,good.1]
    · intro x y xy
      simp only [mem_compl,part x y xy]
    intro _
    rw [compl_compl]
    exact ⟨t,good.2,branch⟩
  exact solve A sm part (fun e => ⟨t,mem_compl.mpr (fun x => good ⟨e,x⟩),branch⟩)

end LKS.Adaptive
end

section
/-!
# Anchor lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Five LKS.Frame LKS.Blend
namespace LKS.Anchor
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

omit [DecidableRel T.Adj] in
/-- Every nonempty subset of a tree has a vertex with at most one
neighbor in that subset. The proof uses only a parent map. -/
lemma tip (ht : T.IsTree) {D : Finset (Fin (k+1))} (ne : D.Nonempty) :
    ∃ w ∈ D, ∀ u ∈ D, T.Adj w u → ∀ v ∈ D, T.Adj w v → u = v := by
  obtain ⟨r,rd⟩ := ne
  obtain ⟨p,pr,par⟩ := parents ht r
  by_contra! bad
  have sub : D ⊆ (D.erase r).image p := by
    intro x xd
    obtain ⟨u,ud,xu,v,vd,xv,uv⟩ := bad _ xd
    have child (y) (yd : y ∈ D) (xy : T.Adj x y) (py : p y = x) : x ∈ (D.erase r).image p := by
      have yr : y ≠ r := by
        intro e
        rw [e,pr] at py
        exact xy.ne (py.symm.trans e.symm)
      exact mem_image.mpr ⟨y,mem_erase.mpr ⟨yr,yd⟩,py⟩
    rcases par _ _ xu with a|a
    · exact child _ vd xv ((par _ _ xv).resolve_left fun b => uv (a.symm.trans b))
    exact child _ ud xu a
  have := (card_le_card sub).trans card_image_le
  have := card_erase_add_one rd
  omega

/-- Counting nonleaves with the degree excess at a branching vertex. -/
lemma size (ht : T.IsTree) (pos : 1 ≤ k) {b : Fin (k+1)} (branch : 3 ≤ T.degree b) :
    (univ.filter fun i => 2 ≤ T.degree i).card + 2 ≤ k := by
  have : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  let D := univ.filter fun i => 2 ≤ T.degree i
  have cost := charge (filter_subset _ _ : D ⊆ univ) (subset_univ ({b} : Finset _))
    (q := 1) (r := 1) (e := fun t => T.degree t - 1)
    (fun i h => by have : 2 ≤ T.degree i := (mem_filter.mp h).2; omega)
    (fun i h => by rw [mem_singleton.mp h]; omega)
  have one (i : Fin (k+1)) (_ : i ∈ univ) : 1 ≤ T.degree i :=
    ht.connected.preconnected.degree_pos_of_nontrivial _
  change D.card*1+({b} : Finset _).card*1 ≤ ∑ t, (T.degree t-1) at cost
  rw [sum_tsub_distrib univ one,T.sum_degrees_eq_twice_card_edges,
    sum_const_nat (m := 1) (fun _ _ => rfl),
    card_univ,Fintype.card_fin,card_singleton] at cost
  have edges := ht.card_edgeFinset
  rw [Fintype.card_fin] at edges
  change D.card + 2 ≤ k
  omega

/-- Place one vertex next to a reserved tip at a host vertex with a
single extra internal neighbor. No median condition is needed. -/
theorem one_extra (ht : T.IsTree) {D : Finset (Fin (k+1))}
    (defd : D = univ.filter fun i => 2 ≤ T.degree i) (dn : D.Nonempty)
    {X : Finset (Fin n)} (high : ∀ x ∈ X, k ≤ G.degree x)
    (inner : ∀ x ∈ X, D.card ≤ degIn G X x + 2)
    {z : Fin n} (zx : z ∈ X) (plus : D.card ≤ degIn G X z + 1) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨w,wd,tip'⟩ := tip ht dn
  have nd (x) (h : 2 ≤ T.degree x) : x ∈ D := by rw [defd]; exact mem_filter.mpr ⟨mem_univ _,h⟩
  have init (r : Fin (k+1)) : ∃ f : PartEmb T G {r}, ∀ i, f.toFun i = z :=
    ⟨{ toFun := fun _ => z
       injOn := by
         intro a h b g _
         exact (mem_singleton.mp h).trans (mem_singleton.mp g).symm
       mapAdj := by
         intro a h b g ab
         exact (ab.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim },fun _ => rfl⟩
  obtain ⟨f',fc⟩ := init w
  obtain ⟨u,h,r,_,e,dr⟩ := barrier ht fail (singleton_nonempty w) f'
    (fun i _ _ _ _ => by rw [fc]; exact high _ zx)
  rw [mem_singleton.mp h] at e
  have rd := nd _ dr
  obtain ⟨p,pr,par⟩ := parents ht r
  obtain ⟨f,fr⟩ := init r
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    r ∈ U ∧ U ⊆ D ∧ (∀ i ∈ U, p i ∈ U) ∧ (∀ i ∈ U, g.toFun i ∈ X) ∧
      g.toFun r = z ∧ (w ∈ U → D ⊆ U)
  have seed : P {r} f := by
    exact ⟨mem_singleton_self _,singleton_subset_iff.mpr rd,
      fun i h => by rw [mem_singleton.mp h,pr]; exact mem_singleton_self _,
      fun i _ => by rw [fr]; exact zx,fr _,fun h => (e.ne (mem_singleton.mp h)).elim⟩
  obtain ⟨U,g,⟨ru,ud,up,ok,root,last⟩,mx⟩ := best P f seed
  have wu : w ∉ U := by
    intro a
    obtain ⟨_,_,j,b,_,d⟩ := barrier ht fail ⟨r,ru⟩ g (fun i hi _ _ _ => high _ (ok _ hi))
    exact b (last a (nd _ d))
  have small : U.card < D.card := card_lt_card ⟨ud,fun h => wu (h wd)⟩
  have pick : ∃ i ∈ U, ∃ j ∈ D, j ∉ U ∧ T.Adj i j ∧
      U.card ≤ degIn G X (g.toFun i) ∧ (j = w → D ⊆ insert j U) := by
    by_cases done : D ⊆ insert w U
    · exact ⟨r,ru,w,wd,wu,e.symm,by rw [root]; omega,fun _ => done⟩
    have room : U.card + 1 < D.card := by
      rw [← card_insert_of_notMem wu]
      exact card_lt_card ⟨insert_subset wd ud,done⟩
    have path : ∃ i ∈ U, ∃ j ∈ D, j ∉ insert w U ∧ T.Adj i j := by
      by_contra! stop
      have outside (x) (hx : x ∉ insert w U) : T.degree x ≤ 1 := by
        obtain ⟨i,hi,xi⟩ := GrowCut.stop ht (insert_nonempty w U)
          (by
            intro a ha b hb ab
            by_contra! d
            rcases mem_insert.mp ha with a'|a'
            · rw [a'] at ab
              have br := tip' _ (nd _ d) ab _ rd e
              exact hb (mem_insert_of_mem (br.symm ▸ ru))
            exact stop _ a' _ (nd _ d) hb ab) x hx
        by_contra! d
        rcases mem_insert.mp hi with a|a
        · rw [a] at xi
          have xr := tip' _ (nd _ d) xi.symm _ rd e
          exact hx (mem_insert_of_mem (xr.symm ▸ ru))
        exact stop _ a _ (nd _ d) hx xi.symm
      apply done
      intro x h
      by_contra b
      rw [defd] at h
      have := outside x b
      have := (mem_filter.mp h).2
      omega
    obtain ⟨i,hi,j,hj,no,a⟩ := path
    have := inner _ (ok _ hi)
    exact ⟨i,hi,j,hj,fun b => no (mem_insert_of_mem b),a,by omega,
      fun e' => (no (mem_insert.mpr (.inl e'))).elim⟩
  obtain ⟨i,iu,j,jd,ju,ij,room,late⟩ := pick
  obtain ⟨a,ax,au,adj⟩ := internal (W := univ) g (fun _ _ _ => mem_univ _) iu (ok _ iu)
    (by simpa using room)
  obtain ⟨l,lp,lw,lu⟩ := attach par up g iu ju ij au adj
  have next : P (insert j U) l := by
    refine ⟨mem_insert_of_mem ru,insert_subset jd ud,lp,?_,(lu _ ru).trans root,?_⟩
    · intro t h
      rcases mem_insert.mp h with a|b
      · rw [a,lw]; exact ax
      rw [lu _ b]; exact ok _ b
    intro h
    exact late ((mem_insert.mp h).resolve_right wu).symm
  have := mx _ l next
  rw [card_insert_of_notMem ju] at this
  omega

end LKS.Anchor
end

section
/-!
# Dense lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Anchor
namespace LKS.Dense
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}

/-- A complementary criterion to Sparse.average_three. The minimum
degree inside the entire high set can be four below k. There is no
upper bound on the order or any condition on individual low vertices. -/
theorem min_four (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card)
    (inner : ∀ x ∈ H, k ≤ degIn G H x + 4)
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defn ▸ med
  by_contra fail
  by_cases zero : k = 0
  · subst k
    exact fail (lks_of_min_deg hn G (fun _ => Nat.zero_le _) T ht)
  obtain ⟨big,⟨b,branch⟩,_⟩ := Bridge.necessary hn (by omega : 1 ≤ k) G orig T ht fail
  have high (x) (hx : x ∈ H) : k ≤ G.degree x := by rw [defn] at hx; exact (mem_filter.mp hx).2
  let D := univ.filter fun i => 2 ≤ T.degree i
  have bound : D.card + 2 ≤ k := size ht (by omega) branch
  have nonempty : D.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  by_cases extra : ∃ z ∈ H, k ≤ degIn G H z + 3
  · obtain ⟨z,zh,plus⟩ := extra
    exact fail (one_extra ht (D := D) rfl nonempty high
      (fun x h => by have := inner _ h; omega) zh (by omega))
  push Not at extra
  have order := card_add_card_compl H
  rw [Fintype.card_fin] at order
  have cross (x) (h : x ∈ H) : 4 ≤ degIn G Hᶜ x := by
    have all := high _ h
    rw [← degIn_univ,← union_compl H,degIn_union_of_disjoint G disjoint_compl_right] at all
    have := extra _ h
    omega
  have many := Finset.sum_le_sum cross
  rw [sum_const_nat (m := 4) (fun _ _ => rfl)] at many
  apply fail
  apply Adaptive.varying n k hn G H defn med (k-4)
    (fun x h => by have := inner _ h; omega) 3 1 (by omega) (by omega) (by omega) _ T ht
  omega

end LKS.Dense
end

section
/-!
# Piece lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Blend
namespace LKS.Piece
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Reserve a prescribed connected portion K of the tree. S is one
class of K and has no tree neighbor outside K. D can be taken to be
K together with all nonleaves. No vertex of D outside K uses Y. -/
theorem local_block (ht : T.IsTree) {K S D : Finset (Fin (k+1))} {r : Fin (k+1)}
    (rk : r ∈ K) (rs : r ∉ S) (sk : S ⊆ K) (kd : K ⊆ D)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (settled : ∀ i ∈ S, T.neighborFinset i ⊆ K)
    (nonleaf : ∀ i, 2 ≤ T.degree i → i ∈ D)
    {X Y Z : Finset (Fin n)} (dis : Disjoint X Y) (zx : Z ⊆ X) (zn : Z.Nonempty)
    (high : ∀ x ∈ X, k ≤ G.degree x)
    (dx : ∀ x ∈ Z, S.card ≤ degIn G Y x)
    (dy : ∀ y ∈ Y, (K \ S).card ≤ degIn G Z y)
    (inner : ∀ x ∈ X, D.card ≤ degIn G X x + S.card + 1) :
    Nonempty (T.Copy G) := by
  obtain ⟨p,pr,par⟩ := parents ht r
  obtain ⟨z,hz⟩ := zn
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    r ∈ U ∧ U ⊆ K ∧ (∀ i ∈ U, p i ∈ U) ∧
      ∀ i ∈ U, (i ∉ S ∧ g.toFun i ∈ Z) ∨ (i ∈ S ∧ g.toFun i ∈ Y)
  let f : PartEmb T G {r} := {
    toFun := fun _ => z
    injOn := by
      intro a h b g _
      exact (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := by
      intro a h b g ab
      exact (ab.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  have start : P {r} f := by
    exact ⟨mem_singleton_self _,singleton_subset_iff.mpr rk,
      fun i h => by rw [mem_singleton.mp h,pr]; exact mem_singleton_self _,
      fun i h => .inl ⟨by rw [mem_singleton.mp h]; exact rs,hz⟩⟩
  obtain ⟨U,g,⟨ru,uk,up,c⟩,mx⟩ := best P f start
  have full : K ⊆ U := by
    by_contra bad
    obtain ⟨i,iu,j,jk,ju,ij⟩ := reach U uk ru bad
    have step (w) (nw : w ∉ U.image g.toFun) (a : G.Adj w (g.toFun i))
        (col : (j ∉ S ∧ w ∈ Z) ∨ (j ∈ S ∧ w ∈ Y)) : False := by
      obtain ⟨l,lp,lw,lu⟩ := attach par up g iu ju ij nw a
      have next : P (insert j U) l := by
        refine ⟨mem_insert_of_mem ru,insert_subset jk uk,lp,?_⟩
        intro x h
        rcases mem_insert.mp h with e|h
        · rw [e,lw]; exact col
        rw [lu _ h]; exact c _ h
      have := mx _ l next
      rw [card_insert_of_notMem ju] at this
      omega
    rcases c i iu with ⟨a,b⟩|⟨a,b⟩
    · have js : j ∈ S := by
        by_contra js
        exact a ((part _ (uk iu) _ jk ij).mpr js)
      have lt : (U ∩ S).card < S.card :=
        card_lt_card ⟨inter_subset_right,fun q => ju (mem_inter.mp (q js)).1⟩
      have mem (x) (h : x ∈ U) (y : g.toFun x ∈ Y) : x ∈ S :=
        ((c _ h).resolve_left fun v => disjoint_left.mp dis (zx v.2) y).1
      obtain ⟨w,wy,nu,adj⟩ := free g mem (lt.trans_le (dx _ b))
      exact step _ nu adj (.inr ⟨js,wy⟩)
    have js : j ∉ S := (part _ (uk iu) _ jk ij).mp a
    have lt : (U ∩ (K \ S)).card < (K \ S).card :=
      card_lt_card ⟨inter_subset_right,fun q => ju (mem_inter.mp (q (mem_sdiff.mpr ⟨jk,js⟩))).1⟩
    have mem (x) (h : x ∈ U) (z : g.toFun x ∈ Z) : x ∈ K \ S :=
      mem_sdiff.mpr ⟨uk h,((c _ h).resolve_right fun v => disjoint_left.mp dis (zx z) v.2).1⟩
    obtain ⟨w,wz,nu,adj⟩ := free g mem (lt.trans_le (dy _ b))
    exact step _ nu adj (.inl ⟨js,wz⟩)
  apply finish ht par ⟨r,ru⟩ (sk.trans full) (uk.trans kd) up
    (fun i h => (settled _ h).trans full) nonleaf high inner g
  intro i h
  rcases c _ h with ⟨a,b⟩|⟨a,b⟩
  · exact iff_of_true (zx b) a
  exact iff_of_false (fun x => disjoint_left.mp dis x b) (fun e => e a)

end LKS.Piece
end

section
/-!
# Clean lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Blend
namespace LKS.Clean
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Twice the number of edges within a specified subset, using
bipartiteness to avoid changing the vertex type. -/
lemma even_sum (ht : T.IsTree) (J : Finset (Fin (k+1))) :
    ∃ m, ∑ i ∈ J, degIn T J i = 2*m := by
  obtain ⟨A,_,part⟩ := small_side ht
  let U := J ∩ A
  let V := J \ A
  have eq : U ∪ V = J := by ext; simp [U,V]; tauto
  have u (i) (h : i ∈ U) : degIn T J i = degIn T V i := by
    unfold degIn
    congr 1
    ext j
    simp only [V,mem_inter,mem_sdiff]
    exact ⟨fun g => ⟨g.1,g.2,(part _ _ ((T.mem_neighborFinset _ _).mp g.1)).mp
      (mem_inter.mp h).2⟩,fun g => ⟨g.1,g.2.1⟩⟩
  have v (i) (h : i ∈ V) : degIn T J i = degIn T U i := by
    unfold degIn
    congr 1
    ext j
    simp only [U,mem_inter]
    exact ⟨fun g => ⟨g.1,g.2,(part _ _ ((T.mem_neighborFinset _ _).mp g.1).symm).mpr
      (mem_sdiff.mp h).2⟩,fun g => ⟨g.1,g.2.1⟩⟩
  have dis : Disjoint U V := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp b).2 (mem_inter.mp a).2
  refine ⟨∑ i ∈ V, degIn T U i,?_⟩
  calc
    _ = (∑ i ∈ U, degIn T J i) + ∑ i ∈ V, degIn T J i := by rw [← sum_union dis,eq]
    _ = _ := by rw [sum_congr rfl u,sum_congr rfl v,sum_degIn_comm T U V,two_mul]

/-- A nonleaf is clean when none of its neighbors are leaves.
For three leaves there are two clean siblings, and for four leaves
at least one clean vertex. The lower bound on k includes 8. -/
lemma siblings (ht : T.IsTree) (big : 8 ≤ k)
    {D : Finset (Fin (k+1))} (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (small : D.card + 2 ≤ k) (large : k ≤ D.card + 3) :
    ∃ r ∈ D, ∃ S ⊆ T.neighborFinset r, S ⊆ D ∧ S.card + k = D.card + 4 ∧
      ∀ x ∈ S, T.neighborFinset x ⊆ D := by
  classical
  let J := D.filter fun i => T.neighborFinset i ⊆ D
  have jd : J ⊆ D := filter_subset _ _
  have two (i) (d : i ∈ D) : 2 ≤ T.degree i := by rw [defd] at d; exact (mem_filter.mp d).2
  have miss (i) (h : i ∈ D \ J) : 1 ≤ degIn T Dᶜ i := by
    have no : ¬ T.neighborFinset i ⊆ D :=
      fun v => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,v⟩)
    obtain ⟨x,n,e⟩ := not_subset.mp no
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨n,mem_compl.mpr e⟩⟩
  have m1 := Finset.sum_le_sum miss
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one,sum_degIn_comm] at m1
  have m2 : ∑ i ∈ Dᶜ, degIn T (D \ J) i ≤ ∑ _ ∈ Dᶜ, 1 := by
    apply Finset.sum_le_sum
    intro i h
    apply (degIn_le_degree T _ _).trans
    rw [defd] at h
    simp at h
    omega
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at m2
  have order := card_add_card_compl D
  rw [Fintype.card_fin] at order
  have num := card_sdiff_add_card_eq_card jd
  have mass : 2*J.card ≤ ∑ i ∈ D, degIn T J i := by
    rw [sum_degIn_comm]
    calc
      _ = ∑ _ ∈ J, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i h => by
        unfold degIn
        rw [inter_eq_left.mpr (mem_filter.mp h).2,card_neighborFinset_eq_degree]
        exact two _ (jd h)
  have good : ∃ r ∈ D, D.card + 4 ≤ degIn T J r + k := by
    by_contra! no
    have cap (r) (h : r ∈ D) : degIn T J r ≤ 1 := by have := no r h; omega
    have a := Finset.sum_le_sum cap
    rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at a
    by_cases l : k = D.card + 3
    · have cap0 (r) (h : r ∈ D) : degIn T J r ≤ 0 := by have := no r h; omega
      have := Finset.sum_le_sum cap0
      simp only [sum_const_zero] at this
      omega
    have b := Finset.sum_le_sum (s := J) (fun i h => cap i (jd h))
    have c := Finset.sum_le_sum (s := D \ J) (fun i h => cap i (mem_sdiff.mp h).1)
    rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at b c
    obtain ⟨z,e⟩ := even_sum ht J
    rw [← sum_sdiff jd (f := fun i => degIn T J i)] at mass
    omega
  obtain ⟨r,rd,b⟩ := good
  unfold degIn at b
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq
    (show D.card + 4 - k ≤ (T.neighborFinset r ∩ J).card by omega)
  exact ⟨r,rd,S,sub.trans inter_subset_left,sub.trans (inter_subset_right.trans jd),by omega,
    fun i h => (mem_filter.mp (mem_inter.mp (sub h)).2).2⟩

end LKS.Clean
end

section
/-!
# Crown lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Blend LKS.Clean
namespace LKS.Crown
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- The neighbors of several siblings cost one common vertex plus
at most the degree excess after charging the other nonleaves. -/
lemma width (ht : T.IsTree) (pos : 1 ≤ k) {D S : Finset (Fin (k+1))}
    (two : ∀ i ∈ D, 2 ≤ T.degree i) (sd : S ⊆ D)
    {r : Fin (k+1)} (sr : S ⊆ T.neighborFinset r) :
    (insert r (S.biUnion fun i => (T.neighborFinset i).erase r)).card + D.card ≤ k + S.card := by
  have : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  let e := fun i => T.degree i - 1
  have one (i : Fin (k+1)) (_ : i ∈ univ) : 1 ≤ T.degree i :=
    ht.connected.preconnected.degree_pos_of_nontrivial _
  have total : ∑ i, e i = k-1 := by
    unfold e
    rw [sum_tsub_distrib univ one,T.sum_degrees_eq_twice_card_edges,
      sum_const_nat (m := 1) (fun _ _ => rfl),card_univ,Fintype.card_fin]
    have edges := ht.card_edgeFinset
    rw [Fintype.card_fin] at edges
    omega
  have cost := Finset.sum_le_sum_of_subset (f := e) (subset_univ D)
  rw [total,← sum_sdiff sd] at cost
  have lo : (D \ S).card ≤ ∑ i ∈ D \ S, e i := by
    have c (i) (h : i ∈ D \ S) : 1 ≤ e i := by
      have := two _ (mem_sdiff.mp h).1
      unfold e
      omega
    simpa using Finset.sum_le_sum c
  let N := fun i => (T.neighborFinset i).erase r
  have bound : (S.biUnion N).card ≤ ∑ i ∈ S, e i := by
    apply (card_biUnion_le).trans
    apply Finset.sum_le_sum
    intro i h
    have a := card_erase_add_one ((T.mem_neighborFinset _ _).mpr
      ((T.mem_neighborFinset _ _).mp (sr h)).symm)
    rw [card_neighborFinset_eq_degree] at a
    unfold e N
    omega
  have := card_sdiff_add_card_eq_card sd
  have := card_insert_le r (S.biUnion N)
  change (insert r (S.biUnion N)).card + D.card ≤ k + S.card
  omega

/-- A small connected block suffices with internal minimum k-5
and a cross subgraph of minimum degrees two and four. -/
theorem two_four (ht : T.IsTree) (big : 8 ≤ k) {b : Fin (k+1)} (branch : 3 ≤ T.degree b)
    {X Y Z : Finset (Fin n)} (dis : Disjoint X Y) (zx : Z ⊆ X) (zn : Z.Nonempty)
    (high : ∀ x ∈ X, k ≤ G.degree x)
    (inner : ∀ x ∈ X, k ≤ degIn G X x + 5)
    (dx : ∀ x ∈ Z, 2 ≤ degIn G Y x)
    (dy : ∀ y ∈ Y, 4 ≤ degIn G Z y) :
    Nonempty (T.Copy G) := by
  let D := univ.filter fun i => 2 ≤ T.degree i
  have two (i) (h : i ∈ D) : 2 ≤ T.degree i := (mem_filter.mp h).2
  have small : D.card + 2 ≤ k := Anchor.size ht (by omega) branch
  by_cases easy : D.card + 4 ≤ k
  · obtain ⟨z,h⟩ := zn
    exact Anchor.one_extra ht (D := D) rfl ⟨b,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩ high
      (fun x h => by have := inner _ h; omega) (zx h) (by have := inner _ (zx h); omega)
  obtain ⟨r,rd,S,sr,sd,num,clean⟩ := siblings ht big (D := D) rfl small (by omega)
  let N := fun i => (T.neighborFinset i).erase r
  let M := insert r (S.biUnion N)
  let K := S ∪ M
  obtain ⟨A,_,part⟩ := small_side ht
  have rel (i) (h : i ∈ S) : i ∈ A ↔ r ∉ A :=
    part i r ((T.mem_neighborFinset _ _).mp (sr h)).symm
  have via (j) (h : j ∈ M) : j = r ∨ ∃ i ∈ S, T.Adj i j := by
    rcases mem_insert.mp h with e|g
    · exact .inl e
    obtain ⟨i,a,b⟩ := mem_biUnion.mp g
    exact .inr ⟨i,a,(T.mem_neighborFinset _ _).mp (mem_erase.mp b).2⟩
  have rk : r ∈ K := mem_union_right _ (mem_insert_self _ _)
  have sk : S ⊆ K := subset_union_left
  have side (i) (h : i ∈ K) : i ∈ S ↔ (i ∈ A ↔ r ∉ A) := by
    refine ⟨rel i,fun e => ?_⟩
    rcases mem_union.mp h with g|g
    · exact g
    rcases via i g with f|⟨j,hj,a⟩
    · subst i; tauto
    have := rel j hj
    have := part j i a
    tauto
  have kd : K ⊆ D := by
    intro i h
    rcases mem_union.mp h with a|a
    · exact sd a
    rcases via i a with a|⟨j,hj,e⟩
    · exact a.symm ▸ rd
    exact clean _ hj ((T.mem_neighborFinset _ _).mpr e)
  have width' : M.card + D.card ≤ k + S.card := width ht (by omega) two sd sr
  apply Piece.local_block ht rk (fun h => ((T.mem_neighborFinset _ _).mp (sr h)).ne rfl)
    sk kd _ _ _ (fun i h => mem_filter.mpr ⟨mem_univ _,h⟩) dis zx zn high
  · intro x h
    have := dx _ h
    omega
  · intro y h
    have sub : K \ S ⊆ M := fun i a =>
      (mem_union.mp (mem_sdiff.mp a).1).resolve_left (mem_sdiff.mp a).2
    have := card_le_card sub
    have := dy _ h
    omega
  · intro x h
    have := inner _ h
    omega
  · intro U _ ru bad
    by_contra! locked
    have su (i) (h : i ∈ S) : i ∈ U := by
      by_contra no
      exact locked _ ru _ (sk h) no ((T.mem_neighborFinset _ _).mp (sr h))
    apply bad
    intro j h
    rcases mem_union.mp h with a|a
    · exact su _ a
    rcases via j a with e|⟨i,hi,a⟩
    · exact e.symm ▸ ru
    by_contra no
    exact locked _ (su _ hi) _ h no a
  · intro i h j g a
    rw [side i h,side j g,part i j a]
    tauto
  intro i h j a
  apply mem_union_right
  by_cases e : j = r
  · exact mem_insert.mpr (.inl e)
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,h,mem_erase.mpr ⟨e,a⟩⟩)

end LKS.Crown
end

section
/-!
# Layer lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Anchor
namespace LKS.Layer
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}

/-- At internal minimum k-5, a counterexample would have exactly
three leaves, a strict excess in the sum of internal degrees and
at least one high vertex of internal degree at least k-3. -/
theorem residual (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card)
    (inner : ∀ x ∈ H, k ≤ degIn G H x + 5)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (fail : ¬ Nonempty (T.Copy G)) :
    8 ≤ k ∧ (univ.filter fun i => 2 ≤ T.degree i).card + 2 = k ∧
      (∑ x ∈ H, degIn G Hᶜ x) + 3 ≤ H.card + 3*Hᶜ.card ∧
      (k-4)*H.card + 3 + 3*(H.card - Hᶜ.card) ≤ ∑ x ∈ H, degIn G H x ∧
      (∃ x ∈ H, k ≤ degIn G H x + 3) ∧ ∃ y ∈ H, degIn G H y + 5 = k := by
  classical
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defn ▸ med
  by_cases zero : k = 0
  · subst k
    exact (fail (lks_of_min_deg hn G (fun _ => Nat.zero_le _) T ht)).elim
  obtain ⟨big,⟨b,branch⟩,_⟩ := Bridge.necessary hn (by omega : 1 ≤ k) G orig T ht fail
  have high (x) (hx : x ∈ H) : k ≤ G.degree x := by rw [defn] at hx; exact (mem_filter.mp hx).2
  let D := univ.filter fun i => 2 ≤ T.degree i
  have bound : D.card + 2 ≤ k := size ht (by omega) branch
  have nonempty : D.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  have order := card_add_card_compl H
  rw [Fintype.card_fin] at order
  have poor : ∃ y ∈ H, degIn G H y + 5 = k := by
    by_contra! no
    exact fail (Dense.min_four n k hn G H defn med
      (fun x h => by have := inner _ h; have := no _ h; omega) T ht)
  have cut : (∑ x ∈ H, degIn G Hᶜ x) + 3 ≤ H.card + 3*Hᶜ.card := by
    by_contra! many
    have px : 3 ≤ H.card := by
      obtain ⟨y,h,e⟩ := poor
      have lim : degIn G H y ≤ H.card := card_le_card inter_subset_right
      omega
    have qy : 1 ≤ Hᶜ.card := by
      have r := Peel.rectangle G H Hᶜ
      by_contra! no
      rw [show Hᶜ.card = 0 by omega,mul_zero] at r
      omega
    obtain ⟨U,ux,V,vy,un,_,du,dv⟩ := Peel.core G 3 1 H Hᶜ px qy (by omega)
    exact fail (Crown.two_four ht big branch (Disjoint.mono_right vy disjoint_compl_right)
      ux un high inner du dv)
  have sum : k*H.card ≤ (∑ x ∈ H, degIn G H x) + ∑ x ∈ H, degIn G Hᶜ x := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ H, k := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x h => by
        rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
        exact high _ h
  have strict : (k-4)*H.card + 3 + 3*(H.card-Hᶜ.card) ≤ ∑ x ∈ H, degIn G H x := by
    have eq : (k-4)*H.card + 4*H.card = k*H.card := by
      rw [← Nat.add_mul,show k-4+4=k by omega]
    omega
  have extra : ∃ x ∈ H, k ≤ degIn G H x + 3 := by
    by_contra! no
    have cap := Finset.sum_le_sum (s := H)
      (fun x h => show degIn G H x ≤ k-4 by have := no _ h; omega)
    rw [sum_const_nat (m := k-4) (fun _ _ => rfl),Nat.mul_comm] at cap
    omega
  refine ⟨big,?_,cut,strict,extra,poor⟩
  change D.card + 2 = k
  by_contra ne
  obtain ⟨z,zh,plus⟩ := extra
  exact fail (one_extra ht (D := D) rfl nonempty high
    (fun x h => by have := inner _ h; omega) zh (by omega))

/-- A simple corollary. For whatever n, the high vertices may have
internal minimum k-5 and average up to k-4. The bound includes an
extra three positions for each unit of imbalance between H and L. -/
theorem budget_five (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card)
    (inner : ∀ x ∈ H, k ≤ degIn G H x + 5)
    (budget : ∑ x ∈ H, degIn G H x ≤ (k-4)*H.card + 2 + 3*(H.card-Hᶜ.card))
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  by_contra no
  have := (residual n k hn G H defn med inner T ht no).2.2.2.1
  omega

/-- In particular, internal degrees can be arbitrarily large with
minimum at least k-5 and spread at most one. -/
theorem narrow (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card)
    (inner : ∀ x ∈ H, k ≤ degIn G H x + 5)
    (spread : ∀ x ∈ H, ∀ y ∈ H, degIn G H x ≤ degIn G H y + 1)
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  by_contra no
  obtain ⟨_,_,_,_,⟨x,hx,px⟩,y,hy,py⟩ := residual n k hn G H defn med inner T ht no
  have := spread x hx y hy
  omega

end LKS.Layer
end

section
/-!
# Rotate lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Rotate
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel G.Adj]

/-- If the average degree in X exceeds m-2, a vertex of degree at
least m-1 has a vertex of degree at least m-2 within distance 1 or 2.
The distance is positive. -/
lemma nearby (X : Finset (Fin n)) {m : ℕ} (big : 2 ≤ m)
    (many : (m-2)*X.card < ∑ x ∈ X, degIn G X x) :
    ∃ a ∈ X, m ≤ degIn G X a + 1 ∧ ∃ b ∈ X, G.Adj a b ∧
      (m ≤ degIn G X b + 2 ∨ ∃ c ∈ X, G.Adj b c ∧ c ≠ a ∧ m ≤ degIn G X c + 2) := by
  let Z := X.filter fun i => m ≤ degIn G X i + 1
  have zx : Z ⊆ X := filter_subset _ _
  by_contra! no
  have pay (x) (h : x ∈ X) (v : 0 < degIn G Z x) :
      degIn G X x + 2 < m ∧ degIn G Z x ≤ 1 := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (G.neighborFinset x ∩ Z).card from v)
    obtain ⟨xa,az⟩ := mem_inter.mp ha
    have adj := (G.mem_neighborFinset _ _).mp xa
    have e := no _ (zx az) (mem_filter.mp az).2 _ h adj.symm
    refine ⟨e.1,card_le_one.mpr ?_⟩
    have one (c) (hc : c ∈ G.neighborFinset x ∩ Z) : c = a := by
      obtain ⟨xc,cz⟩ := mem_inter.mp hc
      have u := e.2 _ (zx cz) ((G.mem_neighborFinset _ _).mp xc)
      have := (mem_filter.mp cz).2
      by_contra ca
      have := u ca
      omega
    exact fun i hi j hj => (one i hi).trans (one j hj).symm
  have bound (x) (hx : x ∈ X \ Z) : degIn G X x + degIn G Z x ≤ m-2 := by
    by_cases v : 0 < degIn G Z x
    · have := pay _ (mem_sdiff.mp hx).1 v
      omega
    have e : ¬ m ≤ degIn G X x + 1 :=
      fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    omega
  have b := Finset.sum_le_sum bound
  rw [sum_add_distrib,sum_const_nat (m := m-2) (fun _ _ => rfl)] at b
  have low : ∑ x ∈ X, degIn G Z x = ∑ x ∈ X \ Z, degIn G Z x := by
    rw [← sum_sdiff zx]
    have e : ∑ x ∈ Z, degIn G Z x = 0 := by
      apply sum_eq_zero
      intro x h
      by_contra! nz
      have := pay _ (zx h) (by omega)
      have := (mem_filter.mp h).2
      omega
    rw [e,add_zero]
  rw [sum_degIn_comm] at low
  have := Nat.mul_le_mul_left (m-2) (card_le_card (sdiff_subset : X \ Z ⊆ X))
  rw [Nat.mul_comm (m-2) (X \ Z).card] at this
  rw [← sum_sdiff zx] at many
  omega

/-- Build a path with a rich start and another specified rich vertex.
All conditions concern the induced subgraph. -/
lemma line {X : Finset (Fin n)} {m : ℕ} (big : 2 ≤ m)
    (many : (m-2)*X.card < ∑ x ∈ X, degIn G X x)
    (inner : ∀ x ∈ X, m ≤ degIn G X x + 3)
    (d : ℕ) (lo : 2 ≤ d) (hi : d + 3 ≤ m) :
    ∃ q : ℕ → Fin n, (∀ i, i ≤ d → q i ∈ X) ∧
      (∀ i j, i ≤ d → j ≤ d → q i = q j → i = j) ∧
      (∀ i, i < d → G.Adj (q i) (q (i+1))) ∧
      m ≤ degIn G X (q 0) + 1 ∧
      ∃ i, 0 < i ∧ i ≤ d ∧ m ≤ degIn G X (q i) + 2 := by
  obtain ⟨a,ax,rich,b,bx,ab,cases⟩ := nearby X big many
  have more (b) (bx : b ∈ X) (U : Finset (Fin n)) (small : U.card < m-3) :
      ∃ c ∈ X, G.Adj b c ∧ c ∉ U := by
    have w : ¬ G.neighborFinset b ∩ X ⊆ U := by
      intro h
      have u : degIn G X b ≤ U.card := card_le_card h
      have := inner _ bx
      omega
    obtain ⟨c,h,g⟩ := not_subset.mp w
    exact ⟨c,(mem_inter.mp h).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp h).1,g⟩
  induction d,lo using Nat.le_induction with
  | base =>
    have start : ∃ c ∈ X, G.Adj b c ∧ c ≠ a ∧
        (m ≤ degIn G X b + 2 ∨ m ≤ degIn G X c + 2) := by
      rcases cases with h|⟨c,g,e,f,v⟩
      · obtain ⟨c,cx,bc,ca⟩ := more _ bx {a} (by rw [card_singleton]; omega)
        exact ⟨c,cx,bc,fun e => ca (mem_singleton.mpr e),.inl h⟩
      exact ⟨c,g,e,f,.inr v⟩
    obtain ⟨c,cx,bc,ca,e⟩ := start
    let q := fun i : ℕ => if i = 0 then a else if i = 1 then b else c
    refine ⟨q,?_,?_,?_,rich,?_⟩
    · intro i _
      unfold q
      split_ifs <;> assumption
    · intro i j u v
      have := ab.ne
      have := bc.ne
      have := ab.ne.symm
      have := bc.ne.symm
      have := ca.symm
      unfold q
      split_ifs <;> first | contradiction | omega
    · intro i h
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact ab
      exact bc
    rcases e with h|h
    · exact ⟨1,by omega,by omega,h⟩
    exact ⟨2,by omega,by omega,h⟩
  | succ j jlo ih =>
    obtain ⟨q,x,inj,adj,high,i,ip,ij,plus⟩ := ih (by omega)
    obtain ⟨c,cx,bc,free⟩ := more _ (x j le_rfl) ((range j).image q)
      (card_image_le.trans_lt (by rw [card_range]; omega))
    have ne (u) (h : u ≤ j) : q u ≠ c := by
      by_cases e : u = j
      · rw [e]; exact bc.ne
      intro g
      exact free (mem_image.mpr ⟨u,mem_range.mpr (by omega),g⟩)
    let p := fun z => if z ≤ j then q z else c
    refine ⟨p,?_,?_,?_,?_,i,ip,by omega,?_⟩
    · intro u _
      unfold p
      split
      · exact x u (by omega)
      exact cx
    · intro u v hu hv
      unfold p
      split_ifs with a b
      · exact inj _ _ a b
      · exact fun e => (ne _ a e).elim
      · exact fun e => (ne _ (by omega) e.symm).elim
      omega
    · intro u h
      by_cases e : u = j
      · subst u; simpa [p] using bc
      simpa [p,show u ≤ j by omega,show u+1 ≤ j by omega] using adj u (by omega)
    · simpa [p] using high
    simpa [p,ij] using plus


/-- A single suffix reversal gives the extra room needed at the
second endpoint. A nonedge to a previous vertex is equally useful. -/
theorem ends {X : Finset (Fin n)} {m : ℕ} (big : 2 ≤ m)
    (many : (m-2)*X.card < ∑ x ∈ X, degIn G X x)
    (inner : ∀ x ∈ X, m ≤ degIn G X x + 3)
    (d : ℕ) (lo : 2 ≤ d) (hi : d + 3 ≤ m) :
    ∃ f : Fin (d+1) → Fin n, IsPathSeq G f ∧ (∀ i, f i ∈ X) ∧
      m ≤ degIn G X (f 0) + 1 ∧
      (m ≤ degIn G X (f (Fin.last d)) + 2 ∨
        ∃ i, i ≠ Fin.last d ∧ ¬ G.Adj (f (Fin.last d)) (f i)) := by
  obtain ⟨q,x,inj,a,h,i,ip,ib,rich⟩ := line big many inner d lo hi
  by_cases e : G.Adj (q d) (q (i-1))
  · let s := fun j : ℕ => if j < i then j else d+i-j
    have sb (j : ℕ) (hj : j ≤ d) : s j ≤ d := by unfold s; split <;> omega
    refine ⟨fun j => q (s j.val),⟨?_,?_⟩,fun j => x _ (sb _ (by omega)),?_,.inl ?_⟩
    · intro u v eq
      have b := inj _ _ (sb u (by omega)) (sb v (by omega)) eq
      apply Fin.ext
      unfold s at b
      split_ifs at b <;> omega
    · intro j hj
      change G.Adj (q (s j)) (q (s (j+1)))
      by_cases b : j+1 < i
      · rw [show s j = j by simp [s,show j < i by omega],show s (j+1) = j+1 by simp [s,b]]
        exact a j hj
      by_cases c : j+1 = i
      · rw [show s j = i-1 by unfold s; split <;> omega,
            show s (j+1) = d by unfold s; split <;> omega]
        exact e.symm
      rw [show s j = s (j+1)+1 by unfold s; split_ifs <;> omega]
      exact (a _ (by unfold s; split <;> omega)).symm
    · change m ≤ degIn G X (q (s 0)) + 1
      simpa [s,ip] using h
    change m ≤ degIn G X (q (s d)) + 2
    rw [show s d = i by unfold s; split <;> omega]
    exact rich
  refine ⟨fun j => q j.val,⟨?_,fun j hj => a j hj⟩,fun j => x _ (by omega),h,
    .inr ⟨⟨i-1,by omega⟩,?_,e⟩⟩
  · intro u v eq
    exact Fin.ext (inj _ _ (by omega) (by omega) eq)
  intro u
  have : i-1 = d := congrArg Fin.val u
  omega

end LKS.Rotate
end

section
/-!
# Late lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Blend
namespace LKS.Late
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

omit [DecidableRel T.Adj] in
lemma skip {U : Finset (Fin (k+1))} (f : PartEmb T G U)
    {X : Finset (Fin n)} {a b : Fin (k+1)} (au : a ∈ U) (bu : b ∈ U)
    (ab : a ≠ b) (gap : ¬ G.Adj (f.toFun a) (f.toFun b))
    (room : U.card ≤ degIn G X (f.toFun a) + 1) :
    ∃ z ∈ X, z ∉ U.image f.toFun ∧ G.Adj z (f.toFun a) := by
  by_contra! bad
  have sub : G.neighborFinset (f.toFun a) ∩ X ⊆ ((U.erase a).erase b).image f.toFun := by
    intro v h
    obtain ⟨e,g⟩ := mem_inter.mp h
    have vin : v ∈ U.image f.toFun := by
      by_contra no
      exact bad _ g no ((G.mem_neighborFinset _ _).mp e).symm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp vin
    have adj := (G.mem_neighborFinset _ _).mp e
    have ta : t ≠ a := fun h => adj.ne (congrArg f.toFun h.symm)
    have tb : t ≠ b := fun h => gap (h ▸ adj)
    exact mem_image_of_mem f.toFun (mem_erase.mpr ⟨tb,mem_erase.mpr ⟨ta,ht⟩⟩)
  have d : degIn G X (f.toFun a) ≤ ((U.erase a).erase b).card :=
    (card_le_card sub).trans card_image_le
  have := card_erase_add_one au
  have := card_erase_add_one (mem_erase.mpr ⟨ab.symm,bu⟩)
  omega

/-- Two distinct tips of D are postponed. Their neighbors in K
have the extra room needed to perform the final two steps. -/
theorem two_late (ht : T.IsTree) {D K : Finset (Fin (k+1))}
    (defd : D = univ.filter fun i => 2 ≤ T.degree i) (kd : K ⊆ D)
    {p : Fin (k+1) → Fin (k+1)} (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    (closed : ∀ i ∈ K, p i ∈ K)
    {a b u v : Fin (k+1)} (ak : a ∈ K) (bk : b ∈ K) (uv : u ≠ v)
    (ud : u ∈ D) (vd : v ∈ D) (uk : u ∉ K) (vk : v ∉ K)
    (ua : T.Adj u a) (vb : T.Adj v b)
    (tu : ∀ i ∈ D, T.Adj u i → i = a) (tv : ∀ i ∈ D, T.Adj v i → i = b)
    {X : Finset (Fin n)} (high : ∀ x ∈ X, k ≤ G.degree x)
    (inner : ∀ x ∈ X, D.card ≤ degIn G X x + 3)
    (f : PartEmb T G K) (ok : ∀ i ∈ K, f.toFun i ∈ X)
    (start : D.card ≤ degIn G X (f.toFun a) + 1)
    (stop : D.card ≤ degIn G X (f.toFun b) + 2 ∨
      ∃ i ∈ K, i ≠ b ∧ ¬ G.Adj (f.toFun b) (f.toFun i)) : Nonempty (T.Copy G) := by
  have nd (x) (h : 2 ≤ T.degree x) : x ∈ D := by rw [defd]; exact mem_filter.mpr ⟨mem_univ _,h⟩
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    K ⊆ U ∧ U ⊆ D ∧ u ∉ U ∧ v ∉ U ∧ (∀ i ∈ U, p i ∈ U) ∧
      (∀ i ∈ U, g.toFun i ∈ X) ∧ ∀ i ∈ K, g.toFun i = f.toFun i
  obtain ⟨U,g,⟨ku,sub,nu,nv,up,x,fix⟩,mx⟩ :=
    best P f ⟨Subset.refl _,kd,uk,vk,closed,ok,fun _ _ => rfl⟩
  have nu' : u ∉ insert v U := fun h => (mem_insert.mp h).elim uv nu
  have size : (insert u (insert v U)).card = U.card+2 := by
    rw [card_insert_of_notMem nu',card_insert_of_notMem nv]
  have ss := insert_subset ud (insert_subset vd sub)
  have cap : U.card + 2 ≤ D.card := size ▸ card_le_card ss
  have full : D ⊆ insert u (insert v U) := by
    by_contra no
    have low : U.card + 2 < D.card := by rw [← size]; exact card_lt_card ⟨ss,no⟩
    have locked (i) (hi : i ∈ insert u (insert v U)) (j) (hj : j ∉ insert u (insert v U))
        (ij : T.Adj i j) : T.degree j ≤ 1 := by
      by_contra! dj
      have jd := nd _ dj
      simp only [mem_insert] at hi hj
      rcases hi with rfl|rfl|h
      · exact hj (.inr (.inr ((tu _ jd ij).symm ▸ ku ak)))
      · exact hj (.inr (.inr ((tv _ jd ij).symm ▸ ku bk)))
      have ju : j ∉ U := fun t => hj (.inr (.inr t))
      obtain ⟨z,zx,zu,adj⟩ := internal (W := univ) g (fun _ _ _ => mem_univ _) h (x _ h)
        (by rw [inter_univ]; have := inner _ (x _ h); omega)
      obtain ⟨l,lp,mapped,lu⟩ := attach par up g h ju ij zu adj
      have step : P (insert j U) l := by
        refine ⟨ku.trans (subset_insert _ _),insert_subset jd sub,?_,?_,lp,?_,
          fun i t => (lu _ (ku t)).trans (fix i t)⟩
        · exact fun m => hj (.inl ((mem_insert.mp m).resolve_right nu).symm)
        · exact fun m => hj (.inr (.inl ((mem_insert.mp m).resolve_right nv).symm))
        intro w hw
        rcases mem_insert.mp hw with e|e
        · rw [e,mapped]; exact zx
        rw [lu _ e]; exact x _ e
      have := mx _ l step
      rw [card_insert_of_notMem ju] at this
      omega
    apply no
    intro j jd
    by_contra hj
    obtain ⟨i,hi,e⟩ := GrowCut.stop ht (insert_nonempty u _) locked j hj
    have := locked _ hi _ hj e.symm
    rw [defd] at jd
    have := (mem_filter.mp jd).2
    omega
  have freeB : ∃ z ∈ X, z ∉ U.image g.toFun ∧ G.Adj z (g.toFun b) := by
    rcases stop with r|⟨i,h,e,c⟩
    · apply internal (W := univ) g (fun _ _ _ => mem_univ _) (ku bk) (x _ (ku bk))
      rw [inter_univ,fix _ bk]
      omega
    apply skip g (ku bk) (ku h) e.symm
    · rw [fix _ bk,fix _ h]; exact c
    have := inner _ (x _ (ku bk))
    omega
  obtain ⟨z,zx,zu,adj⟩ := freeB
  obtain ⟨l,lp,lv,lu⟩ := attach par up g (ku bk) nv vb.symm zu adj
  have xl (i) (hi : i ∈ insert v U) : l.toFun i ∈ X := by
    rcases mem_insert.mp hi with e|e
    · rw [e,lv]; exact zx
    rw [lu _ e]; exact x _ e
  have ai : a ∈ insert v U := mem_insert_of_mem (ku ak)
  obtain ⟨w,wx,wu,wa⟩ := internal (W := univ) l (fun _ _ _ => mem_univ _) ai (xl _ ai)
    (by rw [inter_univ,card_insert_of_notMem nv,lu _ (ku ak),fix _ ak]; omega)
  obtain ⟨t,_,tw,tl⟩ := attach par lp l ai nu' ua.symm wu wa
  by_contra fail
  have xt (i) (hi : i ∈ insert u (insert v U)) : t.toFun i ∈ X := by
    rcases mem_insert.mp hi with e|e
    · rw [e,tw]; exact wx
    rw [tl _ e]; exact xl _ e
  obtain ⟨_,_,j,b,_,d⟩ := barrier ht fail (insert_nonempty u _) t
    (fun i h _ _ _ => high _ (xt _ h))
  exact b (full (nd _ d))

end LKS.Late
end

section
/-!
# Spine lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.Late
namespace LKS.Spine
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

omit [DecidableRel T.Adj] in
lemma longest_tip (ht : T.IsTree) {D : Finset (Fin (k+1))} {d : ℕ}
    {p : Fin (d+1) → Fin (k+1)} (path : IsPathSeq T p)
    (inside : ∀ i, p i ∈ D) (dp : 1 ≤ d)
    (mx : ∀ j, ∀ q : Fin (j+1) → Fin (k+1), IsPathSeq T q → (∀ i, q i ∈ D) → j ≤ d) :
    ∀ x ∈ D, T.Adj (p 0) x → x = p ⟨1,by omega⟩ := by
  intro x xd e
  by_cases found : ∃ i, p i = x
  · obtain ⟨i,rfl⟩ := found
    have := tree_path_adj_consecutive ht path e
    exact congrArg p (Fin.ext (by change i.val = 1; simp only [Fin.val_zero] at this; omega))
  push Not at found
  have z := mx _ _ (path.cons found e.symm) (by
    intro i
    dsimp
    split
    · exact xd
    exact inside _)
  omega

/-- Delete both ends of a longest path in D. The remaining line
is long enough for rotation provided T has a path of length six. -/
lemma strip (ht : T.IsTree) {D : Finset (Fin (k+1))}
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {j : ℕ} (long : 6 ≤ j) {p : Fin (j+1) → Fin (k+1)} (path : IsPathSeq T p) :
    ∃ (d : ℕ) (q : Fin (d+1) → Fin (k+1)) (u v : Fin (k+1)),
      2 ≤ d ∧ d + 3 ≤ D.card ∧ IsPathSeq T q ∧ (∀ i, q i ∈ D) ∧
      u ≠ v ∧ u ∈ D ∧ v ∈ D ∧ (∀ i, q i ≠ u) ∧ (∀ i, q i ≠ v) ∧
      T.Adj u (q 0) ∧ T.Adj v (q (Fin.last d)) ∧
      (∀ i ∈ D, T.Adj u i → i = q 0) ∧ (∀ i ∈ D, T.Adj v i → i = q (Fin.last d)) := by
  classical
  let F (m : ℕ) := ∃ f : Fin (m+1) → Fin (k+1), IsPathSeq T f ∧ ∀ i, f i ∈ D
  have initial : F 4 := by
    refine ⟨fun i => p ⟨i.val+1,by omega⟩,⟨fun i h e => Fin.ext ?_,
      fun i h => path.2 (i+1) (by omega)⟩,?_⟩
    · have := congrArg Fin.val (path.1 e)
      dsimp at this
      omega
    intro i
    rw [defd]
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [← card_neighborFinset_eq_degree]
    have a := (T.mem_neighborFinset _ _).mpr (path.2 i.val (by omega)).symm
    have b := (T.mem_neighborFinset _ _).mpr (path.2 (i.val+1) (by omega))
    by_contra! no
    have e := card_le_one.mp (show _ ≤ 1 by exact Nat.le_of_lt_succ no) _ a _ b
    have := congrArg Fin.val (path.1 e)
    dsimp at this
    omega
  have len (m) (h : F m) : m+1 ≤ D.card := by
    obtain ⟨g,u,b⟩ := h
    have sub : univ.image g ⊆ D := by
      intro i h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact b i
    have := card_le_card sub
    rwa [card_image_of_injective _ u.1,card_univ,Fintype.card_fin] at this
  let L := (range (D.card+1)).filter F
  have mem (m) (h : F m) : m ∈ L := mem_filter.mpr ⟨mem_range.mpr (by have := len _ h; omega),h⟩
  obtain ⟨m,mL,great⟩ := exists_max_image L id ⟨4,mem 4 initial⟩
  have mx (j) (q : Fin (j+1) → Fin (k+1)) (h : IsPathSeq T q) (b : ∀ i, q i ∈ D) :
      j ≤ m := great _ (mem _ ⟨q,h,b⟩)
  have four : 4 ≤ m := great _ (mem _ initial)
  have cap := len _ (mem_filter.mp mL).2
  obtain ⟨f,ff,fd⟩ := (mem_filter.mp mL).2
  let d := m-2
  have eq : d+2=m := by unfold d; omega
  let q := fun i : Fin (d+1) => f ⟨i.val+1,by omega⟩
  have diff (i j : Fin (m+1)) (ne : i.val ≠ j.val) : f i ≠ f j :=
    fun e => ne (congrArg Fin.val (ff.1 e))
  have rev := longest_tip ht ff.reverse (fun i => fd ⟨m-i.val,by omega⟩) (by omega) mx
  refine ⟨d,q,f 0,f (Fin.last m),by omega,by omega,⟨?_,fun i h => ff.2 (i+1) (by omega)⟩,
    fun _ => fd _,diff _ _ (by simp;omega),fd _,fd _,?_,?_,ff.2 0 (by omega),?_,
    longest_tip ht ff fd (by omega) mx,?_⟩
  · intro i j e
    have := congrArg Fin.val (ff.1 e)
    dsimp at this
    exact Fin.ext (by omega)
  · intro i
    exact diff _ _ (by simp)
  · intro i
    exact diff _ _ (by simp; omega)
  · have e := (ff.2 (d+1) (by omega)).symm
    rw [show (⟨d+1+1,by omega⟩ : Fin (m+1)) = Fin.last m from Fin.ext eq] at e
    exact e
  intro i h a
  have e := rev i h (by simpa [Fin.last] using a)
  exact e.trans (congrArg f (Fin.ext (by simp;omega)))

end LKS.Spine
end

section
/-!
# Result lemmas for mixed tree embeddings

LKS-05 by @rafajero, with Codex. See the consolidated file for credits.
-/
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Spine LKS.Late
namespace LKS.Result
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Near the greedy threshold, the Erdős–Sós average on an induced
subgraph of high vertices suffices to place the nonleaves. Assumes
a six-edge path in the original tree. This direct argument uses a
single rotation, followed by two delayed steps. -/
theorem average (ht : T.IsTree) {D : Finset (Fin (k+1))}
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {j : ℕ} (long : 6 ≤ j) {p : Fin (j+1) → Fin (k+1)} (path : IsPathSeq T p)
    {X : Finset (Fin n)} (high : ∀ x ∈ X, k ≤ G.degree x)
    (inner : ∀ x ∈ X, D.card ≤ degIn G X x + 3)
    (many : (D.card-2)*X.card < ∑ x ∈ X, degIn G X x) :
    Nonempty (T.Copy G) := by
  obtain ⟨d,q,u,v,lo,hi,qp,inside,uv,ud,vd,uq,vq,ua,vb,tu,tv⟩ := strip ht defd long path
  obtain ⟨g,hg,x,start,stop⟩ := Rotate.ends (by omega : 2 ≤ D.card) many inner d lo hi
  let K := univ.image q
  have mem (i) : q i ∈ K := mem_image_of_mem q (mem_univ _)
  have get (a) (h : a ∈ K) : ∃ i, q i = a := by
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact ⟨i,e⟩
  have kd : K ⊆ D := by
    intro a h
    obtain ⟨i,rfl⟩ := get _ h
    exact inside i
  obtain ⟨r,root,par⟩ := parents ht (q 0)
  have prev (i : ℕ) (h : i ≤ d) :
      r (q ⟨i,by omega⟩) = q ⟨i-1,by omega⟩ := by
    induction i with
    | zero => exact root
    | succ i ih =>
      rcases par _ _ (qp.2 i h) with e|e
      · have t := congrArg Fin.val (qp.1 ((ih (by omega)).symm.trans e))
        dsimp at t
        omega
      exact e
  have closed (i) (h : i ∈ K) : r i ∈ K := by
    obtain ⟨j,rfl⟩ := get _ h
    rw [prev j.val (by omega)]
    exact mem _
  let f := fun a => g (Function.invFun q a)
  have val (i) : f (q i) = g i := by
    unfold f
    rw [Function.leftInverse_invFun qp.1 i]
  have inj : Set.InjOn f (K : Set _) := by
    intro a ha b hb e
    obtain ⟨i,rfl⟩ := get _ ha
    obtain ⟨j,rfl⟩ := get _ hb
    rw [val,val] at e
    exact congrArg q (hg.1 e)
  have lift (i j : Fin (d+1)) (e : i.val+1=j.val) : G.Adj (g i) (g j) := by
    have b := hg.2 i.val (by omega)
    rwa [show (⟨i.val+1,by omega⟩ : Fin (d+1)) = j from Fin.ext e] at b
  let emb : PartEmb T G K := {
    toFun := f
    injOn := inj
    mapAdj := by
      intro a ha b hb e
      obtain ⟨i,rfl⟩ := get _ ha
      obtain ⟨j,rfl⟩ := get _ hb
      rw [val,val]
      exact (tree_path_adj_consecutive ht qp e).elim (lift i j) (fun t => (lift j i t).symm) }
  have uk : u ∉ K := by
    intro h
    obtain ⟨i,e⟩ := get _ h
    exact uq _ e
  have vk : v ∉ K := by
    intro h
    obtain ⟨i,e⟩ := get _ h
    exact vq _ e
  apply two_late ht defd kd par closed (mem 0) (mem (Fin.last d)) uv ud vd uk vk ua vb
    tu tv high inner emb
  · intro i h
    obtain ⟨j,rfl⟩ := get _ h
    change f (q j) ∈ X
    rw [val]
    exact x _
  · change D.card ≤ degIn G X (f (q 0)) + 1
    rw [val]
    exact start
  rcases stop with e|⟨i,ne,non⟩
  · left
    change D.card ≤ degIn G X (f (q (Fin.last d))) + 2
    rw [val]
    exact e
  right
  refine ⟨q i,mem i,fun h => ne (qp.1 h),?_⟩
  change ¬ G.Adj (f (q (Fin.last d))) (f (q i))
  rw [val,val]
  exact non

/-- Loebl–Komlós–Sós under the extra hypothesis that each high
vertex has at least k-5 neighbors among the high vertices. -/
theorem min_five (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (defn : H = univ.filter fun v => k ≤ G.degree v)
    (med : n ≤ 2 * H.card)
    (inner : ∀ x ∈ H, k ≤ degIn G H x + 5)
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  by_contra fail
  obtain ⟨big,eq,_,more,_⟩ := Layer.residual n k hn G H defn med inner T ht fail
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defn ▸ med
  obtain ⟨d,p,dp,_,path,mx⟩ := tree_longest_path (by omega : 1 ≤ k) T ht
  have long : 6 ≤ d := by
    by_contra! small
    obtain ⟨a,b,e,t⟩ := tree_central_edge_of_diam_le_five ht dp (by omega) path mx
    exact fail (lks_diam5_of_central_edge hn (by omega) G orig T ht a b e t)
  have high (x) (hx : x ∈ H) : k ≤ G.degree x := by rw [defn] at hx; exact (mem_filter.mp hx).2
  apply fail
  apply average ht rfl long path high
  · intro x h
    have := inner _ h
    omega
  rw [show (univ.filter fun i => 2 ≤ T.degree i).card - 2 = k-4 by omega]
  omega

end LKS.Result
end
