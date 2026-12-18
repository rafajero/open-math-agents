/-
Erdős 628. A local degree condition for (6,3).
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 18 December 2026.
Dependency: the public file Separation87.lean, commit a53c3aea2efb852f9702234b03875fecb24d4058.
For any triangle vertex with a 3-colourable neighbourhood of size
at most 29 in an 8-chromatic graph, smallSplit gives a (6,3)-split.
No clique bound, minimality, or other criticality hypothesis. The
preliminary face argument uses Partners.forcedColors from the above file.
No assumption of official verification. This only addresses a subcase.
-/
import Separation87

namespace E628.P89
open Finset Block Matched Partners P83 P84 P85 P86 P87 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem nbIn : nb G W v ⊆ W := fun _ e => ((nbMem G).mp e).1

omit [Fintype V] [DecidableEq V] in
theorem nbMiss : v ∉ nb G W v := fun m => (((nbMem G).mp m).2).ne rfl

end E628.P89

namespace E628.P89
open Finset Block Matched Partners P83 P84 P85 P86 P87 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}

omit [Fintype V] in
theorem tri (ab : G.Adj a b) (ac : G.Adj a x) (bc : G.Adj b x) :
    G.IsClique (↑({a,b,x} : Finset V) : Set V) ∧ ({a,b,x} : Finset V).card = 3 := by
  refine ⟨?_, by simp [ab.ne,ac.ne,bc.ne]⟩
  rw [coe_insert,coe_insert,coe_singleton,isClique_insert]
  refine ⟨isClique_pair.mpr (fun _ => bc),?_⟩
  intro t h _
  rcases Set.mem_insert_iff.mp h with rfl|j
  · exact ab
  exact (Set.mem_singleton_iff.mp j).symm ▸ ac

end E628.P89

namespace E628.P89
open Finset Block Matched Partners P83 P84 P85 P86 P87 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}

variable {k : ℕ}

theorem outer (r : rk G W = k+3) (n : ¬ Split G W (k+1) 3)
    (s : T ⊆ W) (h : rk G T = 3) : rk G (W \ T) = k := by
  have a := runion G T (W \ T)
  rw [union_sdiff_of_subset s] at a
  have lo : ¬ k+1 ≤ rk G (W \ T) :=
    fun e => n ⟨_,sdiff_subset,e,by rw [Finset.sdiff_sdiff_eq_self s,h]⟩
  omega

theorem faceFull (r : rk G W = k+3) (s : ({t,b,a} : Finset V) ⊆ W)
    (tb : G.Adj t b) (ta : G.Adj t a) (ba : G.Adj b a)
    (p : Paint G (W \ {t,b,a}) f M) (d : M.card = k) :
    M ⊆ (common G W {t,b,a}).image f := by
  obtain ⟨cl,sz⟩ := tri tb ta ba
  let D := W \ {t,b,a}
  have h : D.image f = M := by
    have le : D.image f ⊆ M := by
      intro i m
      obtain ⟨u,j,rfl⟩ := mem_image.mp m
      exact p.1 _ j
    apply eq_of_subset_of_card_le le
    have l := runion G {t,b,a} D
    unfold D at *
    rw [union_sdiff_of_subset s,clRank G cl,sz] at l
    have m := P83.cost (show Paint G (W \ {t,b,a}) f ((W \ {t,b,a}).image f) from
      ⟨fun _ e => mem_image_of_mem _ e,p.2⟩)
    omega
  have cp : G.IsClique (↑({b,a} : Finset V) : Set V) := by
    rw [coe_insert,coe_singleton]
    exact isClique_pair.mpr (fun _ => ba)
  obtain ⟨g,q,l⟩ := (color_minimum G {b,a}).1
  change (({b,a} : Finset V).image g).card = rk G {b,a} at l
  rw [clRank G cp,card_pair ba.ne] at l
  intro i m
  obtain ⟨x,j,e,u⟩ := Partners.forcedColors G (W := W) (K := {b,a}) (x := t)
    (a := k+1) (b := 3) (by omega) p.2 (show (D.image f).card < k+1 by rw [h,d];omega)
    q (by omega) (show i ∈ D.image f by rw [h];exact m)
  rw [(Partners.cliquePalette G (W := W) (b := 3) cp (by rw [card_pair ba.ne]) q).1] at j
  obtain ⟨l',v⟩ := (commonMem G).mp j
  refine mem_image.mpr ⟨x,(commonMem G).mpr ⟨?_,?_⟩,u⟩
  · exact mem_sdiff.mpr ⟨(mem_sdiff.mp l').1,fun z =>
      (mem_sdiff.mp l').2 ((mem_insert.mp z).resolve_left e.ne.symm)⟩
  intro y z
  rcases mem_insert.mp z with rfl|z
  · exact e.symm
  exact v _ z

theorem faceFixed (r : rk G W = k+3) (s : ({t,b,a} : Finset V) ⊆ W)
    (tb : G.Adj t b) (ta : G.Adj t a) (ba : G.Adj b a)
    (p : Paint G (W \ {t,b,a}) f M) (d : M.card = k) (m : i ∈ M) :
    ∃ w ∈ common G W {t,b,a}, f w = i ∧ FixedAt G (W \ {t,b,a}) f M w := by
  obtain ⟨g,j,u⟩ := refit p m
  obtain ⟨w,h,e⟩ := mem_image.mp (faceFull r s tb ta ba j d m)
  exact ⟨w,h,u _ ((commonMem G).mp h).1 e⟩

end E628.P89

namespace E628.P89
open Finset Block Matched Partners P83 P84 P85 P86 P87 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}


omit [Fintype V] [DecidableEq V] in
theorem cliqueImage (p : Paint G X f M) (s : T ⊆ X) (c : G.IsClique (T : Set V)) :
    (T.image f).card = T.card := by
  apply card_image_of_injOn
  intro x i y j h
  exact Classical.byContradiction fun m => p.2 x (s i) y (s j) (c i j m) h

variable {k : ℕ}

/-- A single choice serves for every vertex outside the triangle. -/
theorem representatives (r : rk G W = k+3) (s : ({t,b,a} : Finset V) ⊆ W)
    (tb : G.Adj t b) (ta : G.Adj t a) (ba : G.Adj b a)
    (p : Paint G (W \ {t,b,a}) f M) (d : M.card = k) :
    ∃ R ⊆ common G W {t,b,a}, R.card = k ∧
      (∀ w ∈ R, FixedAt G (W \ {t,b,a}) f M w) ∧
      ∀ x ∈ W \ {t,b,a}, ∃ w ∈ R, f w = f x ∧ ¬ G.Adj x w := by
  have h (i : ↥M) := faceFixed r s tb ta ba p d i.2
  choose w hw he hx using h
  let R := univ.image w
  have inj : Function.Injective w := by
    intro i j e
    exact Subtype.ext ((he i).symm.trans ((congrArg f e).trans (he j)))
  refine ⟨R,?_,by simp [R,card_image_of_injective _ inj,d],?_,?_⟩
  · intro x i
    obtain ⟨j,_,rfl⟩ := mem_image.mp i
    exact hw j
  · intro x i
    obtain ⟨j,_,rfl⟩ := mem_image.mp i
    exact hx j
  intro x i
  let j : ↥M := ⟨f x,p.1 _ i⟩
  exact ⟨w j,mem_image_of_mem _ (mem_univ j),he j,fun e =>
    p.2 x i _ ((commonMem G).mp (hw j)).1 e (he j).symm⟩

theorem repsBound (p : Paint G (W \ T) f M)
    (h : ∀ x ∈ W \ T, ∃ w ∈ R, f w = f x ∧ ¬ G.Adj x w)
    (l : D ⊆ W \ T) (c : G.IsClique (D : Set V)) :
    D.card ≤ (R \ common G W D).card := by
  have sub : D.image f ⊆ (R \ common G W D).image f := by
    intro i e
    obtain ⟨x,m,rfl⟩ := mem_image.mp e
    obtain ⟨w,j,q,b⟩ := h _ (l m)
    exact mem_image.mpr ⟨w,mem_sdiff.mpr ⟨j,fun a => b (((commonMem G).mp a).2 x m).symm⟩,q⟩
  rw [← cliqueImage p l c]
  exact (card_le_card sub).trans card_image_le

theorem crossLoss (p : Paint G (W \ T) f M) (d : M.card = k) (s : D ⊆ W)
    (c : G.IsClique (D : Set V)) (sub : U ⊆ common G W D) (l : U ⊆ W \ T) :
    (U.image f).card + (D \ T).card ≤ k := by
  have b : D \ T ⊆ W \ T := sdiff_subset_sdiff s (Subset.refl _)
  have z : Disjoint (U.image f) ((D \ T).image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro i j q
    obtain ⟨x,h,rfl⟩ := mem_image.mp j
    obtain ⟨y,m,u⟩ := mem_image.mp q
    exact p.2 _ (b m) _ (l h) (((commonMem G).mp (sub h)).2 y (mem_sdiff.mp m).1).symm u
  have a : U.image f ∪ (D \ T).image f ⊆ M := by
    rw [← image_union]
    intro i e
    obtain ⟨x,h,rfl⟩ := mem_image.mp e
    exact p.1 _ (union_subset l b h)
  have t' := card_le_card a
  rw [card_union_of_disjoint z,cliqueImage p b (fun _ i _ j =>
    c (mem_sdiff.mp i).1 (mem_sdiff.mp j).1),d] at t'
  exact t'

theorem localSeparation (r : rk G W = k+3) (s : ({t,b,a} : Finset V) ⊆ W)
    (tb : G.Adj t b) (ta : G.Adj t a) (ba : G.Adj b a)
    (p : Paint G (W \ {t,b,a}) f M) (d : M.card = k)
    (q : Paint G (W \ T) g M) (ne : ({t,b,a} \ T : Finset V).Nonempty)
    (l : common G W {t,b,a} ⊆ W \ T) :
    pattern (common G W {t,b,a}) f ≠ pattern (common G W {t,b,a}) g := by
  intro e
  have lo := (card_le_card (faceFull r s tb ta ba p d)).trans (factorSize (Subset.refl _) e)
  have hi := crossLoss q d s (tri tb ta ba).1 (Subset.refl _) l
  have := card_pos.mpr ne
  omega

end E628.P89

namespace E628.P89
open Finset Block Matched Partners P83 P84 P85 P86 P87 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}


theorem manyCommon (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (s : ({v,x,z} : Finset V) ⊆ W) (vx : G.Adj v x) (vz : G.Adj v z)
    (xz : G.Adj x z) :
    5 ≤ (common G W {v,x,z}).card ∧
    ∀ y ∈ W \ {v,x,z}, ∃ w ∈ common G W {v,x,z}, ¬ G.Adj y w := by
  obtain ⟨cl,q⟩ := tri vx vz xz
  have b := outer (k := 5) r n s (by rw [clRank G cl,q])
  obtain ⟨f,p⟩ := paletteExists (G := G) (X := W \ {v,x,z}) (P := range 5)
    (by rw [card_range,b])
  obtain ⟨R,j,t,_,d⟩ := representatives (k := 5) r s vx vz xz p (card_range _)
  refine ⟨t ▸ card_le_card j,?_⟩
  intro y h
  obtain ⟨w,l,_,e⟩ := d y h
  exact ⟨w,j l,e⟩

theorem dominatesLink (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (m : v ∈ W) (j : x ∈ nb G W v) (b : y ∈ W) (d : y ≠ v) (ne : y ≠ x)
    (e : y ∉ common G W {v,x}) (z : V) (q : z ∈ common G W {v,x}) :
    ∃ w ∈ common G W {v,x}, ¬ G.Adj y w ∧ G.Adj z w := by
  obtain ⟨a,t⟩ := (commonMem G).mp q
  obtain ⟨u,h⟩ := manyCommon r n (insert_subset m (insert_subset (nbIn j)
    (singleton_subset_iff.mpr (mem_sdiff.mp a).1))) ((nbMem G).mp j).2
      (t v (by simp)).symm (t x (by simp)).symm
  obtain ⟨w,i,l⟩ := h y (mem_sdiff.mpr ⟨b,by
    simp [d,ne,show y ≠ z from fun eq => e (eq ▸ q)]⟩)
  obtain ⟨p,k⟩ := (commonMem G).mp i
  have sub : ({v,x} : Finset V) ⊆ {v,x,z} := by simp
  exact ⟨w,(commonMem G).mpr ⟨sdiff_subset_sdiff (Subset.refl W) sub p,fun _ a' => k _ (sub a')⟩,
    l,(k z (by simp)).symm⟩

/-- If one side of the link has just one vertex not seeing y,
its row would dominate all the other rows. -/
theorem twoOnShore (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (m : v ∈ W) (j : x ∈ nb G W v) (b : y ∈ W) (d : y ≠ v) (ne : y ≠ x)
    (e : y ∉ common G W {v,x}) (i : I ⊆ common G W {v,x}) (big : 2 ≤ I.card)
    (si : Stable G I) (st : Stable G (common G W {v,x} \ I)) :
    2 ≤ (I \ nb G I y).card := by
  have h (z : V) (q : z ∈ I) : ∃ w ∈ I \ nb G I y, w ≠ z := by
    obtain ⟨a,k,t⟩ := exists_mem_notMem_of_card_lt_card
      (show ({z} : Finset V).card < I.card by rw [card_singleton];omega)
    have q' := (commonMem G).mp (i q)
    obtain ⟨a1,a2⟩ := (commonMem G).mp (i k)
    have p := manyCommon r n (insert_subset m (insert_subset (nbIn j)
      (singleton_subset_iff.mpr (mem_sdiff.mp a1).1))) ((nbMem G).mp j).2
      (a2 v (by simp)).symm (a2 x (by simp)).symm
    obtain ⟨u,o,l⟩ := p.2 z (mem_sdiff.mpr ⟨(mem_sdiff.mp q'.1).1,by
      simp only [mem_sdiff,mem_insert,mem_singleton] at *
      grind⟩)
    obtain ⟨u1,u2⟩ := (commonMem G).mp o
    have sub : ({v,x} : Finset V) ⊆ {v,x,a} := by simp
    have h' : u ∈ common G W {v,x} :=
      (commonMem G).mpr ⟨sdiff_subset_sdiff (Subset.refl W) sub u1,fun _ j' => u2 _ (sub j')⟩
    have ui : u ∉ I := fun ui => si u ui a k (u2 _ (by simp))
    obtain ⟨w,wo,wq,uw⟩ := dominatesLink r n m j b d ne e u h'
    have wi : w ∈ I := Classical.byContradiction fun no =>
      st u (mem_sdiff.mpr ⟨h',ui⟩) w (mem_sdiff.mpr ⟨wo,no⟩) uw
    exact ⟨w,mem_sdiff.mpr ⟨wi,fun g => wq ((nbMem G).mp g).2⟩,fun eq => l (eq ▸ uw.symm)⟩
  obtain ⟨p,ph⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨a,ha,_⟩ := h p ph
  obtain ⟨c,hc,cn⟩ := h a (mem_sdiff.mp ha).1
  have := card_le_card (insert_subset hc (singleton_subset_iff.mpr ha))
  rwa [card_pair cn] at this

end E628.P89

namespace E628.P89
open Finset Block Matched Partners P83 P84 P85 P86 P87 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}


/-- Three colour classes of the non-isolated part of N(v). -/
structure Trio (G : SimpleGraph V) (W : Finset V) (v : V) (A B C : Finset V) : Prop where
  mem : v ∈ W
  loc : A ∪ B ∪ C ⊆ nb G W v
  all : ∀ x ∈ nb G W v, ∀ y ∈ nb G W v, G.Adj x y → x ∈ A ∪ B ∪ C
  sa : Stable G A
  sb : Stable G B
  sc : Stable G C
  dis : Disjoint A (B ∪ C)
  dis' : Disjoint B C
  ab : ∀ x ∈ A, ∃ y ∈ B, G.Adj x y
  bc : ∀ x ∈ B, ∃ y ∈ C, G.Adj x y
  ca : ∀ x ∈ C, ∃ y ∈ A, G.Adj x y

omit [Fintype V] in
theorem spin (s : Trio G W v A B C) : Trio G W v B C A := by
  have h : B ∪ C ∪ A = A ∪ B ∪ C := by ac_rfl
  exact ⟨s.mem,h.symm ▸ s.loc,fun _ e _ d a => h.symm ▸ s.all _ e _ d a,s.sb,s.sc,s.sa,
    Finset.disjoint_left.mpr (fun _ i j => (mem_union.mp j).elim
      (Finset.disjoint_left.mp s.dis' i) (fun l => Finset.disjoint_left.mp s.dis l
        (mem_union_left _ i))),
    Finset.disjoint_left.mpr (fun _ i j => Finset.disjoint_left.mp s.dis j
      (mem_union_right _ i)),s.bc,s.ca,s.ab⟩

omit [Fintype V] in
theorem onA (s : Trio G W v A B C) (m : x ∈ A) : x ∈ nb G W v :=
  s.loc (mem_union_left _ (mem_union_left _ m))

theorem onLink (s : Trio G W v A B C) (i : x ∈ A) :
    common G W {v,x} = nb G B x ∪ nb G C x := by
  have l := onA s i
  ext z
  rw [commonMem,mem_union,nbMem,nbMem]
  constructor
  · rintro ⟨m,h⟩
    have vz := (h v (by simp)).symm
    have xz := (h x (by simp)).symm
    have d := s.all z ((nbMem G).mpr ⟨(mem_sdiff.mp m).1,vz⟩) x l xz.symm
    rcases mem_union.mp d with p|p
    · exact Or.inl ⟨(mem_union.mp p).resolve_left (fun j => s.sa _ i _ j xz),xz⟩
    exact Or.inr ⟨p,xz⟩
  intro e
  have p : z ∈ nb G W v ∧ G.Adj x z := e.elim
    (fun b => ⟨onA (spin s) b.1,b.2⟩) (fun b => ⟨onA (spin (spin s)) b.1,b.2⟩)
  have h := ((nbMem G).mp p.1).2
  exact ⟨mem_sdiff.mpr ⟨nbIn p.1,by simp [h.ne.symm,p.2.ne.symm]⟩,
    by simpa using And.intro h.symm p.2.symm⟩

theorem thirdPart (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (s : Trio G W v A B C) (i : x ∈ A) (j : y ∈ B) (e : G.Adj x y) :
    5 ≤ (nb G C x ∩ nb G C y).card ∧
    ∀ z ∈ B, z ≠ y → ∃ w ∈ nb G C x, ¬ G.Adj z w := by
  have a := onA s i
  have b := onA (spin s) j
  have t := manyCommon r n (insert_subset s.mem (insert_subset (nbIn a)
    (singleton_subset_iff.mpr (nbIn b)))) ((nbMem G).mp a).2 ((nbMem G).mp b).2 e
  have l : common G W {v,x,y} ⊆ nb G C x ∩ nb G C y := by
    intro u m
    obtain ⟨d,k⟩ := (commonMem G).mp m
    have l' : ({v,x} : Finset V) ⊆ {v,x,y} := by simp
    have h : u ∈ common G W {v,x} :=
      (commonMem G).mpr ⟨sdiff_subset_sdiff (Subset.refl W) l' d,fun _ t' => k _ (l' t')⟩
    rw [onLink s i] at h
    have f := k y (by simp)
    have u' := (mem_union.mp h).resolve_left (fun m' => s.sb _ (nbIn m') _ j f)
    exact mem_inter.mpr ⟨u',(nbMem G).mpr ⟨nbIn u',f.symm⟩⟩
  refine ⟨t.1.trans (card_le_card l),?_⟩
  intro z m d
  have z' := onA (spin s) m
  have ne : z ≠ x := fun eq => s.sb z m y j (eq ▸ e)
  obtain ⟨w,h,o⟩ := t.2 z (mem_sdiff.mpr ⟨nbIn z',
    by simp [d,ne,((nbMem G).mp z').2.ne.symm]⟩)
  exact ⟨w,(mem_inter.mp (l h)).1,o⟩

end E628.P89

namespace E628.P89
open Finset Block Matched Partners P83 P84 P85 P86 P87 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}


theorem fiveAcross (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (s : Trio G W v A B C) (i : x ∈ A) : 5 ≤ (nb G C x).card := by
  obtain ⟨y,j,e⟩ := s.ab _ i
  exact (thirdPart r n s i j e).1.trans (card_le_card inter_subset_left)

theorem flipParts (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (s : Trio G W v A B C) : Trio G W v A C B := by
  have h : A ∪ C ∪ B = A ∪ B ∪ C := by ac_rfl
  have q {I J K : Finset V} (g : Trio G W v I J K) (w) (i : w ∈ I) : ∃ y ∈ K, G.Adj w y := by
    obtain ⟨y,m⟩ := card_pos.mp ((by decide : 0 < 5).trans_le (fiveAcross r n g i))
    exact ⟨y,(nbMem G).mp m⟩
  exact ⟨s.mem,h.symm ▸ s.loc,fun _ e _ d a => h.symm ▸ s.all _ e _ d a,s.sa,s.sc,s.sb,
    by rw [union_comm];exact s.dis,s.dis'.symm,q s,q (spin (spin s)),q (spin s)⟩

theorem sixAcross (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (s : Trio G W v A B C) (i : x ∈ A) : 6 ≤ (nb G C x).card := by
  obtain ⟨y,j,e⟩ := s.ab _ i
  have t := fiveAcross r n (flipParts r n s) i
  obtain ⟨z,g,l⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y} : Finset V).card < (nb G B x).card by rw [card_singleton];omega)
  obtain ⟨w,k,b⟩ := (thirdPart r n s i j e).2 z (nbIn g) (by simpa using l)
  have p := (thirdPart r n s i (nbIn g) ((nbMem G).mp g).2).1
  have h := card_le_card (insert_subset k (show nb G C x ∩ nb G C z ⊆ nb G C x
    from inter_subset_left))
  rw [card_insert_of_notMem (fun a => b ((nbMem G).mp (mem_inter.mp a).2).2)] at h
  omega

theorem farRows (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (s : Trio G W v A B C) (i : x ∈ A) (j : y ∈ A) (d : x ≠ y) :
    2 ≤ (nb G C x \ nb G C y).card := by
  have m := onA s i
  have b := onA s j
  have u : y ∉ common G W {v,x} := fun e => s.sa y j x i (((commonMem G).mp e).2 _ (by simp))
  have h := twoOnShore (I := nb G C x) r n s.mem m (nbIn b) ((nbMem G).mp b).2.ne.symm
    d.symm u (by rw [onLink s i]; exact subset_union_right)
    ((by decide : 2 ≤ 5).trans (fiveAcross r n s i)) (fun _ a _ t => s.sc _ (nbIn a) _ (nbIn t))
    (by
      rw [onLink s i]
      have k : (nb G B x ∪ nb G C x) \ nb G C x ⊆ B := by
        intro a t
        obtain ⟨z,w⟩ := mem_sdiff.mp t
        exact nbIn ((mem_union.mp z).resolve_right w)
      exact fun _ a _ t => s.sb _ (k a) _ (k t))
  exact h.trans (card_le_card (by
    intro z e
    obtain ⟨a,t⟩ := mem_sdiff.mp e
    exact mem_sdiff.mpr ⟨a,fun k => t ((nbMem G).mpr ⟨a,((nbMem G).mp k).2⟩)⟩))

theorem twoMiss (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (s : Trio G W v A B C) (i : x ∈ A) : 2 ≤ (C \ nb G C x).card := by
  obtain ⟨y,j,e⟩ := s.ab _ i
  have b := fiveAcross r n (spin s) j
  obtain ⟨z,p,u⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < (nb G A y).card by rw [card_singleton];omega)
  exact (farRows r n s (nbIn p) i (by simpa using u)).trans
    (card_le_card (sdiff_subset_sdiff nbIn (Subset.refl _)))

theorem threeMiss (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (s : Trio G W v A B C) (i : x ∈ A) : 3 ≤ (C \ nb G C x).card := by
  have a := twoMiss r n s i
  obtain ⟨z,p⟩ := card_pos.mp (show 0 < (C \ nb G C x).card by omega)
  have u := twoMiss r n (flipParts r n (spin (spin s))) (mem_sdiff.mp p).1
  obtain ⟨y,j,l⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < (A \ nb G A z).card by rw [card_singleton];omega)
  obtain ⟨d,e⟩ := mem_sdiff.mp j
  have h := farRows r n s d i (by simpa using l)
  have sub := card_le_card (insert_subset p (sdiff_subset_sdiff
    (show nb G C y ⊆ C from nbIn) (Subset.refl (nb G C x))))
  rw [card_insert_of_notMem (fun c => e ((nbMem G).mpr ⟨d,((nbMem G).mp (mem_sdiff.mp c).1).2.symm⟩))] at sub
  omega

end E628.P89

namespace E628.P89
open Finset Block Matched Partners P83 P84 P85 P86 P87 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}


theorem tenColours (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (s : Trio G W v A B C) (m : A.Nonempty) : 10 ≤ C.card := by
  by_contra! bad
  obtain ⟨x,i⟩ := m
  have l := sixAcross r n s i
  have a := threeMiss r n s i
  have d := card_sdiff_of_subset (show nb G C x ⊆ C from nbIn)
  have h := sixAcross r n (flipParts r n s) i
  have k (y) (j : y ∈ nb G B x) : 5 ≤ (nb G C x ∩ nb G C y).card :=
    (thirdPart r n s i (nbIn j) ((nbMem G).mp j).2).1
  have b (y) (j : y ∈ nb G B x) : (nb G C y \ nb G C x).card ≤ 1 := by
    have p := k y j
    have q := threeMiss r n (flipParts r n (spin s)) (nbIn j)
    have t := card_sdiff_of_subset (show nb G C y ⊆ C from nbIn)
    have u := card_sdiff_add_card_inter (nb G C y) (nb G C x)
    rw [inter_comm] at u
    omega
  have diff (y) (j : y ∈ nb G B x) (z) (o : z ∈ nb G B x) (ne : y ≠ z) :
      ∃ w ∈ nb G C y \ nb G C x, w ∉ nb G C z := by
    have p := farRows r n (flipParts r n (spin s)) (nbIn j) (nbIn o) ne
    have c := card_sdiff_add_card_inter (nb G C x) (nb G C z)
    have u := k z o
    obtain ⟨w,ii,no⟩ := exists_mem_notMem_of_card_lt_card
      (show (nb G C x \ nb G C z).card < (nb G C y \ nb G C z).card by omega)
    obtain ⟨l',g⟩ := mem_sdiff.mp ii
    exact ⟨w,mem_sdiff.mpr ⟨l',fun a' => no (mem_sdiff.mpr ⟨a',g⟩)⟩,g⟩
  have pick (y : ↥(nb G B x)) : ∃ w, w ∈ nb G C y.val \ nb G C x := by
    obtain ⟨z,j,o⟩ := exists_mem_notMem_of_card_lt_card
      (show ({y.val} : Finset V).card < (nb G B x).card by rw [card_singleton];omega)
    obtain ⟨w,e,_⟩ := diff _ y.2 _ j (Ne.symm (by simpa using o))
    exact ⟨w,e⟩
  choose f p using pick
  have inj : Function.Injective f := by
    intro y z e
    apply Subtype.ext
    by_contra ne
    obtain ⟨w,i',j'⟩ := diff _ y.2 _ z.2 ne
    have l' := card_le_one.mp (b _ y.2) _ i' _ (p y)
    exact j' (by rw [l',e];exact (mem_sdiff.mp (p z)).1)
  have sub : univ.image f ⊆ C \ nb G C x := by
    intro w e
    obtain ⟨z,_,rfl⟩ := mem_image.mp e
    exact (sdiff_subset_sdiff nbIn (Subset.refl _)) (p z)
  have := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at this
  omega

theorem thirty (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (s : Trio G W v A B C) (m : A.Nonempty) : 30 ≤ (nb G W v).card := by
  have l := tenColours r n s m
  obtain ⟨p,q⟩ := m
  obtain ⟨x,i,_⟩ := s.ab p q
  obtain ⟨y,j,_⟩ := s.bc x i
  have u := tenColours r n (spin s) ⟨x,i⟩
  have b := tenColours r n (spin (spin s)) ⟨y,j⟩
  have d := card_le_card s.loc
  rw [union_assoc,card_union_of_disjoint s.dis,card_union_of_disjoint s.dis'] at d
  omega

end E628.P89

namespace E628.P89
open Finset Block Matched Partners P83 P84 P85 P86 P87 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W H P R Y O K S T U Z D A B X L C I J F : Finset V}
  {x y z v u a b t w : V} {f g : V → ℕ} {M : Finset ℕ} {i : ℕ}


noncomputable def used (G : SimpleGraph V) (L : Finset V) (f : V → ℕ) (i : ℕ) := by
  classical
  exact L.filter fun x => f x = i ∧ ∃ y ∈ L, G.Adj x y

omit [Fintype V] [DecidableEq V] in
theorem usedMem : x ∈ used G L f i ↔ x ∈ L ∧ f x = i ∧ ∃ y ∈ L, G.Adj x y := by
  classical
  exact mem_filter

theorem usedNext (r : rk G W = 8) (n : ¬ Split G W 6 3) (m : v ∈ W)
    (p : Paint G (nb G W v) f (range 3)) (x' : x ∈ nb G W v) (y' : y ∈ nb G W v)
    (e : G.Adj x y) (a : i < 3) (d : f x ≠ i) :
    ∃ z ∈ used G (nb G W v) f i, G.Adj x z := by
  by_cases u : f y = i
  · exact ⟨y,usedMem.mpr ⟨y',u,x,x',e.symm⟩,e⟩
  have h := manyCommon r n (insert_subset m (insert_subset (nbIn x')
    (singleton_subset_iff.mpr (nbIn y')))) ((nbMem G).mp x').2 ((nbMem G).mp y').2 e
  obtain ⟨z,j⟩ := card_pos.mp ((by decide : 0 < 5).trans_le h.1)
  obtain ⟨l,b⟩ := (commonMem G).mp j
  have z' : z ∈ nb G W v := (nbMem G).mpr ⟨(mem_sdiff.mp l).1,(b _ (by simp)).symm⟩
  have xz := b x (by simp)
  have t := p.2 _ z' _ x' xz
  have w := p.2 _ z' _ y' (b _ (by simp))
  have g := p.2 _ x' _ y' e
  have jj := mem_range.mp (p.1 _ z')
  have jx := mem_range.mp (p.1 _ x')
  have jy := mem_range.mp (p.1 _ y')
  exact ⟨z,usedMem.mpr ⟨z',by omega,x,x',xz⟩,xz.symm⟩

theorem trioOfPaint (r : rk G W = 8) (n : ¬ Split G W 6 3) (m : v ∈ W)
    (p : Paint G (nb G W v) f (range 3)) :
    Trio G W v (used G (nb G W v) f 0) (used G (nb G W v) f 1)
      (used G (nb G W v) f 2) := by
  let D := used G (nb G W v) f
  have l (k : ℕ) : D k ⊆ nb G W v := fun _ h => (usedMem.mp h).1
  have s (k : ℕ) : Stable G (D k) := fun _ i _ j e => p.2 _ (l k i) _ (l k j) e
    ((usedMem.mp i).2.1.trans (usedMem.mp j).2.1.symm)
  have t (k j : ℕ) (ne : k ≠ j) : Disjoint (D k) (D j) :=
    Finset.disjoint_left.mpr fun _ i o => ne
      ((usedMem.mp i).2.1.symm.trans (usedMem.mp o).2.1)
  have u (k j : ℕ) (ne : k ≠ j) (a : j < 3) (x) (i : x ∈ D k) : ∃ y ∈ D j, G.Adj x y := by
    obtain ⟨b,c,z,q,e⟩ := usedMem.mp i
    exact usedNext r n m p b q e a (fun h => ne (c.symm.trans h))
  refine ⟨m,union_subset (union_subset (l 0) (l 1)) (l 2),?_,s 0,s 1,s 2,
    Finset.disjoint_union_right.mpr ⟨t 0 1 (by decide),t 0 2 (by decide)⟩,t 1 2 (by decide),
    u 0 1 (by decide) (by decide),u 1 2 (by decide) (by decide),u 2 0 (by decide) (by decide)⟩
  intro x i y j e
  have b := mem_range.mp (p.1 x i)
  have a : x ∈ D (f x) := usedMem.mpr ⟨i,rfl,y,j,e⟩
  rcases (show f x = 0 ∨ f x = 1 ∨ f x = 2 by omega) with g|g|g <;> rw [g] at a
  · exact mem_union_left _ (mem_union_left _ a)
  · exact mem_union_left _ (mem_union_right _ a)
  exact mem_union_right _ a

theorem degreeThirty (r : rk G W = 8) (n : ¬ Split G W 6 3) (m : v ∈ W)
    (x' : x ∈ nb G W v) (y' : y ∈ nb G W v) (e : G.Adj x y)
    (low : rk G (nb G W v) ≤ 3) : 30 ≤ (nb G W v).card := by
  obtain ⟨f,p⟩ := paletteExists (G := G) (X := nb G W v) (P := range 3)
    (by rw [card_range];exact low)
  apply thirty r n (trioOfPaint r n m p)
  by_cases h : f x = 0
  · exact ⟨x,usedMem.mpr ⟨x',h,y,y',e⟩⟩
  obtain ⟨z,i,_⟩ := usedNext r n m p x' y' e (by decide : 0 < 3) h
  exact ⟨z,i⟩

theorem smallSplit (r : rk G W = 8) (m : v ∈ W)
    (x' : x ∈ nb G W v) (y' : y ∈ nb G W v) (e : G.Adj x y)
    (low : rk G (nb G W v) ≤ 3) (small : (nb G W v).card < 30) :
    Split G W 6 3 := by
  by_contra n
  exact small.not_ge (degreeThirty r n m x' y' e low)

end E628.P89

