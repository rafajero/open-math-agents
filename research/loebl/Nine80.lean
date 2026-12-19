import Road80
/- Four simultaneous requests over a five-vertex kernel.
   @rafajero with Codex. The deletion argument builds on work of @PhantasticUniverse.
   This is a partial result. The copy theorems use explicit shape and owner conditions.
   Road80 consolidates local modules through Eight79 and Scale77. This file depends
   on local research sources and is not a standalone official submission. -/
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
namespace LKS.Round80
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B R C Z X : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α] {r : α → Fin n} {D : Finset α}

omit [DecidableRel G.Adj] in
theorem owners80 :
    Pack69 G H B r ↔ ∀ X C Z : Finset (Fin n), C ⊆ Hᶜ → Z ⊆ H →
      (∀ u ∈ X, ∀ j v, Offer57 G H B u j v → j ∈ C ∨ v ∈ Z) →
      (univ.filter fun i => r i ∈ X).card ≤ C.card + Z.card := by
  constructor
  · intro a X C Z _ _ s
    exact (pack69 r).mp a _ C Z (fun i h => s (r i) (mem_filter.mp h).2)
  intro h
  by_contra a
  obtain ⟨D,C,Z,u,v,t,q⟩ := (shortage69 r).mp a
  have b := h (D.image r) C Z u v (by
    rintro _ p
    obtain ⟨i,m,rfl⟩ := mem_image.mp p
    exact q i m)
  exact t.not_ge ((card_le_card (fun i m => mem_filter.mpr
    ⟨mem_univ i,mem_image_of_mem r m⟩ : D ⊆ univ.filter fun i => r i ∈ D.image r)).trans b)

omit [DecidableRel G.Adj] in
omit [Fintype α] in
theorem clean80 (s : Shortage69 G H (Q ∪ B) r D C Z) :
    Shortage69 G H (Q ∪ B) r D (C \ B) (Z \ Q) := by
  refine ⟨sdiff_subset.trans s.1,sdiff_subset.trans s.2.1,lt_of_le_of_lt
    (Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset)) s.2.2.1,?_⟩
  intro i m j v o
  exact (s.2.2.2 i m j v o).imp
    (fun a => mem_sdiff.mpr ⟨a,fun h => o.2.1 (mem_union_right _ h)⟩)
    (fun a => mem_sdiff.mpr ⟨a,fun h => o.2.2.2.1 (mem_union_left _ h)⟩)

omit [DecidableRel G.Adj] in
theorem avoid80 (s : Shortage69 G H B r D C Z)
    (gift : Pack69 G H B (fun _ : α => x)) : D ⊆ univ.filter fun i => r i ≠ x := by
  intro i m
  refine mem_filter.mpr ⟨mem_univ _,fun e => ?_⟩
  apply (shortage69 _).mpr _ gift
  exact ⟨univ,C,Z,s.1,s.2.1,s.2.2.1.trans_le (card_le_univ D |>.trans (by rw [card_univ])),
    fun _ _ => e ▸ s.2.2.2 i m⟩

structure Cage80 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H R B X : Finset (Fin n)) : Prop where
  subHigh : R ⊆ H
  shut : X ⊆ shut70 G H R
  near : ∀ x ∈ X, zone62 G Hᶜ x ⊆ B ∪ trap70 G H R

omit [Fintype α] in
theorem cage80 (qh : Q ⊆ H) (bl : B ⊆ Hᶜ) (qr : ∀ i, r i ∈ Q)
    (s : Shortage69 G H (Q ∪ B) r D C Z) :
    Cage80 G H (Q ∪ Z) (B ∪ C) (D.image r) := by
  have e : (Q ∪ B) ∩ H = Q := by
    ext b
    exact ⟨fun m => (mem_union.mp (mem_inter.mp m).1).resolve_right fun h =>
      mem_compl.mp (bl h) (mem_inter.mp m).2,fun m => mem_inter.mpr ⟨mem_union_left _ m,qh m⟩⟩
  refine ⟨union_subset qh s.2.1,?_,?_⟩
  · intro y p
    obtain ⟨i,m,rfl⟩ := mem_image.mp p
    have u := (shortageRow69 s m).1
    rw [e] at u
    exact mem_filter.mpr ⟨mem_union_left _ (qr i),u⟩
  intro y p j jm
  obtain ⟨i,m,rfl⟩ := mem_image.mp p
  have t := (shortageRow69 s m).2
  rw [e] at t
  have l := (zone69.mp jm).2
  by_cases w : j ∈ B ∪ C
  · exact mem_union_left _ w
  refine mem_union_right _ (mem_filter.mpr ⟨l,t j (mem_sdiff.mpr ⟨jm,?_⟩)⟩)
  rw [union_assoc]
  exact fun h => mem_compl.mp l (qh ((mem_union.mp h).resolve_right w))

theorem Cage80.bound (a : Cage80 G H R B X) (mi : Reduced75 T G) (eq : H=high G k)
    (sm : R.card < H.card) (ne : X.Nonempty) :
    2*H.card-n+X.card+(trap70 G H R).card+1 ≤ 2*R.card :=
  le_trans (by have := card_le_card a.shut; omega) (bound75 mi eq a.subHigh sm (ne.mono a.shut))

theorem Cage80.degree (a : Cage80 G H R B X) (eq : H=high G k) (m : x ∈ X) :
    k+1 ≤ R.card+(zone62 G Hᶜ x).card ∧
    (zone62 G Hᶜ x).card ≤ B.card+(trap70 G H R).card := by
  obtain ⟨u,v⟩ := mem_filter.mp (a.shut m)
  have h := (mem_filter.mp (eq ▸ a.subHigh u : x ∈ high G k)).2
  have := grp69 _ u v
  have d := Nine.splitDegree G H x
  exact ⟨by change _ ≤ _ + degIn G Hᶜ x; omega,(card_le_card (a.near x m)).trans (card_union_le _ _)⟩

theorem Cage80.common (a : Cage80 G H R B X) (eq : H=high G k) (m : x ∈ X) (l : y ∈ X) :
    2*(k+1) ≤ 2*R.card + (zone62 G Hᶜ x ∩ zone62 G Hᶜ y).card + B.card+(trap70 G H R).card := by
  have := card_union_add_card_inter (zone62 G Hᶜ x) (zone62 G Hᶜ y)
  have w := (card_le_card (union_subset (a.near x m) (a.near y l))).trans (card_union_le _ _)
  have d := (a.degree eq m).1
  have e := (a.degree eq l).1
  omega

theorem Cage80.mono (a : Cage80 G H R B X) (s : R ⊆ Q) (h : Q ⊆ H) :
    Cage80 G H Q B X := by
  refine ⟨h,fun i m => ?_,fun i m j p => ?_⟩
  · obtain ⟨u,v⟩ := mem_filter.mp (a.shut m)
    exact mem_filter.mpr ⟨s u,v.trans s⟩
  rcases mem_union.mp (a.near i m p) with b|b
  · exact mem_union_left _ b
  obtain ⟨u,v⟩ := mem_filter.mp b
  exact mem_union_right _ (mem_filter.mpr ⟨u,v.trans s⟩)

theorem Cage80.join {Y : Finset (Fin n)} (a : Cage80 G H R B X) (b : Cage80 G H R B Y) :
    Cage80 G H R B (X ∪ Y) :=
  ⟨a.subHigh,union_subset a.shut b.shut,fun i m => (mem_union.mp m).elim (a.near i) (b.near i)⟩
end LKS.Round80
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
namespace LKS.Round80
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B R C Z X : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {α : Type} {r : α → Fin n} {D : Finset α}

theorem Cage80.cost (a : Cage80 G H R B X) (mi : Reduced75 T G) (eq : H=high G k)
    (sm : R.card < H.card) (ne : X.Nonempty) :
    k+2+(2*H.card-n)+X.card ≤ 3*R.card+B.card := by
  obtain ⟨x,m⟩ := ne
  obtain ⟨h,j⟩ := a.degree eq m
  have := a.bound mi eq sm ⟨x,m⟩
  omega

theorem cut80 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ) (qr : ∀ i, r i ∈ Q)
    (s : Shortage69 G H (Q ∪ B) r D C Z) (dm : D.card ≤ 4) :
    k+(D.image r).card+(2*H.card-n) ≤ 13+B.card+C.card+3*Z.card ∧
    (∀ x ∈ D.image r, ∀ y ∈ D.image r,
       2*k+(D.image r).card+(2*H.card-n) ≤
        17+B.card+C.card+4*Z.card+(zone62 G Hᶜ x ∩ zone62 G Hᶜ y).card) := by
  have a := cage80 qh bl qr s
  have l := s.2.2.1
  have u := card_union_le Q Z
  have v := card_union_le B C
  have hh := minHigh75 mi eq
  have sm : (Q ∪ Z).card < H.card := by omega
  have ne : (D.image r).Nonempty := (card_pos.mp (show 0 < D.card by omega)).image r
  have t := a.bound mi eq sm ne
  refine ⟨by have := a.cost mi eq sm ne; omega,?_⟩
  intro x xm y ym
  have := a.common eq xm ym
  omega

theorem table80 {d c z b h δ : ℕ} (cut : 5+h+δ ≤ b+c+3*z)
    (bad : c+z < d) (live : 1 ≤ h) (bc : b ≤ 4) :
    2 ≤ d ∧ (d=2 → c=0 ∧ z=1 ∧ 2+h+δ ≤ b) ∧
    (d=2 → h=2 → b=4 ∧ δ=0) ∧
    (d=3 → h=3 → (z=2 ∧ c=0 ∧ 2+δ ≤ b) ∨ (z=1 ∧ c=1 ∧ b=4 ∧ δ=0)) := by omega

theorem survive80 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ) (bc : B.card ≤ 4)
    (qr : ∀ i, r i ∈ Q) (s : Shortage69 G H (Q ∪ B) r D C Z) (dm : D.card ≤ 4) :
    2 ≤ D.card ∧
    (D.card=2 → C=∅ ∧ Z.card=1 ∧ 2+(D.image r).card+(2*H.card-n) ≤ B.card) ∧
    (D.card=2 → (D.image r).card=2 → ∀ x ∈ D.image r, ∀ y ∈ D.image r,
      13 ≤ (zone62 G Hᶜ x ∩ zone62 G Hᶜ y).card) ∧
    (D.card=3 → (D.image r).card=3 → ∀ x ∈ D.image r, ∀ y ∈ D.image r,
      10 ≤ (zone62 G Hᶜ x ∩ zone62 G Hᶜ y).card) := by
  obtain ⟨u,v⟩ := cut80 mi eq hk qh qc bl qr s dm
  have h := s.2.2.1
  have ne := card_pos.mpr ((card_pos.mp (show 0 < D.card by omega)).image r)
  obtain ⟨a,p,_,t⟩ := table80 (δ:=2*H.card-n) (by omega : 5+(D.image r).card+(2*H.card-n) ≤
    B.card+C.card+3*Z.card) h ne bc
  refine ⟨a,fun e => ⟨card_eq_zero.mp (p e).1,(p e).2⟩,?_,?_⟩
  · intro d hi x xm y ym
    have := v x xm y ym
    omega
  intro d f x xm y ym
  have := v x xm y ym
  omega

theorem merge80 {U V : Finset (Fin n)} (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qc : Q.card=5) (bc : B.card ≤ 4) (uc : U.card ≤ 1) (vc : V.card ≤ 1)
    (a : Cage80 G H (Q ∪ U) B {x}) (b : Cage80 G H (Q ∪ V) B {y}) (xy : x ≠ y) :
    11 ≤ (zone62 G Hᶜ x ∩ zone62 G Hᶜ y).card := by
  let S := Q ∪ (U ∪ V)
  have sh : S ⊆ H := union_subset (subset_union_left.trans a.subHigh)
    (union_subset (subset_union_right.trans a.subHigh) (subset_union_right.trans b.subHigh))
  have sz : S.card ≤ 7 := by
    unfold S
    have := card_union_le U V
    have := card_union_le Q (U ∪ V)
    omega
  have e := (a.mono (union_subset_union (Subset.refl Q) (show U ⊆ U ∪ V from subset_union_left)) sh).join
    (b.mono (union_subset_union (Subset.refl Q) subset_union_right) sh)
  have u := (a.degree eq (mem_singleton_self _)).1
  have v := (b.degree eq (mem_singleton_self _)).1
  have i := card_union_le Q U
  have j := card_union_le Q V
  have mx : x ∈ ({x} ∪ {y} : Finset _) := by simp
  have my : y ∈ ({x} ∪ {y} : Finset _) := by simp
  have m := minHigh75 mi eq
  have c := e.bound mi eq (by change S.card < _; omega) ⟨x,mx⟩
  have r : ({x} ∪ {y} : Finset _).card=2 := by simp [xy]
  have w := (card_le_card (union_subset (e.near x mx) (e.near y my))).trans (card_union_le _ _)
  have l := card_union_add_card_inter (zone62 G Hᶜ x) (zone62 G Hᶜ y)
  unfold S at *
  omega
end LKS.Round80
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
namespace LKS.Round80
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B R C Z X : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {r : Fin 4 → Fin n} {V : Finset (Fin n)}
structure Duo80 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Q B V : Finset (Fin n)) : Prop where
  size : V.card=2
  box : ∃ R : Finset (Fin n), Q ⊆ R ∧ R.card=6 ∧ R ⊆ H ∧
    (shut70 G H R)=V ∧ (trap70 G H R).card=9 ∧ Disjoint B (trap70 G H R) ∧
    ∀ u ∈ V, insert u (zone62 G H u)=R ∧ zone62 G Hᶜ u = B ∪ trap70 G H R

set_option maxHeartbeats 4000000 in
theorem duo80 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ) (bc : B.card ≤ 4)
    (qr : ∀ i, r i ∈ Q) (gift : Pack69 G H (Q ∪ B) (fun _ : Fin 4 => x))
    (dm : (univ.filter fun i => r i ≠ x).card ≤ 2)
    (v : (univ.filter fun i => r i ≠ x).image r = V) (sz : V.card=2)
    (bad : ¬Pack69 G H (Q ∪ B) r) : Duo80 G H Q B V := by
  obtain ⟨D,C,Z,s⟩ := (shortage69 _).mp bad
  have sub := avoid80 s gift
  have dc := (card_le_card sub).trans dm
  obtain ⟨lo,u,_⟩ := survive80 mi eq hk qh qc bl bc qr s (by omega)
  have de := eq_of_subset_of_card_le sub (dm.trans lo)
  have im : D.image r=V := de.symm ▸ v
  obtain ⟨rfl,zc,l⟩ := u (by omega)
  rw [im] at l
  have a := cage80 qh bl qr s
  rw [im,union_empty] at a
  let R := Q ∪ Z
  have rs : R.card ≤ 6 := by unfold R; have := card_union_le Q Z; omega
  have hh := minHigh75 mi eq
  have vs := a.shut
  have ss := card_le_card vs
  obtain ⟨w,m⟩ := card_pos.mp (by omega : 0 < V.card)
  have ht := bound75 mi eq a.subHigh (by change R.card < _; omega) ⟨_,vs m⟩
  have cc := card_union_add_card_inter B (trap70 G H R)
  have dd := card_le_card (a.near w m)
  have e := (a.degree eq m).1
  change 2*H.card-n+(shut70 G H R).card+(trap70 G H R).card+1 ≤ 2*R.card at ht
  change _ ≤ (shut70 G H R).card at ss
  change _ ≤ (B ∪ trap70 G H R).card at dd
  change _ ≤ R.card + _ at e
  refine ⟨sz,R,subset_union_left,by omega,a.subHigh,
    (eq_of_subset_of_card_le vs (by change (shut70 G H R).card ≤ _; omega)).symm,by omega,
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)),?_⟩
  intro i h
  obtain ⟨j,p⟩ := mem_filter.mp (vs h)
  have hi := (mem_filter.mp (eq ▸ a.subHigh j : i ∈ high G k)).2
  have dn := Nine.splitDegree G H i
  have t : i ∉ zone62 G H i := fun h => (zone69.mp h).1.ne rfl
  have z := card_le_card (a.near i h)
  change degIn G Hᶜ i ≤ (B ∪ trap70 G H R).card at z
  have b := grp69 _ j p
  change _ ≤ R.card at b
  constructor
  · apply eq_of_subset_of_card_le (insert_subset j p)
    rw [card_insert_of_notMem t]
    change R.card ≤ degIn G H i+1
    omega
  exact eq_of_subset_of_card_le (a.near i h) (by change (B ∪ trap70 G H R).card ≤ degIn G Hᶜ i; omega)

theorem Duo80.unique {U A : Finset (Fin n)}
    (a : Duo80 G H Q B V) (b : Duo80 G H Q A U) (m : x ∈ V) (l : x ∈ U) :
    V=U ∧ B=A := by
  obtain ⟨R,_,_,_,s,_,d,h⟩ := a.box
  obtain ⟨S,_,_,_,s',_,d',h'⟩ := b.box
  have rs := (h _ m).1.symm.trans (h' _ l).1
  subst S
  have e := (h _ m).2.symm.trans (h' _ l).2
  refine ⟨s.symm.trans s',?_⟩
  ext u
  constructor
  · intro p
    exact (mem_union.mp (e ▸ mem_union_left (trap70 G H R) p : u ∈ A ∪ trap70 G H R)).resolve_right
      (disjoint_left.mp d p)
  intro p
  exact (mem_union.mp (e.symm ▸ mem_union_left (trap70 G H R) p : u ∈ B ∪ trap70 G H R)).resolve_right
    (disjoint_left.mp d' p)
end LKS.Round80
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
namespace LKS.Round80
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B R C Z X : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {r : Fin 4 → Fin n} {V : Finset (Fin n)}

theorem contacts80 (mi : Reduced75 T G) (eq : H=high G k)
    (sq : Q ⊆ R) (qc : Q.card=5) (rc : R.card=6)
    (tc : (trap70 G H R).card=9)
    (gift : Pack69 G H (Q ∪ B) (fun _ : Fin 4 => x))
    (s : X ⊆ Q) (xc : 2 ≤ X.card) :
    ∃ w ∈ trap70 G H R, (∃ u ∈ X, G.Adj w u) ∧
      Pack69 G H (Q ∪ insert w B) (fun _ : Fin 4 => x) := by
  obtain ⟨f,g,fi,gi,o⟩ := gift
  let F := trap70 G H R
  let I := univ.filter fun i => f i ∈ F
  have isub : I.image g ⊆ R \ Q := by
    intro u h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    obtain ⟨l,t⟩ := mem_filter.mp (mem_filter.mp m).2
    obtain ⟨_,_,h,d,a⟩ := o i
    have b := a.resolve_left (fun e => mem_compl.mp l (e.symm ▸ h))
    exact mem_sdiff.mpr ⟨t (zone69.mpr ⟨b.2,h⟩),fun z => d (mem_union_left _ z)⟩
  have b := card_le_card isub
  rw [card_image_of_injective _ gi,card_sdiff_of_subset sq] at b
  let A := F \ I.image f
  have sz : 8 ≤ A.card := by
    have h : F.card ≤ A.card+(I.image f).card := by
      unfold A
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    rw [card_image_of_injective _ fi] at h
    change F.card=9 at tc
    omega
  have low : A ⊆ (high G k)ᶜ := by rw [← eq];exact sdiff_subset.trans (filter_subset _ _)
  have expand := expand75 mi A (card_pos.mp (by omega)) low
  have ex : ∃ w ∈ A, ∃ u ∈ X, G.Adj w u := by
    by_contra! no
    have le : highNeighbors G k A ⊆ R \ X := by
      intro u m
      obtain ⟨h,w,l,p⟩ := mem_filter.mp m
      rw [←eq] at h
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp l).1).2 (zone69.mpr ⟨p,h⟩),fun e => no w l u e p⟩
    have c := card_le_card le
    rw [card_sdiff_of_subset (s.trans sq)] at c
    omega
  obtain ⟨w,m,t⟩ := ex
  have wm := (mem_sdiff.mp m).1
  refine ⟨w,wm,t,f,g,fi,gi,?_⟩
  intro i
  have fw : f i ≠ w := by
    intro e
    exact (mem_sdiff.mp m).2 (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e.symm ▸ wm⟩,e⟩)
  obtain ⟨a,b,h,d,v⟩ := o i
  have gw : g i ≠ w := fun e => mem_compl.mp (mem_filter.mp wm).1 (e ▸ h)
  exact ⟨a,by simp at b ⊢;tauto,h,by simp at d ⊢;tauto,v⟩

theorem switch80 {M : Fin 4 → Finset (Fin n)} {b : Fin 4 → Fin n}
    (bi : Injective b) (bm : ∀ i, b i ∈ M i) (ml : ∀ i, M i ⊆ Hᶜ)
    (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (qr : ∀ i, r i ∈ Q)
    (gift : Pack69 G H (Q ∪ univ.image b) (fun _ : Fin 4 => x))
    (dm : (univ.filter fun i => r i ≠ x).card ≤ 2)
    (v : (univ.filter fun i => r i ≠ x).image r = V) (sz : V.card=2)
    (s : X ⊆ Q) (xc : 2 ≤ X.card)
    (move : ∀ w ∈ Hᶜ, (∀ u ∈ V, G.Adj w u) → (∃ u ∈ X, G.Adj w u) → ∃ i, w ∈ M i) :
    ∃ c, Injective c ∧ (∀ i, c i ∈ M i) ∧ Pack69 G H (Q ∪ univ.image c) r := by
  by_contra! bad
  have force (c : Fin 4 → Fin n) (ci : Injective c) (cm : ∀ i, c i ∈ M i)
      (p : Pack69 G H (Q ∪ univ.image c) (fun _ : Fin 4 => x)) :
      Duo80 G H Q (univ.image c) V :=
    duo80 mi eq hk qh qc (image_subset_iff.mpr fun i _ => ml _ (cm i))
      (card_image_le.trans (by simp)) qr p dm v sz (bad c ci cm)
  have a := force b bi bm gift
  obtain ⟨R,sq,rc,_,_,tc,dis,each⟩ := a.box
  obtain ⟨w,t,l,p⟩ := contacts80 mi eq sq qc rc tc gift s xc
  have out := disjoint_right.mp dis t
  obtain ⟨i,m⟩ := move w (mem_filter.mp t).1 (fun u um => (zone69.mp
    (show w ∈ zone62 G Hᶜ u by rw [(each u um).2];exact mem_union_right _ t)).1.symm) l
  let c := fun j => if j=i then w else b j
  have fresh (j) : w ≠ b j := fun e => out (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
  have ci : Injective c := by
    intro j k h
    unfold c at h
    split at h <;> split at h
    · exact ‹j=i›.trans ‹k=i›.symm
    · exact (fresh _ h).elim
    · exact (fresh _ h.symm).elim
    exact bi h
  have cm : ∀ j, c j ∈ M j := by
    intro j
    unfold c
    split
    · subst j;exact m
    exact bm j
  have ss : Q ∪ univ.image c ⊆ Q ∪ insert w (univ.image b) := by
    apply union_subset_union (Subset.refl _)
    apply image_subset_iff.mpr
    intro j _
    unfold c
    split
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image_of_mem b (mem_univ j))
  have p' : Pack69 G H (Q ∪ univ.image c) (fun _ : Fin 4 => x) := by
    obtain ⟨f,g,fi,gi,o⟩ := p
    exact ⟨f,g,fi,gi,fun j => ⟨(o j).1,fun e => (o j).2.1 (ss e),(o j).2.2.1,
      fun e => (o j).2.2.2.1 (ss e),(o j).2.2.2.2⟩⟩
  obtain ⟨u,um⟩ := card_pos.mp (by omega : 0 < V.card)
  rw [(a.unique (force c ci cm p') um um).2] at out
  exact out (mem_image.mpr ⟨i,mem_univ _,by simp [c]⟩)
end LKS.Round80

end
section
open SimpleGraph Finset LKS_H2
open LKS.Spider LKS.Minimal LKS.Round77 LKS.Round78 Function
namespace LKS.Round80
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W X F : Finset (Fin n)} {x : Fin n}
set_option maxHeartbeats 4000000 in
theorem priceTable80 (a r c : ℕ) (a8 : 9 ≤ a) (a11 : a ≤ 9) (hr : r ≤ 4) (hc : c ≤ a-6) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 105 ∧ (a-1-c-(if r=4 then 2 else if r=0 then 0 else 1))*p ≤ 420 ∧
    105*(4+c) ≤ (a+2-r)*p ∧ (105*(4+c) < (a+2-r)*p ∨ r=4) := by
  have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  have h : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
  have t : a=9 := by omega
  rcases t with rfl; rcases e with rfl|rfl|rfl|rfl|rfl <;>
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact ⟨105,by decide⟩ | omega |
      exact ⟨84,by decide⟩ | exact ⟨70,by decide⟩ | exact ⟨60,by decide⟩ |
      exact ⟨52,by decide⟩

theorem later80 (a r c : ℕ) (a8 : 9 ≤ a) (a11 : a ≤ 9) (hr : r ≤ 4) (hc : c ≤ a-6)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+c))
    (sub : F ⊆ G.neighborFinset x ∩ Hᶜ) (large : a+2 ≤ F.card+r)
    (pos : ∀ y ∈ F, 1 ≤ degIn G W y)
    (cap : ∀ y ∈ F, degIn G W y+c+(if r=4 then 2 else if r=0 then 0 else 1) ≤ a-1)
    (xc : x ∈ W) (miss : r=4 → ∃ y ∈ G.neighborFinset x ∩ Hᶜ, y ∉ F) : False := by
  obtain ⟨p,_,p1,p2,p4,p3⟩ := priceTable80 a r c a8 a11 hr hc
  let val := fun y => min (420*(n+1)/degIn G W y) (105*(n+1))
  have b : F.card*(p*(n+1)) ≤ ∑ y ∈ F, val y := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y hy
    refine le_min ((Nat.le_div_iff_mul_le (pos y hy)).mpr ?_) (Nat.mul_le_mul_right _ p1)
    have h := cap y hy
    rw [mul_comm,← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right p
      (show degIn G W y ≤ a-1-c-(if r=4 then 2 else if r=0 then 0 else 1) by omega)).trans p2)
  have base := p4.trans (Nat.mul_le_mul_right p (show a+2-r ≤ F.card by omega))
  have lo : 105*(n+1)*(4+c) ≤ ∑ y ∈ F, val y := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right (n+1) base).trans (by rw [mul_assoc]; exact b)
  have inc : (∑ y ∈ F, val y) ≤ price G Hᶜ W x := sum_le_sum_of_subset sub
  rcases p3 with k|rr
  · have g := Nat.mul_le_mul_right p (show a+2-r ≤ F.card by omega)
    have z := Nat.mul_lt_mul_of_pos_right (k.trans_le g) (show 0 < n+1 by omega)
    rw [mul_assoc F.card] at z
    rw [mul_right_comm 105] at cheap
    exact z.not_ge (b.trans (inc.trans cheap))
  obtain ⟨y,ym,no⟩ := miss rr
  have s : insert y F ⊆ G.neighborFinset x ∩ Hᶜ := insert_subset ym sub
  have h : ∑ i ∈ insert y F, val i ≤ price G Hᶜ W x := sum_le_sum_of_subset s
  rw [sum_insert no] at h
  have u : degIn G W y ≤ n := by
    simpa [degIn] using card_le_univ (G.neighborFinset y ∩ W)
  have present : 0 < degIn G W y := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1).symm,xc⟩⟩
  have p0 : 1 ≤ val y := le_min ((Nat.le_div_iff_mul_le (by omega : 0 < degIn G W y)).mpr
    (by omega)) (by omega)
  omega
set_option maxHeartbeats 1600000 in
theorem forkDonor80 {a : ℕ} (a8 : 9 ≤ a) (a11 : a ≤ 9) {α : Type} [Fintype α] (sz : Fintype.card α+5 ≤ a)
    (P : Fork78 G H W) (ws : W ⊆ H) (mx : x ∈ P.q) (hi : 2*a ≤ G.degree x)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
     :
    Joint70 G H P.q (fun _ : α => x) (links78 G H P.a) := by
  let M := links78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun _ _ a => linkLow78 a
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',link78 P i⟩)
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H P.q x v)
  by_contra! bad
  change Z.card+B.card < J.card+Fintype.card α at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+(a-6) := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ a-6 := by omega
  have out (u v : Fin n) (t : Offer57 G H P.q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ P.q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ P.q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [P.sz.1] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (P.sub l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : a+2 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have xc : x ∈ W := P.sub mx
  have miss (r : J.card=4) : ∃ y ∈ G.neighborFinset x ∩ Hᶜ, y ∉ F := by
    have full : J=univ := eq_univ_of_card J (by rw [r,Fintype.card_fin])
    obtain ⟨t,_,e⟩ := mem_image.mp mx
    obtain ⟨l,lt⟩ := (by unfold near78 left78;decide : ∀ v : Fin 5, ∃ i : Fin 4, near78 i v) t
    have ad : G.Adj x (P.c l) := e ▸ (P.ed l t lt).symm
    refine ⟨P.c l,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ad,mem_compl.mpr (P.cl _)⟩,?_⟩
    intro bad
    exact (mem_sdiff.mp bad).2 (mem_inter.mpr ⟨mem_union_left _ (mem_biUnion.mpr
      ⟨l,full.symm ▸ mem_univ _,link78 P l⟩),mem_compl.mpr (P.cl _)⟩)
  refine later80 (G := G) (H := H) (W := W) (x := x) a J.card A.card a8 a11
    (by simpa using card_le_univ J) (by omega) cheap fsub fc ?_ ?_ xc miss
  · intro u hu
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp (fsub hu)).1).symm,xc⟩⟩
  intro u hu
  obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
  have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
  have o := omit78 P J m (fun t => ub (mem_union_left _ t))
  have inc : G.neighborFinset u ∩ W ⊆ (G.neighborFinset u ∩ P.q) ∪ (E ∩ W) := by
    intro v h
    obtain ⟨vu,vw⟩ := mem_inter.mp h
    by_cases vq : v ∈ P.q
    · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
    refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
    by_contra vz
    exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
      fun z => mem_compl.mp m (ws (P.sub z)),ws vw,vq,.inr
      ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
  have a : degIn G W u ≤ degIn G P.q u+(E ∩ W).card :=
    (card_le_card inc).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter E W
  have := card_le_card ax
  omega
end LKS.Round80
open SimpleGraph Finset LKS_H2 LKS.Minimal LKS.Spider
open LKS.Round77 LKS.Round78
namespace LKS.Round80
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H X : Finset (Fin n)} {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {U : Finset (Fin (k+1))} {p : Fin 9 → Fin (k+1)} {α : Type} [Fintype α]
open scoped Classical

variable {a : ℕ}
set_option maxHeartbeats 3000000 in
theorem choose80 (a8 : 8 ≤ a) (a11 : a ≤ 11) (ka : k=2*a) (au : U.card=a)
    (mi : IsCounterexample T G) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (many : U.card-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    ∃ W ⊆ H, tight G Hᶜ W ∧ ∃ x ∈ W, price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x) := by
  obtain ⟨hn,med,fail⟩ := mi
  rw [← eq] at med
  have e := card_add_card_compl U
  rw [Fintype.card_fin] at e
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have hi : ∀ i ∈ H, 2*a ≤ G.degree i := by
    intro i h
    have := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
    omega
  have cap (X : Finset (Fin n)) (s : X ⊆ H) :
      6*X.card ≤ (∑ y ∈ Hᶜ, min 7 (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x := by
    apply trim77 a8
    apply clipAll77 a8 hi _ s
    intro Y ys
    have z := rectangle69 hn ht eq med part (by omega) (by omega) many fail s ys
    rwa [au,show Uᶜ.card=a+1 by omega] at z
  have c := cap H Subset.rfl
  simp [degIn] at c
  have base : 2*H.card ≤ bill G Hᶜ H ∅ := by
    have e' : (∑ y ∈ Hᶜ, min 7 (degIn G H y)) ≤ bill G Hᶜ H ∅ + 4*Hᶜ.card := by
      unfold bill
      rw [show 4*Hᶜ.card = ∑ _ ∈ Hᶜ,4 by simp [mul_comm],← sum_add_distrib]
      apply sum_le_sum
      intro y _
      unfold fee
      omega
    unfold degIn at e'
    omega
  obtain ⟨X,xs,pay,f,g⟩ := shave77 (card_pos.mp (by omega)) base
  have ok : tight G Hᶜ (H \ X) := ⟨f,g⟩
  obtain ⟨x,h,good⟩ := paid77 xs (by omega) pay (cap X xs.1)

  refine ⟨_,sdiff_subset,ok,x,h,?_⟩
  rwa [show H \ (H \ X)=X by exact Finset.sdiff_sdiff_eq_self xs.1]
end LKS.Round80

end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77 LKS.Round78
namespace LKS.Round80
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B W : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {L : Fin 4 → Fin 5} {j : Fin 4 → Fin 5}

noncomputable def lists80 (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (a : Fin 5 → Fin n) (L : Fin 4 → Fin 5) (i : Fin 4) :=
  Hᶜ.filter fun w => ∀ l, l=L i ∨ l=i.succ → G.Adj w (a l)

omit [DecidableRel G.Adj] in
theorem list80 {a : Fin 5 → Fin n} {i : Fin 4} :
    x ∈ lists80 G H a L i ↔ x ∈ Hᶜ ∧ ∀ l, l=L i ∨ l=i.succ → G.Adj x (a l) := by
  simp only [lists80,mem_filter]

omit [DecidableRel G.Adj] in
theorem leq80 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (a : Fin 5 → Fin n) :
    lists80 G H a prev79 = links71 G H a ∧ lists80 G H a left78 = links78 G H a := by
  constructor <;> funext i <;> ext w <;> simp [lists80,links71,links78,near67,near78,prev79]

def Reach80 (L : Fin 4 → Fin 5) (J : Finset (Fin 5)) (l : Fin 5) :=
  ∃ i, (L i ∈ J ∧ l=i.succ) ∨ (i.succ ∈ J ∧ l=L i)

def Ready80 (L : Fin 4 → Fin 5) (j : Fin 4 → Fin 5) (o : Fin 5) :=
  let D := univ.filter fun i => j i ≠ o
  D.card ≤ 1 ∨ (D.card ≤ 2 ∧ (D.image j).card=2 ∧
    ∃ l m, l ≠ m ∧ Reach80 L (D.image j) l ∧ Reach80 L (D.image j) m)

theorem move80 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (a : Fin 5 → Fin n) (ai : Injective a) (ah : ∀ i, a i ∈ H)
    (o : Fin 5) (ok : Ready80 L j o)
    (gift : Joint70 G H (univ.image a) (fun _ : Fin 4 => a o) (lists80 G H a L)) :
    Joint70 G H (univ.image a) (a ∘ j) (lists80 G H a L) := by
  let D := univ.filter fun i => j i ≠ o
  have e : (univ.filter fun i => (a ∘ j) i ≠ a o)=D := by ext; simp [D,ai.eq_iff]
  have qh : univ.image a ⊆ H := image_subset_iff.mpr (fun i (_ : i ∈ univ) => ah i)
  have qc : (univ.image a).card=5 := by rw [card_image_of_injective _ ai];simp
  have qr (i) : (a ∘ j) i ∈ univ.image a := mem_image_of_mem _ (mem_univ _)
  obtain ⟨b,bi,bm,g⟩ := gift
  rcases ok with d|⟨d,sz,l,m,ne,u,v⟩
  · refine ⟨b,bi,bm,?_⟩
    by_contra bad
    obtain ⟨A,C,Z,s⟩ := (shortage69 _).mp bad
    have sub := avoid80 s g
    rw [e] at sub
    have ac := (card_le_card sub).trans d
    have := (survive80 mi eq hk qh qc
      (image_subset_iff.mpr fun i _ => (list80.mp (bm i)).1)
      (card_image_le.trans (by simp)) qr s (by omega)).1
    omega
  let V := (D.image j).image a
  have h (i) (p : i ∈ D.image j) : a i ∈ V := mem_image_of_mem a p
  refine switch80 bi bm (fun _ _ f => (list80.mp f).1) mi eq hk qh qc qr g
    (by rw [e];exact d) (V:=V) (by rw [e];exact (image_image ..).symm)
    (by unfold V;rw [card_image_of_injective _ ai];exact sz)
    (X:={a l,a m}) (insert_subset (mem_image_of_mem _ (mem_univ _)) (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ _))))
    (by simp [ai.ne ne]) ?_
  intro w wl adj touch
  have t (i) (r : Reach80 L (D.image j) i) (wi : G.Adj w (a i)) :
      ∃ z, w ∈ lists80 G H a L z := by
    obtain ⟨z,u⟩ := r
    refine ⟨z,list80.mpr ⟨wl,?_⟩⟩
    rcases u with ⟨p,rfl⟩|⟨p,rfl⟩
    · rintro _ (rfl|rfl)
      · exact adj _ (h _ p)
      exact wi
    rintro _ (rfl|rfl)
    · exact wi
    exact adj _ (h _ p)
  obtain ⟨q,hq,wq⟩ := touch
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl
  · exact t l u wq
  exact t m v wq

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
theorem real80 (mi : Reduced75 T G) (eq : H=high G k) (ka : k=18) (ac : A.card=9)
    (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card)
    (shape : L=prev79 ∨ L=left78) (o : Fin 5) :
    ∃ a : Fin 5 → Fin n, Injective a ∧ (∀ i, a i ∈ H) ∧
    Joint70 G H (univ.image a) (fun _ : Fin 4 => a o) (lists80 G H a L) := by
  obtain ⟨W,ws,ok,x,mx,cheap⟩ := choose80 (by decide : 8 ≤ 9) (by decide) ka ac mi.1 ht eq part many
  have hi : 18 ≤ G.degree x := ka ▸ (mem_filter.mp (eq ▸ ws mx : x ∈ high G k)).2
  rcases shape with rfl|rfl
  · obtain ⟨P,po⟩ := all77 ok mx o
    refine ⟨P.a,P.ai,fun i => ws (P.ah i),?_⟩
    rw [po,(leq80 ..).1]
    exact donorMany77 (α:=Fin 4) (by decide : 8 ≤ 9) (by decide) (by simp) P ws (po ▸ P.mem o) hi cheap
  obtain ⟨P,po⟩ := place78 ok mx o
  refine ⟨P.a,P.ai,fun i => ws (P.ah i),?_⟩
  rw [po,(leq80 ..).2]
  exact forkDonor80 (α:=Fin 4) (by decide : 9 ≤ 9) (by decide) (by simp) P ws (po ▸ P.mem o) hi cheap

theorem copy80 (hn : 0 < n) (med : n ≤ 2*(high G k).card) (ka : k=18)
    (ac : A.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card)
    {p D} (shape : L=prev79 ∨ L=left78) (h : DataParam79 9 T L p j D)
    (o : Fin 5) (ok : Ready80 L j o) : Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨a,ai,ah,gift⟩ := real80 mi rfl ka ac ht part many shape o
  obtain ⟨b,bi,bm,g⟩ := move80 mi rfl (by omega) a ai ah o ok gift
  have sh : shape79 L := shape.imp_right Or.inl
  exact mi.1.2.2 (graftParam79 ht rfl L (fun i => Nat.le_of_lt_succ (depth79 sh i))
    p h.pi h.edges j D h.arms h.apart h.sep h.cover a b ai bi ah
    (fun i => mem_compl.mp (list80.mp (bm i)).1)
    (fun i => (list80.mp (bm i)).2) g)
end LKS.Round80

end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77 LKS.Round78
namespace LKS.Round80
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B W : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {L : Fin 4 → Fin 5} {j : Fin 4 → Fin 5}
def Twist80 (L : Fin 4 → Fin 5) (j : Fin 4 → Fin 5) (o : Fin 5) :=
  let D := univ.filter fun i => j i ≠ o
  let J := D.image j
  D.card ≤ 2 ∧ J.card=2 ∧ ∃ (σ : Equiv.Perm (Fin 5)) (π : Equiv.Perm (Fin 4)),
    σ o=o ∧ J.image σ ≠ J ∧ (∃ l ∈ J, l ∈ J.image σ) ∧
    ∀ i l, l=L i ∨ l=i.succ → σ l ∈ J ∨ σ l=L (π i) ∨ σ l=(π i).succ

theorem sisters80 {o : Fin 5}
    (d : (univ.filter fun i => j i ≠ o).card ≤ 2)
    (h : (univ.filter fun i => j i ≠ o).image j = {2,3})
    (a : o ≠ 2) : Twist80 left78 j o := by
  unfold Twist80
  dsimp only
  rw [h]
  refine ⟨d,by decide,?_⟩
  by_cases e : o=1
  · subst o
    exact ⟨Equiv.swap 0 2,Equiv.refl _,by unfold left78;decide⟩
  refine ⟨Equiv.swap 1 2,Equiv.swap 0 1,Equiv.swap_apply_of_ne_of_ne e a,?_⟩
  unfold left78
  decide

theorem twist80 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (a : Fin 5 → Fin n) (ai : Injective a) (ah : ∀ i, a i ∈ H)
    (o : Fin 5) (ok : Twist80 L j o)
    (gift : Joint70 G H (univ.image a) (fun _ : Fin 4 => a o) (lists80 G H a L)) :
    ∃ a : Fin 5 → Fin n, Injective a ∧ (∀ i, a i ∈ H) ∧
      Joint70 G H (univ.image a) (a ∘ j) (lists80 G H a L) := by
  by_contra fail
  let D := univ.filter fun i => j i ≠ o
  let J := D.image j
  obtain ⟨d,sz,σ,π,fix,ne,⟨l,m,s⟩,ed⟩ := ok
  obtain ⟨b,bi,bm,g⟩ := gift
  have get (f : Fin 5 → Fin n) (fi : Injective f) (fh : ∀ i, f i ∈ H)
      (c : Fin 4 → Fin n) (ci : Injective c) (cm : ∀ i, c i ∈ lists80 G H f L i)
      (t : Pack69 G H (univ.image f ∪ univ.image c) (fun _ : Fin 4 => f o)) :
      Duo80 G H (univ.image f) (univ.image c) (J.image f) := by
    have e : (univ.filter fun i => (f ∘ j) i ≠ f o)=D := by ext; simp [D,fi.eq_iff]
    apply duo80 (r:=f ∘ j) mi eq hk (image_subset_iff.mpr fun i _ => fh i)
      (by rw [card_image_of_injective _ fi];simp)
      (image_subset_iff.mpr fun i _ => (list80.mp (cm i)).1)
      (card_image_le.trans (by simp)) (fun i => mem_image_of_mem f (mem_univ (j i))) t
      (by rw [e];exact d) (by rw [e];exact (image_image ..).symm)
      (by rw [card_image_of_injective _ fi];exact sz)
    exact fun p => fail ⟨f,fi,fh,c,ci,cm,p⟩
  have one := get a ai ah b bi bm g
  obtain ⟨R,_,_,_,_,_,_,all⟩ := one.box
  have cm (i) : (b ∘ π) i ∈ lists80 G H (a ∘ σ) L i := by
    obtain ⟨lo,inc⟩ := list80.mp (bm (π i))
    apply list80.mpr
    refine ⟨lo,fun v hv => ?_⟩
    rcases ed i v hv with u|u
    · have w := (all _ (mem_image_of_mem a u)).2
      exact (zone69.mp (show b (π i) ∈ zone62 G Hᶜ (a (σ v)) by
        rw [w]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ _)))).1.symm
    exact inc _ u
  have same : univ.image (a ∘ σ)=univ.image a := by rw [← image_image,image_univ_of_surjective σ.surjective]
  have same' : univ.image (b ∘ π)=univ.image b := by rw [← image_image,image_univ_of_surjective π.surjective]
  have two := get _ (ai.comp σ.injective) (fun i => ah _) _ (bi.comp π.injective) cm
    (by rw [same,same'];simp only [comp_apply,fix];exact g)
  rw [same,same',←image_image] at two
  have z := (one.unique two (mem_image_of_mem a m) (mem_image_of_mem a s)).1
  exact ne (image_injective ai z.symm)
variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
theorem copyTwist80 (hn : 0 < n) (med : n ≤ 2*(high G k).card) (ka : k=18)
    (ac : A.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card)
    {p D} (shape : L=prev79 ∨ L=left78) (h : DataParam79 9 T L p j D)
    (o : Fin 5) (ok : Twist80 L j o) : Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨a,ai,ah,gift⟩ := real80 mi rfl ka ac ht part many shape o
  obtain ⟨f,fi,fh,b,bi,bm,g⟩ := twist80 mi rfl (by omega) a ai ah o ok gift
  have sh : shape79 L := shape.imp_right Or.inl
  exact mi.1.2.2 (graftParam79 ht rfl L (fun i => Nat.le_of_lt_succ (depth79 sh i))
    p h.pi h.edges j D h.arms h.apart h.sep h.cover f b fi bi fh
    (fun i => mem_compl.mp (list80.mp (bm i)).1)
    (fun i => (list80.mp (bm i)).2) g)
end LKS.Round80

end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77 LKS.Round78
namespace LKS.Round80
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B W : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α] {r : α → Fin n}
omit [DecidableRel G.Adj] in
theorem fill80 {M : Fin 4 → Finset (Fin n)} (low : ∀ i, M i ⊆ Hᶜ)
    (b : Fin 4 → Fin n) (bi : Injective b)
    (ok : ∀ i, (b i ∈ B ∧ b i ∈ M i) ∨ Fintype.card α + 4 ≤ (M i).card)
    (p : Pack69 G H (Q ∪ B) r) : Joint70 G H Q r M := by
  obtain ⟨f,g,fi,gi,o⟩ := p
  let A := univ.image f
  let L := fun i => M i \ A
  have sm : A.card ≤ Fintype.card α := card_image_le.trans (by simp)
  have hall (D : Finset (Fin 4)) : D.card ≤ (D.biUnion L).card := by
    by_cases t : ∀ i ∈ D, b i ∈ B ∧ b i ∈ M i
    · rw [← card_image_of_injective D bi]
      apply card_le_card
      rintro _ h
      obtain ⟨i,im,rfl⟩ := mem_image.mp h
      refine mem_biUnion.mpr ⟨i,im,mem_sdiff.mpr ⟨(t i im).2,?_⟩⟩
      intro u
      obtain ⟨j,_,e⟩ := mem_image.mp u
      exact (o j).2.1 (mem_union_right _ (e.symm ▸ (t i im).1))
    push Not at t
    obtain ⟨i,im,h⟩ := t
    have big := (ok i).resolve_left fun d => h d.1 d.2
    have s : M i ⊆ D.biUnion L ∪ A := by
      intro u um
      by_cases v : u ∈ A
      · exact mem_union_right _ v
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,im,mem_sdiff.mpr ⟨um,v⟩⟩)
    have := (card_le_card s).trans (card_union_le _ _)
    have d : D.card ≤ 4 := by simpa using card_le_univ D
    omega
  obtain ⟨c,ci,cm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  refine ⟨c,ci,fun i => (mem_sdiff.mp (cm i)).1,f,g,fi,gi,?_⟩
  intro j
  obtain ⟨u,l,h,r,w⟩ := o j
  refine ⟨u,?_,h,?_,w⟩
  · intro e
    obtain ⟨i,_,q⟩ := mem_image.mp ((mem_union.mp e).resolve_left fun t => l (mem_union_left _ t))
    exact (mem_sdiff.mp (cm i)).2 (q.symm ▸ mem_image_of_mem f (mem_univ j))
  intro e
  obtain ⟨i,_,q⟩ := mem_image.mp ((mem_union.mp e).resolve_left fun t => r (mem_union_left _ t))
  exact mem_compl.mp (low i (mem_sdiff.mp (cm i)).1) (q.symm ▸ h)

theorem four80 {r : Fin 4 → Fin n}
    (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ) 
    (qr : ∀ i, r i ∈ Q) (gift : Pack69 G H (Q ∪ B) (fun _ : Fin 4 => x))
    (sz : (univ.filter fun i => r i ≠ x).card ≤ 3)
    (inj : Injective r) (tight : B.card+16 < k+(2*H.card-n)) :
    Pack69 G H (Q ∪ B) r := by
  by_contra bad
  obtain ⟨D,C,Z,s⟩ := (shortage69 _).mp bad
  have dc := (card_le_card (avoid80 s gift)).trans sz
  have t := (cut80 mi eq hk qh qc bl qr s (by omega)).1
  rw [card_image_of_injective _ inj] at t
  have := s.2.2.1
  omega

theorem doubles80 {r : Fin 4 → Fin n}
    (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ)
    (qr : ∀ i, r i ∈ Q) (gift : Pack69 G H (Q ∪ B) (fun _ : Fin 4 => x))
    (sz : (univ.filter fun i => r i ≠ x).card ≤ 2)
    (tight : B.card+15 < k+(2*H.card-n)) :
    Pack69 G H (Q ∪ B) r := by
  by_contra bad
  obtain ⟨D,C,Z,s⟩ := (shortage69 _).mp bad
  have dc := (card_le_card (avoid80 s gift)).trans sz
  have t := (cut80 mi eq hk qh qc bl qr s (by omega)).1
  have l := s.2.2.1
  have := card_pos.mpr ((card_pos.mp (show D.card > 0 by omega)).image r)
  omega

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
theorem remaining80 (hn : 0 < n) (med : n ≤ 2*(high G k).card) (ka : k=18)
    (ac : A.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 6 ≤ (univ.filter fun i => T.degree i=1).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    ∃ L p j D, shape79 L ∧ DataParam79 9 T L p j D ∧
    (L=(fun _ => 0) ∨ ∀ o, ¬Ready80 L j o ∧ ¬Twist80 L j o) ∧
    ∀ (a : Fin 5 → Fin n), Injective a → (∀ i, a i ∈ high G k) →
      ¬ Joint70 G (high G k) (univ.image a) (a ∘ j) (lists80 G (high G k) a L) := by
  obtain ⟨_,L,p,j,D,shape,h,deny⟩ := missing79 (by decide : 6 ≤ 9) ka hn med ht part ac two many fail
  refine ⟨L,p,j,D,shape,h,?_,?_⟩
  · by_cases star : L=(fun _ => 0)
    · exact .inl star
    have sh : L=prev79 ∨ L=left78 := shape.imp_right (fun e => e.resolve_right star)
    have l : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card := by omega
    exact .inr fun o => ⟨fun b => fail (copy80 hn med ka ac ht part l sh h o b),
      fun b => fail (copyTwist80 hn med ka ac ht part l sh h o b)⟩
  rintro a ai ah ⟨b,bi,bm,g⟩
  exact deny a b ai bi ah (fun i => mem_compl.mp (list80.mp (bm i)).1)
    (fun i => (list80.mp (bm i)).2) g
end LKS.Round80

end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
open LKS.Round78
namespace LKS.Round80
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S F : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]

set_option maxHeartbeats 3000000 in
theorem five80 (c : ℕ) (hc : c ≤ 3)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+c))
    (sub : F ⊆ G.neighborFinset x ∩ Hᶜ) (large : 7 ≤ F.card)
    (pos : ∀ y ∈ F, 1 ≤ degIn G W y)
    (cap : ∀ y ∈ F, degIn G W y+c ≤ 7)
    (outside : ∃ y ∈ G.neighborFinset x ∩ Hᶜ, y ∉ F ∧ 1 ≤ degIn G W y) :

    5 ≤ (F.filter fun y => 7 ≤ degIn G W y+c).card := by
  let val := fun y => min (420*(n+1)/degIn G W y) (105*(n+1))
  obtain ⟨y,m,o,h⟩ := outside
  have u : degIn G W y ≤ n := by
    simpa [degIn] using card_le_univ (G.neighborFinset y ∩ W)
  have p0 : 1 ≤ val y := le_min ((Nat.le_div_iff_mul_le h).mpr (by omega)) (by omega)
  have le : ∑ i ∈ insert y F, val i ≤ price G Hᶜ W x :=
    sum_le_sum_of_subset (insert_subset m sub)
  rw [sum_insert o] at le
  have bound (A : Finset (Fin n)) (sa : A ⊆ F) (p : ℕ) (pc : p ≤ 105)
      (ok : ∀ i ∈ A, degIn G W i*p ≤ 420) : A.card*(p*(n+1)) ≤ ∑ i ∈ A, val i := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i mi
    refine le_min ((Nat.le_div_iff_mul_le (pos i (sa mi))).mpr ?_) (Nat.mul_le_mul_right _ pc)
    rw [mul_comm,← mul_assoc]
    exact Nat.mul_le_mul_right _ (ok i mi)

  let U := F.filter fun y => 7 ≤ degIn G W y+c
  by_contra! bad
  change U.card < 5 at bad
  have us : U ⊆ F := filter_subset _ _
  have r : 3 ≤ (F \ U).card := by rw [card_sdiff_of_subset us]; omega
  have strict (i) (m : i ∈ F \ U) : degIn G W i+c < 7 :=
    lt_of_not_ge fun t => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,t⟩)
  have extra (p q : ℕ) (h : p ≤ 105) (l : p+q ≤ 105)
      (t : ∀ i ∈ F, degIn G W i*p ≤ 420)
      (v : ∀ i ∈ F \ U, degIn G W i*(p+q) ≤ 420) :
      (7*p+3*q)*(n+1) ≤ ∑ i ∈ F, val i := by
    have b := Nat.add_le_add (bound _ sdiff_subset (p+q) l v) (bound _ us p h (fun i m => t i (us m)))
    rw [sum_sdiff us,← mul_assoc,← mul_assoc,← add_mul] at b
    apply le_trans _ b
    apply Nat.mul_le_mul_right
    rw [mul_add,add_right_comm,←add_mul,card_sdiff_add_card_eq_card us]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ large) (Nat.mul_le_mul_right _ r)
  rcases (by omega : c=0 ∨ c=1 ∨ c=2 ∨ c=3) with rfl|rfl|rfl|rfl
  · have := extra 60 0 (by decide) (by decide) (fun i m => by have := cap i m;omega) (fun i m => by have := strict i m;omega)
    omega
  · have := extra 70 14 (by decide) (by decide) (fun i m => by have := cap i m;omega) (fun i m => by have := strict i m;omega)
    omega
  · have := extra 84 21 (by decide) (by decide) (fun i m => by have := cap i m;omega) (fun i m => by have := strict i m;omega)
    omega
  have := extra 105 0 (by decide) (by decide) (fun i m => by have := cap i m;omega) (fun i m => by have := strict i m;omega)
  omega

variable (P : Hub78 G H W)
set_option maxHeartbeats 5000000 in
theorem hubFail80 (ws : W ⊆ H) (mx : x ∈ P.q) (hi : 18 ≤ G.degree x)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
    (bad0 : ¬Joint70 G H P.q (fun _ : Fin 4 => x) (rays78 G H P.a)) :
    ∃ F ⊆ Hᶜ, 5 ≤ F.card ∧ (∀ y ∈ F, ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ)) ∧
      (univ.biUnion (rays78 G H P.a)).card ≤ 4 := by
  let M := rays78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => filter_subset _ _
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',ray78 P i⟩)
  by_contra goal
  apply bad0
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H P.q x v)
  by_contra! bad
  change Z.card+B.card < J.card+4 at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+3 := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ 3 := by omega
  have out (u v : Fin n) (t : Offer57 G H P.q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ P.q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ P.q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [P.sz] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (P.sub l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : 11 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have xc : x ∈ W := P.sub mx
  have pos (u) (hu : u ∈ F) : 1 ≤ degIn G W u :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp (fsub hu)).1).symm,xc⟩⟩
  have per (u) (hu : u ∈ F) : degIn G W u ≤ degIn G P.q u+(E ∩ W).card ∧
      u ∉ J.biUnion M := by
    obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
    have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
    have inc : G.neighborFinset u ∩ W ⊆ (G.neighborFinset u ∩ P.q) ∪ (E ∩ W) := by
      intro v h
      obtain ⟨vu,vw⟩ := mem_inter.mp h
      by_cases vq : v ∈ P.q
      · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
      refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
      by_contra vz
      exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
        fun z => mem_compl.mp m (ws (P.sub z)),ws vw,vq,.inr
        ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
    exact ⟨(card_le_card inc).trans (card_union_le _ _),fun t => ub (mem_union_left _ t)⟩
  have ew := card_sdiff_add_card_inter E W
  have aw := card_le_card ax
  have cap (u) (hu : u ∈ F) : degIn G W u+A.card+(if J.card=0 then 0 else 1) ≤ 8 := by
    obtain ⟨l,t⟩ := per u hu
    have := hubMiss78 P (mem_inter.mp (fsub hu)).2 J t
    omega
  have full (h : J.card=4) : J=univ := eq_univ_of_card J (by rw [h];decide)
  have outside (h : J.card=4) : ∃ u ∈ G.neighborFinset x ∩ Hᶜ, u ∉ F ∧ 1 ≤ degIn G W u := by
    obtain ⟨i,_,e⟩ := mem_image.mp mx
    obtain ⟨j,ad⟩ : ∃ j, G.Adj (P.c j) x := by
      rw [←e]
      cases i using Fin.cases with
      | zero => exact ⟨0,(P.ed 0).1⟩
      | succ j => exact ⟨j,(P.ed j).2⟩
    have oc : P.c j ∉ F := fun t => (per _ t).2 (mem_biUnion.mpr
      ⟨j,by rw [full h];exact mem_univ _,ray78 P j⟩)
    exact ⟨P.c j,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ad.symm,mem_compl.mpr (P.cl _)⟩,
      oc,card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ad,xc⟩⟩⟩

  have jc : J.card=4 := by
    have sz : J.card ≤ 4 := by simpa using card_le_univ J
    by_contra no
    exact later80 (G:=G) (H:=H) (W:=W) (x:=x) 9 J.card A.card (by decide) (by decide)
      sz (by omega) cheap fsub fc pos (fun u m => by have := cap u m; rw [if_neg no];omega) xc (by omega)
  have rigid := five80 A.card (by omega) cheap fsub (by omega) pos
    (fun u m => by have := cap u m; rw [jc] at this;norm_num at this;omega) (outside jc)
  let U := F.filter fun y => 7 ≤ degIn G W y + A.card
  have us : U ⊆ F := filter_subset _ _
  have all := full jc
  have see (u) (um : u ∈ U) : 4 ≤ degIn G P.q u ∧ 3 ≤ E.card := by
    have l := (per u (us um)).1
    have g := (mem_filter.mp um).2
    have := hubMiss78 P (mem_inter.mp (fsub (us um))).2 J (per u (us um)).2
    rw [jc] at this
    norm_num at this
    omega
  apply goal
  refine ⟨U,us.trans (fsub.trans inter_subset_right),rigid,?_,?_⟩
  · intro u um
    have hu := us um
    have no := (per u hu).2
    have high4 : 4 ≤ (G.neighborFinset u ∩ P.q).card := (see u um).1
    have m := (mem_inter.mp (fsub hu)).2
    have n0 : ¬G.Adj u (P.a 0) := by
      intro ad
      have ss : G.neighborFinset u ∩ P.q ⊆ {P.a 0} := by
        intro v vm
        obtain ⟨va,vq⟩ := mem_inter.mp vm
        obtain ⟨i,_,rfl⟩ := mem_image.mp vq
        cases i using Fin.cases with
        | zero => simp
        | succ j => exact False.elim (no (mem_biUnion.mpr ⟨j,by simp [all],
            mem_filter.mpr ⟨m,ad,(G.mem_neighborFinset _ _).mp va⟩⟩))
      have := card_le_card ss
      rw [card_singleton] at this
      omega
    have ss : G.neighborFinset u ∩ P.q ⊆ P.q.erase (P.a 0) := fun v vm =>
      mem_erase.mpr ⟨fun e => n0 (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1),(mem_inter.mp vm).2⟩
    have l0 : P.a 0 ∈ P.q := mem_image_of_mem _ (mem_univ _)
    have same := eq_of_subset_of_card_le ss (by rw [card_erase_of_mem l0,P.sz];exact high4)
    refine ⟨n0,fun i => (G.mem_neighborFinset _ _).mp ?_⟩
    apply inter_subset_left (s₂ := P.q)
    rw [same]
    exact mem_erase.mpr ⟨P.ai.ne (Fin.succ_ne_zero _),mem_image_of_mem _ (mem_univ _)⟩
  have sub : univ.biUnion (rays78 G H P.a) ⊆ D := by
    intro u m
    obtain ⟨i,t,l⟩ := mem_biUnion.mp m
    exact mem_inter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨i,all.symm ▸ t,l⟩),mh i l⟩
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < U.card from lt_of_lt_of_le (by decide : 0 < 5) rigid)
  have := (see u m).2
  exact (card_le_card sub).trans (by omega)

end LKS.Round80
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
open LKS.Round78
namespace LKS.Round80
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W F : Finset (Fin n)} {x y z : Fin n}

set_option maxHeartbeats 3500000 in
theorem turn80 (P : Hub78 G H W) (low : F ⊆ Hᶜ) (fc : 5 ≤ F.card)
    (ad : ∀ y ∈ F, ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ))
    (x : Fin n) :
    ∃ R : Hub78 G H W, R.q=P.q ∧ x ≠ R.a 0 ∧
      5 ≤ (univ.biUnion (rays78 G H R.a)).card := by
  obtain ⟨j,d⟩ : ∃ j : Fin 4, x ≠ P.a j.succ := by
    by_cases h : x=P.a (0 : Fin 4).succ
    · exact ⟨1,h ▸ P.ai.ne (by decide)⟩
    exact ⟨0,h⟩
  let σ := Equiv.swap (0 : Fin 5) j.succ
  let a := P.a ∘ σ
  have e : x ≠ a 0 := by simpa [a,σ] using d
  let M := rays78 G H a
  have old : P.c j ∈ M j := by
    apply mem_filter.mpr
    exact ⟨mem_compl.mpr (P.cl j),by simpa [a,σ] using (P.ed j).2,by simpa [a,σ] using (P.ed j).1⟩
  have many (i : Fin 4) (ne : i ≠ j) : F ⊆ M i := by
    intro u m
    have dif : i.succ ≠ j.succ := fun h => ne (Fin.succ_injective _ h)
    apply mem_filter.mpr
    refine ⟨low m,?_,?_⟩
    · simpa [a,σ] using (ad u m).2 j
    simpa only [a,comp_apply,σ,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) dif] using (ad u m).2 i
  have large (D : Finset (Fin 4)) (l : ¬D ⊆ {j}) : 5 ≤ (D.biUnion M).card := by
    obtain ⟨i,t,o⟩ := not_subset.mp l
    apply le_trans fc
    exact card_le_card fun _ m => mem_biUnion.mpr ⟨i,t,many i (by simpa using o) m⟩
  have hall (D : Finset (Fin 4)) : D.card ≤ (D.biUnion M).card := by
    by_cases sub : D ⊆ {j}
    · have b := card_le_card sub
      rw [card_singleton] at b
      by_cases z : D.card=0
      · omega
      obtain ⟨i,im⟩ := card_pos.mp (by omega : 0 < D.card)
      have ji := mem_singleton.mp (sub im)
      subst i
      exact b.trans (card_pos.mpr ⟨_,mem_biUnion.mpr ⟨j,im,old⟩⟩)
    exact (show D.card ≤ 4 by simpa using card_le_univ D).trans ((by decide : 4 ≤ 5).trans (large D sub))
  obtain ⟨c,ci,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  let R : Hub78 G H W := ⟨a,c,P.ai.comp σ.injective,ci,fun i => P.ah (σ i),
    fun i => mem_compl.mp (mem_filter.mp (m i)).1,fun i => (mem_filter.mp (m i)).2⟩
  refine ⟨R,?_,e,large univ ?_⟩
  · change univ.image (P.a ∘ σ)=univ.image P.a
    rw [←image_image,image_univ_of_surjective σ.surjective]
  intro sub
  have := card_le_card sub
  rw [card_univ,Fintype.card_fin,card_singleton] at this
  omega

set_option maxHeartbeats 3000000 in
theorem starDonor80 (P : Hub78 G H W) (ws : W ⊆ H) (mx : x ∈ P.q) (away : x ≠ P.a 0)
    (hi : 18 ≤ G.degree x) (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
    :
    ∃ R : Hub78 G H W, R.q=P.q ∧ x ≠ R.a 0 ∧
      Joint70 G H R.q (fun _ : Fin 4 => x) (rays78 G H R.a) := by
  by_cases old : Joint70 G H P.q (fun _ : Fin 4 => x) (rays78 G H P.a)
  · exact ⟨P,rfl,away,old⟩
  obtain ⟨F,l,c,t,_⟩ := hubFail80 P ws mx hi cheap old
  obtain ⟨R,e,d,b⟩ := turn80 P l c t x
  refine ⟨R,e,d,?_⟩
  by_contra bad
  obtain ⟨_,_,_,_,small⟩ := hubFail80 R ws (e.symm ▸ mx) hi cheap bad
  omega
end LKS.Round80

end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
open LKS.Round78
namespace LKS.Round80
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S F : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]
set_option maxHeartbeats 4000000 in
theorem pair80 (ok : tight G Hᶜ W) (mx : x ∈ W)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x)) :
    ∃ y ∈ W, ((shared79 G H W y).card ≤ 3 ∨ price G Hᶜ W y ≤ 105*(n+1)*(4+degIn G (H \ W) y)) ∧ ∃ t ∈ W, y ≠ t ∧ 4 ≤ (shared79 G H W t).card ∧
      ∃ a ∈ row G Hᶜ W y, a ∈ row G Hᶜ W t := by
  let A := W.filter fun i => (shared79 G H W i).card ≤ 3
  by_cases e : A.Nonempty
  · by_contra fail
    refine fan77 ok (filter_subset _ _) e (fun v h =>
      (card_le_card included79).trans (mem_filter.mp h).2) ?_
    intro v h u m
    by_contra! large
    obtain ⟨t,mt⟩ := card_pos.mp (show 0 < (G.neighborFinset u ∩ (W \ A)).card from
      lt_trans Nat.zero_lt_one large)
    obtain ⟨ad,tt⟩ := mem_inter.mp mt
    obtain ⟨tw,ta⟩ := mem_sdiff.mp tt
    have vt : v ≠ t := fun z => ta (z ▸ h)
    have l : ¬ (shared79 G H W t).card ≤ 3 := fun sm => ta (mem_filter.mpr ⟨tw,sm⟩)
    exact fail ⟨v,(mem_filter.mp h).1,.inl (mem_filter.mp h).2,t,tw,vt,
      by omega,u,m,back77 (incident77 m).2.1 (mem_inter.mpr ⟨ad,tw⟩)⟩
  obtain ⟨a,m⟩ := card_pos.mp ((by decide : 0 < 3).trans_le (rows77 ok mx))
  obtain ⟨t,tw,tm,ne⟩ := fresh78 m (by simp : ({x} : Finset _).card ≤ 4)
  have l : ¬ (shared79 G H W t).card ≤ 3 := fun sm => e ⟨t,mem_filter.mpr ⟨tw,sm⟩⟩
  exact ⟨x,mx,.inr cheap,t,tw,Ne.symm (by simpa using ne),by omega,a,m,tm⟩

set_option maxHeartbeats 4000000 in
theorem hubMove80 (P : Hub78 G H W) (mx : x ∈ P.q) (away : x ≠ P.a 0)
    (old : Joint70 G H P.q (fun _ : Fin 4 => x) (rays78 G H P.a)) (i : Fin 5) (ne : i ≠ 0) :
    ∃ R : Hub78 G H W, R.a i=x ∧ Joint70 G H R.q (fun _ : Fin 4 => x) (rays78 G H R.a) := by
  obtain ⟨j,_,e⟩ := mem_image.mp mx
  have nz : j ≠ 0 := fun g => away (e.symm.trans (congrArg P.a g))
  let σ := Equiv.swap i j
  have f : σ 0=0 := Equiv.swap_apply_of_ne_of_ne ne.symm nz.symm
  have step (l : Fin 4) : ∃ t : Fin 4, σ l.succ=t.succ := by
    have o : σ l.succ ≠ 0 := fun h => Fin.succ_ne_zero l (σ.injective (h.trans f.symm))
    revert o
    generalize σ l.succ=m
    cases m using Fin.cases with
    | zero => simp
    | succ t => exact fun _ => ⟨t,rfl⟩
  choose π ep using step
  have pi : Injective π := fun l m z => Fin.succ_injective _ (σ.injective (by rw [ep,ep,z]))
  obtain ⟨b,bi,bl,pack⟩ := old
  have ed (l) : G.Adj ((b ∘ π) l) ((P.a ∘ σ) 0) ∧ G.Adj ((b ∘ π) l) ((P.a ∘ σ) l.succ) := by
    simp only [comp_apply,f,ep]
    exact (mem_filter.mp (bl (π l))).2
  let R : Hub78 G H W := ⟨P.a ∘ σ,b ∘ π,P.ai.comp σ.injective,bi.comp pi,fun l => P.ah _,
    fun l => mem_compl.mp (mem_filter.mp (bl (π l))).1,ed⟩
  refine ⟨R,?_,R.c,R.ci,ray78 R,?_⟩
  · change P.a (σ i)=x
    rw [Equiv.swap_apply_left,e]
  change Pack69 G H (univ.image (P.a ∘ σ) ∪ univ.image (b ∘ π)) _
  rwa [←image_image,←image_image,image_univ_of_surjective σ.surjective,
    image_univ_of_surjective (Finite.surjective_of_injective pi)]

set_option maxHeartbeats 4000000 in
theorem hubLists80 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (a : Fin 5 → Fin n) :
    lists80 G H a (fun _ => 0)=rays78 G H a := by
  funext i
  ext w
  rw [list80]
  simp only [rays78,mem_filter]
  constructor
  · exact fun h => ⟨h.1,h.2 _ (.inl rfl),h.2 _ (.inr rfl)⟩
  rintro ⟨m,u,v⟩
  exact ⟨m,by rintro _ (rfl|rfl); exact u;exact v⟩

set_option maxHeartbeats 4000000 in
theorem twins80 {j : Fin 4 → Fin 5}
    (d : (univ.filter fun i => j i ≠ 4).card ≤ 2)
    (h : (univ.filter fun i => j i ≠ 4).image j = {2,3}) :
    Twist80 (fun _ => 0) j 4 := by
  unfold Twist80
  dsimp only
  rw [h]
  exact ⟨d,by decide,Equiv.swap 1 2,Equiv.swap 0 1,by decide⟩

variable [DecidableRel T.Adj] {U : Finset (Fin (k+1))}
set_option maxHeartbeats 4000000 in
theorem hub80 (mi : Reduced75 T G) (eq : H=high G k) (ka : k=18) (ac : U.card=9)
    (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ U ↔ l ∉ U))
    (many : U.card-3 ≤ (univ.filter fun i => T.degree i=1).card)
    (o : Fin 5) (ne : o ≠ 0) :
    ∃ a : Fin 5 → Fin n, Injective a ∧ (∀ i, a i ∈ H) ∧
    Joint70 G H (univ.image a) (fun _ : Fin 4 => a o) (lists80 G H a (fun _ => 0)) := by
  obtain ⟨W,ws,ok,x,mx,cheap⟩ := choose80 (by decide : 8 ≤ 9) (by decide) ka ac mi.1 ht eq part many
  obtain ⟨y,my,el,t,mt,yt,h,a,ya,ta⟩ := pair80 ok mx cheap
  obtain ⟨r,p,q,b,c,seed⟩ := seed79 ok my mt yt ya ta h
  obtain ⟨P,u,v⟩ := start79 seed
  have yp : y ∈ P.q := v ▸ P.mem 1
  have away : y ≠ P.a 0 := u.symm ▸ yt
  have hi : 18 ≤ G.degree y := ka ▸ (mem_filter.mp (eq ▸ ws my : y ∈ high G k)).2
  have active : ∃ R : Hub78 G H W, R.q=P.q ∧ y ≠ R.a 0 ∧
      Joint70 G H R.q (fun _ : Fin 4 => y) (rays78 G H R.a) := by
    rcases el with few|pay
    · exact ⟨P,rfl,away,sparseParam79 (by decide : 1 ≤ 4) mi eq P ws yp (by omega)⟩
    exact starDonor80 P ws yp away hi pay
  obtain ⟨R,qr,yr,pay⟩ := active
  obtain ⟨S,so,rich⟩ := hubMove80 R (qr.symm ▸ yp) yr pay o ne
  refine ⟨S.a,S.ai,fun i => ws (S.ah i),?_⟩
  rw [hubLists80,so]
  exact rich

set_option maxHeartbeats 4000000 in
theorem starCopy80 (hn : 0 < n) (med : n ≤ 2*(high G k).card) (ka : k=18)
    (ac : U.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ U ↔ l ∉ U))
    (many : U.card-3 ≤ (univ.filter fun i => T.degree i=1).card)
    {p j D} (h : DataParam79 9 T (fun _ => 0) p j D)
    (o : Fin 5) (ne : o ≠ 0) (ok : Ready80 (fun _ => 0) j o ∨ Twist80 (fun _ => 0) j o) :
    Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨a,ai,ah,gift⟩ := hub80 mi rfl ka ac ht part many o ne
  have ex : ∃ f : Fin 5 → Fin N, Injective f ∧ (∀ i, f i ∈ high F k) ∧
      Joint70 F (high F k) (univ.image f) (f ∘ j) (lists80 F (high F k) f (fun _ => 0)) := by
    rcases ok with e|e
    · exact ⟨a,ai,ah,move80 mi rfl (by omega) a ai ah o e gift⟩
    exact twist80 mi rfl (by omega) a ai ah o e gift
  obtain ⟨f,fi,fh,b,bi,bm,g⟩ := ex
  exact mi.1.2.2 (graftParam79 ht rfl (fun _ => 0) (fun i => Nat.zero_le _)
    p h.pi h.edges j D h.arms h.apart h.sep h.cover f b fi bi fh
    (fun i => mem_compl.mp (list80.mp (bm i)).1)
    (fun i => (list80.mp (bm i)).2) g)
end LKS.Round80

end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77 LKS.Round78
namespace LKS.Round80
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B W : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α] {r : α → Fin n}
variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
theorem final80 (hn : 0 < n) (med : n ≤ 2*(high G k).card) (ka : k=18)
    (ac : A.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 6 ≤ (univ.filter fun i => T.degree i=1).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    ∃ L p j D, shape79 L ∧ DataParam79 9 T L p j D ∧
    (∀ o, (L=(fun _ => 0) → o ≠ 0) → ¬Ready80 L j o ∧ ¬Twist80 L j o) ∧
    ∀ (a : Fin 5 → Fin n), Injective a → (∀ i, a i ∈ high G k) →
      ¬ Joint70 G (high G k) (univ.image a) (a ∘ j) (lists80 G (high G k) a L) := by
  obtain ⟨L,p,j,D,sh,h,v,w⟩ := remaining80 hn med ka ac ht part two many fail
  refine ⟨L,p,j,D,sh,h,?_,w⟩
  intro o ok
  rcases v with e|e
  · subst L
    have l : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card := by omega
    have no := fun m => fail (starCopy80 hn med ka ac ht part l h o (ok rfl) m)
    exact ⟨fun b => no (.inl b),fun b => no (.inr b)⟩
  exact e o
end LKS.Round80

end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
namespace LKS.Round80
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B R C Z X : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {α : Type} {r : α → Fin n} {D : Finset α}

theorem Cage80.localCost (a : Cage80 G H R B X) (mi : Reduced75 T G) (eq : H=high G k)
    (sm : R.card < H.card) (m : x ∈ X) :
    k+2+(2*H.card-n)+(shut70 G H R).card ≤
      3*R.card+((zone62 G Hᶜ x ∩ B) \ trap70 G H R).card := by
  have b := bound75 mi eq a.subHigh sm ⟨x,a.shut m⟩
  have t : zone62 G Hᶜ x ⊆ ((zone62 G Hᶜ x ∩ B) \ trap70 G H R) ∪ trap70 G H R := by
    intro w h
    by_cases l : w ∈ trap70 G H R
    · exact mem_union_right _ l
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,(mem_union.mp (a.near x m h)).resolve_right l⟩,l⟩)
  have := (card_le_card t).trans (card_union_le _ _)
  have d := (a.degree eq m).1
  omega

set_option maxHeartbeats 3000000 in
theorem Cage80.sharp (a : Cage80 G H R B X) (mi : Reduced75 T G) (eq : H=high G k)
    (sm : R.card < H.card) (ne : X.Nonempty)
    (e : 3*R.card+B.card ≤ k+2+(2*H.card-n)+X.card) :
    shut70 G H R=X ∧ 2*H.card-n+X.card+(trap70 G H R).card+1=2*R.card ∧
    Disjoint B (trap70 G H R) ∧ ∀ x ∈ X, G.degree x=k ∧ insert x (zone62 G H x)=R ∧
      zone62 G Hᶜ x=B ∪ trap70 G H R := by
  have j := bound75 mi eq a.subHigh sm (ne.mono a.shut)
  have l := card_le_card a.shut
  have d := card_union_add_card_inter B (trap70 G H R)
  obtain ⟨u,mu⟩ := ne
  have w := (a.degree eq mu).1
  have w' := card_le_card (a.near u mu)
  refine ⟨(eq_of_subset_of_card_le a.shut (by omega)).symm,by omega,
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)),?_⟩
  intro i h
  obtain ⟨m,t⟩ := mem_filter.mp (a.shut h)
  have hi := (mem_filter.mp (eq ▸ a.subHigh m : i ∈ high G k)).2
  have dn := Nine.splitDegree G H i
  have p : i ∉ zone62 G H i := fun h => (zone69.mp h).1.ne rfl
  have z := card_le_card (a.near i h)
  change degIn G Hᶜ i ≤ (B ∪ trap70 G H R).card at z
  have b := grp69 _ m t
  refine ⟨by omega,?_,eq_of_subset_of_card_le (a.near i h) (by change _ ≤ degIn G Hᶜ i;omega)⟩
  apply eq_of_subset_of_card_le (insert_subset m t)
  rw [card_insert_of_notMem p]
  change R.card ≤ degIn G H i+1
  omega

set_option maxHeartbeats 3000000 in
theorem triple80 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ) (bc : B.card ≤ 4)
    (qr : ∀ i, r i ∈ Q) (s : Shortage69 G H (Q ∪ B) r D C Z)
    (dc : D.card=3) (hc : (D.image r).card=3)
    (mx : x ∈ D.image r) (my : y ∈ D.image r) (mz : z ∈ D.image r) :
    8 ≤ (zone62 G Hᶜ x ∩ zone62 G Hᶜ y ∩ zone62 G Hᶜ z).card := by
  have a := cage80 qh bl qr s
  have h := s.2.2.1
  have t := minHigh75 mi eq
  have u := card_union_le Q Z
  have v := card_union_le B C
  have b := a.bound mi eq (by omega) ⟨x,mx⟩
  have l := (a.degree eq mz).1
  have j := a.common eq mx my
  have r' := card_union_add_card_inter (zone62 G Hᶜ x ∩ zone62 G Hᶜ y) (zone62 G Hᶜ z)
  have c := (card_le_card (union_subset ((show zone62 G Hᶜ x ∩ zone62 G Hᶜ y ⊆ zone62 G Hᶜ x from inter_subset_left).trans (a.near x mx)) (a.near z mz))).trans
    (card_union_le _ _)
  omega
end LKS.Round80

end
