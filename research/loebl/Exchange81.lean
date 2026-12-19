import Core81
/- Simultaneous offers, terminal stability, and tight cuts (LKS-81).
   @rafajero with Codex. The deletion estimate builds on work of
   @PhantasticUniverse. This partial result needs local research modules.
   Core81 is a local consolidation of the required declarations through
   Nine80. In the full dependency tree use import Nine80 in its place.
   The bounds and exchange lemmas below do not assert a universal copy. -/
section

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80
namespace LKS.Round81
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q R B A C U V X Y F : Finset (Fin n)} {x y z u v w e : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α] {r f g : α → Fin n} {D : Finset α}

omit [DecidableRel G.Adj] in
theorem finish81 (d : ∀ i, i ∉ D → r i=x)
    (p q : α → Fin n) (pi : Set.InjOn p D) (qi : Set.InjOn q D)
    (ext : ∀ i ∈ D, Offer57 G H B (r i) (p i) (q i))
    (fi : Injective f) (gi : Injective g)
    (live : ∀ i, g i ∉ D.image q → Offer57 G H B x (f i) (g i) ∧ f i ∉ D.image p) :
    Pack69 G H B r := by
  let K := univ.filter fun i => g i ∉ D.image q
  have le : Dᶜ.card ≤ K.card := by
    have sub : Kᶜ.image g ⊆ D.image q := by
      apply image_subset_iff.mpr
      intro i m
      by_contra no
      exact mem_compl.mp m (mem_filter.mpr ⟨mem_univ _,no⟩)
    have h := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective _ gi,card_compl] at h
    rw [card_compl]
    omega
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α:=↥(Dᶜ)) (β:=↥K) (by simpa only [Fintype.card_coe] using le)
  have m (i) (h : i ∉ D) := live (a ⟨i,mem_compl.mpr h⟩)
    (mem_filter.mp (a ⟨i,mem_compl.mpr h⟩).property).2
  let blend (b c : α → Fin n) := fun i => if h : i ∈ D then b i else c (a ⟨i,mem_compl.mpr h⟩)
  have inj (b c : α → Fin n) (bi : Set.InjOn b D) (ci : Injective c)
      (avoid : ∀ i (h : i ∉ D), c (a ⟨i,mem_compl.mpr h⟩) ∉ D.image b) :
      Injective (blend b c) := by
    intro i j h
    unfold blend at h
    split at h <;> split at h
    · exact bi ‹i ∈ D› ‹j ∈ D› h
    · exact (avoid j ‹j ∉ D› (mem_image.mpr ⟨i,‹i ∈ D›,h⟩)).elim
    · exact (avoid i ‹i ∉ D› (mem_image.mpr ⟨j,‹j ∈ D›,h.symm⟩)).elim
    exact congrArg Subtype.val (a.injective (Subtype.ext (ci h)))
  refine ⟨blend p f,blend q g,inj p f pi fi (fun i h => (m i h).2),
    inj q g qi gi (fun i h => (mem_filter.mp (a ⟨i,mem_compl.mpr h⟩).property).2),?_⟩
  intro i
  by_cases h : i ∈ D
  · simp only [blend,dif_pos h];exact ext i h
  simp only [blend,dif_neg h,d i h]
  exact (m i h).1

theorem absorb81 (d : ∀ i, i ∉ D → r i=x)
    (p q : α → Fin n) (pi : Set.InjOn p D) (qi : Set.InjOn q D)
    (ext : ∀ i ∈ D, Offer57 G H (Q ∪ B) (r i) (p i) (q i))
    (gift : Pack69 G H (Q ∪ A) (fun _ : α => x))
    (safe : B ∪ D.image p ⊆ (Q ∪ A) ∪ (D.image q ∪ trap70 G H (Q ∪ D.image q))) :
    Pack69 G H (Q ∪ B) r := by
  obtain ⟨f,g,fi,gi,o⟩ := gift
  refine finish81 d p q pi qi ext fi gi ?_
  intro i free
  obtain ⟨adj,l,h,t,s⟩ := o i
  have out : f i ∉ B ∪ D.image p := by
    intro z
    rcases mem_union.mp ((mem_union.mp (safe z)).resolve_left l) with a|a
    · exact free (by rwa [←s.resolve_right (fun b => b.1 (by
        obtain ⟨j,mj,eq⟩ := mem_image.mp a
        exact eq ▸ (ext j mj).2.2.1))])
    obtain ⟨lo,b⟩ := mem_filter.mp a
    have u := s.resolve_left (fun e => mem_compl.mp lo (e.symm ▸ h))
    exact free ((mem_union.mp (b (zone69.mpr ⟨u.2,h⟩))).resolve_left (fun m => t (mem_union_left _ m)))
  have nf : f i ∉ B := fun m => out (mem_union_left _ m)
  have ng : g i ∉ B := by
    intro b
    rcases mem_union.mp ((mem_union.mp (safe (mem_union_left _ b))).resolve_left t) with a|a
    · exact free a
    exact mem_compl.mp (mem_filter.mp a).1 h
  exact ⟨⟨adj,fun m => nf ((mem_union.mp m).resolve_left (fun a => l (mem_union_left _ a))),
    h,fun m => ng ((mem_union.mp m).resolve_left (fun a => t (mem_union_left _ a))),s⟩,
    fun m => out (mem_union_right _ m)⟩
end LKS.Round81

end
section

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80
namespace LKS.Round81
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q R B A C U V X Y F : Finset (Fin n)} {x y z u v w e : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α] {r f g : α → Fin n} {D : Finset α}

theorem small81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (ym : y ∈ Q) (close : zone62 G H y ⊆ Q) :
    14 ≤ (zone62 G Hᶜ y).card ∧ (trap70 G H Q).card ≤ 8 := by
  have s : y ∈ shut70 G H Q := mem_filter.mpr ⟨ym,close⟩
  have q := minHigh75 mi eq
  have e := bound75 mi eq qh (by omega) ⟨_,s⟩
  have t := card_pos.mpr (show (shut70 G H Q).Nonempty from ⟨_,s⟩)
  have b := grp69 _ ym close
  have a := Nine.splitDegree G H y
  have h := (mem_filter.mp (eq ▸ qh ym : y ∈ high G k)).2
  change 14 ≤ degIn G Hᶜ y ∧ _
  omega

theorem terminal81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (ym : y ∈ Q) (size : (A ∪ B).card ≤ 5)
    (a : Cage80 G H (insert u Q) A {y}) (b : Cage80 G H (insert v Q) B {y}) :
    u=v := by
  by_contra no
  have meet (S : Finset (Fin n)) (i : S ⊆ insert u Q) (j : S ⊆ insert v Q) : S ⊆ Q := by
    intro w m
    by_contra h
    exact no (((mem_insert.mp (i m)).resolve_right h).symm.trans
      ((mem_insert.mp (j m)).resolve_right h))
  have m := mem_singleton_self y
  obtain ⟨l,t⟩ := small81 mi eq hk qh qc ym (meet _ (mem_filter.mp (a.shut m)).2
    (mem_filter.mp (b.shut m)).2)
  have z : zone62 G Hᶜ y ⊆ (A ∪ B) ∪ trap70 G H Q := by
    intro i j
    by_cases h : i ∈ A ∪ B
    · exact mem_union_left _ h
    have p := (mem_union.mp (a.near y m j)).resolve_left (fun x => h (mem_union_left _ x))
    have q := (mem_union.mp (b.near y m j)).resolve_left (fun x => h (mem_union_right _ x))
    exact mem_union_right _ (mem_filter.mpr ⟨(zone69.mp j).2,meet _ (mem_filter.mp p).2
      (mem_filter.mp q).2⟩)
  have := (card_le_card z).trans (card_union_le _ _)
  omega

theorem touch81 (mi : Reduced75 T G) (eq : H=high G k) (fr : F ⊆ trap70 G H R)
    (xs : X ⊆ R) (sz : 2*(R.card-X.card) ≤ F.card+(2*H.card-n)) (ne : F.Nonempty) :
    ∃ w ∈ F, ∃ t ∈ X, G.Adj w t := by
  by_contra! no
  subst H
  have e := expand75 mi F ne (fr.trans (filter_subset _ _))
  have h : highNeighbors G k F ⊆ R \ X := by
    intro v m
    obtain ⟨vh,w,wf,wv⟩ := mem_filter.mp m
    exact mem_sdiff.mpr ⟨(mem_filter.mp (fr wf)).2 (zone69.mpr ⟨wv,vh⟩),fun p => no w wf v p wv⟩
  have := card_le_card h
  rw [card_sdiff_of_subset xs] at this
  omega

theorem wall81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qc : Q.card=5) (bc : B.card ≤ 4) (vn : v ∉ Q)
    (a : Cage80 G H (insert v Q) B {y}) :
    9 ≤ (zone62 G Hᶜ y \ B).card ∧
    3+(2*H.card-n) ≤ ((zone62 G Hᶜ y ∩ B) \ trap70 G H (insert v Q)).card ∧
    (∀ p ∈ insert v Q, (∀ w ∈ zone62 G Hᶜ y \ B, ¬G.Adj w p) →
      2*H.card-n=0 ∧ (zone62 G Hᶜ y \ B).card=9 ∧ B.card=4 ∧ B ⊆ zone62 G Hᶜ y ∧
      G.degree y=18 ∧ degIn G H y=5) := by
  have m := mem_singleton_self y
  have hh := minHigh75 mi eq
  have rc := card_insert_of_notMem vn
  have c := a.localCost mi eq (by omega) m
  have sh := card_pos.mpr (show (shut70 G H (insert v Q)).Nonempty from ⟨_,a.shut m⟩)
  have g := (a.degree eq m).1
  have t := card_sdiff_add_card_inter (zone62 G Hᶜ y) B
  have sub : zone62 G Hᶜ y ∩ B ⊆ B := inter_subset_right
  have l := card_le_card sub
  refine ⟨by omega,by omega,?_⟩
  intro p pm no
  have f : zone62 G Hᶜ y \ B ⊆ trap70 G H (insert v Q) :=
    fun _ h => (mem_union.mp (a.near _ m (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
  have u : (zone62 G Hᶜ y \ B).card+(2*H.card-n) < 2*((insert v Q).card-({p} : Finset _).card) := by
    by_contra! w
    obtain ⟨z,h,i,b,j⟩ := touch81 mi eq f (singleton_subset_iff.mpr pm) w (card_pos.mp (by omega))
    exact no z h (mem_singleton.mp b ▸ j)
  rw [card_singleton] at u
  have highy := (mem_filter.mp (eq ▸ a.subHigh (mem_filter.mp (a.shut m)).1 : y ∈ high G k)).2
  have k0 := grp69 _ (mem_filter.mp (a.shut m)).1 (mem_filter.mp (a.shut m)).2
  have t0 := Nine.splitDegree G H y
  have d : (zone62 G Hᶜ y).card=degIn G Hᶜ y := rfl
  have e := eq_of_subset_of_card_le sub (by omega)
  exact ⟨by omega,by omega,by omega,fun _ h => (mem_inter.mp (e.symm ▸ h : _ ∈ zone62 G Hᶜ y ∩ B)).1,
    by omega,by omega⟩
end LKS.Round81

end
section

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80
namespace LKS.Round81
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q R B A C U V X Y F : Finset (Fin n)} {x y z u v w e : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α] {r f g : α → Fin n} {D : Finset α}

theorem extra81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (ym : y ∈ Q)
    (bc : B.card ≤ 4) (bl : B ⊆ Hᶜ) (vn : v ∉ Q)
    (a : Cage80 G H (insert v Q) B {y}) (wl : w ∈ Hᶜ) :
    ∃ t, Offer57 G H (Q ∪ insert w B) y t v ∧
      (t=v ∨ t ∈ trap70 G H (insert v Q)) := by
  have vh := a.subHigh (mem_insert_self _ _)
  have vo : v ∉ Q ∪ insert w B := by
    intro m
    exact mem_compl.mp (insert_subset wl bl ((mem_union.mp m).resolve_left vn)) vh
  by_cases h : G.Adj y v
  · exact ⟨v,⟨h,vo,vh,vo,.inl rfl⟩,.inl rfl⟩
  have m := mem_singleton_self y
  have s : zone62 G H y ⊆ Q := by
    intro i g
    exact (mem_insert.mp ((mem_filter.mp (a.shut m)).2 g)).resolve_left
      (fun t => h (t ▸ (zone69.mp g).1))
  obtain ⟨l,t⟩ := small81 mi eq hk qh qc ym s
  have ex : ¬zone62 G Hᶜ y ⊆ insert w B ∪ trap70 G H Q := by
    intro sub
    have := (card_le_card sub).trans (card_union_le _ _)
    have := card_insert_le w B
    omega
  obtain ⟨p,hp,out⟩ := not_subset.mp ex
  obtain ⟨adj,low⟩ := zone69.mp hp
  have nt : p ∉ insert w B := fun g => out (mem_union_left _ g)
  have pr := (mem_union.mp (a.near _ m hp)).resolve_left (fun g => nt (mem_insert_of_mem g))
  have av : G.Adj p v := by
    by_contra no
    apply out
    refine mem_union_right _ (mem_filter.mpr ⟨low,?_⟩)
    intro i g
    exact (mem_insert.mp ((mem_filter.mp pr).2 g)).resolve_left
      (fun t => no (t ▸ (zone69.mp g).1))
  exact ⟨p,⟨adj,fun z => mem_compl.mp low (qh ((mem_union.mp z).resolve_right nt)),
    vh,vo,.inr ⟨mem_compl.mp low,av⟩⟩,.inr pr⟩

theorem exchange81 {i j : α} (ne : i ≠ j) (ri : r i=y) (rj : r j=y)
    (rest : ∀ l, l ≠ i → l ≠ j → r l=x)
    (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (ym : y ∈ Q)
    (bc : B.card ≤ 4) (bl : B ⊆ Hᶜ) (vn : v ∉ Q)
    (a : Cage80 G H (insert v Q) B {y})
    (gift : Pack69 G H (Q ∪ B) (fun _ : α => x))
    (em : e ∈ B) (ea : G.Adj y e) (esc : e ∉ trap70 G H (insert v Q))
    (wf : w ∈ zone62 G Hᶜ y \ B) (sub : A ⊆ insert w B) (out : e ∉ A) :
    Pack69 G H (Q ∪ A) r := by
  have wt := (mem_union.mp (a.near _ (mem_singleton_self _) (mem_sdiff.mp wf).1)).resolve_left
    (mem_sdiff.mp wf).2
  have el := bl em
  have no : ¬zone62 G H e ⊆ insert v Q := fun l => esc (mem_filter.mpr ⟨el,l⟩)
  obtain ⟨u,eu,uo⟩ := not_subset.mp no
  obtain ⟨adj,uh⟩ := zone69.mp eu
  have uv : u ≠ v := fun h => uo (mem_insert.mpr (.inl h))
  have al : A ⊆ Hᶜ := sub.trans (insert_subset (mem_filter.mp wt).1 bl)
  have first : Offer57 G H (Q ∪ A) y e u :=
    ⟨ea,fun h => mem_compl.mp el (qh ((mem_union.mp h).resolve_right out)),uh,
    fun h => uo (mem_insert_of_mem ((mem_union.mp h).resolve_right
      (fun z => mem_compl.mp (al z) uh))),.inr ⟨mem_compl.mp el,adj⟩⟩
  obtain ⟨t,o,tr⟩ := extra81 mi eq hk qh qc ym bc bl vn a (mem_filter.mp wt).1
  have ss := union_subset_union (Subset.refl Q) sub
  have second : Offer57 G H (Q ∪ A) y t v := ⟨o.1,fun m => o.2.1 (ss m),o.2.2.1,
    fun m => o.2.2.2.1 (ss m),o.2.2.2.2⟩
  have et : e ≠ t := fun h => o.2.1 (mem_union_right _ (mem_insert_of_mem (h ▸ em)))
  let p := fun l => if l=i then e else t
  let q := fun l => if l=i then u else v
  have pi : Set.InjOn p (↑({i,j} : Finset α)) := by
    simp only [Set.InjOn,mem_coe,mem_insert,mem_singleton]
    rintro _ (rfl|rfl) _ (rfl|rfl) <;> simp [p,ne.symm,et,et.symm]
  have qi : Set.InjOn q (↑({i,j} : Finset α)) := by
    simp only [Set.InjOn,mem_coe,mem_insert,mem_singleton]
    rintro _ (rfl|rfl) _ (rfl|rfl) <;> simp [q,ne.symm,uv,uv.symm]
  refine absorb81 (D:={i,j}) ?_ p q pi qi ?_ gift ?_
  · intro l g
    exact rest l (fun h => g (by simp [h])) (fun h => g (by simp [h]))
  · intro l h
    rcases mem_insert.mp h with h|h
    · simpa [h,p,q,ri] using first
    simpa [mem_singleton.mp h,p,q,ne.symm,rj] using second
  have vm : v ∈ ({i,j} : Finset α).image q := mem_image.mpr ⟨j,by simp,by simp [q,ne.symm]⟩
  have inc : trap70 G H (insert v Q) ⊆ trap70 G H (Q ∪ ({i,j} : Finset α).image q) := by
    intro l h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans
      (insert_subset (mem_union_right _ vm) subset_union_left)⟩
  apply union_subset
  · exact sub.trans (insert_subset (mem_union_right _ (mem_union_right _ (inc wt)))
      (Subset.trans subset_union_right subset_union_left))
  apply image_subset_iff.mpr
  intro l _
  unfold p
  split
  · exact mem_union_left _ (mem_union_right _ em)
  apply mem_union_right
  rcases tr with h|h
  · exact mem_union_left _ (h.symm ▸ vm)
  exact mem_union_right _ (inc h)
end LKS.Round81

end
section

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80
namespace LKS.Round81
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q R B A C U V X Y F : Finset (Fin n)} {x y z u v w e : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α] {r f g : α → Fin n} {D : Finset α}

theorem escape81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (a : Cage80 G H R B X) (rc : R.card=6) (xc : X.card=3)
    (tc : (trap70 G H R).card=8) (bc : B.card=5) (bl : B ⊆ Hᶜ)
    (dis : Disjoint B (trap70 G H R)) :
    3 ≤ ((B.biUnion (zone62 G H)) \ R).card := by
  let S := R ∪ B.biUnion (zone62 G H)
  have rs : R ⊆ S := subset_union_left
  have sh : S ⊆ H := by
    refine union_subset a.subHigh ?_
    intro i m
    obtain ⟨j,_,g⟩ := mem_biUnion.mp m
    exact (zone69.mp g).2
  have t : B ∪ trap70 G H R ⊆ trap70 G H S := by
    intro i m
    rcases mem_union.mp m with h|h
    · exact mem_filter.mpr ⟨bl h,fun _ u => mem_union_right _ (mem_biUnion.mpr ⟨_,h,u⟩)⟩
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans rs⟩
  by_contra! no
  have h := card_le_card t
  rw [card_union_of_disjoint dis] at h
  have sm : S.card ≤ 8 := by
    unfold S
    rw [union_comm]
    have := card_sdiff_add_card (B.biUnion (zone62 G H)) R
    omega
  have := minHigh75 mi eq
  have := (a.mono rs sh).bound mi eq (by omega) (card_pos.mp (by omega))
  omega

omit [Fintype α] in
theorem sharpThree81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ) (bc : B.card ≤ 2)
    (qr : ∀ i, r i ∈ Q) (s : Shortage69 G H (Q ∪ B) r D C V)
    (dc : D.card=3) (hc : (D.image r).card=3) :
    B.card=2 ∧ C=∅ ∧ V.card=2 ∧ (Q ∪ V).card=7 ∧ 2*H.card-n=0 ∧
    (trap70 G H (Q ∪ V)).card=10 ∧ Disjoint B (trap70 G H (Q ∪ V)) ∧
    ∀ i ∈ D, insert (r i) (zone62 G H (r i))=Q ∪ V ∧
       zone62 G Hᶜ (r i)=B ∪ trap70 G H (Q ∪ V) := by
  have l := s.2.2.1
  have u := card_union_le Q V
  have t := minHigh75 mi eq
  have a := cage80 qh bl qr s
  have ne : (D.image r).Nonempty := card_pos.mp (by omega)
  have z := a.cost mi eq (by omega) ne
  have w := card_union_le B C
  have ce : C=∅ := card_eq_zero.mp (by omega)
  rw [ce,union_empty] at a
  obtain ⟨_,j,dis,each⟩ := a.sharp mi eq (by omega) ne (by omega)
  exact ⟨by omega,ce,by omega,by omega,by omega,by omega,dis,
    fun i m => (each _ (mem_image_of_mem _ m)).2⟩

theorem three81 (d : ∀ i, i ∉ D → r i=x)
    (dc : D.card=3) (vc : V.card=2) (dis : Disjoint V Q)
    (qh : Q ⊆ H) (vh : V ⊆ H) (bl : B ⊆ Hᶜ) (qr : ∀ i, r i ∈ Q)
    (each : ∀ i ∈ D, insert (r i) (zone62 G H (r i))=Q ∪ V ∧
       zone62 G Hᶜ (r i)=B ∪ trap70 G H (Q ∪ V))
    (gift : Pack69 G H (Q ∪ B) (fun _ : α => x))
    (em : e ∈ B) (esc : e ∉ trap70 G H (Q ∪ V))
    (wt : w ∈ trap70 G H (Q ∪ V)) (sub : A ⊆ insert w B) (out : e ∉ A) :
    Pack69 G H (Q ∪ A) r := by
  have el := bl em
  have no : ¬zone62 G H e ⊆ Q ∪ V := fun h => esc (mem_filter.mpr ⟨el,h⟩)
  obtain ⟨u,eu,uo⟩ := not_subset.mp no
  obtain ⟨adj,uh⟩ := zone69.mp eu
  have uv : u ∉ V := fun m => uo (mem_union_right _ m)
  have al : A ⊆ Hᶜ := sub.trans (insert_subset (mem_filter.mp wt).1 bl)
  have size : D.card=(insert u V).card := by rw [card_insert_of_notMem uv];omega
  let a : ↥D ≃ ↥(insert u V) := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using size)
  let q := fun i => if h : i ∈ D then (a ⟨i,h⟩).val else u
  let p := fun i => if q i=u then e else q i
  have qm (i) (m : i ∈ D) : q i ∈ insert u V := by
    simp only [q,dif_pos m]
    exact (a ⟨i,m⟩).property
  have qi : Set.InjOn q D := by
    intro i hi j hj l
    change i ∈ D at hi
    change j ∈ D at hj
    simp only [q,dif_pos hi,dif_pos hj] at l
    exact congrArg Subtype.val (a.injective (Subtype.ext l))
  have im : D.image q=insert u V := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr qm)
    rw [card_image_of_injOn qi,size]
  have highq (i) (m : i ∈ D) : q i ∈ H := insert_subset uh vh (qm i m)
  have pi : Set.InjOn p D := by
    intro i hi j hj l
    apply qi hi hj
    unfold p at l
    split at l <;> split at l
    · exact ‹q i=u›.trans ‹q j=u›.symm
    · exact (mem_compl.mp el (l.symm ▸ highq j hj)).elim
    · exact (mem_compl.mp el (l ▸ highq i hi)).elim
    exact l
  refine absorb81 d p q pi qi ?_ gift ?_
  · intro i m
    have qo : q i ∉ Q := by
      intro h
      exact (mem_insert.mp (qm i m)).elim (fun g => uo (mem_union_left _ (g ▸ h)))
        (fun g => disjoint_left.mp dis g h)
    have lo : q i ∉ Q ∪ A := fun h => mem_compl.mp (al ((mem_union.mp h).resolve_left qo)) (highq i m)
    unfold p
    split
    next l =>
      have ea : e ∈ zone62 G Hᶜ (r i) := by rw [(each i m).2];exact mem_union_left _ em
      exact ⟨(zone69.mp ea).1,fun h => mem_compl.mp el (qh ((mem_union.mp h).resolve_right out)),
        highq i m,lo,.inr ⟨mem_compl.mp el,l.symm ▸ adj⟩⟩
    next l =>
      have a0 : q i ∈ insert (r i) (zone62 G H (r i)) := by
        rw [(each i m).1]
        exact mem_union_right _ ((mem_insert.mp (qm i m)).resolve_left l)
      exact ⟨(zone69.mp ((mem_insert.mp a0).resolve_left (fun h => qo (h.symm ▸ qr i)))).1,
        lo,highq i m,lo,.inl rfl⟩
  rw [im]
  have tw : w ∈ trap70 G H (Q ∪ insert u V) := mem_filter.mpr ⟨(mem_filter.mp wt).1,
    (mem_filter.mp wt).2.trans (union_subset_union (Subset.refl _) (subset_insert _ _))⟩
  refine union_subset (sub.trans (insert_subset (mem_union_right _ (mem_union_right _ tw))
    (Subset.trans subset_union_right subset_union_left))) (image_subset_iff.mpr ?_)
  intro i m
  unfold p
  split
  · exact mem_union_left _ (mem_union_right _ em)
  exact mem_union_right _ (mem_union_left _ (qm i m))
end LKS.Round81

end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80
namespace LKS.Round81
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q R B A C U V X Y F : Finset (Fin n)} {x y z u v w e : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α] {r f g : α → Fin n} {D : Finset α}

theorem jointBox81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (rc : R.card=7) (ac : A.card=7) (pr : x ∈ R) (pa : x ∈ A)
    (bc : B.card ≤ 3)
    (a : Cage80 G H R B {y}) (b : Cage80 G H A C {y})
    (q : ∀ u ∈ C, G.Adj u x)
    (no : ∀ u ∈ zone62 G Hᶜ y, G.Adj u x → u ∈ B) : R=A := by
  by_contra h
  let S := R ∩ A
  have sh : S ⊆ H := inter_subset_left.trans a.subHigh
  have sc : S.card ≤ 6 := by
    have le : S.card ≤ R.card := card_le_card inter_subset_left
    by_contra! gt
    have s : S=R := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact h (s.symm.trans (eq_of_subset_of_card_le inter_subset_right (by omega)))
  have cage : Cage80 G H S B {y} := by
    refine ⟨sh,?_,?_⟩
    · intro i m
      have u := mem_filter.mp (a.shut m)
      have v := mem_filter.mp (b.shut m)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨u.1,v.1⟩,subset_inter u.2 v.2⟩
    intro i m w g
    obtain rfl := mem_singleton.mp m
    by_cases z : w ∈ B
    · exact mem_union_left _ z
    have t := mem_filter.mp ((mem_union.mp (a.near _ m g)).resolve_left z)
    have s := mem_filter.mp ((mem_union.mp (b.near _ m g)).resolve_left (fun f => z (no _ g (q _ f))))
    exact mem_union_right _ (mem_filter.mpr ⟨t.1,subset_inter t.2 s.2⟩)
  have f : zone62 G Hᶜ y \ B ⊆ trap70 G H S := by
    intro w m
    exact (mem_union.mp (cage.near _ (mem_singleton_self y) (mem_sdiff.mp m).1)).resolve_left
      (mem_sdiff.mp m).2
  have t := card_sdiff_add_card_inter (zone62 G Hᶜ y) B
  have l : (zone62 G Hᶜ y ∩ B).card ≤ B.card := card_le_card inter_subset_right
  have := (cage.degree eq (mem_singleton_self y)).1
  have z := card_singleton x
  obtain ⟨w,m,i,bx,u⟩ := touch81 mi eq f (singleton_subset_iff.mpr (mem_inter.mpr ⟨pr,pa⟩ :
    x ∈ S)) (by omega) (card_pos.mp (by omega))
  exact (mem_sdiff.mp m).2 (no _ (mem_sdiff.mp m).1 (mem_singleton.mp bx ▸ u))

theorem fourLeaves81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (rc : R.card=7) (yc : 4 ≤ Y.card)
    (data : ∀ i ∈ Y, ∃ D : Finset (Fin n), D.card ≤ 3 ∧ Cage80 G H R D {i}) :
    Y.card=4 ∧ (trap70 G H R).card=9 ∧ 2*H.card-n=0 ∧
    ∀ i ∈ Y, ∀ D : Finset (Fin n), D.card ≤ 3 → Cage80 G H R D {i} →
      Disjoint D (trap70 G H R) ∧ insert i (zone62 G H i)=R ∧
      zone62 G Hᶜ i=D ∪ trap70 G H R := by
  have ys : Y ⊆ shut70 G H R := by
    intro i m
    obtain ⟨_,_,a⟩ := data i m
    exact a.shut (mem_singleton_self i)
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨D,dc,a⟩ := data i m
  have sz := minHigh75 mi eq
  have h := bound75 mi eq a.subHigh (by omega) ⟨i,ys m⟩
  have l := card_le_card ys
  have g := a.degree eq (mem_singleton_self i)
  refine ⟨by omega,by omega,by omega,?_⟩
  intro j _ E ec b
  have d := card_union_add_card_inter E (trap70 G H R)
  have c := card_le_card (b.near j (mem_singleton_self j))
  obtain ⟨jr,jh⟩ := mem_filter.mp (b.shut (mem_singleton_self j))
  have u := (mem_filter.mp (eq ▸ b.subHigh jr : j ∈ high G k)).2
  have v := Nine.splitDegree G H j
  have w : (zone62 G Hᶜ j).card=degIn G Hᶜ j := rfl
  have z := grp69 _ jr jh
  have zh : (zone62 G H j).card=degIn G H j := rfl
  refine ⟨disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)),
    eq_of_subset_of_card_le (insert_subset jr jh) ?_,
    eq_of_subset_of_card_le (b.near _ (mem_singleton_self j)) (by omega)⟩
  rw [card_insert_of_notMem (fun m => G.loopless.irrefl _ (zone69.mp m).1)]
  omega

theorem chain81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (ym : y ∈ Q)
    (b : ℕ → Finset (Fin n)) (v : ℕ → Fin n) (t : ℕ)
    (live : ∀ i ≤ t, Cage80 G H (insert (v i) Q) (b i) {y})
    (step : ∀ i < t, (b i ∪ b (i+1)).card ≤ 5) : v 0=v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (ih (fun i l => live i (by omega)) (fun i l => step i (by omega))).trans
      (terminal81 mi eq hk qh qc ym (step t (by omega)) (live _ (by omega)) (live _ le_rfl))

omit [Fintype α] in
theorem scaleCut81 (mi : Reduced75 T G) (eq : H=high G k)
    (qh : Q ⊆ H) (bl : B ⊆ Hᶜ) (qr : ∀ i, r i ∈ Q)
    (s : Shortage69 G H (Q ∪ B) r D C V) (sm : 2*(Q.card+D.card) ≤ k+2) :
    k+2+(2*H.card-n)+(D.image r).card ≤ 3*Q.card+B.card+C.card+3*V.card ∧
    ∀ x ∈ D.image r, ∀ y ∈ D.image r,
      2*k+3+(D.image r).card+(2*H.card-n) ≤
        4*Q.card+B.card+C.card+4*V.card+(zone62 G Hᶜ x ∩ zone62 G Hᶜ y).card := by
  have a := cage80 qh bl qr s
  have l := s.2.2.1
  have u := card_union_le Q V
  have v := card_union_le B C
  have hh := minHigh75 mi eq
  have small : (Q ∪ V).card < H.card := by omega
  have ne : (D.image r).Nonempty := (card_pos.mp (show 0 < D.card by omega)).image r
  have t := a.bound mi eq small ne
  refine ⟨by have := a.cost mi eq small ne; omega,?_⟩
  intro i m j l
  have := a.common eq m l
  omega

theorem scalePack81 (mi : Reduced75 T G) (eq : H=high G k)
    (qh : Q ⊆ H) (bl : B ⊆ Hᶜ) (qr : ∀ i, r i ∈ Q)
    (gift : Pack69 G H (Q ∪ B) (fun _ : α => x))
    {t : ℕ} (ext : (univ.filter fun i => r i ≠ x).card ≤ t)
    (size : 2*(Q.card+t) ≤ k+2)
    (tight : 3*Q.card+B.card+3*t ≤ k+5+(2*H.card-n) ∨
      Injective r ∧ 3*Q.card+B.card+2*t < k+5+(2*H.card-n)) : Pack69 G H (Q ∪ B) r := by
  by_contra bad
  obtain ⟨D,C,Z,s⟩ := (shortage69 _).mp bad
  have dc := (card_le_card (avoid80 s gift)).trans ext
  have a := (scaleCut81 mi eq qh bl qr s (by omega)).1
  have l := s.2.2.1
  have ne := card_pos.mpr ((card_pos.mp (show 0 < D.card by omega)).image r)
  rcases tight with g|⟨i,g⟩
  · omega
  rw [card_image_of_injective _ i] at a
  omega

end LKS.Round81
end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80
namespace LKS.Round81
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q R B A C U V X Y F : Finset (Fin n)} {x y z u v w e : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α] {r f g : α → Fin n} {D : Finset α}

omit [DecidableRel G.Adj] [Fintype α] in
theorem reroute81 {i : α} (pi : x ∈ Q) (xh : x ∈ H)
    (out : x ∉ B) (edge : G.Adj (r i) x) (gi : g i=v)
    (fi : Injective f) (ii : Injective g)
    (old : ∀ j, Offer57 G H (Q ∪ B) (r j) (f j) (g j)) :
    Pack69 G H (insert v (Q.erase x) ∪ B) r := by
  let h (p : α → Fin n) := fun j => if j=i then x else p j
  have inj (p : α → Fin n) (ip : Injective p) (np : ∀ j, p j ∉ Q ∪ B) : Injective (h p) := by
    intro j l e
    unfold h at e
    split at e <;> split at e
    · exact (‹j=i›).trans (‹l=i›.symm)
    · exact (np l (mem_union_left _ (e ▸ pi))).elim
    · exact (np j (mem_union_left _ (e.symm ▸ pi))).elim
    exact ip e
  have nt := (old i).2.2.2.1
  rw [gi] at nt
  have xv : x ≠ v := fun e => nt (mem_union_left _ (e ▸ pi))
  refine ⟨h f,h g,inj f fi (fun j => (old j).2.1),inj g ii (fun j => (old j).2.2.2.1),?_⟩
  intro j
  by_cases e : j=i
  · subst j
    have a : x ∉ insert v (Q.erase x) ∪ B := by simp [xv,out]
    simp only [h,if_pos rfl]
    exact ⟨edge,a,xh,a,Or.inl rfl⟩
  simp only [h,if_neg e]
  obtain ⟨ad,l,u,q,b⟩ := old j
  have gv : g j ≠ v := fun z => e (ii (z.trans gi.symm))
  have fv : f j ≠ v := by
    intro z
    rcases b with a|a
    · exact gv (a.symm.trans z)
    exact a.1 (z.symm ▸ (gi ▸ (old i).2.2.1 : v ∈ H))
  have step (p : Fin n) (m : p ∉ Q ∪ B) (ne : p ≠ v) : p ∉ insert v (Q.erase x) ∪ B := by
    intro o
    rcases mem_union.mp o with z|z
    · exact m (mem_union_left _ (mem_erase.mp ((mem_insert.mp z).resolve_left ne)).2)
    exact m (mem_union_right _ z)
  exact ⟨ad,step _ l fv,u,step _ q gv,b⟩

theorem leaf81 {i j : α} (ne : i ≠ j) (ri : r i=y) (rj : r j=y)
    (rest : ∀ l, l ≠ i → l ≠ j → r l=x)
    (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (ym : y ∈ Q)
    (bc : B.card ≤ 4) (bl : B ⊆ Hᶜ) (vn : v ∉ Q)
    (a : Cage80 G H (insert v Q) B {y})
    (gift : Pack69 G H (Q ∪ B) (fun _ : α => x))
    (em : e ∈ B) (ea : G.Adj y e) (esc : e ∉ trap70 G H (insert v Q))
    (wf : w ∈ zone62 G Hᶜ y \ B) {p : Fin n} (pq : p ∈ Q) (yp : G.Adj y p) :
    Pack69 G H (insert v (Q.erase p) ∪ insert w (B.erase e)) r := by
  let A := insert w (B.erase e)
  have we : w ≠ e := fun l => (mem_sdiff.mp wf).2 (l.symm ▸ em)
  have old := exchange81 ne ri rj rest mi eq hk qh qc ym bc bl vn a gift em ea esc wf
    (show A ⊆ insert w B from insert_subset_insert w (erase_subset _ _))
    (by simp [A,Ne.symm we])
  obtain ⟨f,g,fi,gi,o⟩ := old
  have pn : p ∉ A := by
    intro l
    have h : A ⊆ Hᶜ := insert_subset (zone69.mp (mem_sdiff.mp wf).1).2 ((erase_subset _ _).trans bl)
    exact mem_compl.mp (h l) (qh pq)
  have caseY (l) (m : r l=y) (z : f l ≠ e) : Pack69 G H (insert v (Q.erase p) ∪ A) r := by
    obtain ⟨ad,nf,gh,ng,step⟩ := o l
    rw [m] at ad
    have t : g l ∈ insert v Q := by
      rcases step with d|⟨low,adj⟩
      · exact (mem_filter.mp (a.shut (mem_singleton_self _))).2
          (zone69.mpr ⟨d ▸ ad,gh⟩)
      have tr := (mem_union.mp (a.near _ (mem_singleton_self _) (zone69.mpr
        ⟨ad,mem_compl.mpr low⟩))).resolve_left (fun b =>
        nf (mem_union_right _ (mem_insert_of_mem (mem_erase.mpr ⟨z,b⟩))))
      exact (mem_filter.mp tr).2 (zone69.mpr ⟨adj,gh⟩)
    have gv := (mem_insert.mp t).resolve_right (fun h => ng (mem_union_left _ h))
    exact reroute81 pq (qh pq) pn (m.symm ▸ yp) gv fi gi o
  by_cases s : f i=e
  · exact caseY j rj (fun l => ne (fi (s.trans l.symm)))
  exact caseY i ri s

omit [Fintype α] in
theorem pairCut81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ) (bc : B.card ≤ 4)
    (qr : ∀ i, r i ∈ Q) (s : Shortage69 G H (Q ∪ B) r D C V)
    (dc : D.card=2) (hc : (D.image r).card=2) :
    B.card=4 ∧ Duo80 G H Q B (D.image r) := by
  obtain ⟨_,u,_⟩ := survive80 mi eq hk qh qc bl bc qr s (by omega)
  obtain ⟨rfl,zc,l⟩ := u dc
  have a := cage80 qh bl qr s
  rw [union_empty] at a
  have hh := minHigh75 mi eq
  have rs := card_union_le Q V
  have ne : (D.image r).Nonempty := card_pos.mp (by omega)
  have sm : (Q ∪ V).card < H.card := by omega
  have t := a.cost mi eq sm ne
  obtain ⟨sh,f,b,g⟩ := a.sharp mi eq sm ne (by omega)
  exact ⟨by omega,hc,Q ∪ V,subset_union_left,by omega,a.subHigh,sh,by omega,b,
    fun i m => ⟨(g i m).2.1,(g i m).2.2⟩⟩

theorem weak81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ) (bc : B.card ≤ 4)
    (qr : ∀ i, r i ∈ Q) (gift : Pack69 G H (Q ∪ B) (fun _ : α => x))
    (sm : (univ.filter fun i => r i ≠ x).card ≤ 2)
    (same : ∀ i, r i ≠ x → r i=y)
    (bad : ¬Pack69 G H (Q ∪ B) r) :
    ∃ v ∈ H, v ∉ Q ∧ Cage80 G H (insert v Q) B {y} := by
  obtain ⟨P,A,U,s⟩ := (shortage69 _).mp bad
  have t := clean80 s
  have sub := avoid80 t gift
  have d := (card_le_card sub).trans sm
  obtain ⟨l,u,_⟩ := survive80 mi eq hk qh qc bl bc qr t (by omega)
  obtain ⟨e,z,_⟩ := u (by omega)
  obtain ⟨v,m⟩ := card_eq_one.mp z
  have vm : v ∈ U \ Q := m.symm ▸ mem_singleton_self v
  have b : P.image r={y} := by
    apply eq_singleton_iff_unique_mem.mpr
    obtain ⟨i,h⟩ := card_pos.mp (show 0 < P.card by omega)
    refine ⟨mem_image.mpr ⟨i,h,same i (mem_filter.mp (sub h)).2⟩,?_⟩
    intro w o
    obtain ⟨j,g,rfl⟩ := mem_image.mp o
    exact same j (mem_filter.mp (sub g)).2
  have a := cage80 qh bl qr t
  rw [b,e,union_empty,m,union_singleton] at a
  exact ⟨v,t.2.1 vm,(mem_sdiff.mp vm).2,a⟩

theorem drop81 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ) (bc : B.card ≤ 4)
    (qr : ∀ i, r i ∈ Q) (gift : Pack69 G H (Q ∪ B) (fun _ : α => x))
    (sm : (univ.filter fun i => r i ≠ x).card ≤ 2)
    (same : ∀ i, r i ≠ x → r i=y)
    (a : Cage80 G H (insert v Q) A {y}) (size : (A ∪ B).card ≤ 5)
    (ym : y ∈ Q) (em : e ∈ zone62 G Hᶜ y) (out : e ∉ B)
    (esc : e ∉ trap70 G H (insert v Q)) : Pack69 G H (Q ∪ B) r := by
  by_contra bad
  obtain ⟨u,_,_,b⟩ := weak81 mi eq hk qh qc bl bc qr gift sm same bad
  obtain rfl := terminal81 mi eq hk qh qc ym size a b
  exact esc ((mem_union.mp (b.near _ (mem_singleton_self y) em)).resolve_left out)

theorem scaleTerminal81 (mi : Reduced75 T G) (eq : H=high G k)
    (qh : Q ⊆ H) (ym : y ∈ Q) (proper : 2*Q.card ≤ k)
    (size : 3*Q.card+(A ∪ B).card < k+3+(2*H.card-n))
    (a : Cage80 G H (insert u Q) A {y}) (b : Cage80 G H (insert v Q) B {y}) :
    u=v := by
  by_contra no
  have meet (S : Finset (Fin n)) (i : S ⊆ insert u Q) (j : S ⊆ insert v Q) : S ⊆ Q := by
    intro w m
    by_contra h
    exact no (((mem_insert.mp (i m)).resolve_right h).symm.trans
      ((mem_insert.mp (j m)).resolve_right h))
  have small := minHigh75 mi eq
  have c : Cage80 G H Q (A ∪ B) {y} := by
    refine ⟨qh,?_,?_⟩
    · intro i m
      exact mem_filter.mpr ⟨mem_singleton.mp m ▸ ym,meet _ (mem_filter.mp (a.shut m)).2
        (mem_filter.mp (b.shut m)).2⟩
    intro l m i j
    by_cases h : i ∈ A ∪ B
    · exact mem_union_left _ h
    have p := (mem_union.mp (a.near l m j)).resolve_left (fun x => h (mem_union_left _ x))
    have q := (mem_union.mp (b.near l m j)).resolve_left (fun x => h (mem_union_right _ x))
    exact mem_union_right _ (mem_filter.mpr ⟨(zone69.mp j).2,meet _ (mem_filter.mp p).2
      (mem_filter.mp q).2⟩)
  have l := c.cost mi eq (by omega) (singleton_nonempty _)
  rw [card_singleton] at l
  omega

end LKS.Round81
end
