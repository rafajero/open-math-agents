import ForkEight78
import All77
import Mathlib.Logic.Equiv.Fintype
/- Loebl-Komlos-Sos. Five internal anchors. @rafajero with Codex.
   Extension of the local modules ForkEight78 and All77. Lean 4.33.1.
   Uses the deletion approach after @PhantasticUniverse.
   universal79 proves the 8+9 bipartition case with at least five leaves
   and degree at most two on the nine-side, for every positive host order.
   residual79 is a structural reduction only. No general LKS claim. -/
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

def shared79 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W : Finset (Fin n)) (x : Fin n) :=
  (G.neighborFinset x ∩ Hᶜ).filter fun u => 2 ≤ degIn G W u

theorem included79 : row G Hᶜ W x ⊆ shared79 G H W x := by
  intro u m
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_filter.mp (incident77 m).2.1).1⟩,
    (by decide : 2 ≤ 5).trans (incident77 m).2.2⟩

set_option maxHeartbeats 4000000 in
theorem sparse79 (mi : Reduced75 T G) (eq : H=high G k) (P : Hub78 G H W)
    (ws : W ⊆ H) (mx : x ∈ P.q) (hi : 16 ≤ G.degree x)
    (few : (shared79 G H W x).card ≤ 4) :
    Joint70 G H P.q (fun _ : Fin 3 => x) (rays78 G H P.a) := by
  let M := rays78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => filter_subset _ _
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',ray78 P i⟩)
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H P.q x v)
  by_contra! bad
  change Z.card+B.card < J.card+3 at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+2 := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ 2 := by omega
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
  let C := shared79 G H W x
  let R := J.biUnion M
  have rs : R ⊆ D := by
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have count := card_sdiff_add_card_eq_card rs
  have jr : J.card ≤ R.card := hall J
  let F := (G.neighborFinset x ∩ Hᶜ) \ (C ∪ (D \ R))
  have fs : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : 6 ≤ F.card := by
    have d : degIn G Hᶜ x ≤ F.card + (C ∪ (D \ R)).card := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have l := card_union_le C (D \ R)
    have := LKS.Nine.splitDegree G H x
    change C.card ≤ 4 at few
    omega
  have low : F ⊆ (high G k)ᶜ := by rw [← eq]; exact fs.trans inter_subset_right
  have big := expand75 mi F (card_pos.mp (by omega)) low
  have sub : highNeighbors G k F ⊆ insert x Z := by
    intro v hv
    obtain ⟨vh,u,m,ad⟩ := mem_filter.mp hv
    rw [←eq] at vh
    obtain ⟨ux,ul⟩ := mem_inter.mp (fs m)
    have one : degIn G W u < 2 := lt_of_not_ge fun le =>
      (mem_sdiff.mp m).2 (mem_union_left _ (mem_filter.mpr ⟨fs m,le⟩))
    have same (l r : Fin n) (a : G.Adj u l) (b : G.Adj u r) (ml : l ∈ W) (mr : r ∈ W) : l=r := by
      by_contra ne
      have sub : ({l,r} : Finset _) ⊆ G.neighborFinset u ∩ W :=
        insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr a,ml⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr b,mr⟩))
      exact one.not_ge ((by simp [ne] : 2 ≤ ({l,r} : Finset _).card).trans (card_le_card sub))
    by_cases vq : v ∈ P.q
    · exact mem_insert.mpr (.inl (same v x ad ((G.mem_neighborFinset _ _).mp ux).symm (P.sub vq) (P.sub mx)))
    refine mem_insert.mpr (.inr ?_)
    by_contra no
    have ub := out u v ⟨(G.mem_neighborFinset _ _).mp ux,fun h => mem_compl.mp ul (ws (P.sub h)),
      vh,vq,.inr ⟨mem_compl.mp ul,ad⟩⟩ no
    apply (mem_sdiff.mp m).2
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ub,ul⟩,?_⟩)
    intro mu
    obtain ⟨i,_,g⟩ := mem_biUnion.mp mu
    obtain ⟨_,l,r⟩ := mem_filter.mp g
    exact Fin.succ_ne_zero i (P.ai (same _ _ r l (P.ah _) (P.ah _)))
  have z := (card_le_card sub).trans (card_insert_le _ _)
  have e : Z.card ≤ E.card := card_le_card subset_union_left
  omega

def eligible79 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W : Finset (Fin n)) (x : Fin n) :=
  (shared79 G H W x).card ≤ 4 ∨ price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x)

set_option maxHeartbeats 3000000 in
theorem pair79 (ok : tight G Hᶜ W) (mx : x ∈ W)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x)) :
    ∃ y ∈ W, eligible79 G H W y ∧ ∃ t ∈ W, y ≠ t ∧ 4 ≤ (shared79 G H W t).card ∧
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
    exact fail ⟨v,(mem_filter.mp h).1,.inl ((mem_filter.mp h).2.trans (by decide)),t,tw,vt,
      by omega,u,m,back77 (incident77 m).2.1 (mem_inter.mpr ⟨ad,tw⟩)⟩
  obtain ⟨a,m⟩ := card_pos.mp ((by decide : 0 < 3).trans_le (rows77 ok mx))
  obtain ⟨t,tw,tm,ne⟩ := fresh78 m (by simp : ({x} : Finset _).card ≤ 4)
  have l : ¬ (shared79 G H W t).card ≤ 3 := fun sm => e ⟨t,mem_filter.mpr ⟨tw,sm⟩⟩
  exact ⟨x,mx,.inr cheap,t,tw,Ne.symm (by simpa using ne),by omega,a,m,tm⟩

end LKS.Round78

section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

def bridge79 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (a x y : Fin n) :=
  a ∉ H ∧ G.Adj a x ∧ G.Adj a y

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 4500000 in
theorem plant79 (mx : x ∈ W) (my : y ∈ W) (mz : z ∈ W) (mv : v ∈ W) (mw : w ∈ W)
    (xa : bridge79 G H a x y) (xb : bridge79 G H b x z)
    (xc : bridge79 G H c x v) (xd : bridge79 G H d x w)
    (h : x ≠ y ∧ x ≠ z ∧ x ≠ v ∧ x ≠ w ∧ y ≠ z ∧ y ≠ v ∧ y ≠ w ∧ z ≠ v ∧ z ≠ w ∧ v ≠ w)
    (t : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ∃ P : Hub78 G H W, P.a 0=x ∧ P.a 1=y ∧ P.a 2=z ∧ P.a 3=v ∧ P.a 4=w := by
  have la := xa.1
  have lb := xb.1
  have lc := xc.1
  have ld := xd.1
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  obtain ⟨t1,t2,t3,t4,t5,t6⟩ := t
  let q : Fin 5 → Fin n := fun i => if i.val=0 then x else if i.val=1 then y else if i.val=2 then z else if i.val=3 then v else w
  let e : Fin 4 → Fin n := fun i => if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d
  have qi : Function.Injective q := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [q,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,
        Ne.symm h5,Ne.symm h6,Ne.symm h7,Ne.symm h8,Ne.symm h9,Ne.symm h10]
  have ei : Function.Injective e := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [e,t1,t2,t3,t4,t5,t6,Ne.symm t1,Ne.symm t2,Ne.symm t3,Ne.symm t4,Ne.symm t5,Ne.symm t6]
  have ah : ∀ i, q i ∈ W := by intro i;fin_cases i <;> simp [q,mx,my,mz,mv,mw]
  have el : ∀ i, e i ∉ H := by intro i; fin_cases i <;> simp [e,la,lb,lc,ld]

  have ed : ∀ i, G.Adj (e i) (q 0) ∧ G.Adj (e i) (q i.succ) := by
    intro i
    fin_cases i
    · exact xa.2
    · exact xb.2
    · exact xc.2
    exact xd.2
  exact ⟨⟨q,e,qi,ei,ah,el,ed⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem bridgeRow79 (m : a ∈ row G Hᶜ W x) (l : a ∈ row G Hᶜ W y) : bridge79 G H a x y :=
  ⟨mem_compl.mp (mem_filter.mp (incident77 m).2.1).1,(incident77 m).1,(incident77 l).1⟩

structure Seed79 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W : Finset (Fin n))
    (t x r a b c d : Fin n) : Prop where
  mt : t ∈ W
  mx : x ∈ W
  mr : r ∈ W
  ne : t ≠ x ∧ t ≠ r ∧ x ≠ r
  ba : bridge79 G H a t x
  bb : bridge79 G H b t r
  tc : c ∈ row G Hᶜ W t
  td : d ∈ row G Hᶜ W t
  diff : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

set_option maxHeartbeats 4000000 in
theorem seed79 (ok : tight G Hᶜ W) (mx : x ∈ W) (mt : t ∈ W) (ne : x ≠ t)
    (xa : a ∈ row G Hᶜ W x) (ta : a ∈ row G Hᶜ W t)
    (size : 4 ≤ (shared79 G H W t).card) :
    ∃ r a b c d, Seed79 G H W t x r a b c d := by
  obtain ⟨c,tc,ca,_⟩ := take78 (rows77 ok mt) a a
  obtain ⟨d,td,da,dc⟩ := take78 (rows77 ok mt) a c
  obtain ⟨b,tb,o⟩ := not_subset.mp (big78 size a c d)
  simp only [mem_insert,mem_singleton,not_or] at o
  obtain ⟨m,s⟩ := mem_filter.mp tb
  obtain ⟨l,g⟩ := mem_inter.mp m
  have bt := ((G.mem_neighborFinset _ _).mp l).symm
  obtain ⟨r,rr,ex⟩ := avoid77 (show ({t} : Finset _).card < (G.neighborFinset b ∩ W).card by
    rw [card_singleton];exact s)
  have rt : r ≠ t := by simpa using ex
  have br := (G.mem_neighborFinset _ _).mp (mem_inter.mp rr).1
  by_cases h : r=x
  · subst r
    obtain ⟨y,my,ya,oo⟩ := fresh78 ta ((three78 t x x).trans (by decide))
    simp only [mem_insert,mem_singleton,not_or] at oo
    exact ⟨y,b,a,c,d,mt,mx,my,⟨ne.symm,(Ne.symm oo.1),(Ne.symm oo.2.1)⟩,
      ⟨mem_compl.mp g,bt,br⟩,bridgeRow79 ta ya,tc,td,
      ⟨o.1,o.2.1,o.2.2,ca.symm,da.symm,dc.symm⟩⟩
  exact ⟨r,a,b,c,d,mt,mx,(mem_inter.mp rr).2,⟨ne.symm,rt.symm,(Ne.symm h)⟩,bridgeRow79 ta xa,
    ⟨mem_compl.mp g,bt,br⟩,tc,td,⟨(Ne.symm o.1),ca.symm,da.symm,o.2.1,o.2.2,dc.symm⟩⟩

theorem start79 (s : Seed79 G H W t x r a b c d) :
    ∃ P : Hub78 G H W, P.a 0=t ∧ P.a 1=x := by
  obtain ⟨v,mv,vc,vo⟩ := fresh78 s.tc ((three78 t x r).trans (by decide))
  obtain ⟨w,mw,wd,wo⟩ := fresh78 s.td (upper77 t x r v)
  simp only [mem_insert,mem_singleton,not_or] at vo wo
  obtain ⟨P,f,g,_⟩ := plant79 s.mt s.mx s.mr mv mw s.ba s.bb (bridgeRow79 s.tc vc)
    (bridgeRow79 s.td wd) (by have := s.ne;grind) s.diff
  exact ⟨P,f,g⟩

end LKS.Round78
end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}
variable {U : Finset (Fin (k+1))} {α : Type} [Fintype α] [DecidableRel T.Adj]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem choose79 (ka : k=2*8) (au : U.card=8)
    (mi : IsCounterexample T G) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (many : U.card-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    ∃ W ⊆ H, tight G Hᶜ W ∧ ∃ x ∈ W, eligible79 G H W x ∧
      ∃ t r a b c d, Seed79 G H W t x r a b c d := by
  obtain ⟨hn,med,fail⟩ := mi
  rw [← eq] at med
  have e := card_add_card_compl U
  rw [Fintype.card_fin] at e
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have hi : ∀ i ∈ H, 16 ≤ G.degree i := by
    intro i h
    have := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
    omega
  have cap (X : Finset (Fin n)) (s : X ⊆ H) :
      6*X.card ≤ (∑ y ∈ Hᶜ, min 7 (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x := by
    apply clip77 hi _ s
    intro Y ys
    have z := rectangle69 hn ht eq med part (by omega) (by omega) many fail s ys
    rwa [au,show Uᶜ.card=9 by omega] at z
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
  obtain ⟨y,my,el,t,mt,ne,size,a,ya,ta⟩ := pair79 ok h
    (by rwa [show H \ (H \ X)=X by exact Finset.sdiff_sdiff_eq_self xs.1])
  exact ⟨_,sdiff_subset,ok,y,my,el,t,seed79 ok my mt ne ya ta size⟩

omit [DecidableRel T.Adj] in
theorem gift79 (mi : Reduced75 T G) (eq : H=high G k) (hk : 16 ≤ k)
    (ws : W ⊆ H) (ok : tight G Hᶜ W) (el : eligible79 G H W x)
    (P : Hub78 G H W) (mx : x ∈ P.q) (away : x ≠ P.a 0) :
    ∃ R : Hub78 G H W, R.q=P.q ∧ x ≠ R.a 0 ∧
      Joint70 G H R.q (fun _ : Fin 3 => x) (rays78 G H R.a) := by
  have hi := hk.trans (mem_filter.mp (eq ▸ ws (P.sub mx) : x ∈ high G k)).2
  rcases el with few|cheap
  · exact ⟨P,rfl,away,sparse79 mi eq P ws mx hi few⟩
  exact starDonor78 P ws mx away hi cheap ((by decide : 0 < 3).trans_le (rows77 ok (P.sub mx)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem repeatStar79 (ka : k=2*8) (au : U.card=8) (hn : 0 < n) (med : n ≤ 2*H.card) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    
    (many : U.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (p : Idx78 → Fin (k+1)) (pi : Injective p)
    (edges : ∀ i j, T.Adj (p i) (p j) ↔ inc78 (fun _ => 0) i j)
    (j : Fin 3 → Fin 5) (D : Fin 3 → Finset (Fin (k+1)))
    (arms : ∀ i, Arm T (p (.inl (j i))) (D i) 2)
    (apart : ∀ i l, i ≠ l → Disjoint (D i) (D l))
    (sep : ∀ i, Disjoint (univ.image p) (D i))
    (cover : ∀ i ∉ univ.image p, (∀ t, i ∉ D t) → ∃ v : Fin 5, ∀ u, T.Adj i u → u=p (.inl v))
    (i : Fin 5) (leaf : i ≠ 0) (d : Fin 3) (rep : ∀ l, l ≠ d → j l=i) : Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (T:=T) (G:=G) ⟨hn,eq ▸ med,bad⟩
  let K := high F k
  obtain ⟨W,ws,ok,x,mx,el,t,r,a,b,c,e,s⟩ := choose79 ka au mi.1 ht (H:=K) rfl part many
  obtain ⟨P,u,v⟩ := start79 s
  obtain ⟨R,E,f,gift⟩ := gift79 mi (H:=K) rfl (by omega) ws ok el P
    (v ▸ P.mem 1) (by rw [u];exact s.ne.1.symm)
  obtain ⟨V,l,old⟩ := hubMove78 R (by rw [E,←v];exact P.mem _) f gift i leaf
  obtain ⟨b',bi,bl,pack⟩ := hubBorrow78 (r:=V.a ∘ j) mi (H:=K) rfl (by omega) V ws old d (j d) rfl
    (fun t o => by rw [comp_apply,rep t o,l])
  apply mi.1.2.2
  refine graft78 ht (G:=F) (H:=K) rfl (fun _ => 0) (fun _ => Nat.zero_le _) p pi edges j D arms apart sep cover
    V.a b' V.ai bi (fun z => ws (V.ah z)) (fun z => mem_compl.mp (mem_filter.mp (bl z)).1) ?_ pack
  rintro l i (rfl|rfl)
  · exact (mem_filter.mp (bl l)).2.1
  exact (mem_filter.mp (bl l)).2.2

end LKS.Round78
end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H W : Finset (Fin n)}
variable {α : Type} [Fintype α] {x : Fin n}

def Hub78.b (P : Hub78 G H W) := univ.image P.c
omit [DecidableRel G.Adj] in
theorem Hub78.used (P : Hub78 G H W) (i) : P.c i ∈ P.b := mem_image_of_mem _ (mem_univ _)
omit [DecidableRel G.Adj] in
theorem Hub78.four (P : Hub78 G H W) : P.b.card=4 := by
  rw [Hub78.b,card_image_of_injective _ P.ci];simp

theorem wake79 (P : Hub78 G H W) (ws : W ⊆ H) (mi : Reduced75 T G)
    (eq : H=high G k) (hk : 16 ≤ k) (D : Finset (Fin 5)) :
    ∃ R : Hub78 G H W, R.a=P.a ∧
      (∀ i ∈ D, ∃ u v, Offer57 G H (R.q ∪ R.b) (R.a i) u v) ∧
      ∀ w u v, Offer57 G H (P.q ∪ P.b) w u v → Offer57 G H (R.q ∪ R.b) w u v := by
  induction D using Finset.induction_on with
  | empty => exact ⟨P,rfl,by simp,fun _ _ _ t => t⟩
  | @insert i D _ ih =>
    obtain ⟨R,h,o,keep⟩ := ih
    let S := (R.b ∪ trap70 G H R.q)ᶜ
    obtain ⟨b,bi,bl,u,v,f⟩ := hubSave78 mi eq hk R ws i S
      (fun l m => mem_compl.mp m (mem_union_left _ (R.used l)))
      (fun _ t m => mem_compl.mp m (mem_union_right _ t))
    let V : Hub78 G H W := ⟨R.a,b,R.ai,bi,R.ah,
      fun l => mem_compl.mp (mem_filter.mp (bl l).1).1,fun l => (mem_filter.mp (bl l).1).2⟩
    have up (w s t) (off : Offer57 G H (R.q ∪ R.b) w s t) : Offer57 G H (V.q ∪ V.b) w s t := by
      obtain ⟨a,y,m,z,r⟩ := off
      refine ⟨a,?_,m,?_,r⟩
      · intro q
        obtain ⟨l,_,e⟩ := mem_image.mp ((mem_union.mp q).resolve_left (fun g => y (mem_union_left _ g)))
        apply (bl l).2
        rw [show b l=s from e]
        apply mem_compl.mpr
        intro g
        obtain ⟨low,sh⟩ := mem_filter.mp ((mem_union.mp g).resolve_left (fun p => y (mem_union_right _ p)))
        rcases r with e'|⟨_,a'⟩
        · exact mem_compl.mp low (e'.symm ▸ m)
        exact z (mem_union_left _ (sh (zone69.mpr ⟨a',m⟩)))
      intro q
      obtain ⟨l,_,e⟩ := mem_image.mp ((mem_union.mp q).resolve_left (fun g => z (mem_union_left _ g)))
      exact V.cl l (e.symm ▸ m)
    refine ⟨V,h,?_,fun w a c t => up _ _ _ (keep w a c t)⟩
    intro j jm
    rcases mem_insert.mp jm with rfl|d
    · exact ⟨u,v,f⟩
    obtain ⟨s,t,h'⟩ := o j d
    exact ⟨s,t,up _ _ _ h'⟩


end LKS.Round78
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}
set_option maxHeartbeats 2000000 in
theorem fill79 (a : Fin 5 → Fin n) (b : Fin 4 → Fin n) (bi : Injective b)
    (ok : ∀ i, (b i ∈ B ∧ b i ∈ rays78 G H a i) ∨ rich G H (a 0) (a i.succ))
    (p : Pack69 G H (Q ∪ B) (trio x y z)) :
    Joint70 G H Q (trio x y z) (rays78 G H a) := by
  obtain ⟨f,g,fi,gi,o⟩ := p
  let A := univ.image f
  let L := fun i => rays78 G H a i \ A
  have sm : A.card ≤ 3 := card_image_le.trans (by simp)
  have hall (D : Finset (Fin 4)) : D.card ≤ (D.biUnion L).card := by
    by_cases t : ∀ i ∈ D, b i ∈ B ∧ b i ∈ rays78 G H a i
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
    have big : rich G H (a 0) (a i.succ) :=
      (ok i).resolve_left fun d => h d.1 d.2
    have s : zone62 G Hᶜ (a 0) ∩ zone62 G Hᶜ (a i.succ) ⊆ D.biUnion L ∪ A := by
      intro u um
      by_cases v : u ∈ A
      · exact mem_union_right _ v
      obtain ⟨l,r⟩ := mem_inter.mp um
      refine mem_union_left _ (mem_biUnion.mpr ⟨i,im,mem_sdiff.mpr ⟨mem_filter.mpr ⟨(zone69.mp l).2,?_⟩,v⟩⟩)
      exact ⟨(zone69.mp l).1.symm,(zone69.mp r).1.symm⟩
    have := (card_le_card s).trans (card_union_le _ _)
    have d : D.card ≤ 4 := by simpa using card_le_univ D
    unfold rich at big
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
  exact mem_compl.mp ((mem_filter.mp (mem_sdiff.mp (cm i)).1).1) (q.symm ▸ h)

end LKS.Round78
end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

def good79 (P : Hub78 G H W) (x : Fin n) :=
  Joint70 G H P.q (fun _ : Fin 3 => x) (rays78 G H P.a)
def deny79 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W : Finset (Fin n)) (x : Fin n) :=
  ∀ P : Hub78 G H W, x ∈ P.q → x ≠ P.a 0 → ∀ y z, y ∈ P.q → z ∈ P.q →
    y ≠ P.a 0 → z ≠ P.a 0 → y ≠ x → z ≠ x → y ≠ z →
    ¬ Joint70 G H P.q (trio x y z) (rays78 G H P.a)

structure Loss79 (T : SimpleGraph (Fin (k+1))) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H W : Finset (Fin n)) (x : Fin n) : Prop where
  mi : Reduced75 T G
  eq : H=high G k
  hk : 16 ≤ k
  ws : W ⊆ H
  ok : tight G Hᶜ W
  el : eligible79 G H W x
  no : deny79 G H W x

variable (h : Loss79 T G H W x)
include h
theorem active79 (P : Hub78 G H W) (old : good79 P x) :
    ∃ R : Hub78 G H W, R.a=P.a ∧ alive G H R.q R.b ∧ send G H R.q R.b x := by
  obtain ⟨b,bi,bl,f,g,fi,gi,off⟩ := old
  let B : Hub78 G H W := ⟨P.a,b,P.ai,bi,P.ah,
    fun l => mem_compl.mp (mem_filter.mp (bl l)).1,fun l => (mem_filter.mp (bl l)).2⟩
  obtain ⟨R,ra,live,up⟩ := wake79 B h.ws h.mi h.eq h.hk univ
  refine ⟨R,ra,?_,f,g,fi,gi,fun i => up _ _ _ (off i)⟩
  intro y m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact live i (mem_univ _)

theorem press79 (P : Hub78 G H W) (live : alive G H P.q P.b) (gift : send G H P.q P.b x)
    (mx : x ∈ P.q) (nx : x ≠ P.a 0) (my : y ∈ P.q) (mz : z ∈ P.q)
    (ny : y ≠ P.a 0) (nz : z ≠ P.a 0) (yx : y ≠ x) (zx : z ≠ x) (yz : y ≠ z)
    (bs : B ⊆ P.b) (fit : ∀ i, P.c i ∈ B ∨ rich G H (P.a 0) (P.a i.succ)) :
    rich G H y z ∧ 2 ≤ B.card ∧ (B.card ≤ 3 → ∃ v, Tie G H P.q B y z v) := by
  have low : B ⊆ Hᶜ := by
    intro u m
    obtain ⟨i,_,rfl⟩ := mem_image.mp (bs m)
    exact mem_compl.mpr (P.cl _)
  refine force77 h.mi h.eq h.hk (P.sub.trans h.ws) P.sz low ((card_le_card bs).trans P.four.le)
    my mz yz ?_ ?_ ?_ mx
  · intro v vm
    obtain ⟨f,t,p⟩ := live v vm
    exact ⟨f,t,shrink77 p (union_subset_union Subset.rfl bs)⟩
  · obtain ⟨f,t,fi,ti,o⟩ := gift
    exact ⟨f,t,fi,ti,fun j => shrink77 (o j) (union_subset_union Subset.rfl bs)⟩
  intro p
  apply h.no P mx nx y z my mz ny nz yx zx yz
  exact fill79 P.a P.c P.ci (fun i => (fit i).imp_left fun m => ⟨m,ray78 P i⟩) p

theorem rich79 (P : Hub78 G H W) (old : good79 P x) (mx : x ∈ P.q) (nx : x ≠ P.a 0)
    (my : y ∈ P.q) (mz : z ∈ P.q) (ny : y ≠ P.a 0) (nz : z ≠ P.a 0)
    (yx : y ≠ x) (zx : z ≠ x) (yz : y ≠ z) : rich G H y z := by
  obtain ⟨R,e,l,g⟩ := active79 h P old
  have q : R.q=P.q := by rw [Hub78.q,e];rfl
  exact (press79 h R l g (q.symm ▸ mx) (by rw [e];exact nx)
    (q.symm ▸ my) (q.symm ▸ mz) (by rw [e];exact ny) (by rw [e];exact nz) yx zx yz
    Subset.rfl (fun i => .inl (R.used i))).1

set_option maxHeartbeats 4000000 in
theorem unique79 (P R : Hub78 G H W) (o : good79 P x) (p : good79 R x)
    (mx : x ∈ P.q) (nx : x ≠ P.a 0) (rx : x ≠ R.a 0) (same : R.q=P.q) :
    P.a 0=R.a 0 := by
  by_contra ne
  obtain ⟨V,e,l,g⟩ := active79 h P o
  have q : V.q=P.q := by rw [Hub78.q,e];rfl
  have vm : x ∈ V.q := q.symm ▸ mx
  have rm : R.a 0 ∈ V.q := by rw [q,←same];exact R.mem _
  have vx : x ≠ V.a 0 := by rw [e];exact nx
  have vr : V.a 0 ≠ R.a 0 := by rw [e];exact ne
  have eq : R.q=V.q := same.trans q.symm
  obtain ⟨i,_,hi⟩ := mem_image.mp vm
  obtain ⟨j,_,hj⟩ := mem_image.mp rm
  obtain ⟨a,ea⟩ : ∃ a : Fin 4, V.a a.succ=x := by
    cases i using Fin.cases with
    | zero => exact False.elim (vx hi.symm)
    | succ a => exact ⟨a,hi⟩
  obtain ⟨b,eb⟩ : ∃ b : Fin 4, V.a b.succ=R.a 0 := by
    cases j using Fin.cases with
    | zero => exact False.elim (vr hj)
    | succ b => exact ⟨b,hj⟩
  let B : Finset _ := {V.c a,V.c b}
  have bs : B ⊆ V.b := insert_subset (V.used _) (singleton_subset_iff.mpr (V.used _))
  have bc : B.card ≤ 2 := by
    have := card_insert_le (V.c a) ({V.c b} : Finset _)
    rwa [card_singleton] at this
  have fit (i : Fin 4) : V.c i ∈ B ∨ rich G H (V.a 0) (V.a i.succ) := by
    by_cases u : i=a
    · exact .inl (by simp [B,u])
    by_cases v : i=b
    · exact .inl (by simp [B,v])
    exact .inr (rich79 h R p (eq.symm ▸ vm) rx (eq.symm ▸ V.mem _) (eq.symm ▸ V.mem _) vr
      (by rw [←eb];exact V.ai.ne (fun z => v (Fin.succ_injective _ z))) vx.symm
      (by rw [←ea];exact V.ai.ne (fun z => u (Fin.succ_injective _ z))) (V.ai.ne (Fin.succ_ne_zero _).symm))
  obtain ⟨u,um,uo⟩ := avoid77 ((three78 x (V.a 0) (R.a 0)).trans_lt (by rw [V.sz];decide : 3 < V.q.card))
  obtain ⟨v,vm',vo⟩ := avoid77 ((upper77 x (V.a 0) (R.a 0) u).trans_lt (by rw [V.sz];decide : 4 < V.q.card))
  simp only [mem_insert,mem_singleton,not_or] at uo vo
  have small := bc.trans (by decide : 2 ≤ 3)
  obtain ⟨w,d⟩ := (press79 h V l g vm vx um rm uo.2.1 vr.symm uo.1 rx.symm uo.2.2 bs fit).2.2 small
  obtain ⟨z,f⟩ := (press79 h V l g vm vx vm' rm vo.2.1 vr.symm vo.1 rx.symm vo.2.2.1 bs fit).2.2 small
  have zz := share78 d f rm bs bs l
  subst z
  have := (triple78 h.mi h.eq h.hk (V.sub.trans h.ws) V.sz d f um vm' rm (Ne.symm vo.2.2.2)
    uo.2.2 vo.2.2.1 small small).2.1
  omega

end LKS.Round78
end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}
variable {F : Finset (Fin n)}
set_option maxHeartbeats 3500000 in
theorem turn79 (P : Hub78 G H W) (low : F ⊆ Hᶜ) (fc : F.card=6)
    (ad : ∀ y ∈ F, ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ))
    (j : Fin 4) :
    ∃ R : Hub78 G H W, R.q=P.q ∧ R.a 0=P.a j.succ ∧
      6 ≤ (univ.biUnion (rays78 G H R.a)).card := by
  let σ := Equiv.swap (0 : Fin 5) j.succ
  let a := P.a ∘ σ
  have e : a 0=P.a j.succ := by simp [a,σ]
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
  have large (D : Finset (Fin 4)) (l : ¬D ⊆ {j}) : 6 ≤ (D.biUnion M).card := by
    obtain ⟨i,t,o⟩ := not_subset.mp l
    rw [←fc]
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
    exact (show D.card ≤ 4 by simpa using card_le_univ D).trans ((by decide : 4 ≤ 6).trans (large D sub))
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


theorem richEdge79 (l : rich G H x y) (c : B.card ≤ 4) :
    ∃ a, bridge79 G H a x y ∧ a ∉ B := by
  unfold rich at l
  obtain ⟨a,m,o⟩ := avoid77 (c.trans_lt ((by decide : 4 < 7).trans_le l))
  obtain ⟨p,q⟩ := mem_inter.mp m
  exact ⟨a,⟨mem_compl.mp (zone69.mp p).2,(zone69.mp p).1.symm,(zone69.mp q).1.symm⟩,o⟩

variable (h : Loss79 T G H W x)
include h
theorem forced79 (P : Hub78 G H W) (mx : x ∈ P.q) (_nx : x ≠ P.a 0) : good79 P x := by
  have hi := h.hk.trans (mem_filter.mp (h.eq ▸ h.ws (P.sub mx) : x ∈ high G k)).2
  have pos := (by decide : 0 < 3).trans_le (rows77 h.ok (P.sub mx))
  rcases h.el with few|cheap
  · exact sparse79 h.mi h.eq P h.ws mx hi few
  by_contra bad
  obtain ⟨F,l,c,t,_⟩ := hubFail78 P h.ws mx hi cheap pos bad
  have alt (y) (m : y ∈ P.q) (ny : y ≠ P.a 0) (yx : y ≠ x) :
      ∃ R : Hub78 G H W, R.q=P.q ∧ R.a 0=y ∧ good79 R x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    cases i using Fin.cases with
    | zero => exact False.elim (ny rfl)
    | succ j =>
      obtain ⟨R,e,d,b⟩ := turn79 P l c t j
      refine ⟨R,e,d,?_⟩
      by_contra no
      obtain ⟨_,_,_,_,small⟩ := hubFail78 R h.ws (e.symm ▸ mx) hi cheap pos no
      omega
  obtain ⟨u,um,uo⟩ := avoid77 ((three78 x (P.a 0) x).trans_lt (by rw [P.sz];decide : 3 < P.q.card))
  obtain ⟨v,vm,vo⟩ := avoid77 ((three78 x (P.a 0) u).trans_lt (by rw [P.sz];decide : 3 < P.q.card))
  simp only [mem_insert,mem_singleton,not_or] at uo vo
  obtain ⟨U,eu,du,gu⟩ := alt _ um uo.2.1 uo.1
  obtain ⟨V,ev,dv,gv⟩ := alt _ vm vo.2.1 vo.1
  exact vo.2.2 (dv.symm.trans ((unique79 h V U gv gu (ev.symm ▸ mx) (by rw [dv];exact (Ne.symm vo.1))
    (by rw [du];exact (Ne.symm uo.1)) (eu.trans ev.symm)).trans du))

set_option maxHeartbeats 3500000 in
theorem rotate79 (P : Hub78 G H W) (mx : x ∈ P.q) (nx : x ≠ P.a 0)
    (mr : r ∈ P.q) (nr : r ≠ P.a 0) (rx : r ≠ x)
    (ba : bridge79 G H a r x) (bb : bridge79 G H b r (P.a 0)) (ab : a ≠ b) : False := by
  have g := forced79 h P mx nx
  obtain ⟨u,um,uo⟩ := avoid77 ((three78 x (P.a 0) r).trans_lt (by rw [P.sz];decide : 3 < P.q.card))
  obtain ⟨v,vm,vo⟩ := avoid77 ((upper77 x (P.a 0) r u).trans_lt (by rw [P.sz];decide : 4 < P.q.card))
  simp only [mem_insert,mem_singleton,not_or] at uo vo
  have ru := rich79 h P g mx nx mr um nr uo.2.1 rx uo.1 (Ne.symm uo.2.2)
  have rv := rich79 h P g mx nx mr vm nr vo.2.1 rx vo.1 (Ne.symm vo.2.2.1)
  obtain ⟨c,bc,co⟩ := richEdge79 ru ((three78 a b b).trans (by decide))
  obtain ⟨d,bd,do'⟩ := richEdge79 rv ((three78 a b c).trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at co do'
  obtain ⟨R,e0,e1,e2,e3,e4⟩ := plant79 (P.sub mr) (P.sub mx) (P.ah 0) (P.sub um) (P.sub vm)
    ba bb bc bd ⟨rx,nr,(Ne.symm uo.2.2),(Ne.symm vo.2.2.1),nx,(Ne.symm uo.1),(Ne.symm vo.1),(Ne.symm uo.2.1),
      (Ne.symm vo.2.1),(Ne.symm vo.2.2.2)⟩ ⟨ab,(Ne.symm co.1),(Ne.symm do'.1),(Ne.symm co.2.1),(Ne.symm do'.2.1),(Ne.symm do'.2.2)⟩
  have same : R.q=P.q := by
    apply eq_of_subset_of_card_le _ (by rw [P.sz,R.sz])
    apply image_subset_iff.mpr
    intro i _
    fin_cases i
    · exact e0.symm ▸ mr
    · exact e1.symm ▸ mx
    · exact e2.symm ▸ P.mem 0
    · exact e3.symm ▸ um
    exact e4.symm ▸ vm
  have away : x ≠ R.a 0 := by rw [e0];exact rx.symm
  exact nr (e0.symm.trans (unique79 h P R g (forced79 h R (same.symm ▸ mx) away) mx nx away same).symm)

end LKS.Round78
end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W : Finset (Fin n)} {x y : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]

variable {A : Finset (Fin n)} (P : Hub78 G H A)
omit [DecidableRel G.Adj] in
theorem colors79 (ha : A ⊆ H) :
    (P.q ∪ P.b) ∩ H = P.q ∧ (P.q ∪ P.b) ∩ Hᶜ = P.b := by
  constructor
  · apply Subset.antisymm _ (subset_inter subset_union_left (P.sub.trans ha))
    intro u t
    obtain ⟨v,w⟩ := mem_inter.mp t
    rcases mem_union.mp v with q|g
    · exact q
    obtain ⟨l,_,rfl⟩ := mem_image.mp g
    exact False.elim (P.cl l w)
  have low : P.b ⊆ Hᶜ := by
    intro y t
    obtain ⟨l,_,rfl⟩ := mem_image.mp t
    exact mem_compl.mpr (P.cl l)
  apply Subset.antisymm _ (subset_inter subset_union_right low)
  intro u t
  obtain ⟨v,w⟩ := mem_inter.mp t
  exact (mem_union.mp v).resolve_left fun f => mem_compl.mp w (ha (P.sub f))
omit [Fintype α] in
theorem contain79 (ha : A ⊆ H)
    {D : Finset α} {r : α → Fin n} {C Z : Finset (Fin n)}
    (s : Shortage69 G H (P.q ∪ P.b) r D C Z) :
    Closed75 G H (D.image r) (P.q ∪ Z) (P.b ∪ C) := by
  intro x m
  obtain ⟨t,tm,rfl⟩ := mem_image.mp m
  obtain ⟨a,b⟩ := shortageRow69 s tm
  rw [(colors79 P ha).1] at a b
  refine ⟨a,?_⟩
  intro y ym
  obtain ⟨g,o⟩ := mem_sdiff.mp ym
  have h := (zone69.mp g).2
  refine mem_filter.mpr ⟨h,b y (mem_sdiff.mpr ⟨g,?_⟩)⟩
  rw [union_assoc]
  exact fun p => mem_compl.mp h (ha (P.sub ((mem_union.mp p).resolve_right o)))


end LKS.Round78
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

structure Box79 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Q S D : Finset (Fin n))
    (r w : Fin n) : Prop where
  qs : Q ⊆ S
  sh : S ⊆ H
  sc : S.card ≤ 6
  dc : D.card ≤ 5
  total : D.card + S.card ≤ 10
  close : Closed75 G H {r,w} S D
  spare : ∃ a ∈ D, ¬ G.Adj r a

variable (h : Loss79 T G H W x)
include h
set_option maxHeartbeats 4500000 in
theorem lock79 (P : Hub78 G H W) (mx : x ∈ P.q) (nx : x ≠ P.a 0)
    (mr : r ∈ P.q) (mw : w ∈ P.q) (nr : r ≠ P.a 0) (nw : w ≠ P.a 0)
    (rx : r ≠ x) (wx : w ≠ x) (rw' : r ≠ w) :
    ∃ S D, Box79 G H P.q S D r w := by
  obtain ⟨R,e,live,gift⟩ := active79 h P (forced79 h P mx nx)
  have q : R.q=P.q := by rw [Hub78.q,e];rfl
  have xm : x ∈ R.q := q.symm ▸ mx
  have rm : r ∈ R.q := q.symm ▸ mr
  have xn : x ≠ R.a 0 := by rw [e];exact nx
  have rn : r ≠ R.a 0 := by rw [e];exact nr
  have no : ¬Pack69 G H (R.q ∪ R.b) (trio x r w) :=
    fun p => h.no R xm xn r w rm (q.symm ▸ mw) rn (by rw [e];exact nw) rx wx rw'
      ⟨R.c,R.ci,ray78 R,p⟩
  obtain ⟨D,C,Z,s⟩ := (shortage69 _).mp no
  have l := s.2.2.1
  have dx : (0 : Fin 3) ∉ D := by
    intro dm
    apply (shortage69 _).mpr _ gift
    refine ⟨univ,C,Z,s.1,s.2.1,by have := card_le_univ D; rw [card_univ];omega,?_⟩
    intro _ _ u v o
    exact s.2.2.2 0 dm u v o
  obtain ⟨i,im⟩ := card_pos.mp (show 0 < D.card by omega)
  have sub : D ⊆ ({1,2} : Finset (Fin 3)) := by
    intro j jm
    fin_cases j
    · exact False.elim (dx jm)
    · decide
    decide
  have iq : trio x r w i ∈ R.q := by
    have := sub im
    simp only [mem_insert,mem_singleton] at this
    rcases this with rfl|rfl
    · exact rm
    exact q.symm ▸ mw
  obtain ⟨u,v,o⟩ := live _ iq
  have ge : 2 ≤ D.card := by
    rcases s.2.2.2 i im u v o with f|f
    · have := card_pos.mpr (show C.Nonempty from ⟨_,f⟩);omega
    have := card_pos.mpr (show Z.Nonempty from ⟨_,f⟩);omega
  have de : D = {1,2} := eq_of_subset_of_card_le sub ((by decide : ({1,2} : Finset (Fin 3)).card ≤ 2).trans ge)
  have dc : D.card=2 := by rw [de];decide
  have box := contain79 R h.ws s
  rw [de,image_insert,image_singleton] at box
  have sz := card_union_le R.q Z
  have su := card_union_le R.b C
  have sc := R.sz
  have bc := R.four
  rw [←q]
  refine ⟨R.q ∪ Z,R.b ∪ C,subset_union_left,union_subset (R.sub.trans h.ws) s.2.1,
    by omega,by omega,by omega,box,?_⟩
  have leaf (z) (m : z ∈ R.q) (n : z ≠ R.a 0) : ∃ j : Fin 4, R.a j.succ=z := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    cases j using Fin.cases with
    | zero => exact False.elim (n rfl)
    | succ j => exact ⟨j,rfl⟩
  obtain ⟨j,ej⟩ := leaf x xm xn
  obtain ⟨k,ek⟩ := leaf r rm rn
  refine ⟨R.c j,mem_union_left _ (R.used _),fun ad => ?_⟩
  exact rotate79 h R xm xn rm rn rx (a:=R.c j) (b:=R.c k)
    ⟨R.cl _,ad.symm,ej ▸ (R.ed j).2⟩ ⟨R.cl _,ek ▸ (R.ed k).2,(R.ed k).1⟩
    (R.ci.ne (fun z => rx (by rw [←ek,←ej,z])))

end LKS.Round78
end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

theorem enclose79 (box : Box79 G H Q S D r w) (m : z ∈ H) (rr : rich G H r z) : z ∈ S := by
  by_contra out
  have sub : zone62 G Hᶜ r ∩ zone62 G Hᶜ z ⊆ D := by
    intro i im
    obtain ⟨a1,b1⟩ := mem_inter.mp im
    by_contra no
    have g := (box.close r (by simp)).2 (mem_sdiff.mpr ⟨a1,no⟩)
    exact out ((mem_filter.mp g).2 (zone69.mpr ⟨(zone69.mp b1).1.symm,m⟩))
  exact (by decide : ¬7 ≤ 5) (rr.trans ((card_le_card sub).trans box.dc))

set_option maxHeartbeats 3000000 in
theorem cost79 (mi : Reduced75 T G) (eq : H=high G k) (hk : 16 ≤ k)
    (box : Box79 G H Q S D r w) (m : r ∈ S) :
    (shut70 G H S).card ≤ 3 := by
  have cl := box.close r (by simp)
  have rs : r ∈ shut70 G H S := mem_filter.mpr ⟨m,cl.1⟩
  have size := box.sc
  have big := minHigh75 mi eq
  have bound := bound75 mi eq box.sh (by omega) ⟨_,rs⟩
  have hi := (mem_filter.mp (eq ▸ box.sh m : r ∈ high G k)).2
  have sp := Nine.splitDegree G H r
  change degIn G H r + (zone62 G Hᶜ r).card = _ at sp
  have dh := grp69 S m cl.1
  obtain ⟨a,ad,no⟩ := box.spare
  have sub : zone62 G Hᶜ r ⊆ trap70 G H S ∪ D.erase a := by
    intro y ym
    by_cases yd : y ∈ D
    · exact mem_union_right _ (mem_erase.mpr ⟨fun e => no (e ▸ (zone69.mp ym).1),yd⟩)
    exact mem_union_left _ (cl.2 (mem_sdiff.mpr ⟨ym,yd⟩))
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem ad] at h
  have := box.total
  have := card_pos.mpr (show D.Nonempty from ⟨_,ad⟩)
  have tc := box.total
  omega

end LKS.Round78
end
section
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

variable (h : Loss79 T G H W x)
include h

set_option maxHeartbeats 5500000 in
theorem collide79 (P R : Hub78 G H W) (p0 : P.a 0=t) (p1 : P.a 1=x) (p2 : P.a 2=r)
    (p3 : P.a 3=v) (p4 : P.a 4=w) (q0 : R.a 0=t) (q1 : R.a 1=x) (q2 : R.a 2=r)
    (q3 : R.a 3=z) (q4 : R.a 4=w) (zo : z ∉ P.q) : False := by
  have mt : t ∈ P.q := p0 ▸ P.mem 0
  have mx : x ∈ P.q := p1 ▸ P.mem 1
  have mr : r ∈ P.q := p2 ▸ P.mem 2
  have mv : v ∈ P.q := p3 ▸ P.mem 3
  have mw : w ∈ P.q := p4 ▸ P.mem 4
  have mz : z ∈ R.q := q3 ▸ R.mem 3
  have nn (i j : Fin 5) (l : i ≠ j) := P.ai.ne l
  have nx : x ≠ P.a 0 := by rw [←p1];exact nn 1 0 (by decide)
  have nr : r ≠ P.a 0 := by rw [←p2];exact nn 2 0 (by decide)
  have nv : v ≠ P.a 0 := by rw [←p3];exact nn 3 0 (by decide)
  have nw : w ≠ P.a 0 := by rw [←p4];exact nn 4 0 (by decide)
  have rx : r ≠ x := by rw [←p1,←p2];exact nn 2 1 (by decide)
  have vx : v ≠ x := by rw [←p1,←p3];exact nn 3 1 (by decide)
  have wx : w ≠ x := by rw [←p1,←p4];exact nn 4 1 (by decide)
  have rv : r ≠ v := by rw [←p2,←p3];exact nn 2 3 (by decide)
  have rw' : r ≠ w := by rw [←p2,←p4];exact nn 2 4 (by decide)
  have vw : v ≠ w := by rw [←p3,←p4];exact nn 3 4 (by decide)
  have rz : r ≠ z := fun e => zo (e ▸ mr)
  have vz : v ≠ z := fun e => zo (e ▸ mv)
  have zx : z ≠ x := fun e => zo (e.symm ▸ mx)
  have nz : z ≠ R.a 0 := by rw [q0]; exact fun e => zo (e.symm ▸ mt)
  have xn : x ≠ R.a 0 := by rw [q0,←p0];exact nx
  have rn : r ≠ R.a 0 := by rw [q0,←p0];exact nr
  have xm : x ∈ R.q := q1 ▸ R.mem 1
  have rm : r ∈ R.q := q2 ▸ R.mem 2
  have richv := rich79 h P (forced79 h P mx nx) mx nx mr mv nr nv rx vx rv
  have richz := rich79 h R (forced79 h R xm xn) xm xn rm mz rn nz rx zx rz
  obtain ⟨A,B,f⟩ := lock79 h P mx nx mr mv nr nv rx vx rv
  obtain ⟨C,D,g⟩ := lock79 h P mx nx mr mw nr nw rx wx rw'
  obtain ⟨E,F,i⟩ := lock79 h R xm xn rm mz rn nz rx zx rz
  have zh := h.ws (R.sub mz)
  have e1 : insert z P.q=A := eq_of_subset_of_card_le
    (insert_subset (enclose79 f zh richz) f.qs) (by rw [card_insert_of_notMem zo,P.sz];exact f.sc)
  have e2 : insert z P.q=C := eq_of_subset_of_card_le
    (insert_subset (enclose79 g zh richz) g.qs) (by rw [card_insert_of_notMem zo,P.sz];exact g.sc)
  have sub : P.q ⊆ E := by
    apply image_subset_iff.mpr
    intro j _
    fin_cases j
    · exact i.qs (by change P.a 0 ∈ R.q;rw [p0,←q0];exact R.mem _)
    · exact i.qs (by change P.a 1 ∈ R.q;rw [p1];exact xm)
    · exact i.qs (by change P.a 2 ∈ R.q;rw [p2];exact rm)
    · change P.a 3 ∈ E
      rw [p3]
      exact enclose79 i (h.ws (P.sub mv)) richv
    exact i.qs (by change P.a 4 ∈ R.q;rw [p4,←q4];exact R.mem _)
  have e3 : insert z P.q=E := eq_of_subset_of_card_le
    (insert_subset (i.qs mz) sub) (by rw [card_insert_of_notMem zo,P.sz];exact i.sc)
  subst A C E
  have cl : ({r,v,z,w} : Finset _) ⊆ shut70 G H (insert z P.q) :=
    insert_subset (mem_filter.mpr ⟨mem_insert_of_mem mr,(f.close r (by simp)).1⟩)
    (insert_subset (mem_filter.mpr ⟨mem_insert_of_mem mv,(f.close v (by simp)).1⟩)
    (insert_subset (mem_filter.mpr ⟨mem_insert_self _ _,(i.close z (by simp)).1⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_insert_of_mem mw,(g.close w (by simp)).1⟩))))
  have too := (card_le_card cl).trans (cost79 h.mi h.eq h.hk f (f.qs mr))
  have zw : z ≠ w := fun e => zo (e.symm ▸ mw)
  rw [card_insert_of_notMem (by simp [rv,rz,rw']),card_insert_of_notMem (by simp [vz,vw]),
    card_insert_of_notMem (by simp [zw]),card_singleton] at too
  omega

set_option maxHeartbeats 4500000 in
theorem defeat79 (s : Seed79 G H W t x r a b c d) : False := by
  obtain ⟨v,mv,vc,vo⟩ := fresh78 s.tc ((three78 t x r).trans (by decide))
  obtain ⟨w,mw,wd,wo⟩ := fresh78 s.td (upper77 t x r v)
  simp only [mem_insert,mem_singleton,not_or] at vo wo
  obtain ⟨P,p0,p1,p2,p3,p4⟩ := plant79 s.mt s.mx s.mr mv mw s.ba s.bb (bridgeRow79 s.tc vc)
    (bridgeRow79 s.td wd) (by have := s.ne;grind) s.diff
  have mt : t ∈ P.q := p0 ▸ P.mem 0
  have mx : x ∈ P.q := p1 ▸ P.mem 1
  have mr : r ∈ P.q := p2 ▸ P.mem 2
  have wm : w ∈ P.q := p4 ▸ P.mem 4
  by_cases sub : col G W c ⊆ P.q
  · have same := eq_of_subset_of_card_le sub (P.sz.le.trans (incident77 s.tc).2.2)
    have adj (i) (m : i ∈ P.q) : G.Adj c i :=
      (G.mem_neighborFinset _ _).mp (mem_inter.mp (same.symm ▸ m : i ∈ col G W c)).1
    exact rotate79 h P mx (by rw [p0];exact s.ne.1.symm) mr (by rw [p0];exact s.ne.2.1.symm)
      s.ne.2.2.symm (a:=c) (b:=b)
      ⟨(bridgeRow79 s.tc vc).1,adj _ mr,adj _ mx⟩
      ⟨s.bb.1,s.bb.2.2,by rw [p0];exact s.bb.2.1⟩ s.diff.2.2.2.1.symm
  obtain ⟨z,zm,zo⟩ := not_subset.mp sub
  have tz : t ≠ z := fun e => zo (e ▸ mt)
  have xz : x ≠ z := fun e => zo (e ▸ mx)
  have rz : r ≠ z := fun e => zo (e ▸ mr)
  have wz : w ≠ z := fun e => zo (e ▸ wm)
  obtain ⟨R,q0,q1,q2,q3,q4⟩ := plant79 s.mt s.mx s.mr (mem_inter.mp zm).2 mw s.ba s.bb
    (bridgeRow79 s.tc (back77 (incident77 s.tc).2.1 zm)) (bridgeRow79 s.td wd)
    ⟨s.ne.1,s.ne.2.1,tz,(Ne.symm wo.1),s.ne.2.2,xz,(Ne.symm wo.2.1),rz,(Ne.symm wo.2.2.1),wz.symm⟩ s.diff
  exact collide79 h P R p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 zo

end LKS.Round78
end

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}


set_option maxHeartbeats 4500000 in
theorem align79 (P : Hub78 G H W) (j : Fin 3 → Fin 5) (ji : Injective j)
    (mx : x ∈ P.q) (my : y ∈ P.q) (mz : z ∈ P.q) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (center : 0 ∈ univ.image j ↔ P.a 0 ∈ ({x,y,z} : Finset _))
    (p : Joint70 G H P.q (trio x y z) (rays78 G H P.a)) :
    ∃ R : Hub78 G H W, Joint70 G H R.q (R.a ∘ j) (rays78 G H R.a) := by
  obtain ⟨i,_,ei⟩ := mem_image.mp mx
  obtain ⟨l,_,el⟩ := mem_image.mp my
  obtain ⟨m,_,em⟩ := mem_image.mp mz
  let A := univ.image j
  let B : Finset _ := {i,l,m}
  have iffB (t) : t ∈ B ↔ P.a t ∈ ({x,y,z} : Finset _) := by
    simp only [B,mem_insert,mem_singleton,←ei,←el,←em,P.ai.eq_iff]
  have il : i ≠ l := fun h => xy (by rw [←ei,←el,h])
  have im : i ≠ m := fun h => xz (by rw [←ei,←em,h])
  have lm : l ≠ m := fun h => yz (by rw [←el,←em,h])
  have sz : A.card=B.card := by
    unfold A B
    rw [card_image_of_injective _ ji,card_insert_of_notMem (by simp [il,im]),
      card_insert_of_notMem (by simp [lm]),card_singleton];decide
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_map_finset_eq A B sz
  have mt (t) : τ t ∈ B ↔ t ∈ A := by rw [←hτ];simp
  let σ := τ.trans (Equiv.swap (τ 0) 0)
  have f : σ 0=0 := Equiv.swap_apply_left _ _
  have mark (t : Fin 3) : P.a (σ (j t)) ∈ ({x,y,z} : Finset _) := by
    apply (iffB _).mp
    have u := (mt _).mpr (show j t ∈ A from mem_image_of_mem _ (mem_univ _))
    have v : τ 0 ∈ B ↔ 0 ∈ B := (mt 0).trans (center.trans (iffB 0).symm)
    change Equiv.swap (τ 0) 0 (τ (j t)) ∈ B
    by_cases h : τ (j t)=τ 0
    · rw [h,Equiv.swap_apply_left];exact v.mp (h ▸ u)
    by_cases e : τ (j t)=0
    · rw [e,Equiv.swap_apply_right];exact v.mpr (e ▸ u)
    rwa [Equiv.swap_apply_of_ne_of_ne h e]
  have take (t : Fin 3) : ∃ a, trio x y z a=P.a (σ (j t)) := by
    have M := mark t
    simp only [mem_insert,mem_singleton] at M
    rcases M with u|u|u
    · exact ⟨0,u.symm⟩
    · exact ⟨1,u.symm⟩
    exact ⟨2,u.symm⟩
  choose t te using take
  have ti : Injective t := fun _ _ h => ji (σ.injective (P.ai (by rw [←te,h,te])))
  have step (l : Fin 4) : ∃ t : Fin 4, σ l.succ=t.succ := by
    have o : σ l.succ ≠ 0 := fun h => Fin.succ_ne_zero l (σ.injective (h.trans f.symm))
    revert o
    generalize σ l.succ=m
    cases m using Fin.cases with
    | zero => simp
    | succ t => exact fun _ => ⟨t,rfl⟩
  choose π ep using step
  have pi : Injective π := fun l m z => Fin.succ_injective _ (σ.injective (by rw [ep,ep,z]))
  obtain ⟨b,bi,bl,g,h,gi,hi,off⟩ := p
  have ed (l) : G.Adj ((b ∘ π) l) ((P.a ∘ σ) 0) ∧ G.Adj ((b ∘ π) l) ((P.a ∘ σ) l.succ) := by
    simp only [comp_apply,f,ep]
    exact (mem_filter.mp (bl (π l))).2
  let R : Hub78 G H W := ⟨P.a ∘ σ,b ∘ π,P.ai.comp σ.injective,bi.comp pi,fun l => P.ah _,
    fun l => mem_compl.mp (mem_filter.mp (bl (π l))).1,ed⟩
  refine ⟨R,R.c,R.ci,ray78 R,g ∘ t,h ∘ t,gi.comp ti,hi.comp ti,?_⟩
  intro u
  have step' := off (t u)
  rw [te] at step'
  change Offer57 G H (univ.image (P.a ∘ σ) ∪ univ.image (b ∘ π)) (P.a (σ (j u))) (g (t u)) (h (t u))
  rw [←image_image,←image_image,image_univ_of_surjective σ.surjective,
    image_univ_of_surjective (Finite.surjective_of_injective pi)]
  exact step'

theorem ready79 (mi : Reduced75 T G) (eq : H=high G k) (hk : 16 ≤ k) (ws : W ⊆ H) (P : Hub78 G H W) (old : good79 P x) :
    ∃ R : Hub78 G H W, R.a=P.a ∧ alive G H R.q R.b ∧ send G H R.q R.b x := by
  obtain ⟨b,bi,bl,f,g,fi,gi,off⟩ := old
  let B : Hub78 G H W := ⟨P.a,b,P.ai,bi,P.ah,
    fun l => mem_compl.mp (mem_filter.mp (bl l)).1,fun l => (mem_filter.mp (bl l)).2⟩
  obtain ⟨R,ra,live,up⟩ := wake79 B ws mi eq hk univ
  refine ⟨R,ra,?_,f,g,fi,gi,fun i => up _ _ _ (off i)⟩
  intro y m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact live i (mem_univ _)


set_option maxHeartbeats 4500000 in
theorem central79 (mi : Reduced75 T G) (eq : H=high G k) (hk : 16 ≤ k) (ws : W ⊆ H)
    (P : Hub78 G H W) (mx : x ∈ P.q) (nx : x ≠ P.a 0) (old : good79 P x)
    (j : Fin 3 → Fin 5) (ji : Injective j) (jc : 0 ∈ univ.image j) :
    ∃ R : Hub78 G H W, Joint70 G H R.q (R.a ∘ j) (rays78 G H R.a) := by
  by_contra fail
  obtain ⟨R,e,l,g⟩ := ready79 mi eq hk ws P old
  have q : R.q=P.q := by rw [Hub78.q,e];rfl
  have xm : x ∈ R.q := q.symm ▸ mx
  have xn : x ≠ R.a 0 := by rw [e];exact nx
  have play (B : Finset (Fin n)) (bs : B ⊆ R.b)
      (fit : ∀ i, R.c i ∈ B ∨ rich G H (R.a 0) (R.a i.succ))
      (y) (ym : y ∈ R.q) (yx : y ≠ x) (yn : y ≠ R.a 0) :
      rich G H y (R.a 0) ∧ 2 ≤ B.card ∧ (B.card ≤ 3 → ∃ v, Tie G H R.q B y (R.a 0) v) := by
    have low : B ⊆ Hᶜ := by
      intro u m
      obtain ⟨i,_,rfl⟩ := mem_image.mp (bs m)
      exact mem_compl.mpr (R.cl _)
    refine force77 mi eq hk (R.sub.trans ws) R.sz low ((card_le_card bs).trans R.four.le)
      ym (R.mem 0) yn ?_ ?_ ?_ xm
    · intro v vm
      obtain ⟨f,t,p⟩ := l v vm
      exact ⟨f,t,shrink77 p (union_subset_union Subset.rfl bs)⟩
    · obtain ⟨f,t,fi,ti,o⟩ := g
      exact ⟨f,t,fi,ti,fun a => shrink77 (o a) (union_subset_union Subset.rfl bs)⟩
    intro p
    apply fail
    apply align79 R j ji xm ym (R.mem 0) yx.symm xn yn (iff_of_true jc (by simp))
    exact fill79 R.a R.c R.ci (fun i => (fit i).imp_left fun m => ⟨m,ray78 R i⟩) p
  obtain ⟨i,_,ei⟩ := mem_image.mp xm
  obtain ⟨a,ea⟩ : ∃ a : Fin 4, R.a a.succ=x := by
    cases i using Fin.cases with
    | zero => exact False.elim (xn ei.symm)
    | succ a => exact ⟨a,ei⟩
  let B := ({R.c a} : Finset _)
  have bs : B ⊆ R.b := singleton_subset_iff.mpr (R.used _)
  have fit (i : Fin 4) : R.c i ∈ B ∨ rich G H (R.a 0) (R.a i.succ) := by
    by_cases u : i=a
    · exact .inl (by simp [B,u])
    exact .inr (flip77 (play _ Subset.rfl (fun z => .inl (R.used z)) _ (R.mem i.succ)
      (by rw [←ea];exact R.ai.ne (fun z => u (Fin.succ_injective _ z))) (R.ai.ne (Fin.succ_ne_zero i))).1)
  obtain ⟨u,um,uo⟩ := avoid77 ((three78 x (R.a 0) x).trans_lt (by rw [R.sz];decide : 3 < R.q.card))
  simp only [mem_insert,mem_singleton,not_or] at uo
  have := (play B bs fit _ um uo.1 uo.2.1).2.1
  simp [B] at this

variable {U : Finset (Fin (k+1))} [DecidableRel T.Adj]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem distinctStar79 (ka : k=2*8) (au : U.card=8) (hn : 0 < n) (med : n ≤ 2*H.card) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    
    (many : U.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (p : Idx78 → Fin (k+1)) (pi : Injective p)
    (edges : ∀ i j, T.Adj (p i) (p j) ↔ inc78 (fun _ => 0) i j)
    (j : Fin 3 → Fin 5) (D : Fin 3 → Finset (Fin (k+1)))
    (arms : ∀ i, Arm T (p (.inl (j i))) (D i) 2)
    (apart : ∀ i l, i ≠ l → Disjoint (D i) (D l))
    (sep : ∀ i, Disjoint (univ.image p) (D i))
    (cover : ∀ i ∉ univ.image p, (∀ t, i ∉ D t) → ∃ v : Fin 5, ∀ u, T.Adj i u → u=p (.inl v))
    (ji : Injective j) : Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (T:=T) (G:=G) ⟨hn,eq ▸ med,bad⟩
  let K := high F k
  obtain ⟨W,ws,ok,x,mx,el,t,r,a,b,c,e,s⟩ := choose79 ka au mi.1 ht (H:=K) rfl part many
  have result : ∃ R : Hub78 F K W, Joint70 F K R.q (R.a ∘ j) (rays78 F K R.a) := by
    by_cases jc : 0 ∈ univ.image j
    · obtain ⟨P,u,v⟩ := start79 s
      obtain ⟨R,E,f,gift⟩ := gift79 mi (H:=K) rfl (by omega) ws ok el P
        (v ▸ P.mem 1) (by rw [u];exact s.ne.1.symm)
      exact central79 mi (H:=K) rfl (by omega) ws R (by rw [E,←v];exact P.mem _) f gift j ji jc
    by_contra fail
    refine defeat79 (T:=T) ⟨mi,rfl,by omega,ws,ok,el,?_⟩ s
    intro P xp xn y z ym zm yn zn yx zx yz joint
    exact fail (align79 P j ji xp ym zm yx.symm zx.symm yz (iff_of_false jc
      (by simp [Ne.symm xn,Ne.symm yn,Ne.symm zn])) joint)
  obtain ⟨V,b',bi,bl,pack⟩ := result
  apply mi.1.2.2
  refine graft78 ht (G:=F) (H:=K) rfl (fun _ => 0) (fun _ => Nat.zero_le _) p pi edges j D arms apart sep cover
    V.a b' V.ai bi (fun z => ws (V.ah z)) (fun z => mem_compl.mp (mem_filter.mp (bl z)).1) ?_ pack
  rintro l i (rfl|rfl)
  · exact (mem_filter.mp (bl l)).2.1
  exact (mem_filter.mp (bl l)).2.2


end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {T : SimpleGraph (Fin 17)} [DecidableRel T.Adj]
variable {A I S : Finset (Fin 17)}

theorem grow79 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ii : I=A.filter fun i => T.degree i ≠ 1) (sub : S ⊆ I) (ne : S.Nonempty)
    (small : S.card < I.card) :
    ∃ x ∈ I, x ∉ S ∧ ∃ b ∉ A, T.Adj b x ∧ ∃ y ∈ S, T.Adj b y := by
  by_contra! bad
  let ok := fun b => ∀ y ∈ I, T.Adj b y → y ∈ S
  let reach := fun x => if x ∈ A then (x ∈ I → x ∈ S) ∧ ∀ b, T.Adj x b → ok b else ok x
  have good (x) (m : x ∈ S) (b) (e : T.Adj x b) : ok b := by
    intro y yi ey
    by_contra out
    exact bad y yi out b ((part _ _ e).mp (by have := sub m;rw [ii] at this;exact (mem_filter.mp this).1))
      ey x m e.symm
  have step (x y) (adj : T.Adj x y) (r : reach x) : reach y := by
    unfold reach at *
    by_cases a : x ∈ A
    · rw [if_pos a] at r
      rw [if_neg ((part _ _ adj).mp a)]
      exact r.2 _ adj
    have ay : y ∈ A := (part _ _ adj.symm).mpr a
    rw [if_neg a] at r
    rw [if_pos ay]
    by_cases m : y ∈ I
    · have ym := r _ m adj
      exact ⟨fun _ => ym,good y ym⟩
    have d : T.degree y=1 := by
      by_contra no
      exact m (by rw [ii];exact mem_filter.mpr ⟨ay,no⟩)
    obtain ⟨v,_,u⟩ := degree_eq_one_iff_existsUnique_adj.mp d
    refine ⟨fun h => False.elim (m h),fun b e => ?_⟩
    rwa [(u b e).trans (u x adj.symm).symm]
  have go {i j} (p : T.Walk i j) : reach i → reach j := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun m => ih (step _ _ h m)
  obtain ⟨x,xm⟩ := ne
  have ia : I ⊆ A := by rw [ii];exact filter_subset _ _
  have start : reach x := by
    unfold reach
    rw [if_pos (ia (sub xm))]
    exact ⟨fun _ => xm,good x xm⟩
  apply small.not_ge
  apply card_le_card
  intro y ym
  obtain ⟨p⟩ := ht.connected.preconnected x y
  have f := go p start
  unfold reach at f
  rw [if_pos (ia ym)] at f
  exact f.1 ym

set_option maxHeartbeats 4000000 in
theorem ladder79 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ii : I=A.filter fun i => T.degree i ≠ 1) (sz : I.card=5) :
    ∃ (f : Fin 5 → Fin 17) (b : Fin 4 → Fin 17) (L : Fin 4 → Fin 5),
      Injective f ∧ univ.image f=I ∧ (∀ i, (L i).val ≤ i.val) ∧
      ∀ i, b i ∉ A ∧ T.Adj (b i) (f (L i)) ∧ T.Adj (b i) (f i.succ) := by
  obtain ⟨x,mx⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨y,my,yo,a,ao,ay,u,um,au⟩ := grow79 ht part ii (singleton_subset_iff.mpr mx)
    (singleton_nonempty _) (by rw [card_singleton,sz];decide)
  obtain ⟨z,mz,zo,b,bo,bz,v,vm,bv⟩ := grow79 ht part ii
    (insert_subset mx (singleton_subset_iff.mpr my)) (insert_nonempty _ _)
    (by have := card_insert_le x ({y} : Finset _);rw [card_singleton] at this;omega)
  obtain ⟨w,mw,wo,c,co,cw,r,rm,cr⟩ := grow79 ht part ii
    (insert_subset mx (insert_subset my (singleton_subset_iff.mpr mz))) (insert_nonempty _ _)
    ((three78 x y z).trans_lt (by omega))
  obtain ⟨t,mt,to',d,do',dt,s,sm,ds⟩ := grow79 ht part ii
    (insert_subset mx (insert_subset my (insert_subset mz (singleton_subset_iff.mpr mw)))) (insert_nonempty _ _)
    ((upper77 x y z w).trans_lt (by omega))
  simp only [mem_singleton,mem_insert,not_or] at yo zo wo to' um vm rm sm
  subst u
  let f : Fin 5 → Fin 17 := fun i => if i=0 then x else if i=1 then y else if i=2 then z else if i=3 then w else t
  let low : Fin 4 → Fin 17 := fun i => if i=0 then a else if i=1 then b else if i=2 then c else d
  have h : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ x ≠ t ∧ y ≠ z ∧ y ≠ w ∧ y ≠ t ∧ z ≠ w ∧ z ≠ t ∧ w ≠ t := by grind
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  have fi : Injective f := by
    intro i j;fin_cases i <;> fin_cases j <;>
      simp [f,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,
        Ne.symm h5,Ne.symm h6,Ne.symm h7,Ne.symm h8,Ne.symm h9,Ne.symm h10]
  have eq : univ.image f=I := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ fi,sz];decide)
    apply image_subset_iff.mpr
    intro i _
    fin_cases i <;> simp [f,mx,my,mz,mw,mt]
  have h (i : Fin 4) : ∃ j : Fin 5, j.val ≤ i.val ∧ low i ∉ A ∧
      T.Adj (low i) (f j) ∧ T.Adj (low i) (f i.succ) := by
    fin_cases i
    · exact ⟨0,by decide,ao,au,ay⟩
    · rcases vm with rfl|rfl
      · exact ⟨0,by decide,bo,bv,bz⟩
      exact ⟨1,by decide,bo,bv,bz⟩
    · rcases rm with rfl|rfl|rfl
      · exact ⟨0,by decide,co,cr,cw⟩
      · exact ⟨1,by decide,co,cr,cw⟩
      exact ⟨2,by decide,co,cr,cw⟩
    rcases sm with rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,do',ds,dt⟩
    · exact ⟨1,by decide,do',ds,dt⟩
    · exact ⟨2,by decide,do',ds,dt⟩
    exact ⟨3,by decide,do',ds,dt⟩
  choose L l using h
  exact ⟨f,low,L,fi,eq,fun i => (l i).1,fun i => (l i).2⟩
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {T : SimpleGraph (Fin 17)} [DecidableRel T.Adj]
variable {A I S : Finset (Fin 17)}


def prev79 (i : Fin 4) : Fin 5 := i.castSucc

def shape79 (L : Fin 4 → Fin 5) := L=prev79 ∨ L=left78 ∨ L=(fun _ => 0)

def canon79 (L : Fin 4 → Fin 5) :=
  ∃ (K : Fin 4 → Fin 5) (σ : Fin 5 → Fin 5) (π : Fin 4 → Fin 4),
    shape79 K ∧ Injective σ ∧ ∀ i,
      (σ (K i)=L (π i) ∧ σ i.succ=(π i).succ) ∨ (σ (K i)=(π i).succ ∧ σ i.succ=L (π i))

def seq79 (x : Fin 2) (y : Fin 3) (z : Fin 4) (i : Fin 4) : Fin 5 :=
  if i=0 then 0 else if i=1 then ⟨x.val,by omega⟩ else if i=2 then ⟨y.val,by omega⟩ else z.castSucc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem table79 (x : Fin 2) (y : Fin 3) (z : Fin 4) : canon79 (seq79 x y z) := by
  fin_cases x <;> fin_cases y <;> fin_cases z
  · exact ⟨(fun _ => 0),five 0 1 2 3 4,four 0 1 2 3,.inr (.inr rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 0 1 2 3 4,four 0 1 2 3,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 0 2 1 3 4,four 1 0 2 3,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 0 3 1 2 4,four 2 0 1 3,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 0 1 2 4 3,four 0 1 3 2,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 1 0 3 4 2,four 0 2 3 1,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨prev79,five 3 1 0 2 4,four 2 0 1 3,.inl rfl,by unfold Injective;decide,by decide⟩
  · exact ⟨prev79,five 2 0 1 3 4,four 1 0 2 3,.inl rfl,by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 0 2 1 4 3,four 1 0 3 2,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨prev79,five 3 2 0 1 4,four 2 1 0 3,.inl rfl,by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 2 0 3 4 1,four 1 2 3 0,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨prev79,five 1 0 2 3 4,four 0 1 2 3,.inl rfl,by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 0 1 3 4 2,four 0 2 3 1,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 1 0 2 4 3,four 0 1 3 2,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨prev79,five 3 0 1 2 4,four 2 0 1 3,.inl rfl,by unfold Injective;decide,by decide⟩
  · exact ⟨prev79,five 2 1 0 3 4,four 1 0 2 3,.inl rfl,by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 1 0 2 3 4,four 0 1 2 3,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨(fun _ => 0),five 1 0 2 3 4,four 0 1 2 3,.inr (.inr rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 1 2 0 3 4,four 1 0 2 3,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 1 3 0 2 4,four 2 0 1 3,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨prev79,five 3 2 1 0 4,four 2 1 0 3,.inl rfl,by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 1 2 0 4 3,four 1 0 3 2,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨left78,five 2 1 3 4 0,four 1 2 3 0,.inr (.inl rfl),by unfold Injective;decide,by decide⟩
  · exact ⟨prev79,five 0 1 2 3 4,four 0 1 2 3,.inl rfl,by unfold Injective;decide,by decide⟩

theorem classify79 (L : Fin 4 → Fin 5) (l : ∀ i, (L i).val ≤ i.val) : canon79 L := by
  let x : Fin 2 := ⟨(L 1).val,Nat.lt_succ_of_le (l 1)⟩
  let y : Fin 3 := ⟨(L 2).val,Nat.lt_succ_of_le (l 2)⟩
  let z : Fin 4 := ⟨(L 3).val,Nat.lt_succ_of_le (l 3)⟩
  have eq : L=seq79 x y z := by
    funext i
    fin_cases i
    · exact Fin.ext (Nat.eq_zero_of_le_zero (l 0))
    · exact Fin.ext rfl
    · exact Fin.ext rfl
    exact Fin.ext rfl
  rw [eq]
  exact table79 x y z

theorem sorted79 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ii : I=A.filter fun i => T.degree i ≠ 1) (sz : I.card=5) :
    ∃ (f : Fin 5 → Fin 17) (b : Fin 4 → Fin 17) (L : Fin 4 → Fin 5),
      Injective f ∧ univ.image f=I ∧ shape79 L ∧
      ∀ i, b i ∉ A ∧ T.Adj (b i) (f (L i)) ∧ T.Adj (b i) (f i.succ) := by
  obtain ⟨f,b,L,fi,im,l,ad⟩ := ladder79 ht part ii sz
  obtain ⟨K,σ,π,shape,si,edges⟩ := classify79 L l
  refine ⟨f ∘ σ,b ∘ π,K,fi.comp si,?_,shape,fun i => ⟨(ad _).1,?_⟩⟩
  · rwa [←image_image,image_univ_of_surjective (Finite.surjective_of_injective si)]
  simp only [comp_apply]
  rcases edges i with ⟨p,q⟩|⟨p,q⟩
  · rw [p,q];exact (ad _).2
  rw [p,q];exact (ad _).2.symm
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {T : SimpleGraph (Fin 17)} [DecidableRel T.Adj]
variable {A I S : Finset (Fin 17)}

theorem boundDegree79 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ac : A.card=8) (ii : I=A.filter fun i => T.degree i ≠ 1) (sz : I.card=5)
    (x) (m : x ∈ I) : T.degree x ≤ 5 := by
  have cnt := tree77 (k:=16) ht (by decide) (A:=Aᶜ) (by
    intro i j h
    simpa using (part j i h.symm).symm)
  rw [compl_compl] at cnt
  have tot := card_add_card_compl A
  rw [Fintype.card_fin] at tot
  have sub : I ⊆ A := by rw [ii];exact filter_subset _ _
  have le : ∑ y ∈ I, (T.degree y-1) ≤ ∑ y ∈ A, (T.degree y-1) := sum_le_sum_of_subset sub
  have low : (I.erase x).card ≤ ∑ y ∈ I.erase x, (T.degree y-1) := by
    calc
      _ = ∑ _y ∈ I.erase x, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro y h
        have yi := (mem_erase.mp h).2
        rw [ii] at yi
        have no := (mem_filter.mp yi).2
        obtain ⟨z,adj⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
        have pos : 0 < T.degree y := by
          rw [←card_neighborFinset_eq_degree]
          exact card_pos.mpr ⟨_,(T.mem_neighborFinset _ _).mpr adj⟩
        omega
  have c := card_erase_of_mem m
  rw [← add_sum_erase _ _ m] at le
  rw [cnt] at le
  omega

theorem depth79 {L : Fin 4 → Fin 5} (shape : shape79 L) (i : Fin 4) :
    (L i).val < i.succ.val := by
  rcases shape with rfl|rfl|rfl <;> fin_cases i <;> decide

set_option maxHeartbeats 3500000 in
theorem middle79 (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (f : Fin 5 → Fin 17) (b : Fin 4 → Fin 17) (L : Fin 4 → Fin 5)
    (fi : Injective f) (fa : ∀ i, f i ∈ A) (shape : shape79 L)
    (ad : ∀ i, b i ∉ A ∧ T.Adj (b i) (f (L i)) ∧ T.Adj (b i) (f i.succ)) :
    Injective b ∧ Injective (Sum.elim f b) ∧ (∀ i, T.degree (b i)=2) ∧
    (∀ i, T.neighborFinset (b i)={f (L i),f i.succ}) ∧
    (∀ i j, T.Adj (Sum.elim f b i) (Sum.elim f b j) ↔ inc78 L i j) := by
  have nn (i) : f (L i) ≠ f i.succ := fi.ne (Fin.ne_of_val_ne (depth79 shape i).ne)
  have all (i) : T.neighborFinset (b i)={f (L i),f i.succ} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset ((T.mem_neighborFinset _ _).mpr (ad i).2.1)
        (singleton_subset_iff.mpr ((T.mem_neighborFinset _ _).mpr (ad i).2.2))
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [nn i]),card_singleton]
    exact two _ (ad i).1
  have rel (i j) : T.Adj (b i) (f j) ↔ j=L i ∨ j=i.succ := by
    rw [← T.mem_neighborFinset,all]
    simp [fi.eq_iff]
  have le (i j) (e : b i=b j) : i.val ≤ j.val := by
    have s := (rel j i.succ).mp (e ▸ (ad i).2.2)
    have l := depth79 shape j
    rcases s with h|h <;> have := congrArg Fin.val h <;> simp only [Fin.val_succ] at * <;> omega
  have bi : Injective b := fun i j h => Fin.ext (le_antisymm (le i j h) (le j i h.symm))
  have ne (i j) : f i ≠ b j := fun h => (ad j).1 (h ▸ fa i)
  refine ⟨bi,?_,?_,all,?_⟩
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (fi h)
    · exact False.elim (ne i j h)
    · exact False.elim (ne j i h.symm)
    exact congrArg Sum.inr (bi h)
  · intro i
    rw [← card_neighborFinset_eq_degree,all,card_insert_of_notMem (by simp [nn i]),card_singleton]
  rintro (i|i) (j|j)
  · exact iff_false_intro fun h => (part _ _ h).mp (fa i) (fa j)
  · exact ⟨fun h => (rel j i).mp h.symm,fun h => ((rel j i).mpr h).symm⟩
  · exact rel i j
  exact iff_false_intro fun h => (ad i).1 ((part _ _ h).mpr (ad j).1)

structure Data79 (T : SimpleGraph (Fin 17)) [DecidableRel T.Adj] (L : Fin 4 → Fin 5)
    (p : Idx78 → Fin 17) (j : Fin 3 → Fin 5) (D : Fin 3 → Finset (Fin 17)) : Prop where
  pi : Injective p
  edges : ∀ i l, T.Adj (p i) (p l) ↔ inc78 L i l
  arms : ∀ i, Arm T (p (.inl (j i))) (D i) 2
  apart : ∀ i l, i ≠ l → Disjoint (D i) (D l)
  sep : ∀ i, Disjoint (univ.image p) (D i)
  cover : ∀ i ∉ univ.image p, (∀ t, i ∉ D t) → ∃ v : Fin 5, ∀ u, T.Adj i u → u=p (.inl v)
  root : L=(fun _ => 0) → ∀ i l, j i=0 → j l=0 → i=l

end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {T : SimpleGraph (Fin 17)} [DecidableRel T.Adj]
variable {A I S : Finset (Fin 17)}

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 6000 in
theorem extract79 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ac : A.card=8) (two : ∀ i ∉ A, T.degree i ≤ 2)
    (five : (univ.filter fun i => T.degree i=1).card=5) :
    ∃ L p j D, shape79 L ∧ Data79 T L p j D := by
  obtain ⟨seven,_,three,sz⟩ := sizes78 (k:=16) ht rfl ac part two five
  let I := A.filter fun i => T.degree i ≠ 1
  obtain ⟨f,b,L,fi,im,shape,ad⟩ := sorted79 ht part (I:=I) rfl sz
  have fm (i) : f i ∈ I := im ▸ mem_image_of_mem f (mem_univ i)
  have fa (i) := (mem_filter.mp (fm i)).1
  obtain ⟨bi,pi,deg,hood,edges⟩ := middle79 part two f b L fi fa shape ad
  let p : Idx78 → Fin 17 := Sum.elim f b
  let e := (equivFinOfCardEq three).symm
  let l : Fin 3 → Fin 17 := fun i => (e i).val
  have li : Injective l := Subtype.val_injective.comp e.injective
  have la (i) : l i ∈ A := (mem_filter.mp (e i).property).1
  have ld (i) : T.degree (l i)=1 := (mem_filter.mp (e i).property).2
  have lf (i u) : l i ≠ f u := fun h => (mem_filter.mp (fm u)).2 (h ▸ ld i)
  have find (v) (m : v ∈ A) (o : T.degree v=1) : ∃ i, l i=v := by
    obtain ⟨i,h⟩ := e.surjective ⟨v,mem_filter.mpr ⟨m,o⟩⟩
    exact ⟨i,congrArg Subtype.val h⟩
  have peel (i) : ∃ a, a ∉ A ∧ ∃ u, T.degree a=2 ∧ T.Adj (l i) a ∧
      T.neighborFinset a={l i,f u} ∧ Arm T (f u) {a,l i} 2 := by
    obtain ⟨a,ao,y,ya,yn,d,g,h,q⟩ := peelArm78 (k:=16) ht rfl part two _ (la i) (ld i)
    have yi : y ∈ I := mem_filter.mpr ⟨ya,yn⟩
    rw [←im] at yi
    obtain ⟨u,_,rfl⟩ := mem_image.mp yi
    exact ⟨a,ao,u,d,g,h,q⟩
  choose a ao rest using peel
  choose j prop using rest
  have ai : Injective a := by
    intro i t h
    have m := (T.mem_neighborFinset _ _).mpr (prop i).2.1.symm
    rw [h,(prop t).2.2.1,mem_insert,mem_singleton] at m
    exact li (m.resolve_right (lf i _))
  have ab (i t) : a i ≠ b t := by
    intro h
    have m := (T.mem_neighborFinset _ _).mpr (prop i).2.1.symm
    rw [h,hood,mem_insert,mem_singleton] at m
    exact (lf i _) (m.resolve_right (lf i _))
  have af (i t) : a i ≠ f t := fun h => ao i (h.symm ▸ fa t)
  have lb (i t) : l i ≠ b t := fun h => (ad t).1 (h ▸ la i)
  have al (i t) : a i ≠ l t := fun h => ao i (h.symm ▸ la t)
  have db : Disjoint (univ.image a) (univ.image b) := by
    apply Finset.disjoint_left.mpr
    intro z m n
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨t,_,h⟩ := mem_image.mp n
    exact ab _ _ h.symm
  have eq : univ.image a ∪ univ.image b = Aᶜ.filter (fun i => T.degree i=2) := by
    apply eq_of_subset_of_card_le
    · exact union_subset (image_subset_iff.mpr fun i _ =>
        mem_filter.mpr ⟨mem_compl.mpr (ao i),(prop i).1⟩)
        (image_subset_iff.mpr fun i _ => mem_filter.mpr ⟨mem_compl.mpr (ad i).1,deg i⟩)
    rw [card_union_of_disjoint db,card_image_of_injective _ ai,card_image_of_injective _ bi,seven]
    decide
  refine ⟨L,p,j,fun i => {a i,l i},shape,pi,edges,fun i => (prop i).2.2.2,?_,?_,?_,?_⟩
  · intro i t ne
    apply Finset.disjoint_left.mpr
    intro u g h
    simp only [mem_insert,mem_singleton] at g h
    rcases g with rfl|rfl
    · exact (ai.ne ne) (h.resolve_right (al i t))
    exact (li.ne ne) (h.resolve_left (Ne.symm (al t i)))
  · intro i
    apply Finset.disjoint_left.mpr
    intro u g h
    obtain ⟨t,_,rfl⟩ := mem_image.mp g
    simp only [mem_insert,mem_singleton] at h
    cases t with
    | inl v => exact (lf i v) (h.resolve_left (Ne.symm (af i v))).symm
    | inr v => exact (lb i v) (h.resolve_left (ab i v).symm).symm
  · intro u out miss
    have ua : u ∉ A := by
      intro m
      by_cases d : T.degree u=1
      · obtain ⟨i,rfl⟩ := find _ m d
        exact miss i (by simp)
      have ui : u ∈ I := mem_filter.mpr ⟨m,d⟩
      rw [←im] at ui
      obtain ⟨v,_,rfl⟩ := mem_image.mp ui
      exact out (mem_image_of_mem p (mem_univ (Sum.inl v : Idx78)))
    have small : T.degree u ≠ 2 := by
      intro d
      have m : u ∈ univ.image a ∪ univ.image b := by
        rw [eq]
        exact mem_filter.mpr ⟨mem_compl.mpr ua,d⟩
      rcases mem_union.mp m with m|m
      · obtain ⟨i,_,rfl⟩ := mem_image.mp m
        exact miss i (by simp)
      obtain ⟨v,_,rfl⟩ := mem_image.mp m
      exact out (mem_image_of_mem p (mem_univ (Sum.inr v : Idx78)))
    obtain ⟨v,uv⟩ := ht.connected.preconnected.exists_adj_of_nontrivial u
    have pos : 0 < T.degree u := by
      rw [←card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨_,(T.mem_neighborFinset _ _).mpr uv⟩
    have du := two u ua
    obtain ⟨w,uw,only⟩ := degree_eq_one_iff_existsUnique_adj.mp (show T.degree u=1 by omega)
    have wi : w ∈ I := by
      have wa := (part _ _ uw.symm).mpr ua
      refine mem_filter.mpr ⟨wa,fun dw => ?_⟩
      obtain ⟨i,rfl⟩ := find w wa dw
      obtain ⟨v,_,un⟩ := degree_eq_one_iff_existsUnique_adj.mp (ld i)
      have e' := (un _ uw.symm).trans (un _ (prop i).2.1).symm
      exact miss i (by simp [e'])
    rw [←im] at wi
    obtain ⟨v,_,rfl⟩ := mem_image.mp wi
    exact ⟨v,only⟩
  intro center i t ci ct
  by_contra no
  have big (v) (cv : j v=0) : a v ∈ T.neighborFinset (f 0) := by
    have h := (prop v).2.2.1
    rw [cv] at h
    exact (T.mem_neighborFinset _ _).mpr (((T.mem_neighborFinset _ _).mp
      (by rw [h];simp : f 0 ∈ T.neighborFinset (a v))).symm)
  have sub : insert (a i) (insert (a t) (univ.image b)) ⊆ T.neighborFinset (f 0) := by
    refine insert_subset (big _ ci) (insert_subset (big _ ct) (image_subset_iff.mpr ?_))
    intro r _
    have h := (ad r).2.1
    rw [center] at h
    exact (T.mem_neighborFinset _ _).mpr h.symm
  have out (v) : a v ∉ univ.image b := Finset.disjoint_left.mp db (mem_image_of_mem a (mem_univ v))
  have bound := (card_le_card sub).trans ((card_neighborFinset_eq_degree _ _).le.trans
    (boundDegree79 ht part ac rfl sz _ (fm 0)))
  rw [card_insert_of_notMem (by simp [ai.ne no,out]),card_insert_of_notMem (out t),
    card_image_of_injective _ bi] at bound
  exact (by decide : ¬(univ : Finset (Fin 4)).card+1+1 ≤ 5) bound
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {T : SimpleGraph (Fin 17)} [DecidableRel T.Adj]
variable {A : Finset (Fin 17)}
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

def position79 (i : Fin 9) : Idx78 :=
  if h : i.val % 2 = 0 then .inl ⟨i.val/2,by omega⟩ else .inr ⟨i.val/2,by omega⟩

theorem positionEven79 (i : Fin 5) : position79 (ev67 i)=.inl i := by
  fin_cases i <;> rfl

set_option maxHeartbeats 3800000 in
theorem pathData79 (hn : 0 < n) (med : n ≤ 2*(high G 16).card)
    (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ac : A.card=8) (many : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card)
    {p j D} (h : Data79 T prev79 p j D) : Nonempty (T.Copy G) := by
  let a := p ∘ position79
  have pos : Injective position79 := by unfold Injective;decide
  have hp : IsPathSeq T a := by
    refine ⟨h.pi.comp pos,?_⟩
    have adj (i : Fin 8) : inc78 prev79 (position79 i.castSucc) (position79 i.succ) := by
      fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
    intro i hi
    exact (h.edges _ _).mpr (adj ⟨i,hi⟩)
  have im : univ.image a=univ.image p := by
    have su : Surjective position79 :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [Idx78]))).mp pos
    unfold a
    rw [←image_image,image_univ_of_surjective su]
  refine pathEight77 (G:=G) (k:=16) rfl ac (by decide) hn med ht rfl part many hp j D ?_ h.apart ?_ ?_
  · intro i
    rw [show a (ev67 (j i))=p (.inl (j i)) by simp [a,positionEven79]]
    exact h.arms i
  · rw [im];exact h.sep
  rw [im]
  intro i o no
  obtain ⟨v,f⟩ := h.cover i o no
  exact ⟨v,by simpa only [a,comp_apply,positionEven79] using f⟩

set_option maxHeartbeats 4000000 in
theorem universal79 (hn : 0 < n) (med : n ≤ 2*(high G 16).card)
    (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ac : A.card=8) (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 5 ≤ (univ.filter fun i => T.degree i=1).card) :
    Nonempty (T.Copy G) := by
  by_cases m : A.card ≤ (univ.filter fun i => T.degree i=1).card+2
  · exact Old73LKS.Boundary.leavesPlus (k:=16) hn ht med part m
  have leaves : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card := by omega
  obtain ⟨L,p,j,D,shape,h⟩ := extract79 ht part ac two (by omega)
  rcases shape with rfl|rfl|rfl
  · exact pathData79 hn med ht part ac leaves h
  · exact fullFork78 (G:=G) (k:=16) rfl ac hn med ht rfl part leaves p h.pi h.edges j D
      h.arms h.apart h.sep h.cover
  by_cases inj : Injective j
  · exact distinctStar79 (G:=G) (k:=16) rfl ac hn med ht rfl part leaves p h.pi h.edges j D
      h.arms h.apart h.sep h.cover inj
  unfold Injective at inj
  push Not at inj
  obtain ⟨r,s,e,ne⟩ := inj
  have ns : j s ≠ 0 := fun eq => ne (h.root rfl r s (e.trans eq) eq)
  have l : ({r,s} : Finset (Fin 3)).card=2 := by simp [ne]
  have small : (univ \ {r,s} : Finset (Fin 3)).card=1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,l];decide
  obtain ⟨d,de⟩ := card_eq_one.mp small
  refine repeatStar79 (G:=G) (k:=16) rfl ac hn med ht rfl part leaves p h.pi h.edges j D
    h.arms h.apart h.sep h.cover (j s) ns d ?_
  intro t nt
  by_cases u : t ∈ ({r,s} : Finset (Fin 3))
  · simp at u
    rcases u with rfl|rfl <;> trivial
  exact False.elim (nt (mem_singleton.mp (de ▸ mem_sdiff.mpr ⟨mem_univ t,u⟩ : t ∈ ({d} : Finset (Fin 3)))))
end LKS.Round78

open SimpleGraph Finset Function LKS.Spider LKS.Round77
namespace LKS.Round78
variable {k : ℕ} {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))}

set_option maxHeartbeats 3000000 in
theorem sizesParam79 (ht : T.IsTree) {a : ℕ} (ha : 6 ≤ a) (ka : k=2*a) (ac : A.card=a)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ b ∉ A, T.degree b ≤ 2)
    (five : (univ.filter fun i => T.degree i=1).card=a-3) :
    (Aᶜ.filter fun i => T.degree i=2).card=a-1 ∧
    (Aᶜ.filter fun i => T.degree i=1).card=2 ∧
    (A.filter fun i => T.degree i=1).card=a-5 ∧ (A.filter fun i => T.degree i ≠ 1).card=5 := by
  have cnt := tree77 ht (by omega) part
  have s : (∑ y ∈ Aᶜ, (T.degree y-1)) = (Aᶜ.filter fun i => T.degree i=2).card := by
    rw [← Nat.cast_id (Aᶜ.filter fun i => T.degree i=2).card,←sum_boole]
    apply sum_congr rfl
    intro y m
    have := two y (mem_compl.mp m)
    split <;> omega
  have m := card_add_card_compl A
  rw [Fintype.card_fin] at m
  have inst : Nontrivial (Fin (k+1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  have e : (Aᶜ.filter fun i => T.degree i ≠ 2) = (Aᶜ.filter fun i => T.degree i=1) := by
    apply filter_congr
    intro i mi
    obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial i
    have lo : 0 < T.degree i := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨u,(T.mem_neighborFinset _ _).mpr hu⟩
    have := two i (mem_compl.mp mi)
    omega
  have b := card_filter_add_card_filter_not (s:=Aᶜ) (fun i => T.degree i=2)
  rw [e] at b
  have a := card_filter_add_card_filter_not (s:=A) (fun i => T.degree i=1)
  have all : (univ.filter fun i => T.degree i=1) =
      (A.filter fun i => T.degree i=1) ∪ (Aᶜ.filter fun i => T.degree i=1) := by
    rw [←filter_union,union_compl]
  have dis : Disjoint (A.filter fun i => T.degree i=1) (Aᶜ.filter fun i => T.degree i=1) :=
    disjoint_left.mpr fun _ g h => mem_compl.mp (mem_filter.mp h).1 (mem_filter.mp g).1
  rw [all,card_union_of_disjoint dis] at five
  change _ + (A.filter fun i => T.degree i ≠ 1).card = A.card at a
  omega

omit [DecidableRel T.Adj] in
theorem exitsParam79 (ht : T.IsTree) (ka : 3 ≤ k) (S : Finset (Fin (k+1))) (small : S.card ≤ 3)
    {x : Fin (k+1)} (xs : x ∈ S) (closed : ∀ i ∈ S, ∀ j, T.Adj i j → j ∈ S) : False := by
  have go {i j} (p : T.Walk i j) : i ∈ S → j ∈ S := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun m => ih (closed _ m _ h)
  have sub : univ ⊆ S := by
    intro i _
    obtain ⟨p⟩ := ht.connected.preconnected x i
    exact go p xs
  have := card_le_card sub
  rw [card_univ,Fintype.card_fin] at this
  omega

set_option maxHeartbeats 3000000 in
theorem peelParam79 (ht : T.IsTree) (ka : 3 ≤ k)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ b ∉ A, T.degree b ≤ 2) (x : Fin (k+1)) (mx : x ∈ A) (dx : T.degree x=1) :
    ∃ b ∉ A, ∃ y ∈ A, T.degree y ≠ 1 ∧ T.degree b=2 ∧ T.Adj x b ∧
      T.neighborFinset b={x,y} ∧ Arm T y {b,x} 2 := by
  obtain ⟨b,xb,only⟩ := degree_eq_one_iff_existsUnique_adj.mp dx
  have out := (part x b xb).mp mx
  have other : ∃ y, T.Adj b y ∧ y ≠ x := by
    by_contra! bad
    apply exitsParam79 ht ka {x,b} ((card_insert_le _ _).trans (by simp)) (x:=x) (by simp)
    intro i m j e
    simp only [mem_insert,mem_singleton] at m ⊢
    rcases m with rfl|rfl
    · exact .inr (only j e)
    exact .inl (bad j e)
  obtain ⟨y,by1,yx⟩ := other
  have my := (part y b by1.symm).mpr out
  have sub : ({x,y} : Finset _) ⊆ T.neighborFinset b := insert_subset
    ((T.mem_neighborFinset _ _).mpr xb.symm) (singleton_subset_iff.mpr ((T.mem_neighborFinset _ _).mpr by1))
  have cn : T.neighborFinset b={x,y} := (eq_of_subset_of_card_le sub (by
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [yx.symm]),card_singleton]
    exact two b out)).symm
  have db : T.degree b=2 := by rw [←card_neighborFinset_eq_degree,cn];simp [yx.symm]
  refine ⟨b,out,y,my,?_,db,xb,cn,Arm.more by1.symm db (by simp [xb.ne.symm]) (Arm.last xb.symm dx)⟩
  intro dy
  obtain ⟨c,_,cy⟩ := degree_eq_one_iff_existsUnique_adj.mp dy
  apply exitsParam79 ht ka {x,b,y} (three78 x b y) (x:=x) (by simp)
  intro i m j e
  simp only [mem_insert,mem_singleton] at m ⊢
  rcases m with rfl|rfl|rfl
  · exact .inr (.inl (only j e))
  · have := (T.mem_neighborFinset _ _).mpr e
    rw [cn,mem_insert,mem_singleton] at this
    exact this.elim Or.inl (fun h => .inr (.inr h))
  exact .inr (.inl ((cy j e).trans (cy b by1.symm).symm))

end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {k : ℕ} {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A I S : Finset (Fin (k+1))}

theorem growParam79 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ii : I=A.filter fun i => T.degree i ≠ 1) (sub : S ⊆ I) (ne : S.Nonempty)
    (small : S.card < I.card) :
    ∃ x ∈ I, x ∉ S ∧ ∃ b ∉ A, T.Adj b x ∧ ∃ y ∈ S, T.Adj b y := by
  by_contra! bad
  let ok := fun b => ∀ y ∈ I, T.Adj b y → y ∈ S
  let reach := fun x => if x ∈ A then (x ∈ I → x ∈ S) ∧ ∀ b, T.Adj x b → ok b else ok x
  have good (x) (m : x ∈ S) (b) (e : T.Adj x b) : ok b := by
    intro y yi ey
    by_contra out
    exact bad y yi out b ((part _ _ e).mp (by have := sub m;rw [ii] at this;exact (mem_filter.mp this).1))
      ey x m e.symm
  have step (x y) (adj : T.Adj x y) (r : reach x) : reach y := by
    unfold reach at *
    by_cases a : x ∈ A
    · rw [if_pos a] at r
      rw [if_neg ((part _ _ adj).mp a)]
      exact r.2 _ adj
    have ay : y ∈ A := (part _ _ adj.symm).mpr a
    rw [if_neg a] at r
    rw [if_pos ay]
    by_cases m : y ∈ I
    · have ym := r _ m adj
      exact ⟨fun _ => ym,good y ym⟩
    have d : T.degree y=1 := by
      by_contra no
      exact m (by rw [ii];exact mem_filter.mpr ⟨ay,no⟩)
    obtain ⟨v,_,u⟩ := degree_eq_one_iff_existsUnique_adj.mp d
    refine ⟨fun h => False.elim (m h),fun b e => ?_⟩
    rwa [(u b e).trans (u x adj.symm).symm]
  have go {i j} (p : T.Walk i j) : reach i → reach j := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun m => ih (step _ _ h m)
  obtain ⟨x,xm⟩ := ne
  have ia : I ⊆ A := by rw [ii];exact filter_subset _ _
  have start : reach x := by
    unfold reach
    rw [if_pos (ia (sub xm))]
    exact ⟨fun _ => xm,good x xm⟩
  apply small.not_ge
  apply card_le_card
  intro y ym
  obtain ⟨p⟩ := ht.connected.preconnected x y
  have f := go p start
  unfold reach at f
  rw [if_pos (ia ym)] at f
  exact f.1 ym

set_option maxHeartbeats 4000000 in
theorem ladderParam79 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ii : I=A.filter fun i => T.degree i ≠ 1) (sz : I.card=5) :
    ∃ (f : Fin 5 → Fin (k+1)) (b : Fin 4 → Fin (k+1)) (L : Fin 4 → Fin 5),
      Injective f ∧ univ.image f=I ∧ (∀ i, (L i).val ≤ i.val) ∧
      ∀ i, b i ∉ A ∧ T.Adj (b i) (f (L i)) ∧ T.Adj (b i) (f i.succ) := by
  obtain ⟨x,mx⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨y,my,yo,a,ao,ay,u,um,au⟩ := growParam79 ht part ii (singleton_subset_iff.mpr mx)
    (singleton_nonempty _) (by rw [card_singleton,sz];decide)
  obtain ⟨z,mz,zo,b,bo,bz,v,vm,bv⟩ := growParam79 ht part ii
    (insert_subset mx (singleton_subset_iff.mpr my)) (insert_nonempty _ _)
    (by have := card_insert_le x ({y} : Finset _);rw [card_singleton] at this;omega)
  obtain ⟨w,mw,wo,c,co,cw,r,rm,cr⟩ := growParam79 ht part ii
    (insert_subset mx (insert_subset my (singleton_subset_iff.mpr mz))) (insert_nonempty _ _)
    ((three78 x y z).trans_lt (by omega))
  obtain ⟨t,mt,to',d,do',dt,s,sm,ds⟩ := growParam79 ht part ii
    (insert_subset mx (insert_subset my (insert_subset mz (singleton_subset_iff.mpr mw)))) (insert_nonempty _ _)
    ((upper77 x y z w).trans_lt (by omega))
  simp only [mem_singleton,mem_insert,not_or] at yo zo wo to' um vm rm sm
  subst u
  let f : Fin 5 → Fin (k+1) := fun i => if i=0 then x else if i=1 then y else if i=2 then z else if i=3 then w else t
  let low : Fin 4 → Fin (k+1) := fun i => if i=0 then a else if i=1 then b else if i=2 then c else d
  have h : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ x ≠ t ∧ y ≠ z ∧ y ≠ w ∧ y ≠ t ∧ z ≠ w ∧ z ≠ t ∧ w ≠ t := by grind
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  have fi : Injective f := by
    intro i j;fin_cases i <;> fin_cases j <;>
      simp [f,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,
        Ne.symm h5,Ne.symm h6,Ne.symm h7,Ne.symm h8,Ne.symm h9,Ne.symm h10]
  have eq : univ.image f=I := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ fi,sz];decide)
    apply image_subset_iff.mpr
    intro i _
    fin_cases i <;> simp [f,mx,my,mz,mw,mt]
  have h (i : Fin 4) : ∃ j : Fin 5, j.val ≤ i.val ∧ low i ∉ A ∧
      T.Adj (low i) (f j) ∧ T.Adj (low i) (f i.succ) := by
    fin_cases i
    · exact ⟨0,by decide,ao,au,ay⟩
    · rcases vm with rfl|rfl
      · exact ⟨0,by decide,bo,bv,bz⟩
      exact ⟨1,by decide,bo,bv,bz⟩
    · rcases rm with rfl|rfl|rfl
      · exact ⟨0,by decide,co,cr,cw⟩
      · exact ⟨1,by decide,co,cr,cw⟩
      exact ⟨2,by decide,co,cr,cw⟩
    rcases sm with rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,do',ds,dt⟩
    · exact ⟨1,by decide,do',ds,dt⟩
    · exact ⟨2,by decide,do',ds,dt⟩
    exact ⟨3,by decide,do',ds,dt⟩
  choose L l using h
  exact ⟨f,low,L,fi,eq,fun i => (l i).1,fun i => (l i).2⟩
theorem sortedParam79 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ii : I=A.filter fun i => T.degree i ≠ 1) (sz : I.card=5) :
    ∃ (f : Fin 5 → Fin (k+1)) (b : Fin 4 → Fin (k+1)) (L : Fin 4 → Fin 5),
      Injective f ∧ univ.image f=I ∧ shape79 L ∧
      ∀ i, b i ∉ A ∧ T.Adj (b i) (f (L i)) ∧ T.Adj (b i) (f i.succ) := by
  obtain ⟨f,b,L,fi,im,l,ad⟩ := ladderParam79 ht part ii sz
  obtain ⟨K,σ,π,shape,si,edges⟩ := classify79 L l
  refine ⟨f ∘ σ,b ∘ π,K,fi.comp si,?_,shape,fun i => ⟨(ad _).1,?_⟩⟩
  · rwa [←image_image,image_univ_of_surjective (Finite.surjective_of_injective si)]
  simp only [comp_apply]
  rcases edges i with ⟨p,q⟩|⟨p,q⟩
  · rw [p,q];exact (ad _).2
  rw [p,q];exact (ad _).2.symm
theorem boundDegreeParam79 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    {a : ℕ} (ha : 6 ≤ a) (ka : k=2*a) (ac : A.card=a) (ii : I=A.filter fun i => T.degree i ≠ 1) (sz : I.card=5)
    (x) (m : x ∈ I) : T.degree x ≤ a-3 := by
  have inst : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  have cnt := tree77 (k:=k) ht (by omega) (A:=Aᶜ) (by
    intro i j h
    simpa using (part j i h.symm).symm)
  rw [compl_compl] at cnt
  have tot := card_add_card_compl A
  rw [Fintype.card_fin] at tot
  have sub : I ⊆ A := by rw [ii];exact filter_subset _ _
  have le : ∑ y ∈ I, (T.degree y-1) ≤ ∑ y ∈ A, (T.degree y-1) := sum_le_sum_of_subset sub
  have low : (I.erase x).card ≤ ∑ y ∈ I.erase x, (T.degree y-1) := by
    calc
      _ = ∑ _y ∈ I.erase x, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro y h
        have yi := (mem_erase.mp h).2
        rw [ii] at yi
        have no := (mem_filter.mp yi).2
        obtain ⟨z,adj⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
        have pos : 0 < T.degree y := by
          rw [←card_neighborFinset_eq_degree]
          exact card_pos.mpr ⟨_,(T.mem_neighborFinset _ _).mpr adj⟩
        omega
  have c := card_erase_of_mem m
  rw [← add_sum_erase _ _ m] at le
  rw [cnt] at le
  omega

set_option maxHeartbeats 3500000 in
theorem middleParam79 (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (f : Fin 5 → Fin (k+1)) (b : Fin 4 → Fin (k+1)) (L : Fin 4 → Fin 5)
    (fi : Injective f) (fa : ∀ i, f i ∈ A) (shape : shape79 L)
    (ad : ∀ i, b i ∉ A ∧ T.Adj (b i) (f (L i)) ∧ T.Adj (b i) (f i.succ)) :
    Injective b ∧ Injective (Sum.elim f b) ∧ (∀ i, T.degree (b i)=2) ∧
    (∀ i, T.neighborFinset (b i)={f (L i),f i.succ}) ∧
    (∀ i j, T.Adj (Sum.elim f b i) (Sum.elim f b j) ↔ inc78 L i j) := by
  have nn (i) : f (L i) ≠ f i.succ := fi.ne (Fin.ne_of_val_ne (depth79 shape i).ne)
  have all (i) : T.neighborFinset (b i)={f (L i),f i.succ} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset ((T.mem_neighborFinset _ _).mpr (ad i).2.1)
        (singleton_subset_iff.mpr ((T.mem_neighborFinset _ _).mpr (ad i).2.2))
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [nn i]),card_singleton]
    exact two _ (ad i).1
  have rel (i j) : T.Adj (b i) (f j) ↔ j=L i ∨ j=i.succ := by
    rw [← T.mem_neighborFinset,all]
    simp [fi.eq_iff]
  have le (i j) (e : b i=b j) : i.val ≤ j.val := by
    have s := (rel j i.succ).mp (e ▸ (ad i).2.2)
    have l := depth79 shape j
    rcases s with h|h <;> have := congrArg Fin.val h <;> simp only [Fin.val_succ] at * <;> omega
  have bi : Injective b := fun i j h => Fin.ext (le_antisymm (le i j h) (le j i h.symm))
  have ne (i j) : f i ≠ b j := fun h => (ad j).1 (h ▸ fa i)
  refine ⟨bi,?_,?_,all,?_⟩
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (fi h)
    · exact False.elim (ne i j h)
    · exact False.elim (ne j i h.symm)
    exact congrArg Sum.inr (bi h)
  · intro i
    rw [← card_neighborFinset_eq_degree,all,card_insert_of_notMem (by simp [nn i]),card_singleton]
  rintro (i|i) (j|j)
  · exact iff_false_intro fun h => (part _ _ h).mp (fa i) (fa j)
  · exact ⟨fun h => (rel j i).mp h.symm,fun h => ((rel j i).mpr h).symm⟩
  · exact rel i j
  exact iff_false_intro fun h => (ad i).1 ((part _ _ h).mpr (ad j).1)

structure DataParam79 (a : ℕ) (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (L : Fin 4 → Fin 5)
    (p : Idx78 → Fin (k+1)) (j : Fin (a-5) → Fin 5) (D : Fin (a-5) → Finset (Fin (k+1))) : Prop where
  pi : Injective p
  edges : ∀ i l, T.Adj (p i) (p l) ↔ inc78 L i l
  arms : ∀ i, Arm T (p (.inl (j i))) (D i) 2
  apart : ∀ i l, i ≠ l → Disjoint (D i) (D l)
  sep : ∀ i, Disjoint (univ.image p) (D i)
  cover : ∀ i ∉ univ.image p, (∀ t, i ∉ D t) → ∃ v : Fin 5, ∀ u, T.Adj i u → u=p (.inl v)
  root : L=(fun _ => 0) → (univ.filter fun i => j i=0).card ≤ a-7
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 6000 in
theorem extractParam79 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    {a : ℕ} (ha : 6 ≤ a) (ka : k=2*a) (ac : A.card=a) (two : ∀ i ∉ A, T.degree i ≤ 2)
    (five : (univ.filter fun i => T.degree i=1).card=a-3) :
    ∃ L p j D, shape79 L ∧ DataParam79 a T L p j D := by
  have inst : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  obtain ⟨seven,_,three,sz⟩ := sizesParam79 ht ha ka ac part two five
  let I := A.filter fun i => T.degree i ≠ 1
  obtain ⟨f,b,L,fi,im,shape,ad⟩ := sortedParam79 ht part (I:=I) rfl sz
  have fm (i) : f i ∈ I := im ▸ mem_image_of_mem f (mem_univ i)
  have fa (i) := (mem_filter.mp (fm i)).1
  obtain ⟨bi,pi,deg,hood,edges⟩ := middleParam79 part two f b L fi fa shape ad
  let p : Idx78 → Fin (k+1) := Sum.elim f b
  let e := (equivFinOfCardEq three).symm
  let l : Fin (a-5) → Fin (k+1) := fun i => (e i).val
  have li : Injective l := Subtype.val_injective.comp e.injective
  have la (i) : l i ∈ A := (mem_filter.mp (e i).property).1
  have ld (i) : T.degree (l i)=1 := (mem_filter.mp (e i).property).2
  have lf (i u) : l i ≠ f u := fun h => (mem_filter.mp (fm u)).2 (h ▸ ld i)
  have find (v) (m : v ∈ A) (o : T.degree v=1) : ∃ i, l i=v := by
    obtain ⟨i,h⟩ := e.surjective ⟨v,mem_filter.mpr ⟨m,o⟩⟩
    exact ⟨i,congrArg Subtype.val h⟩
  have peel (i) : ∃ a, a ∉ A ∧ ∃ u, T.degree a=2 ∧ T.Adj (l i) a ∧
      T.neighborFinset a={l i,f u} ∧ Arm T (f u) {a,l i} 2 := by
    obtain ⟨a,ao,y,ya,yn,d,g,h,q⟩ := peelParam79 ht (by omega) part two _ (la i) (ld i)
    have yi : y ∈ I := mem_filter.mpr ⟨ya,yn⟩
    rw [←im] at yi
    obtain ⟨u,_,rfl⟩ := mem_image.mp yi
    exact ⟨a,ao,u,d,g,h,q⟩
  choose mid ao rest using peel
  choose j prop using rest
  have ai : Injective mid := by
    intro i t h
    have m := (T.mem_neighborFinset _ _).mpr (prop i).2.1.symm
    rw [h,(prop t).2.2.1,mem_insert,mem_singleton] at m
    exact li (m.resolve_right (lf i _))
  have ab (i t) : mid i ≠ b t := by
    intro h
    have m := (T.mem_neighborFinset _ _).mpr (prop i).2.1.symm
    rw [h,hood,mem_insert,mem_singleton] at m
    exact (lf i _) (m.resolve_right (lf i _))
  have af (i t) : mid i ≠ f t := fun h => ao i (h.symm ▸ fa t)
  have lb (i t) : l i ≠ b t := fun h => (ad t).1 (h ▸ la i)
  have al (i t) : mid i ≠ l t := fun h => ao i (h.symm ▸ la t)
  have db : Disjoint (univ.image mid) (univ.image b) := by
    apply Finset.disjoint_left.mpr
    intro z m n
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨t,_,h⟩ := mem_image.mp n
    exact ab _ _ h.symm
  have eq : univ.image mid ∪ univ.image b = Aᶜ.filter (fun i => T.degree i=2) := by
    apply eq_of_subset_of_card_le
    · exact union_subset (image_subset_iff.mpr fun i _ =>
        mem_filter.mpr ⟨mem_compl.mpr (ao i),(prop i).1⟩)
        (image_subset_iff.mpr fun i _ => mem_filter.mpr ⟨mem_compl.mpr (ad i).1,deg i⟩)
    rw [card_union_of_disjoint db,card_image_of_injective _ ai,card_image_of_injective _ bi,seven]
    rw [card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  refine ⟨L,p,j,fun i => {mid i,l i},shape,pi,edges,fun i => (prop i).2.2.2,?_,?_,?_,?_⟩
  · intro i t ne
    apply Finset.disjoint_left.mpr
    intro u g h
    simp only [mem_insert,mem_singleton] at g h
    rcases g with rfl|rfl
    · exact (ai.ne ne) (h.resolve_right (al i t))
    exact (li.ne ne) (h.resolve_left (Ne.symm (al t i)))
  · intro i
    apply Finset.disjoint_left.mpr
    intro u g h
    obtain ⟨t,_,rfl⟩ := mem_image.mp g
    simp only [mem_insert,mem_singleton] at h
    cases t with
    | inl v => exact (lf i v) (h.resolve_left (Ne.symm (af i v))).symm
    | inr v => exact (lb i v) (h.resolve_left (ab i v).symm).symm
  · intro u out miss
    have ua : u ∉ A := by
      intro m
      by_cases d : T.degree u=1
      · obtain ⟨i,rfl⟩ := find _ m d
        exact miss i (by simp)
      have ui : u ∈ I := mem_filter.mpr ⟨m,d⟩
      rw [←im] at ui
      obtain ⟨v,_,rfl⟩ := mem_image.mp ui
      exact out (mem_image_of_mem p (mem_univ (Sum.inl v : Idx78)))
    have small : T.degree u ≠ 2 := by
      intro d
      have m : u ∈ univ.image mid ∪ univ.image b := by
        rw [eq]
        exact mem_filter.mpr ⟨mem_compl.mpr ua,d⟩
      rcases mem_union.mp m with m|m
      · obtain ⟨i,_,rfl⟩ := mem_image.mp m
        exact miss i (by simp)
      obtain ⟨v,_,rfl⟩ := mem_image.mp m
      exact out (mem_image_of_mem p (mem_univ (Sum.inr v : Idx78)))
    obtain ⟨v,uv⟩ := ht.connected.preconnected.exists_adj_of_nontrivial u
    have pos : 0 < T.degree u := by
      rw [←card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨_,(T.mem_neighborFinset _ _).mpr uv⟩
    have du := two u ua
    obtain ⟨w,uw,only⟩ := degree_eq_one_iff_existsUnique_adj.mp (show T.degree u=1 by omega)
    have wi : w ∈ I := by
      have wa := (part _ _ uw.symm).mpr ua
      refine mem_filter.mpr ⟨wa,fun dw => ?_⟩
      obtain ⟨i,rfl⟩ := find w wa dw
      obtain ⟨v,_,un⟩ := degree_eq_one_iff_existsUnique_adj.mp (ld i)
      have e' := (un _ uw.symm).trans (un _ (prop i).2.1).symm
      exact miss i (by simp [e'])
    rw [←im] at wi
    obtain ⟨v,_,rfl⟩ := mem_image.mp wi
    exact ⟨v,only⟩
  intro center
  let J := univ.filter fun i => j i=0
  have big (v) (cv : j v=0) : mid v ∈ T.neighborFinset (f 0) := by
    have h := (prop v).2.2.1
    rw [cv] at h
    exact (T.mem_neighborFinset _ _).mpr (((T.mem_neighborFinset _ _).mp
      (by rw [h];simp : f 0 ∈ T.neighborFinset (mid v))).symm)
  have sub : J.image mid ∪ univ.image b ⊆ T.neighborFinset (f 0) := by
    refine union_subset (image_subset_iff.mpr (fun i m => big i (mem_filter.mp m).2)) (image_subset_iff.mpr ?_)
    intro r _
    have h := (ad r).2.1
    rw [center] at h
    exact (T.mem_neighborFinset _ _).mpr h.symm
  have bound := (card_le_card sub).trans ((card_neighborFinset_eq_degree _ _).le.trans
    (boundDegreeParam79 ht part ha ka ac rfl sz _ (fm 0)))
  rw [card_union_of_disjoint (Disjoint.mono_left (image_subset_image (subset_univ J)) db),
    card_image_of_injective _ ai,card_image_of_injective _ bi,card_univ,Fintype.card_fin] at bound
  change J.card ≤ _
  omega

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem residual79 {a : ℕ} (ha : 6 ≤ a) (ka : k=2*a) (hn : 0 < n)
    (med : n ≤ 2*(high G k).card) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A)) (ac : A.card=a)
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i=1).card)
    (fail : ¬Nonempty (T.Copy G)) :
    a ≠ 8 ∧ (univ.filter fun i => T.degree i=1).card=a-3 ∧
    ∃ L p j D, shape79 L ∧ DataParam79 a T L p j D := by
  have small : ¬A.card ≤ (univ.filter fun i => T.degree i=1).card+2 :=
    fun l => fail (Old73LKS.Boundary.leavesPlus hn ht med part l)
  refine ⟨?_,by omega,extractParam79 ht part ha ka ac two (by omega)⟩
  intro h
  rw [h] at ka ac many
  subst k
  exact fail (universal79 hn med ht part ac two many)
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

set_option maxHeartbeats 4000000 in
theorem sparseParam79 {m : ℕ} (pos : 1 ≤ m) (mi : Reduced75 T G) (eq : H=high G k) (P : Hub78 G H W)
    (ws : W ⊆ H) (mx : x ∈ P.q) (hi : 3*m+3+(shared79 G H W x).card ≤ G.degree x) :
    Joint70 G H P.q (fun _ : Fin m => x) (rays78 G H P.a) := by
  let M := rays78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => filter_subset _ _
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',ray78 P i⟩)
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H P.q x v)
  by_contra! bad
  rw [Fintype.card_fin] at bad
  change Z.card+B.card < J.card+m at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card < J.card+m := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card < m := by omega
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
  let C := shared79 G H W x
  let R := J.biUnion M
  have rs : R ⊆ D := by
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have count := card_sdiff_add_card_eq_card rs
  have jr : J.card ≤ R.card := hall J
  let F := (G.neighborFinset x ∩ Hᶜ) \ (C ∪ (D \ R))
  have fs : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : 2*m ≤ F.card := by
    have d : degIn G Hᶜ x ≤ F.card + (C ∪ (D \ R)).card := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have l := card_union_le C (D \ R)
    have := LKS.Nine.splitDegree G H x
    change 3*m+3+C.card ≤ G.degree x at hi
    omega
  have low : F ⊆ (high G k)ᶜ := by rw [← eq]; exact fs.trans inter_subset_right
  have big := expand75 mi F (card_pos.mp (by omega)) low
  have sub : highNeighbors G k F ⊆ insert x Z := by
    intro v hv
    obtain ⟨vh,u,m,ad⟩ := mem_filter.mp hv
    rw [←eq] at vh
    obtain ⟨ux,ul⟩ := mem_inter.mp (fs m)
    have one : degIn G W u < 2 := lt_of_not_ge fun le =>
      (mem_sdiff.mp m).2 (mem_union_left _ (mem_filter.mpr ⟨fs m,le⟩))
    have same (l r : Fin n) (a : G.Adj u l) (b : G.Adj u r) (ml : l ∈ W) (mr : r ∈ W) : l=r := by
      by_contra ne
      have sub : ({l,r} : Finset _) ⊆ G.neighborFinset u ∩ W :=
        insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr a,ml⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr b,mr⟩))
      exact one.not_ge ((by simp [ne] : 2 ≤ ({l,r} : Finset _).card).trans (card_le_card sub))
    by_cases vq : v ∈ P.q
    · exact mem_insert.mpr (.inl (same v x ad ((G.mem_neighborFinset _ _).mp ux).symm (P.sub vq) (P.sub mx)))
    refine mem_insert.mpr (.inr ?_)
    by_contra no
    have ub := out u v ⟨(G.mem_neighborFinset _ _).mp ux,fun h => mem_compl.mp ul (ws (P.sub h)),
      vh,vq,.inr ⟨mem_compl.mp ul,ad⟩⟩ no
    apply (mem_sdiff.mp m).2
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ub,ul⟩,?_⟩)
    intro mu
    obtain ⟨i,_,g⟩ := mem_biUnion.mp mu
    obtain ⟨_,l,r⟩ := mem_filter.mp g
    exact Fin.succ_ne_zero i (P.ai (same _ _ r l (P.ah _) (P.ah _)))
  have z := (card_le_card sub).trans (card_insert_le _ _)
  have e : Z.card ≤ E.card := card_le_card subset_union_left
  omega

end LKS.Round78
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H : Finset (Fin n)}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem graftParam79 {m : ℕ} (ht : T.IsTree) (eq : H=high G k) (L : Fin 4 → Fin 5)
    (lt : ∀ i, (L i).val ≤ i.val)
    (p : Idx78 → Fin (k+1)) (pi : Injective p)
    (edges : ∀ i j, T.Adj (p i) (p j) ↔ inc78 L i j)
    (j : Fin m → Fin 5) (D : Fin m → Finset (Fin (k+1)))
    (arms : ∀ i, Arm T (p (.inl (j i))) (D i) 2)
    (apart : ∀ i l, i ≠ l → Disjoint (D i) (D l))
    (sep : ∀ i, Disjoint (univ.image p) (D i))
    (cover : ∀ i ∉ univ.image p, (∀ t, i ∉ D t) → ∃ v : Fin 5, ∀ u, T.Adj i u → u=p (.inl v))
    (a : Fin 5 → Fin n) (b : Fin 4 → Fin n) (ai : Injective a) (bi : Injective b)
    (hi : ∀ i, a i ∈ H) (lo : ∀ i, b i ∉ H)
    (ed : ∀ i l, l=L i ∨ l=i.succ → G.Adj (b i) (a l))
    (pack : Pack69 G H (univ.image a ∪ univ.image b) (a ∘ j)) : Nonempty (T.Copy G) := by
  obtain ⟨q,qr,par⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.parents ht (p (.inl 0))
  have step (i : Fin 5) : q (p (.inl i)) = p (.inl 0) ∨
      ∃ t : Fin 4, i=t.succ ∧ q (p (.inl i))=p (.inr t) := by
    induction i using WellFounded.induction (measure (fun a : Fin 5 => a.val)).wf with
    | h r ih =>
     cases r using Fin.cases with
     | zero => exact .inl qr
     | succ i =>
      have prev : q (p (.inl (L i))) ≠ p (.inr i) := by
        intro h
        have hl := lt i
        have d : (L i).val < i.succ.val := by rw [Fin.val_succ];omega
        rcases ih (L i) d with u|⟨r,v,u⟩
        · cases pi (u.symm.trans h)
        have e := Sum.inr.inj (pi (u.symm.trans h))
        subst r;rw [v,Fin.val_succ] at hl;omega
      have link := (par _ _ ((edges (.inl (L i)) (.inr i)).mpr (.inl rfl))).resolve_left prev
      exact .inr ⟨i,rfl,(par _ _ ((edges (.inl i.succ) (.inr i)).mpr (.inr rfl))).resolve_right
        (fun e => by have hh := Sum.inl.inj (pi (link.symm.trans e));have hhh := lt i;rw [hh,Fin.val_succ] at hhh;omega)⟩
  have mid (i : Fin 4) : q (p (.inr i))=p (.inl (L i)) := by
    refine (par _ _ ((edges (.inl (L i)) (.inr i)).mpr (.inl rfl))).resolve_left ?_
    intro h
    rcases step (L i) with r|⟨t,e,r⟩
    · cases pi (r.symm.trans h)
    have ee := Sum.inr.inj (pi (r.symm.trans h))
    have tt := lt i
    subst t;rw [e,Fin.val_succ] at tt;omega
  let U := univ.image p
  have up (t) (m : t ∈ U) : q t ∈ U := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    cases i with
    | inl i =>
      rcases step i with r|⟨u,_,r⟩ <;> rw [r] <;> exact mem_image_of_mem _ (mem_univ _)
    | inr i => rw [mid];exact mem_image_of_mem _ (mem_univ _)
  let g := Sum.elim a b
  have gi : Injective g := by
    rintro (i|i) (l|l) h
    · exact congrArg Sum.inl (ai h)
    · exact False.elim (lo l ((show a i=b l from h) ▸ hi i))
    · exact False.elim (lo i ((show a l=b i from h.symm) ▸ hi l))
    exact congrArg Sum.inr (bi h)
  let f := g ∘ invFun p
  have val (i) : f (p i)=g i := congrArg g (leftInverse_invFun pi i)
  let emb : PartEmb T G U := {
    toFun := f
    injOn := by
      intro t mt l ml e
      obtain ⟨i,_,rfl⟩ := mem_image.mp mt
      obtain ⟨r,_,rfl⟩ := mem_image.mp ml
      rw [val,val] at e
      exact congrArg p (gi e)
    mapAdj := by
      intro t mt l ml e
      obtain ⟨i,_,rfl⟩ := mem_image.mp mt
      obtain ⟨r,_,rfl⟩ := mem_image.mp ml
      rw [val,val]
      have t := (edges i r).mp e
      cases i <;> cases r
      · exact False.elim t
      · exact (ed _ _ t).symm
      · exact ed _ _ t
      exact False.elim t }
  have sub : U.image f ⊆ univ.image a ∪ univ.image b := by
    intro t m
    obtain ⟨u,h,rfl⟩ := mem_image.mp m
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [val]
    cases i with
    | inl i => exact mem_union_left _ (mem_image_of_mem a (mem_univ i))
    | inr i => exact mem_union_right _ (mem_image_of_mem b (mem_univ i))
  obtain ⟨c,d,ci,di,o⟩ := pack
  refine graft69 par (H:=H) (fun t m => (mem_filter.mp (eq ▸ m : t ∈ high G k)).2)
    (fun l => p (.inl (j l))) D univ (fun i _ => arms i) (fun i _ l _ => apart i l) up emb
    (fun i _ => mem_image_of_mem _ (mem_univ _)) (fun i _ => sep i) ?_ c d ci di ?_
  · intro i m no
    obtain ⟨l,e⟩ := cover i m (fun t => no t (mem_univ t))
    refine ⟨_,mem_image_of_mem p (mem_univ (.inl l)),?_,e⟩
    change f (p _) ∈ H
    rw [val];exact hi l
  intro i _
  change Offer57 G H (U.image f) (f (p (.inl (j i)))) _ _
  rw [val]
  obtain ⟨e,h,m,t,r⟩ := o i
  exact ⟨e,fun a => h (sub a),m,fun a => t (sub a),r⟩
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj] {A : Finset (Fin (k+1))}

theorem missing79 {a : ℕ} (ha : 6 ≤ a) (ka : k=2*a) (hn : 0 < n)
    (med : n ≤ 2*(high G k).card) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A)) (ac : A.card=a)
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i=1).card)
    (fail : ¬Nonempty (T.Copy G)) :
    a ≠ 8 ∧ ∃ L p j D, shape79 L ∧ DataParam79 a T L p j D ∧
      ∀ (f : Fin 5 → Fin n) (b : Fin 4 → Fin n), Injective f → Injective b →
      (∀ i, f i ∈ high G k) → (∀ i, b i ∉ high G k) →
      (∀ i l, l=L i ∨ l=i.succ → G.Adj (b i) (f l)) →
      ¬Pack69 G (high G k) (univ.image f ∪ univ.image b) (f ∘ j) := by
  obtain ⟨ne,_,L,p,j,D,shape,h⟩ := residual79 ha ka hn med ht part ac two many fail
  refine ⟨ne,L,p,j,D,shape,h,?_⟩
  intro f b fi bi fh bl ed pack
  exact fail (graftParam79 ht rfl L (fun i => Nat.le_of_lt_succ (depth79 shape i))
    p h.pi h.edges j D h.arms h.apart h.sep h.cover f b fi bi fh bl ed pack)
end LKS.Round78

