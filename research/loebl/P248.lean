import Range
/- Loebl–Komlós–Sós, partial result. Rafael Jerônimo de Lima e Silva (@rafajero)
with Codex. Lean 4.33.1. Local dependency Range from the previous result.
LKS.Round87.p248 covers all parameters a under the stated bipartition,
degree and leaf conditions. The first four blocks restore the earlier
two-branch results of rounds 53–56 in the namespace of SpiderAll82.
Previous rounds use the minimum-host deletion of @PhantasticUniverse
and Hall's theorem from Mathlib. This does not claim the full conjecture. -/
namespace Alt82
section
-- Seven53
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- Continuation at a prescribed high vertex after spending two positions. -/
theorem seven53 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 2)
    (deg : ∀ i ∈ S ∩ H, 12 ≤ degIn G S i)
    (zh : z ∈ S ∩ H) : Can G H (S.erase z) z 7 := by
  by_contra no
  obtain ⟨zs,zH⟩ := mem_inter.mp zh
  obtain ⟨C,c,zc,pc⟩ := component G H zs
  have loc := inside47 c deg
  have hi : (C ∩ H).Nonempty := ⟨z,mem_inter.mpr ⟨zc,zH⟩⟩
  have bound := surplus min eq c miss used ⟨z,zc⟩
  have rate := rate53 pc c.1 loc zc hi (t:=3) no
  have floor := floor53 hi loc
  have len := card_sdiff_add_card_inter C H
  have dense (i) (ih : i ∈ C ∩ H) (j) (jc : j ∈ C) (ij : i ≠ j) : G.Adj i j := by
    have sub : G.neighborFinset i ∩ C ⊆ C.erase i := fun _ h =>
      mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).ne.symm,(mem_inter.mp h).2⟩
    have := card_erase_add_one (mem_inter.mp ih).1
    have di := loc i ih
    unfold degIn at di
    have e := eq_of_subset_of_card_le sub (by omega)
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (e.symm ▸ mem_erase.mpr ⟨ij.symm,jc⟩ :
      j ∈ G.neighborFinset i ∩ C)).1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (C \ H).card by omega)
  obtain ⟨yc,yl⟩ := mem_sdiff.mp hy
  have zy := dense z (mem_inter.mpr ⟨zc,zH⟩) y yc (fun e => yl (e ▸ zH))
  have := card_erase_add_one (show z ∈ C ∩ H from mem_inter.mpr ⟨zc,zH⟩)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((C ∩ H).erase z).card by omega)
  obtain ⟨uz,uw⟩ := mem_erase.mp hu
  have uy := dense u uw y yc (fun e => yl (e ▸ (mem_inter.mp uw).2))
  let D := (C.erase z).erase y
  have yy := mem_erase.mpr ⟨zy.ne.symm,yc⟩
  have ud : u ∈ D := mem_erase.mpr ⟨uy.ne,mem_erase.mpr ⟨uz,(mem_inter.mp uw).1⟩⟩
  obtain ⟨P,p,up,pp⟩ := component G H ud
  have ds : D ⊆ (S.erase z).erase y := erase_subset_erase _ (erase_subset_erase _ c.1)
  have hd (v) (vh : v ∈ D ∩ H) : 10 ≤ degIn G D v := by
    have l := loc v (mem_inter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_inter.mp vh).1).2).2,(mem_inter.mp vh).2⟩)
    have e := degStep G v z (C.erase z)
    have f := degStep G v y D
    rw [insert_erase zc] at e
    rw [show insert y D=C.erase z from insert_erase yy] at f
    omega
  have hp : (P ∩ H).Nonempty := ⟨u,mem_inter.mpr ⟨up,(mem_inter.mp uw).2⟩⟩
  have rp := rate53 pp (p.1.trans ds) (inside47 p hd) up hp (t:=1)
    (fun go => no (.step zy (mem_erase.mpr ⟨zy.ne.symm,c.1 yc⟩) (.step uy.symm (ds ud) go)))
  have inc : P \ H ⊆ (C \ H).erase y := by
    intro i h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    obtain ⟨iy,ic⟩ := mem_erase.mp (p.1 a)
    exact mem_erase.mpr ⟨iy,mem_sdiff.mpr ⟨(mem_erase.mp ic).2,b⟩⟩
  have := (card_le_card inc).trans_lt (card_erase_lt_of_mem hy)
  have := floor53 hp (inside47 p hd)
  omega
end LKS.Spider
end
section
-- Six53
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

theorem six53 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 3)
    (deg : ∀ i ∈ S ∩ H, 11 ≤ degIn G S i)
    (zh : z ∈ S ∩ H) : Can G H (S.erase z) z 6 := by
  by_contra no
  obtain ⟨zs,zH⟩ := mem_inter.mp zh
  obtain ⟨C,c,zc,pc⟩ := component G H zs
  have loc := inside47 c deg
  have zcH := mem_inter.mpr ⟨zc,zH⟩
  have hi : (C ∩ H).Nonempty := ⟨z,zcH⟩
  have bound := surplus min eq c miss used ⟨z,zc⟩
  have rate := rate53 pc c.1 loc zc hi (t:=2) no
  have floor := floor53 hi loc
  have len := card_sdiff_add_card_inter C H
  have := card_erase_add_one zcH
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((C ∩ H).erase z).card by omega)
  obtain ⟨uz,uw⟩ := mem_erase.mp hu
  let L := G.neighborFinset z ∩ C
  let R := G.neighborFinset u ∩ C
  have l : 11 ≤ L.card := loc z zcH
  have r : 11 ≤ R.card := loc u uw
  have := card_union_add_card_inter L R
  have := card_le_card (show L ∪ R ⊆ C from union_subset inter_subset_right inter_subset_right)
  have := card_sdiff_add_card_inter (L ∩ R) H
  have := card_le_card (show L ∩ R ∩ H ⊆ C ∩ H from
    inter_subset_inter (inter_subset_left.trans inter_subset_right) Subset.rfl)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((L ∩ R) \ H).card by omega)
  obtain ⟨yr,yl⟩ := mem_sdiff.mp hy
  obtain ⟨yl',ur⟩ := mem_inter.mp yr
  have yc := (mem_inter.mp yl').2
  have zy := (G.mem_neighborFinset _ _).mp (mem_inter.mp yl').1
  have uy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ur).1
  let D := (C.erase z).erase y
  have yy := mem_erase.mpr ⟨zy.ne.symm,yc⟩
  have ud : u ∈ D := mem_erase.mpr ⟨uy.ne,mem_erase.mpr ⟨uz,(mem_inter.mp uw).1⟩⟩
  obtain ⟨P,p,up,pp⟩ := component G H ud
  have ds : D ⊆ (S.erase z).erase y := erase_subset_erase _ (erase_subset_erase _ c.1)
  have hd (v) (vh : v ∈ D ∩ H) : 9 ≤ degIn G D v := by
    have l := loc v (mem_inter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_inter.mp vh).1).2).2,(mem_inter.mp vh).2⟩)
    have e := degStep G v z (C.erase z)
    have f := degStep G v y D
    rw [insert_erase zc] at e
    rw [show insert y D=C.erase z from insert_erase yy] at f
    omega
  have hp : (P ∩ H).Nonempty := ⟨u,mem_inter.mpr ⟨up,(mem_inter.mp uw).2⟩⟩
  have rp := rate53 pp (p.1.trans ds) (inside47 p hd) up hp (t:=0)
    (fun go => no (.step zy (mem_erase.mpr ⟨zy.ne.symm,c.1 yc⟩) (.step uy.symm (ds ud) go)))
  have dc : D ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
  have := card_le_card (sdiff_subset_sdiff (p.1.trans dc) (Subset.refl H))
  have := floor53 hp (inside47 p hd)
  have := card_sdiff_add_card_inter P H
  have := card_sdiff_add_card_eq_card p.1
  have := card_le_card dc
  have all : (C ∩ H).erase z ⊆ P ∩ H := by
    intro v hv
    obtain ⟨vz,vw⟩ := mem_erase.mp hv
    obtain ⟨vc,vH⟩ := mem_inter.mp vw
    refine mem_inter.mpr ⟨?_,vH⟩
    by_contra vp
    have vd : v ∈ D := mem_erase.mpr ⟨fun h => yl (h ▸ vH),mem_erase.mpr ⟨vz,vc⟩⟩
    have h : ((D \ P) ∩ H).Nonempty := ⟨v,mem_inter.mpr ⟨mem_sdiff.mpr ⟨vd,vp⟩,vH⟩⟩
    have := floor53 h (inside47 (splitOff p) hd)
    have := card_sdiff_add_card_inter (D \ P) H
    omega
  have := card_le_card all
  omega
end LKS.Spider
end
section
-- Thin53
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- Low columns with at most two high neighbours can be thinned
to a large family with mutually disjoint high neighbourhoods. -/
theorem thin53 (min : IsMinimal T G) (eq : H=high G k)
    (sh : S ⊆ H) (size : 13*t ≤ S.card)
    (wide : ∀ i ∈ S, 13 ≤ degIn G Hᶜ i)
    (few : ∀ i ∈ S, ∀ y ∈ Hᶜ, G.Adj i y → degIn G H y ≤ 2) :
    ∃ M ⊆ Hᶜ, t ≤ M.card ∧ ∀ i ∈ H, degIn G M i ≤ 1 := by
  classical
  let L := Hᶜ.filter fun y => degIn G H y ≤ 2
  let F := L.powerset.filter fun M => ∀ i ∈ H, degIn G M i ≤ 1
  have empty : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [degIn]⟩
  obtain ⟨M,hm,mx⟩ := exists_max_image F card ⟨∅,empty⟩
  obtain ⟨ms,ok⟩ := mem_filter.mp hm
  have ml : M ⊆ L := mem_powerset.mp ms
  let D := H.filter fun i => 0 < degIn G M i
  have dh : D ⊆ H := filter_subset _ _
  have cost : D.card ≤ 2*M.card := by
    have q : D.card ≤ ∑ i ∈ D, degIn G M i := by
      simpa using sum_le_sum (s:=D) (f:=fun _ => 1) (g:=degIn G M)
        (fun i h => (mem_filter.mp h).2)
    rw [sum_degIn_comm] at q
    exact q.trans (DoubleCut.cap _ (fun i hi => (degIn_mono G dh i).trans (mem_filter.mp (ml hi)).2))
  refine ⟨M,ml.trans (filter_subset _ _),?_,ok⟩
  by_contra! small
  let V := S \ D
  have vh : V ⊆ H := sdiff_subset.trans sh
  have large : S.card ≤ V.card + D.card := by
    have := card_sdiff_add_card_inter S D
    have := card_le_card (show S ∩ D ⊆ D from inter_subset_right)
    unfold V;omega
  let P := privateLows G k (S ∪ D) ∩ L
  have pc : P.card < 2*(S ∪ D).card :=
    (card_le_card inter_subset_left).trans_lt (private_lt min _ (card_pos.mp
      (by have := card_le_card (show S ⊆ S ∪ D from subset_union_left);omega)))
  have cover (i) (iv : i ∈ V) (y) (yl : y ∈ Hᶜ) (iy : G.Adj i y) : y ∈ P := by
    obtain ⟨is',id⟩ := mem_sdiff.mp iv
    have yy : y ∈ L := mem_filter.mpr ⟨yl,few i is' y yl iy⟩
    have ym : y ∉ M := fun ym => id (mem_filter.mpr ⟨vh iv,card_pos.mpr
      ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iy,ym⟩⟩⟩)
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨by rwa [← eq],?_⟩,yy⟩
    intro j hj yj
    rw [← eq] at hj
    obtain ⟨jh,jd⟩ := mem_sdiff.mp hj
    have ij : i ≠ j := fun h => jd (mem_union_left _ (h ▸ is'))
    have two : G.neighborFinset y ∩ H = {i,j} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · intro v hv
        rcases mem_insert.mp hv with rfl|g
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iy.symm,vh iv⟩
        rw [mem_singleton.mp g]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yj,jh⟩
      rw [card_pair ij]
      exact (mem_filter.mp yy).2
    have better : insert y M ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset yy ml),?_⟩
      intro v hv
      by_cases vy : y ∈ G.neighborFinset v
      · have e : v ∈ G.neighborFinset y ∩ H := mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp vy).symm,hv⟩
        rw [two,mem_insert,mem_singleton] at e
        have vd : v ∉ D := by
          rcases e with rfl|rfl
          · exact id
          exact fun h => jd (mem_union_right _ h)
        have b : ¬0 < degIn G M v := fun h => vd (mem_filter.mpr ⟨hv,h⟩)
        have := degStep G v y M
        omega
      unfold degIn
      rw [inter_insert_of_notMem vy]
      exact ok v hv
    have := mx _ better
    rw [card_insert_of_notMem ym] at this
    omega
  have q : 13*V.card ≤ ∑ i ∈ V, degIn G P i := by
    rw [show 13*V.card = ∑ _ ∈ V,13 by simp [mul_comm]]
    apply sum_le_sum
    intro i iv
    apply (wide i (mem_sdiff.mp iv).1).trans
    exact card_le_card (fun y h => mem_inter.mpr ⟨(mem_inter.mp h).1,cover i iv y (mem_inter.mp h).2
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩)
  rw [sum_degIn_comm] at q
  have := q.trans (DoubleCut.cap _ (b:=2) (fun i hi =>
    (degIn_mono G vh i).trans (mem_filter.mp (mem_inter.mp hi).2).2))
  have := card_union_le S D
  omega
end LKS.Spider
end
section
-- Contact53
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}

theorem contact53 (min : IsMinimal T G) (eq : H=high G k) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (seven : A.card=7) (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    (∃ x ∈ H, ∃ y, ∃ z ∈ H, G.Adj x y ∧ G.Adj y z ∧ x ≠ z ∧
      9 ≤ degIn G H x ∧ (y ∈ H → 10 ≤ degIn G H x)) ∨
    (∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ Hᶜ, G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z ∧
      13 ≤ degIn G H x ∧ 3 ≤ degIn G H z ∧ ∀ u ∈ H, G.Adj y u → u=x) := by
  classical
  obtain ⟨hn,med,bad⟩ := min.1
  obtain ⟨_,_,ord,_,_,_,_,_⟩ := residual47 hn ht part two bal med many bad
  obtain ⟨Q,count,_,sel⟩ := Plus.roots52 hn ht part two bal med many seven bad
  rw [← eq] at med
  have hc := card_add_card_compl H
  rw [Fintype.card_fin] at hc
  have high (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ Minimal.high G k)).2
  let R := H.filter fun i => degIn G Hᶜ i ≤ 5
  have rh : R ⊆ H := filter_subset _ _
  by_contra no
  have low (i) (ir : i ∈ R) (j) (jl : j ∈ Hᶜ) (ij : G.Adj i j) (u) (uh : u ∈ H)
      (ju : G.Adj j u) : u=i := by
    by_contra ne
    have := (mem_filter.mp ir).2
    have := high i (rh ir)
    have := Nine.splitDegree G H i
    exact no (.inl ⟨i,rh ir,j,u,uh,ij,ju,Ne.symm ne,by omega,fun h => (mem_compl.mp jl h).elim⟩)
  have rich (i) (ir : i ∈ R) : 13 ≤ degIn G H i := by
    have sub : G.neighborFinset i ∩ Hᶜ ⊆ privateLows G k {i} := by
      intro j h
      obtain ⟨ij,jl⟩ := mem_inter.mp h
      refine mem_filter.mpr ⟨by rwa [←eq],?_⟩
      intro u uh ju
      rw [←eq] at uh
      exact (mem_sdiff.mp uh).2 (mem_singleton.mpr
        (low i ir j jl ((G.mem_neighborFinset _ _).mp ij) u (mem_sdiff.mp uh).1 ju))
    have d := (card_le_card sub).trans_lt (private_lt min _ (singleton_nonempty _))
    rw [card_singleton] at d
    have q := Nine.splitDegree G H i
    have := high i (rh ir)
    unfold degIn at *
    omega
  let U := H.filter fun j => ∃ i ∈ R, G.Adj i j
  have uh : U ⊆ H := filter_subset _ _
  have star (j) (_jj : j ∈ U) (i) (ir : i ∈ R) (ij : G.Adj i j)
      (u) (hh : u ∈ H) (ju : G.Adj j u) : u=i := by
    by_contra ne
    have := rich i ir
    exact no (.inl ⟨i,rh ir,j,u,hh,ij,ju,Ne.symm ne,by omega,by intros;omega⟩)
  have one (j) (jj : j ∈ U) : degIn G H j ≤ 1 := by
    obtain ⟨i,ir,ij⟩ := (mem_filter.mp jj).2
    have sub : G.neighborFinset j ∩ H ⊆ {i} := fun u h => mem_singleton.mpr
      (star j jj i ir ij u (mem_inter.mp h).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1))
    exact (card_le_card sub).trans (by simp)
  have size : 13*R.card ≤ U.card := by
    have q : 13*R.card ≤ ∑ i ∈ R, degIn G U i := by
      rw [show 13*R.card = ∑ _ ∈ R,13 by simp [mul_comm]]
      apply sum_le_sum
      intro i ir
      exact (rich i ir).trans (card_le_card fun j h => mem_inter.mpr ⟨(mem_inter.mp h).1,
        mem_filter.mpr ⟨(mem_inter.mp h).2,i,ir,(G.mem_neighborFinset _ _).mp (mem_inter.mp h).1⟩⟩)
    rw [sum_degIn_comm] at q
    simpa using q.trans (DoubleCut.cap _ (b:=1) (fun i hi => (degIn_mono G rh i).trans (one i hi)))
  have wide (j) (jj : j ∈ U) : 13 ≤ degIn G Hᶜ j := by
    have := one j jj
    have := high j (uh jj)
    have := Nine.splitDegree G H j
    omega
  have few (j) (jj : j ∈ U) (z) (zl : z ∈ Hᶜ) (jz : G.Adj j z) : degIn G H z ≤ 2 := by
    by_contra! many
    obtain ⟨i,ir,ij⟩ := (mem_filter.mp jj).2
    have sep : ¬ G.Adj i z := fun iz => ij.ne.symm (low i ir z zl iz j (uh jj) jz.symm)
    exact no (.inr ⟨i,rh ir,j,uh jj,z,zl,ij,jz,sep,rich i ir,many,star j jj i ir ij⟩)
  obtain ⟨M,ml,large,thin⟩ := thin53 min eq uh size wide few
  have a := card_sdiff_add_card_eq_card rh
  have b := card_sdiff_add_card_eq_card ml
  have := card_le_card uh
  have pay (i) (hi : i ∈ H \ R) :
      5 ≤ degIn G (Hᶜ \ M) i ∧ 14 ≤ degIn G H i + degIn G (Hᶜ \ M) i + 2 := by
    obtain ⟨hh,nr⟩ := mem_sdiff.mp hi
    have lim : ¬degIn G Hᶜ i ≤ 5 := fun v => nr (mem_filter.mpr ⟨hh,v⟩)
    have := thin i hh
    have := degIn_sdiff_add G ml i
    have := Nine.splitDegree G H i
    have := high i hh
    omega
  obtain ⟨r,ra⟩ := card_pos.mp (show 0 < A.card by omega)
  apply bad
  refine PairCut.irregular (Q:=Q) (X₀:=H \ R) (Y₀:=Hᶜ \ M) ht part ?_
    ⟨r,ra,fun i ia d => ((two i ia).not_gt d).elim⟩ high sdiff_subset
    (disjoint_compl_right.mono_right sdiff_subset) (card_pos.mp (by omega)) (by omega) ?_ ?_
  · intro j jq
    obtain ⟨ja,d,_,_,_,_,l,jl,v⟩ := sel j jq
    exact ⟨ja,d,l,jl,v.le⟩
  · intro i hi
    have := (pay i hi).1
    omega
  intro i hi
  have := (pay i hi).2
  omega
end LKS.Spider
end
section
-- Bridge53
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

theorem pairs53 (xh : x ∈ H) (fee : (H \ B).card + 1 ≤ degIn G H x) (miss : x ∉ B) :
    Run G H x B [2,2] := by
  have d : 2 ≤ degIn G (B ∩ H) x := by
    have cap : degIn G (H \ B) x < (H \ B).card := by
      apply lt_of_le_of_lt _ (card_erase_lt_of_mem (mem_sdiff.mpr ⟨xh,miss⟩))
      exact card_le_card fun i h => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp
        (mem_inter.mp h).1).ne.symm,(mem_inter.mp h).2⟩
    have s := degIn_sdiff_add G (show H \ B ⊆ H from sdiff_subset) x
    rw [show H \ (H \ B) = B ∩ H by ext; simp [and_comm]] at s
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) d)
  have := card_erase_add_one hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((G.neighborFinset x ∩ (B ∩ H)).erase i).card by
    unfold degIn at d;omega)
  obtain ⟨xi,iw⟩ := mem_inter.mp hi
  obtain ⟨ji,jf⟩ := mem_erase.mp hj
  obtain ⟨xj,jw⟩ := mem_inter.mp jf
  exact .cons (.next ((G.mem_neighborFinset _ _).mp xi) (mem_inter.mp iw).1 (.wait (mem_inter.mp iw).2))
    (.cons (.next ((G.mem_neighborFinset _ _).mp xj) (mem_erase.mpr ⟨ji,(mem_inter.mp jw).1⟩)
      (.wait (mem_inter.mp jw).2)) .nil)

theorem bridge53 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (xh : x ∈ H) (xy : G.Adj x y) (yz : G.Adj y z) (xz : x ≠ z)
    (choice : (z ∈ H ∧ 9 ≤ degIn G H x ∧ (y ∈ H → 10 ≤ degIn G H x)) ∨
      (y ∈ H ∧ z ∉ H ∧ ¬ G.Adj x z ∧ 13 ≤ degIn G H x ∧ 3 ≤ degIn G H z ∧
      ∀ u ∈ H, G.Adj y u → u=x)) :
    let S := ((univ.erase x).erase y).erase z
    ∃ W B, Draw G H S z 1 W ∧ Draw G H W z 7 B ∧ Run G H x B [2,2] := by
  intro S
  let V := (univ.erase x).erase y
  have vv : x ∉ V := by simp [V]
  have out : x ∉ S := by simp [S]
  have zV : z ∈ V := mem_erase.mpr ⟨yz.ne.symm,mem_erase.mpr ⟨xz.symm,mem_univ _⟩⟩
  have h : (H \ univ.erase x).card = 1 := by
    rw [show H \ univ.erase x = {x} by ext; simp; grind,card_singleton]
  have fee : (H \ V).card ≤ 2 := (charge49 H _ _).trans (by omega)
  have high (v) (vh : v ∈ H) : 14 ≤ G.degree v := by
    rw [←ord];exact (mem_filter.mp (eq ▸ vh : v ∈ Minimal.high G k)).2
  have first (v) (vh : v ∈ V ∩ H) : 12 ≤ degIn G V v := by
    have e := degStep G v x (univ.erase x)
    rw [insert_erase (mem_univ _),degIn_univ] at e
    have f := degStep G v y V
    rw [show insert y V = univ.erase x from insert_erase (mem_erase.mpr ⟨xy.ne.symm,mem_univ _⟩)] at f
    have := high v (mem_inter.mp vh).2
    omega
  rcases choice with ⟨zh,d,q⟩|⟨yh,zl,sep,d,rich,star⟩
  · have go := seven53 min eq vv fee first (mem_inter.mpr ⟨zV,zh⟩)
    obtain ⟨B,b,cost,_⟩ := reserve go (by decide)
    have c := charge49 H V z
    refine ⟨S,B,.wait zh,b,pairs53 xh ?_ (fun h => out (b.sub h))⟩
    by_cases sy : y ∈ H
    · have := q sy;omega
    have small : (H \ V).card = 1 := by unfold V;rw [sub49 sy,h]
    omega
  have many : 2 ≤ degIn G (S ∩ H) z := by
    have sub : G.neighborFinset z ∩ H ⊆ insert y (G.neighborFinset z ∩ (S ∩ H)) := by
      intro i hi
      obtain ⟨iz,ih⟩ := mem_inter.mp hi
      have zi := (G.mem_neighborFinset _ _).mp iz
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
        mem_inter.mpr ⟨iz,mem_inter.mpr ⟨mem_erase.mpr ⟨zi.ne.symm,mem_erase.mpr ⟨ne,
          mem_erase.mpr ⟨fun e => sep (e ▸ zi.symm),mem_univ _⟩⟩⟩,ih⟩⟩)
    have := (card_le_card sub).trans (card_insert_le _ _)
    unfold degIn at *;omega
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) many)
  have := card_erase_add_one ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((G.neighborFinset z ∩ (S ∩ H)).erase a).card by
    unfold degIn at many;omega)
  obtain ⟨za,aw⟩ := mem_inter.mp ha
  obtain ⟨ba,bf⟩ := mem_erase.mp hb
  obtain ⟨zb,bw⟩ := mem_inter.mp bf
  let W := S.erase a
  have bW : b ∈ W := mem_erase.mpr ⟨ba,(mem_inter.mp bw).1⟩
  have used : (H \ W).card ≤ 3 := by
    apply (charge49 H S a).trans
    change (H \ V.erase z).card+1 ≤ 3
    rw [sub49 zl];omega
  have miss : x ∉ W := fun h => out (mem_erase.mp h).2
  have room (u) (uw : u ∈ W ∩ H) : 11 ≤ degIn G W u := by
    have uh := (mem_inter.mp uw).2
    have un : u ≠ x := fun e => miss (e ▸ (mem_inter.mp uw).1)
    have skip : y ∉ G.neighborFinset u := fun h => un (star u uh ((G.mem_neighborFinset _ _).mp h).symm)
    have e := degStep G u x (univ.erase x)
    rw [insert_erase (mem_univ _),degIn_univ] at e
    have f : degIn G (univ.erase x) u = degIn G V u := by
      have h : insert y V = univ.erase x := insert_erase (mem_erase.mpr ⟨xy.ne.symm,mem_univ _⟩)
      calc
        _ = degIn G (insert y V) u := by rw [h]
        _ = _ := by unfold degIn;rw [inter_insert_of_notMem skip]
    have g := degStep G u z S
    rw [show insert z S = V from insert_erase zV] at g
    have l := degStep G u a W
    rw [show insert a W = S from insert_erase (mem_inter.mp aw).1] at l
    have := high u uh
    omega
  have go := six53 min eq miss used room (mem_inter.mpr ⟨bW,(mem_inter.mp bw).2⟩)
  obtain ⟨B,p,cost,_⟩ := reserve go (by decide)
  have := charge49 H W b
  exact ⟨W,B,.last ((G.mem_neighborFinset _ _).mp za) (mem_inter.mp aw).1,
    .next ((G.mem_neighborFinset _ _).mp zb) bW p,pairs53 xh (by omega)
      (fun h => miss (mem_erase.mp (p.sub h)).2)⟩
end LKS.Spider
end
section
-- Join53
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A U V D : Finset (Fin (k+1))} {r j s : Fin (k+1)}
omit [DecidableRel G.Adj] [DecidableRel T.Adj] in
theorem Done.grow53 {E : Finset (Fin (k+1))} {f : PartEmb T G U} {g : PartEmb T G V}
    (a : Done H E f) (sub : U ⊆ V) (fix : ∀ i ∈ U, g.toFun i=f.toFun i) : Done H E g := by
  intro w we wv
  obtain ⟨i,iu,ih,h⟩ := a w we (fun p => wv (sub p))
  exact ⟨i,sub iu,by rwa [fix _ iu],h⟩

theorem join53 {l m : ℕ} (ht : T.IsTree) (eq : H=high G k)
    (rj : T.Adj r j) (js : T.Adj j s) (rs : r ≠ s)
    (left : Pile T r D [2,2]) (short : Arm T s U l) (long : Arm T s V m)
    (off : Disjoint (insert s (insert j {r})) (U ∪ (V ∪ D)))
    (a : Disjoint U (V ∪ D)) (b : Disjoint V D)
    (all : univ ⊆ insert s (insert j {r}) ∪ (U ∪ (V ∪ D)))
    (xy : G.Adj x y) (yz : G.Adj y z) (xz : x ≠ z)
    (one : Draw G H (((univ.erase x).erase y).erase z) z l W)
    (two : Draw G H W z m B) (pay : Run G H x B [2,2]) : Nonempty (T.Copy G) := by
  obtain ⟨p,pr,par⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.parents ht r
  let f : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := fun _ h _ g _ => (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := fun _ h _ g e => (e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  have free : Free (univ.erase x) f := by simp [Free,f]
  have tr := mem_singleton_self r
  obtain ⟨g,gf,gp,gj,fg⟩ := move par (by simp [pr]) f free tr (by simp [rj.ne.symm])
    rj xy (mem_erase.mpr ⟨xy.ne.symm,mem_univ _⟩)
  obtain ⟨h,hf,hp,hs,gh⟩ := move par gp g gf (mem_insert_self j _) (by simp [js.ne.symm,rs.symm])
    js (by rwa [gj]) (show z ∈ (univ.erase x).erase y from
      mem_erase.mpr ⟨yz.ne.symm,mem_erase.mpr ⟨xz.symm,mem_univ _⟩⟩)
  obtain ⟨d1,d23⟩ := disjoint_union_right.mp off
  obtain ⟨P,q,qf,sub,loc,qp,hq,first⟩ :=
    place par hp h hf (mem_insert_self s _) short d1 one hs
  have sep := (disjoint_union_left.mpr ⟨d23,a⟩).mono_left loc
  obtain ⟨d2,d3⟩ := disjoint_union_right.mp sep
  obtain ⟨R,v,vf,inc,bnd,vp,qv,second⟩ := place par qp q qf
    (sub (mem_insert_self _ _)) long d2 two ((hq _ (mem_insert_self _ _)).trans hs)
  have rr : r ∈ insert s (insert j ({r} : Finset _)) := by simp
  have rx : v.toFun r=x := by
    rw [qv r (sub rr),hq r rr,gh r (mem_insert_of_mem tr),fg r tr]
  obtain ⟨Z,w,e,vw,last⟩ := realize par vp v vf (inc (sub rr)) left
    ((disjoint_union_left.mpr ⟨d3,b⟩).mono_left bnd) pay rx
  have done (i) (iz : i ∉ Z) : ∃ j ∈ Z, w.toFun j ∈ H ∧ ∀ u, T.Adj i u → u=j := by
    rcases mem_union.mp (all (mem_univ i)) with l|l
    · exact (iz (e (inc (sub l)))).elim
    rcases mem_union.mp l with u|l
    · exact ((first.grow53 inc qv).grow53 e vw) i u iz
    rcases mem_union.mp l with u|l
    · exact (second.grow53 e vw) i u iz
    exact last i l iz
  choose! j m e' t using done
  apply w.extendLeaves j m t
  intro i iz
  exact (mem_filter.mp (eq ▸ e' i iz : w.toFun (j i) ∈ high G k)).2
end LKS.Spider
end
section
-- Final53
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A U V D : Finset (Fin (k+1))} {r j s : Fin (k+1)}

/-- The common-root profile with a two-edge bridge, two pairs
at one endpoint and arms of lengths one and seven at the other. -/
theorem double53 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7)
    (rj : T.Adj r j) (js : T.Adj j s) (rs : r ≠ s)
    (left : Pile T r D [2,2]) (short : Arm T s U 1) (long : Arm T s V 7)
    (off : Disjoint (insert s (insert j {r})) (U ∪ (V ∪ D)))
    (a : Disjoint U (V ∪ D)) (b : Disjoint V D)
    (all : univ ⊆ insert s (insert j {r}) ∪ (U ∪ (V ∪ D))) : Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨_,_,ord,_⟩ := residual47 hn ht part two bal med many fail
  obtain ⟨m,J,dec,_,h⟩ := exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
  apply h.1.2.2
  rcases contact53 h rfl ht part two bal seven many with
    ⟨x,xh,y,z,zh,xy,yz,xz,q,p⟩ | ⟨x,xh,y,yh,z,zl,xy,yz,sep,q,p,star⟩
  · obtain ⟨W,B,c,d,e⟩ := bridge53 h rfl (by omega) xh xy yz xz (.inl ⟨zh,q,p⟩)
    exact join53 ht rfl rj js rs left short long off a b all xy yz xz c d e
  have xz : x ≠ z := fun e => mem_compl.mp zl (e ▸ xh)
  obtain ⟨W,B,c,d,e⟩ := bridge53 h rfl (by omega) xh xy yz xz
    (.inr ⟨yh,mem_compl.mp zl,sep,q,p,star⟩)
  exact join53 ht rfl rj js rs left short long off a b all xy yz xz c d e

theorem two53 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (fail : ¬ Nonempty (T.Copy G)) :
    (univ.filter fun i => T.degree i = 1).card = 4 ∧
      ∃ r ∈ A, ∃ s ∈ A, r ≠ s ∧ T.degree r = 3 ∧ T.degree s = 3 ∧
        ∀ i, i ≠ r → i ≠ s → T.degree i ≤ 2 := by
  obtain ⟨_,_,ord,nl,_⟩ := residual47 hn ht part two bal med many fail
  have four : (univ.filter fun i => T.degree i = 1).card = 4 := by omega
  obtain ⟨r,ra,s,sa,ne,dr,ds⟩ := branches53 hn ht part two bal med many fail
  have sr := ne.symm
  have cost := Nine.surplus39 ht (by omega)
  rw [four] at cost
  let Z := (univ : Finset (Fin (k+1))).erase r
  have sz : s ∈ Z := mem_erase.mpr ⟨sr,mem_univ _⟩
  have q : (∑ i ∈ Z, (T.degree i - 2)) + (T.degree r - 2) = ∑ i, (T.degree i - 2) :=
    sum_erase_add _ _ (mem_univ r)
  have e := sum_erase_add Z (fun i => T.degree i - 2) sz
  refine ⟨four,r,ra,s,sa,ne,by omega,by omega,?_⟩
  intro i ir is'
  have iz : i ∈ Z.erase s := mem_erase.mpr ⟨is',mem_erase.mpr ⟨ir,mem_univ _⟩⟩
  have := single_le_sum (f := fun a => T.degree a - 2) (fun _ _ => Nat.zero_le _) iz
  omega
end LKS.Spider
end
end Alt82
namespace Alt82
section
-- Five54
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- Continuation at a prescribed high vertex after spending at most three high positions. -/
theorem five54 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 3)
    (deg : ∀ i ∈ S ∩ H, 10 ≤ degIn G S i)
    (zh : z ∈ S ∩ H) : Can G H (S.erase z) z 5 := by
  by_contra no
  obtain ⟨zs,zH⟩ := mem_inter.mp zh
  obtain ⟨C,c,zc,pc⟩ := component G H zs
  have loc := inside47 c deg
  have hi : (C ∩ H).Nonempty := ⟨z,mem_inter.mpr ⟨zc,zH⟩⟩
  have bound := surplus min eq c miss used ⟨z,zc⟩
  have rate := rate53 pc c.1 loc zc hi (t:=1) no
  have floor := floor53 hi loc
  have len := card_sdiff_add_card_inter C H
  have dense (i) (ih : i ∈ C ∩ H) (j) (jc : j ∈ C) (ij : i ≠ j) : G.Adj i j := by
    have sub : G.neighborFinset i ∩ C ⊆ C.erase i := fun _ h =>
      mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).ne.symm,(mem_inter.mp h).2⟩
    have := card_erase_add_one (mem_inter.mp ih).1
    have di := loc i ih
    unfold degIn at di
    have e := eq_of_subset_of_card_le sub (by omega)
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (e.symm ▸ mem_erase.mpr ⟨ij.symm,jc⟩ :
      j ∈ G.neighborFinset i ∩ C)).1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (C \ H).card by omega)
  obtain ⟨yc,yl⟩ := mem_sdiff.mp hy
  have zy := dense z (mem_inter.mpr ⟨zc,zH⟩) y yc (fun e => yl (e ▸ zH))
  have := card_erase_add_one (show z ∈ C ∩ H from mem_inter.mpr ⟨zc,zH⟩)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((C ∩ H).erase z).card by omega)
  obtain ⟨uz,uw⟩ := mem_erase.mp hu
  have uy := dense u uw y yc (fun e => yl (e ▸ (mem_inter.mp uw).2))
  let D := (C.erase z).erase y
  have yy := mem_erase.mpr ⟨zy.ne.symm,yc⟩
  have ud : u ∈ D := mem_erase.mpr ⟨uy.ne,mem_erase.mpr ⟨uz,(mem_inter.mp uw).1⟩⟩
  obtain ⟨P,p,up,pp⟩ := component G H ud
  have ds : D ⊆ (S.erase z).erase y := erase_subset_erase _ (erase_subset_erase _ c.1)
  have hd (v) (vh : v ∈ D ∩ H) : 8 ≤ degIn G D v := by
    have l := loc v (mem_inter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_inter.mp vh).1).2).2,(mem_inter.mp vh).2⟩)
    have e := degStep G v z (C.erase z)
    have f := degStep G v y D
    rw [insert_erase zc] at e
    rw [show insert y D=C.erase z from insert_erase yy] at f
    omega
  have hp : (P ∩ H).Nonempty := ⟨u,mem_inter.mpr ⟨up,(mem_inter.mp uw).2⟩⟩
  have rp := short53 pp (p.1.trans ds) (inside47 p hd) up hp
    (fun go => no (.step zy (mem_erase.mpr ⟨zy.ne.symm,c.1 yc⟩) (.step uy.symm (ds ud) go)))
  have inc : P \ H ⊆ (C \ H).erase y := by
    intro i h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    obtain ⟨iy,ic⟩ := mem_erase.mp (p.1 a)
    exact mem_erase.mpr ⟨iy,mem_sdiff.mpr ⟨(mem_erase.mp ic).2,b⟩⟩
  have := (card_le_card inc).trans_lt (card_erase_lt_of_mem hy)
  have := card_pos.mpr hp
  omega
end LKS.Spider
end
section
-- Keep54
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

omit [DecidableRel G.Adj] in
theorem Draw.insert54 (dr : Draw G H S x t B) (out : b ∉ S) :
    Draw G H (insert b S) x t (insert b B) := by
  induction dr with
  | wait h => exact .wait h
  | @last S x y e a =>
    have yb : y ≠ b := by rintro rfl;exact out a
    rw [←erase_insert_of_ne yb.symm]
    exact .last e (mem_insert_of_mem a)
  | @next S B x y l e a _ ih =>
    have yb : y ≠ b := by rintro rfl;exact out a
    refine .next e (mem_insert_of_mem a) ?_
    rw [erase_insert_of_ne yb.symm]
    exact ih (fun h => out (mem_erase.mp h).2)

theorem Draw.loss54 (dr : Draw G H S x t B) (u : Fin n) :
    degIn G S u ≤ degIn G B u+t := by
  induction dr with
  | wait => omega
  | @last S x y e a =>
    have h := degStep G u y (S.erase y)
    rwa [insert_erase a] at h
  | @next S B x y l e a _ ih =>
    have h := degStep G u y (S.erase y)
    rw [insert_erase a] at h
    omega

/-- The first high may have degree nine. The other highs have ten
neighbors even without it, ruling out a two-high obstruction. -/
theorem keep54 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 4)
    (bh : b ∈ S ∩ H) (db : 9 ≤ degIn G S b)
    (room : ∀ i ∈ S.erase b ∩ H, 10 ≤ degIn G (S.erase b) i) :
    Can G H (S.erase b) b 4 := by
  by_contra no
  obtain ⟨bs,bH⟩ := mem_inter.mp bh
  obtain ⟨C,c,bc,pc⟩ := component G H bs
  have deg (i) (ih : i ∈ S ∩ H) : 9 ≤ degIn G S i := by
    by_cases ib : i=b
    · rwa [ib]
    have l := room i (mem_inter.mpr ⟨mem_erase.mpr ⟨ib,(mem_inter.mp ih).1⟩,(mem_inter.mp ih).2⟩)
    exact (show 9 ≤ 10 by decide).trans (l.trans
      (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _))))
  have loc := inside47 c deg
  have both : b ∈ C ∩ H := mem_inter.mpr ⟨bc,bH⟩
  have hi : (C ∩ H).Nonempty := ⟨b,both⟩
  have bound := surplus min eq c miss used ⟨b,bc⟩
  have rate := four53 pc c.1 loc bc hi no
  have floor := floor53 hi loc
  have len := card_sdiff_add_card_inter C H
  have := card_erase_add_one both
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((C ∩ H).erase b).card by omega)
  obtain ⟨ub,uw⟩ := mem_erase.mp hu
  obtain ⟨uc,uh⟩ := mem_inter.mp uw
  have singleton : (C ∩ H).erase b = {u} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hu)
    rw [card_singleton]
    omega
  have sub : G.neighborFinset u ∩ S.erase b ⊆ C \ H := by
    intro v hv
    obtain ⟨vu,vs⟩ := mem_inter.mp hv
    obtain ⟨vb,vs'⟩ := mem_erase.mp vs
    have uv := (G.mem_neighborFinset _ _).mp vu
    have vc := c.2 u uc v vs' ⟨uv,.inl uh⟩
    refine mem_sdiff.mpr ⟨vc,fun vh => uv.ne.symm ?_⟩
    have w : v ∈ (C ∩ H).erase b := mem_erase.mpr ⟨vb,mem_inter.mpr ⟨vc,vh⟩⟩
    rwa [singleton,mem_singleton] at w
  have := (room u (mem_inter.mpr ⟨mem_erase.mpr ⟨ub,c.1 uc⟩,uh⟩)).trans (card_le_card sub)
  omega
end LKS.Spider
end
section
-- Reserve54
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- Protect b while constructing the short arm. -/
theorem protect54 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (out : z ∉ S) (used : (H \ S).card ≤ 2)
    (many : 2 ≤ degIn G (S ∩ H) z) (zb : G.Adj z b) (bh : b ∈ S ∩ H)
    (db : 12 ≤ degIn G S b) (room : ∀ i ∈ S.erase b ∩ H, 12 ≤ degIn G (S.erase b) i) :
    ∃ W B, Draw G H S z 3 W ∧ Draw G H W z 5 B ∧ (H \ B).card ≤ 8 := by
  obtain ⟨bs,bH⟩ := mem_inter.mp bh
  let R := S.erase b
  have price : (H \ R).card ≤ (H \ S).card+1 := charge49 H S b
  have step := update (x:=z) price (erase_subset b S) G
  have cap : (H \ R).card ≤ 3 := by omega
  have free : z ∉ R := fun h => out (mem_erase.mp h).2
  have go := rooted min eq free cap room (r:=1) (by omega) (by decide) (t:=1) (by decide)
    (.inl ⟨by decide,by decide⟩)
  obtain ⟨P,p,h,d⟩ := reserve go (by decide)
  have br : b ∉ R := notMem_erase _ _
  have bp : b ∉ P := fun h => br (p.sub h)
  let W := insert b P
  have bw : b ∈ W := mem_insert_self _ _
  have first : Draw G H S z 3 W := by
    have q := p.insert54 br
    rwa [show insert b R=S from insert_erase bs] at q
  have left : (H \ W).card ≤ 4 := by
    have e : H \ P = insert b (H \ W) := by
      ext i
      by_cases ib : i=b
      · subst i;simp [bH,bp]
      simp [W,ib]
    rw [e,card_insert_of_notMem (show b ∉ H \ W by simp [bw])] at h
    omega
  have rest (i) (ih : i ∈ W.erase b ∩ H) : 10 ≤ degIn G (W.erase b) i := by
    rw [show W.erase b=P from erase_insert bp] at ih ⊢
    have r : 12 ≤ degIn G R i := room i (mem_inter.mpr ⟨p.sub (mem_inter.mp ih).1,(mem_inter.mp ih).2⟩)
    have := d i ih
    omega
  have e := first.loss54 b
  have cont := keep54 min eq (fun h => miss (first.sub h)) left
    (mem_inter.mpr ⟨bw,bH⟩) (by omega) rest
  have full : Can G H W z 5 := .step zb bw cont
  obtain ⟨B,q,cost,_⟩ := reserve full (by decide)
  exact ⟨W,B,first,q,by omega⟩
end LKS.Spider
end
section
-- High54
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- A high hub can pay both odd arms and itself with at most seven highs. -/
theorem high54 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 2)
    (deg : ∀ i ∈ S ∩ H, 12 ≤ degIn G S i) (zh : z ∈ S ∩ H) :
    ∃ W B, Draw G H (S.erase z) z 3 W ∧ Draw G H W z 5 B ∧
      (H \ B).card ≤ (H \ S).card+7 := by
  obtain ⟨zs,zH⟩ := mem_inter.mp zh
  let V := S.erase z
  have zv : z ∉ V := notMem_erase _ _
  have cost : (H \ V).card ≤ (H \ S).card+1 := charge49 H S z
  have cap : (H \ V).card ≤ 3 := by omega
  by_cases easy : ∃ w ∈ V, w ∉ H ∧ G.Adj z w ∧ ∃ u ∈ V, u ∈ H ∧ G.Adj w u
  · obtain ⟨w,wv,wl,zw,u,uv,uh,wu⟩ := easy
    let R := S.erase w
    let D := R.erase u
    have ws := (mem_erase.mp wv).2
    have ur : u ∈ R := mem_erase.mpr ⟨wu.ne.symm,(mem_erase.mp uv).2⟩
    have dz : z ∈ D := mem_erase.mpr ⟨(mem_erase.mp uv).1.symm,mem_erase.mpr ⟨zw.ne,zs⟩⟩
    have ds : D ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have small : (H \ D).card ≤ (H \ S).card+1 := by
      apply (charge49 H R u).trans
      unfold R
      rw [sub49 wl]
    have room (i) (ih : i ∈ D ∩ H) : 10 ≤ degIn G D i := by
      have := deg i (mem_inter.mpr ⟨ds (mem_inter.mp ih).1,(mem_inter.mp ih).2⟩)
      have e := degStep G i w R
      have f := degStep G i u D
      rw [show insert w R=S from insert_erase ws] at e
      rw [show insert u D=R from insert_erase ur] at f
      omega
    have go := five54 min eq (fun h => miss (ds h)) (by omega) room (mem_inter.mpr ⟨dz,zH⟩)
    obtain ⟨B,p,h,_⟩ := reserve go (by decide)
    have := charge49 H D z
    refine ⟨D.erase z,B,?_,p,by omega⟩
    rw [show D.erase z = (V.erase w).erase u by ext; simp only [D,R,V,mem_erase];tauto]
    exact .next zw wv (.next wu (mem_erase.mpr ⟨wu.ne.symm,uv⟩) (.wait uh))
  have sub : (G.neighborFinset z ∩ V) \ H ⊆ privateLows G k (H \ V) := by
    intro w hw
    obtain ⟨h,wl⟩ := mem_sdiff.mp hw
    obtain ⟨zw,wv⟩ := mem_inter.mp h
    refine mem_filter.mpr ⟨by rw [←eq];exact mem_compl.mpr wl,?_⟩
    intro u hu wu
    rw [←eq] at hu
    obtain ⟨uh,un⟩ := mem_sdiff.mp hu
    exact un (mem_sdiff.mpr ⟨uh,fun uv => easy ⟨w,wv,wl,
      (G.mem_neighborFinset _ _).mp zw,u,uv,uh,wu⟩⟩)
  have live (i) (ih : i ∈ S ∩ H) : 11 ≤ degIn G V i := by
    have e := degStep G i z V
    rw [show insert z V=S from insert_erase zs] at e
    have := deg i ih
    omega
  have room (i) (ih : i ∈ V ∩ H) : 11 ≤ degIn G V i :=
    live i (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp ih).1).2,(mem_inter.mp ih).2⟩)
  have start : 6 ≤ degIn G (V ∩ H) z := by
    have q := (card_le_card sub).trans_lt (private_lt min _ ⟨z,mem_sdiff.mpr ⟨zH,zv⟩⟩)
    have l := card_sdiff_add_card_inter (G.neighborFinset z ∩ V) H
    rw [inter_assoc] at l
    have m := live z zh
    unfold degIn at *
    omega
  have go := rooted min eq zv cap room start (by decide) (t:=1) (by decide)
    (.inl ⟨by decide,by decide⟩)
  obtain ⟨W,p,h,d⟩ := reserve go (by decide)
  have step := update (x:=z) (show (H \ W).card ≤ (H \ V).card+2 by omega) p.sub G
  have left (i) (ih : i ∈ W ∩ H) : 9 ≤ degIn G W i := by
    have := room i (mem_inter.mpr ⟨p.sub (mem_inter.mp ih).1,(mem_inter.mp ih).2⟩)
    have := d i ih
    omega
  have next := long53 min eq (fun e => zv (p.sub e)) (h:=5) (r:=4) (t:=0)
    (by omega) left (by omega) (by decide) (by decide) (by decide)
  obtain ⟨B,b,bill,_⟩ := reserve next (by decide)
  exact ⟨W,B,p,b,by omega⟩
end LKS.Spider
end
section
-- Bridge54
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

theorem highBridge54 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (xh : x ∈ H) (xy : G.Adj x y) (yz : G.Adj y z) (xz : x ≠ z)
    (zh : z ∈ H) (d : 9 ≤ degIn G H x) (q : y ∈ H → 10 ≤ degIn G H x) :
    let S := ((univ.erase x).erase y).erase z
    ∃ W B, Draw G H S z 3 W ∧ Draw G H W z 5 B ∧ Run G H x B [2,2] := by
  intro S
  let V := (univ.erase x).erase y
  have vv : x ∉ V := by simp [V]
  have out : x ∉ S := by simp [S]
  have zV : z ∈ V := mem_erase.mpr ⟨yz.ne.symm,mem_erase.mpr ⟨xz.symm,mem_univ _⟩⟩
  have h : (H \ univ.erase x).card = 1 := by
    rw [show H \ univ.erase x = {x} by ext; simp; grind,card_singleton]
  have fee : (H \ V).card ≤ 2 := (charge49 H _ _).trans (by omega)
  have high (v) (vh : v ∈ H) : 14 ≤ G.degree v := by
    rw [←ord];exact (mem_filter.mp (eq ▸ vh : v ∈ Minimal.high G k)).2
  have first (v) (vh : v ∈ V ∩ H) : 12 ≤ degIn G V v := by
    have e := degStep G v x (univ.erase x)
    rw [insert_erase (mem_univ _),degIn_univ] at e
    have f := degStep G v y V
    rw [show insert y V = univ.erase x from insert_erase (mem_erase.mpr ⟨xy.ne.symm,mem_univ _⟩)] at f
    have := high v (mem_inter.mp vh).2
    omega
  obtain ⟨W,B,p,b,cost⟩ := high54 min eq vv fee first (mem_inter.mpr ⟨zV,zh⟩)
  refine ⟨W,B,p,b,pairs53 xh ?_ (fun h => out (p.sub (b.sub h)))⟩
  by_cases sy : y ∈ H
  · have := q sy;omega
  have small : (H \ V).card = 1 := by unfold V;rw [sub49 sy,h]
  omega

theorem lowBridge54 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (xh : x ∈ H)
    (zl : z ∉ H) (sep : ¬ G.Adj x z) (d : 13 ≤ degIn G H x)
    (rich : 3 ≤ degIn G H z) (star : ∀ u ∈ H, G.Adj y u → u=x)
    (isolated : ∀ u ∈ H, G.Adj x u → ∀ v ∈ H, G.Adj u v → v=x) :
    let S := ((univ.erase x).erase y).erase z
    ∃ W B, Draw G H S z 3 W ∧ Draw G H W z 5 B ∧ Run G H x B [2,2] := by
  intro S
  let V := (univ.erase x).erase y
  have out : x ∉ S := by simp [S]
  have h : (H \ univ.erase x).card = 1 := by
    rw [show H \ univ.erase x = {x} by ext; simp; grind,card_singleton]
  have fee : (H \ V).card ≤ 2 := (charge49 H _ _).trans (by omega)
  have high (v) (vh : v ∈ H) : 14 ≤ G.degree v := by
    rw [←ord];exact (mem_filter.mp (eq ▸ vh : v ∈ Minimal.high G k)).2
  have many : 2 ≤ degIn G (S ∩ H) z := by
    have sub : G.neighborFinset z ∩ H ⊆ insert y (G.neighborFinset z ∩ (S ∩ H)) := by
      intro i hi
      obtain ⟨iz,ih⟩ := mem_inter.mp hi
      have zi := (G.mem_neighborFinset _ _).mp iz
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
        mem_inter.mpr ⟨iz,mem_inter.mpr ⟨mem_erase.mpr ⟨zi.ne.symm,mem_erase.mpr ⟨ne,
          mem_erase.mpr ⟨fun e => sep (e ▸ zi.symm),mem_univ _⟩⟩⟩,ih⟩⟩)
    have := (card_le_card sub).trans (card_insert_le _ _)
    unfold degIn at *;omega
  obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) many)
  obtain ⟨zb,bw⟩ := mem_inter.mp hb
  obtain ⟨bs,bH⟩ := mem_inter.mp bw
  have used : (H \ S).card ≤ 2 := by
    change (H \ V.erase z).card ≤ 2
    rw [sub49 zl];exact fee
  have bx : b ≠ x := fun e => out (e ▸ bs)
  have free (u) (uw : u ∈ S ∩ H) : 12 ≤ degIn G (S.erase b) u := by
    have uh := (mem_inter.mp uw).2
    have un : u ≠ x := fun e => out (e ▸ (mem_inter.mp uw).1)
    have skip : y ∉ G.neighborFinset u := fun h => un (star u uh ((G.mem_neighborFinset _ _).mp h).symm)
    let j := if G.Adj u b then b else x
    have sub : G.neighborFinset u ⊆ insert j (insert z (G.neighborFinset u ∩ S.erase b)) := by
      intro i hi
      have ui := (G.mem_neighborFinset _ _).mp hi
      by_cases iz : i=z
      · exact mem_insert_of_mem (mem_insert.mpr (.inl iz))
      by_cases ib : i=b
      · subst i;exact mem_insert.mpr (.inl (by simp [j,ui]))
      by_cases ix : i=x
      · subst i
        have nb : ¬ G.Adj u b := fun e => bx (isolated u uh ui.symm b bH e)
        exact mem_insert.mpr (.inl (by simp [j,nb]))
      exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hi,mem_erase.mpr
        ⟨ib,mem_erase.mpr ⟨iz,mem_erase.mpr ⟨fun e => skip (e ▸ hi),
          mem_erase.mpr ⟨ix,mem_univ _⟩⟩⟩⟩⟩))
    have cap := (card_le_card sub).trans (card_insert_le _ _)
    rw [G.card_neighborFinset_eq_degree] at cap
    have := card_insert_le z (G.neighborFinset u ∩ S.erase b)
    have := high u uh
    unfold degIn
    omega
  have db : 12 ≤ degIn G S b := (free b bw).trans
    (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _)))
  have room (u) (uw : u ∈ S.erase b ∩ H) : 12 ≤ degIn G (S.erase b) u :=
    free u (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp uw).1).2,(mem_inter.mp uw).2⟩)
  obtain ⟨W,B,p,q,cost⟩ := protect54 min eq out (notMem_erase _ _) used many
    ((G.mem_neighborFinset _ _).mp zb) bw db room
  exact ⟨W,B,p,q,pairs53 xh (by omega) (fun h => out (p.sub (q.sub h)))⟩
end LKS.Spider
end
section
-- Final54
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A U V D : Finset (Fin (k+1))} {r j s : Fin (k+1)}

/-- The common-root profile with a two-edge bridge, two pairs
at one endpoint and arms of lengths three and five at the other. -/
theorem p270_54 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7)
    (rj : T.Adj r j) (js : T.Adj j s) (rs : r ≠ s)
    (left : Pile T r D [2,2]) (short : Arm T s U 3) (long : Arm T s V 5)
    (off : Disjoint (insert s (insert j {r})) (U ∪ (V ∪ D)))
    (a : Disjoint U (V ∪ D)) (b : Disjoint V D)
    (all : univ ⊆ insert s (insert j {r}) ∪ (U ∪ (V ∪ D))) : Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨_,_,ord,_⟩ := residual47 hn ht part two bal med many fail
  obtain ⟨m,J,dec,_,h⟩ := exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
  apply h.1.2.2
  rcases contact53 h rfl ht part two bal seven many with
    ⟨x,xh,y,z,zh,xy,yz,xz,q,p⟩ | ⟨x,xh,y,yh,z,zl,xy,yz,sep,q,p,star⟩
  · obtain ⟨W,B,c,d,e⟩ := highBridge54 h rfl (by omega) xh xy yz xz zh q p
    exact join53 ht rfl rj js rs left short long off a b all xy yz xz c d e
  have xz : x ≠ z := fun e => mem_compl.mp zl (e ▸ xh)
  have isolated (u) (uh : u ∈ high J k) (xu : J.Adj x u)
      (v) (vh : v ∈ high J k) (uv : J.Adj u v) : v=x := by
    by_contra ne
    obtain ⟨W,B,c,d,e⟩ := highBridge54 h rfl (by omega) xh xu uv (Ne.symm ne) vh
      (by omega) (fun _ => by omega)
    exact h.1.2.2 (join53 ht rfl rj js rs left short long off a b all xu uv (Ne.symm ne) c d e)
  obtain ⟨W,B,c,d,e⟩ := lowBridge54 h rfl (by omega) xh (mem_compl.mp zl) sep q p star isolated
  exact join53 ht rfl rj js rs left short long off a b all xy yz xz c d e
end LKS.Spider
end
end Alt82
namespace Alt82
section
-- Span55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

/-- Costs for an arbitrary set of occupied positions.  Non-neighbours
do not count against the remaining degree. -/
theorem span55 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H S : Finset (Fin n)) (u : Fin n) :
    degIn G Sᶜ u + degIn G S u = G.degree u ∧
    G.degree u ≤ degIn G Sᶜ u + S.card ∧
    degIn G H u = degIn G (Sᶜ ∩ H) u + degIn G (S ∩ H) u ∧
    (u ∈ S ∩ H → degIn G H u + 1 ≤ degIn G (Sᶜ ∩ H) u + (S ∩ H).card) := by
  have e := degIn_union_of_disjoint G (disjoint_compl_left (a:=S)) u
  rw [union_comm Sᶜ S,union_compl,degIn_univ] at e
  have h : degIn G H u = degIn G (Sᶜ ∩ H) u + degIn G (S ∩ H) u := by
    rw [←degIn_union_of_disjoint G (disjoint_compl_left.mono
      (inter_subset_left : Sᶜ ∩ H ⊆ Sᶜ) (inter_subset_left : S ∩ H ⊆ S))]
    rw [←union_inter_distrib_right,union_comm Sᶜ S,union_compl,univ_inter]
  have cap : degIn G S u ≤ S.card := card_le_card inter_subset_right
  refine ⟨e.symm,by omega,h,fun us => ?_⟩
  have lt : degIn G (S ∩ H) u < (S ∩ H).card := by
    apply lt_of_le_of_lt _ (card_erase_lt_of_mem us)
    exact card_le_card fun i hi => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp
      (mem_inter.mp hi).1).ne.symm,(mem_inter.mp hi).2⟩
  omega

theorem room55 (eq : H=high G k) (cost : S.card+d ≤ k) :
    ∀ i ∈ Sᶜ ∩ H, d ≤ degIn G Sᶜ i := by
  intro i ih
  have h : k ≤ G.degree i := (mem_filter.mp (eq ▸ (mem_inter.mp ih).2 : i ∈ high G k)).2
  have := (span55 G H S i).2.1
  omega

theorem pay55 (h : x ∈ S ∩ H) (z : Fin n)
    (rich : (S ∩ H).card + 6 ≤ degIn G H x) (go : Can G H (Sᶜ.erase z) z 5) :
    ∃ B, Draw G H (insert z S)ᶜ z 5 B ∧ Run G H x B [2,2] := by
  obtain ⟨B,p,cost,_⟩ := reserve go (by decide)
  have ch := charge49 H Sᶜ z
  rw [show H \ Sᶜ = S ∩ H by ext; simp [and_comm]] at ch
  have miss : x ∉ B := fun e => mem_compl.mp (mem_erase.mp (p.sub e)).2 (mem_inter.mp h).1
  rw [show (insert z S)ᶜ = Sᶜ.erase z by ext; simp]
  exact ⟨B,p,pairs53 (mem_inter.mp h).2 (by omega) miss⟩

/-- Mixed bridge. At most three high positions have been used before z. -/
theorem mixed55 (min : IsMinimal T G) (eq : H=high G k)
    (cost : S.card+10 ≤ k) (used : (S ∩ H).card ≤ 3) (xh : x ∈ S ∩ H)
    (zh : z ∈ H) (r : z ∉ S) (rich : (S ∩ H).card + 6 ≤ degIn G H x) :
    ∃ B, Draw G H (insert z S)ᶜ z 5 B ∧ Run G H x B [2,2] := by
  have miss : x ∉ Sᶜ := fun h => mem_compl.mp h (mem_inter.mp xh).1
  have cap : (H \ Sᶜ).card ≤ 3 := by
    rwa [show H \ Sᶜ = S ∩ H by ext; simp [and_comm]]
  exact pay55 xh z rich (five54 min eq miss cap (room55 eq cost)
    (mem_inter.mpr ⟨mem_compl.mpr r,zh⟩))

/-- The bridge may be entirely high when both ends have enough starts. -/
theorem full55 (min : IsMinimal T G) (eq : H=high G k)
    (cost : S.card+10 ≤ k) (used : (S ∩ H).card ≤ 4) (xh : x ∈ S ∩ H)
    (zh : z ∈ H) (rich : 10 ≤ degIn G H x) (endpts : 8 ≤ degIn G H z) :
    ∃ B, Draw G H (insert z S)ᶜ z 5 B ∧ Run G H x B [2,2] := by
  let J := insert z S
  have zz : z ∈ J ∩ H := mem_inter.mpr ⟨mem_insert_self _ _,zh⟩
  have bill : (J ∩ H).card ≤ 5 := by
    unfold J
    rw [insert_inter_of_mem zh]
    exact (card_insert_le _ _).trans (by omega)
  have start := (span55 G H J z).2.2.2 zz
  have cap : (H \ Jᶜ).card ≤ 5 := by
    rwa [show H \ Jᶜ = J ∩ H by ext; simp [and_comm]]
  have room : J.card+9 ≤ k := by
    have : J.card ≤ S.card+1 := card_insert_le _ _
    omega
  have go := long53 min eq (show z ∉ Jᶜ from fun h => mem_compl.mp h (mem_inter.mp zz).1)
    cap (t:=0) (room55 eq room) (r:=4) (by omega) (by decide) (by decide) (by decide)
  apply pay55 xh z (by omega)
  rwa [show Sᶜ.erase z = Jᶜ by ext; simp [J]]
end LKS.Spider
end
section
-- Reverse55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

/-- Five steps at free degree seven, provided the starting list is large. -/
theorem starts55 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) {h : ℕ} (used : (H \ S).card ≤ h)
    (deg : ∀ u ∈ S ∩ H, 7 ≤ degIn G S u)
    (start : h ≤ degIn G (S ∩ H) x) (pos : 0 < h) :
    Can G H S x 5 := by
  by_contra no
  let J := G.neighborFinset x ∩ (S ∩ H)
  change h ≤ J.card at start
  have js : J ⊆ S := inter_subset_right.trans inter_subset_left
  have jh : J ⊆ H := inter_subset_right.trans inter_subset_right
  obtain ⟨C,c,all,bill⟩ := weight53 G H S J 3 0 1 (by
    intro B b pc bn
    obtain ⟨u,hu⟩ := bn
    obtain ⟨ub,uj⟩ := mem_inter.mp hu
    rw [add_zero,one_mul]
    exact failLong50 pc b.1 (inside47 b deg) ub (jh uj)
      (fun go => no (.step ((G.mem_neighborFinset _ _).mp (mem_inter.mp uj).1) (js uj) go)))
  rw [inter_eq_right.mpr js] at all
  have le := start.trans (card_le_card (subset_inter all jh))
  have v := surplus min eq c miss used ((card_pos.mp (pos.trans_le start)).mono all)
  omega

/-- Reserve both high exits at z and build the long arm at x first.
Neither the degree nor the colour of z is prescribed. -/
theorem reverse55 (min : IsMinimal T G) (eq : H=high G k)
    (cost : S.card+9 ≤ k) (used : (S ∩ H).card ≤ 3) (xh : x ∈ S ∩ H)
    (rich : 9 ≤ degIn G H x) (ends : 2 ≤ degIn G (Sᶜ ∩ H) z) :
    ∃ B, Draw G H Sᶜ x 5 B ∧ Run G H z B [2,2] := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) ends)
  have := card_erase_add_one hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((G.neighborFinset z ∩ (Sᶜ ∩ H)).erase i).card by
    unfold degIn at ends;omega)
  obtain ⟨zi,iw⟩ := mem_inter.mp hi
  obtain ⟨ji,jf⟩ := mem_erase.mp hj
  obtain ⟨zj,jw⟩ := mem_inter.mp jf
  obtain ⟨ii,ih⟩ := mem_inter.mp iw
  obtain ⟨jj,jh⟩ := mem_inter.mp jw
  let D := insert j (insert i S)
  have fee : (D ∩ H).card ≤ 5 := by
    unfold D
    rw [insert_inter_of_mem jh,insert_inter_of_mem ih]
    have := card_insert_le i (S ∩ H)
    exact (card_insert_le _ _).trans (by omega)
  have live : D.card + 7 ≤ k := by
    have := card_insert_le i S
    have : D.card ≤ (insert i S).card+1 := card_insert_le _ _
    omega
  have xd : x ∈ D ∩ H := mem_inter.mpr ⟨mem_insert_of_mem
    (mem_insert_of_mem (mem_inter.mp xh).1),(mem_inter.mp xh).2⟩
  have first := (span55 G H D x).2.2.2 xd
  have paid : (H \ Dᶜ).card ≤ 5 := by rwa [show H \ Dᶜ = D ∩ H by ext; simp [and_comm]]
  have go := starts55 min eq (show x ∉ Dᶜ from fun h => mem_compl.mp h (mem_inter.mp xd).1)
    paid (room55 eq live) (by omega) (by decide)
  obtain ⟨P,p,_,_⟩ := reserve go (by decide)
  have q := p.insert54 (show j ∉ Dᶜ by simp [D])
  have e : insert j Dᶜ = Sᶜ.erase i := by
    ext v
    by_cases vj : v=j
    · subst v;simp [ji,mem_compl.mp jj]
    simp [D,vj]
  rw [e] at q
  have r := q.insert54 (notMem_erase i _)
  rw [insert_erase ii] at r
  exact ⟨_,r,.cons (.next ((G.mem_neighborFinset _ _).mp zi) (mem_insert_self _ _) (.wait ih))
    (.cons (.next ((G.mem_neighborFinset _ _).mp zj)
      (mem_erase.mpr ⟨ji,mem_insert_of_mem (mem_insert_self _ _)⟩) (.wait jh)) .nil)⟩
end LKS.Spider
end
section
-- Path55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

structure Chain55 {α : Type} (F : SimpleGraph α) (x y u v z : α) : Prop where
  xy : F.Adj x y
  yu : F.Adj y u
  uv : F.Adj u v
  vz : F.Adj v z
  xu : x ≠ u
  xv : x ≠ v
  xz : x ≠ z
  yv : y ≠ v
  yz : y ≠ z
  uz : u ≠ z

def Access55 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) : Prop :=
  ∃ x y u v z, Chain55 G x y u v z ∧ z ∈ H ∧
    ∃ B, Draw G H ({z,v,u,y,x} : Finset (Fin n))ᶜ z 5 B ∧ Run G H x B [2,2]

theorem take55 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (p : Chain55 G x y u v z) (xh : x ∈ H) (zh : z ∈ H)
    (cap : 9 ≤ degIn G H x ∨ (8 ≤ degIn G H x ∧ y ∉ H))
    (vl : v ∉ H) : Access55 G H := by
  let S : Finset (Fin n) := {v,u,y,x}
  have c : S.card ≤ 4 := by
    simp [S,p.yv.symm,p.xv.symm,p.xu.symm,p.xy.ne.symm,p.yu.ne.symm,p.uv.ne.symm]
  have r : z ∉ S := by simp [S,p.vz.ne.symm,p.uz.symm,p.yz.symm,p.xz.symm]
  have h : (S ∩ H).card ≤ 3 ∧ (S ∩ H).card + 6 ≤ degIn G H x := by
    have sub : S ∩ H ⊆ insert u ({y,x} ∩ H) := by
      intro i hi
      obtain ⟨is',ih⟩ := mem_inter.mp hi
      rcases mem_insert.mp is' with e|w
      · exact (vl (e ▸ ih)).elim
      exact mem_insert.mpr ((mem_insert.mp w).imp_right fun iy => mem_inter.mpr ⟨iy,ih⟩)
    have f := (card_le_card sub).trans (card_insert_le _ _)
    rcases cap with a|⟨a,yl⟩
    · have := (card_le_card (inter_subset_left : ({y,x} : Finset _) ∩ H ⊆ {y,x})).trans
        (card_insert_le y {x})
      rw [card_singleton] at this
      omega
    rw [insert_inter_of_notMem yl] at f
    have := card_le_card (inter_subset_left : ({x} : Finset _) ∩ H ⊆ {x})
    rw [card_singleton] at this
    omega
  exact ⟨x,y,u,v,z,p,zh,mixed55 min eq (by omega : S.card+10 ≤ k) h.1
    (mem_inter.mpr ⟨by simp,xh⟩) zh r h.2⟩

theorem takeMid55 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (p : Chain55 G x y u v z) (xh : x ∈ H) (zh : z ∈ H)
    (cap : 9 ≤ degIn G H x) (ul : u ∉ H) : Access55 G H := by
  let S : Finset (Fin n) := {v,u,y,x}
  have c : S.card ≤ 4 := by
    simp [S,p.yv.symm,p.xv.symm,p.xu.symm,p.xy.ne.symm,p.yu.ne.symm,p.uv.ne.symm]
  have r : z ∉ S := by simp [S,p.vz.ne.symm,p.uz.symm,p.yz.symm,p.xz.symm]
  have h : (S ∩ H).card ≤ 3 := by
    have sub : S ∩ H ⊆ ({v,y,x} : Finset _) := by
      intro i hi
      simp only [S,mem_inter,mem_insert,mem_singleton] at hi ⊢
      grind
    apply (card_le_card sub).trans
    simp [p.yv.symm,p.xv.symm,p.xy.ne.symm]
  exact ⟨x,y,u,v,z,p,zh,mixed55 min eq (by omega : S.card+10 ≤ k) h
    (mem_inter.mpr ⟨by simp,xh⟩) zh r (by change (S ∩ H).card+6 ≤ _; omega)⟩

theorem takeFull55 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (p : Chain55 G x y u v z) (xh : x ∈ H) (zh : z ∈ H)
    (cap : 10 ≤ degIn G H x) (last : 8 ≤ degIn G H z) : Access55 G H := by
  let S : Finset (Fin n) := {v,u,y,x}
  have c : S.card ≤ 4 := by
    simp [S,p.yv.symm,p.xv.symm,p.xu.symm,p.xy.ne.symm,p.yu.ne.symm,p.uv.ne.symm]
  exact ⟨x,y,u,v,z,p,zh,full55 min eq (by omega : S.card+10 ≤ k)
    ((card_le_card inter_subset_left).trans c) (mem_inter.mpr ⟨by simp,xh⟩) zh cap last⟩

theorem takeBack55 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (p : Chain55 G x y u v z) (xh : x ∈ H) (ul : u ∉ H) (zl : z ∉ H)
    (cap : 9 ≤ degIn G H x) (ends : 2 ≤ degIn G (({x,y,u,v,z} : Finset _)ᶜ ∩ H) z) :
    Access55 G H := by
  let S : Finset (Fin n) := {x,y,u,v,z}
  have c : S.card ≤ 5 := by
    simp [S,p.xu,p.xv,p.xz,p.yv,p.yz,p.uz,p.xy.ne,p.yu.ne,p.uv.ne,p.vz.ne]
  have h : (S ∩ H).card ≤ 3 := by
    have sub : S ∩ H ⊆ ({x,y,v} : Finset _) := by
      intro i hi
      simp only [S,mem_inter,mem_insert,mem_singleton] at hi ⊢
      grind
    apply (card_le_card sub).trans
    simp [p.yv,p.xv,p.xy.ne]
  exact ⟨z,v,u,y,x,⟨p.vz.symm,p.uv.symm,p.yu.symm,p.xy.symm,p.uz.symm,p.yz.symm,
    p.xz.symm,p.yv.symm,p.xv.symm,p.xu.symm⟩,xh,
    reverse55 min eq (by omega : S.card+9 ≤ k) h (mem_inter.mpr ⟨by simp,xh⟩) cap ends⟩
end LKS.Spider
end
section
-- Rich55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
variable {R U V M D L Y : Finset (Fin n)}
variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Access55 G H)
include min eq ord no

/-- A two-step landing has only private low neighbours if no mixed
bridge works. A low intermediate vertex saves one further position. -/
theorem via55 (xh : x ∈ H) (uh : u ∈ H) (xy : G.Adj x y) (yu : G.Adj y u)
    (xu : x ≠ u) (cap : 9 ≤ degIn G H x ∨ (8 ≤ degIn G H x ∧ y ∉ H)) :
    9 ≤ degIn G H u ∧ (y ∉ H → 10 ≤ degIn G H u) := by
  let F := G.neighborFinset u ∩ Hᶜ
  have localize (v) (hv : v ∈ F) (vy : v ≠ y) (z) (zh : z ∈ H) (vz : G.Adj v z)
      (zy : z ≠ y) (zx : z ≠ x) (zu : z ≠ u) : False := by
    obtain ⟨uv,vl⟩ := mem_inter.mp hv
    have out := mem_compl.mp vl
    exact no (take55 min eq ord
      ⟨xy,yu,(G.mem_neighborFinset _ _).mp uv,vz,xu,fun e => out (e ▸ xh),
        zx.symm,vy.symm,zy.symm,zu.symm⟩ xh zh cap out)
  have hi : 14 ≤ G.degree u := by rw [←ord];exact (mem_filter.mp (eq ▸ uh : u ∈ high G k)).2
  have spl : degIn G H u + F.card = G.degree u := Nine.splitDegree G H u
  by_cases yh : y ∈ H
  · have sub : F ⊆ privateLows G k {x,y,u} := by
      intro v hv
      refine mem_filter.mpr ⟨by rw [←eq];exact (mem_inter.mp hv).2,?_⟩
      intro z hz vz
      rw [←eq] at hz
      obtain ⟨zh,out⟩ := mem_sdiff.mp hz
      simp only [mem_insert,mem_singleton,not_or] at out
      exact localize v hv (fun e => mem_compl.mp (mem_inter.mp hv).2 (e.symm ▸ yh))
        z zh vz out.2.1 out.1 out.2.2
    have l := (card_le_card sub).trans_lt (private_lt min _ (insert_nonempty _ _))
    rw [show ({x,y,u} : Finset _).card=3 by simp [xy.ne,xu,yu.ne]] at l
    exact ⟨by omega,fun e => (e yh).elim⟩
  have sub : F.erase y ⊆ privateLows G k {x,u} := by
    intro v hv
    obtain ⟨vy,hf⟩ := mem_erase.mp hv
    refine mem_filter.mpr ⟨by rw [←eq];exact (mem_inter.mp hf).2,?_⟩
    intro z hz vz
    rw [←eq] at hz
    obtain ⟨zh,out⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton,not_or] at out
    exact localize v hf vy z zh vz (fun e => yh (e ▸ zh)) out.1 out.2
  have l := (card_le_card sub).trans_lt (private_lt min _ (insert_nonempty _ _))
  rw [card_pair xu] at l
  have := card_erase_add_one (show y ∈ F from mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr yu.symm,mem_compl.mpr yh⟩)
  exact ⟨by omega,fun _ => by omega⟩

theorem jump55 (xh : x ∈ H) (rich : 8 ≤ degIn G H x) : 10 ≤ degIn G H x := by
  by_cases h : ∃ y ∈ Hᶜ, G.Adj x y ∧ ∃ u ∈ H, u ≠ x ∧ G.Adj y u
  · obtain ⟨y,yl,xy,u,uh,ux,yu⟩ := h
    have v := (via55 min eq ord no xh uh xy yu ux.symm (.inr ⟨rich,mem_compl.mp yl⟩)).1
    exact (via55 min eq ord no uh xh yu.symm xy.symm ux (.inl v)).2 (mem_compl.mp yl)
  have sub : G.neighborFinset x ∩ Hᶜ ⊆ privateLows G k {x} := by
    intro y hy
    obtain ⟨xy,yl⟩ := mem_inter.mp hy
    refine mem_filter.mpr ⟨by rwa [←eq],?_⟩
    intro u hu yu
    rw [←eq] at hu
    exact h ⟨y,yl,(G.mem_neighborFinset _ _).mp xy,u,(mem_sdiff.mp hu).1,
      fun e => (mem_sdiff.mp hu).2 (mem_singleton.mpr e),yu⟩
  have l := (card_le_card sub).trans_lt (private_lt min _ (singleton_nonempty _))
  rw [card_singleton] at l
  have hi : 14 ≤ G.degree x := by rw [←ord];exact (mem_filter.mp (eq ▸ xh : x ∈ high G k)).2
  have := Nine.splitDegree G H x
  unfold degIn at *
  omega

theorem stop55 (p : Chain55 G x y u v z) (xh : x ∈ H) (uh : u ∈ H) (zh : z ∈ H)
    (rich : 10 ≤ degIn G H x) : False := by
  have m := (via55 min eq ord no xh uh p.xy p.yu p.xu (.inl (by omega))).1
  have l := (via55 min eq ord no uh zh p.uv p.vz p.uz (.inl m)).1
  exact no (takeFull55 min eq ord p xh zh rich (by omega))
end LKS.Spider
end
section
-- Fans55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
theorem pick55 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n)
    (H B : Finset (Fin n)) (size : B.card < degIn G H x) :
    ∃ y ∈ H, y ∉ B ∧ G.Adj x y := by
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr (show ¬ G.neighborFinset x ∩ H ⊆ B from
    fun h => size.not_ge (card_le_card h))
  obtain ⟨e,out⟩ := mem_sdiff.mp hy
  exact ⟨y,(mem_inter.mp e).2,out,(G.mem_neighborFinset _ _).mp (mem_inter.mp e).1⟩

variable {R U V M D L Y : Finset (Fin n)}
variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Access55 G H)
include min eq ord no
theorem fan55 (xh : x ∈ H) (rich : 10 ≤ degIn G H x)
    (_yh : y ∈ H) (vh : v ∈ H) (xy : G.Adj x y) (xv : G.Adj x v)
    (hy : 3 ≤ degIn G H y) (hv : 3 ≤ degIn G H v) : y=v := by
  by_contra yv
  obtain ⟨u,uh,out,yu⟩ := pick55 G y H {x,v} (by rw [card_pair xv.ne];omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  have ur := (via55 min eq ord no xh uh xy yu (Ne.symm out.1) (.inl (by omega))).1
  have find : ∃ z ∈ H, z ≠ x ∧ z ≠ u ∧ z ≠ y ∧ G.Adj v z := by
    by_cases vy : G.Adj v y
    · have big := (via55 min eq ord no xh vh xy vy.symm xv.ne (.inl (by omega))).1
      obtain ⟨z,zh,ne,vz⟩ := pick55 G v H {x,u,y} (by
        rw [show ({x,u,y} : Finset _).card=3 by simp [(Ne.symm out.1),xy.ne,yu.ne.symm]]
        omega)
      simp only [mem_insert,mem_singleton,not_or] at ne
      exact ⟨z,zh,ne.1,ne.2.1,ne.2.2,vz⟩
    obtain ⟨z,zh,ne,vz⟩ := pick55 G v H {x,u} (by rw [card_pair (Ne.symm out.1)];omega)
    simp only [mem_insert,mem_singleton,not_or] at ne
    exact ⟨z,zh,ne.1,ne.2,fun e => vy (e ▸ vz),vz⟩
  obtain ⟨z,zh,zx,zu,zy,vz⟩ := find
  exact stop55 min eq ord no
    ⟨yu.symm,xy.symm,xv,vz,out.1,out.2,zu.symm,yv,zy.symm,zx.symm⟩ uh xh zh
      (jump55 min eq ord no uh (by omega))

/-- Each vertex in the dense set contributes at least nine contacts,
and each contact is shared by at most two dense vertices. -/
theorem many55 (rh : R ⊆ H) (rich : ∀ i ∈ R, 10 ≤ degIn G H i) :
    ∃ S ⊆ H \ R, 9*R.card ≤ 2*S.card ∧ ∀ y ∈ S,
      degIn G H y ≤ 2 ∧ ∃ x ∈ R, G.Adj x y := by
  let S := H.filter fun y => degIn G H y ≤ 2 ∧ ∃ x ∈ R, G.Adj x y
  have sh : S ⊆ H \ R := by
    intro i hi
    obtain ⟨ih,h,_⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨ih,fun ir => by have := rich i ir;omega⟩
  refine ⟨S,sh,?_,fun i h => (mem_filter.mp h).2⟩
  have cnt : 9*R.card ≤ ∑ i ∈ R, degIn G S i := by
    rw [show 9*R.card=∑ _ ∈ R,9 by simp [mul_comm]]
    apply sum_le_sum
    intro i ir
    let N := G.neighborFinset i ∩ H
    have one : (N \ S).card ≤ 1 := by
      apply card_le_one.mpr
      have f (y) (hy : y ∈ N \ S) : y ∈ H ∧ G.Adj i y ∧ 3 ≤ degIn G H y := by
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        obtain ⟨iy,yh⟩ := mem_inter.mp a
        have e := (G.mem_neighborFinset _ _).mp iy
        refine ⟨yh,e,?_⟩
        by_contra h
        exact b (mem_filter.mpr ⟨yh,by omega,i,ir,e⟩)
      intro y hy v hv
      obtain ⟨yh,iy,q⟩ := f y hy
      obtain ⟨vh,iv,p⟩ := f v hv
      exact fan55 min eq ord no (rh ir) (rich i ir) yh vh iy iv q p
    have := card_sdiff_add_card_inter N S
    have : 10 ≤ N.card := rich i ir
    have : (N ∩ S).card ≤ degIn G S i :=
      card_le_card (inter_subset_inter inter_subset_left (Subset.refl _))
    omega
  rw [sum_degIn_comm] at cnt
  exact cnt.trans (DoubleCut.cap _ (b:=2) (fun i hi =>
    (degIn_mono G rh i).trans (mem_filter.mp hi).2.1))
end LKS.Spider
end
section
-- Near55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
variable {R U V M D L Y : Finset (Fin n)}
variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Access55 G H)
include min eq ord no
variable (rh : R ⊆ H) (rich : ∀ i ∈ R, 10 ≤ degIn G H i)
    (sh : S ⊆ H \ R) (touch : ∀ y ∈ S, degIn G H y ≤ 2 ∧ ∃ x ∈ R, G.Adj x y)
include rh rich sh touch
theorem near55 (ys : y ∈ S) (ul : u ∈ Hᶜ) (yu : G.Adj y u)
    (vb : v ∈ H \ R) (yv : y ≠ v) (uv : G.Adj u v) :
    degIn G H v ≤ 2 ∧ ∀ z ∈ Hᶜ, z ≠ u → G.Adj v z →
      degIn G (H \ R) z ≤ 3 ∧ (¬G.Adj y z → degIn G (H \ R) z ≤ 2) := by
  obtain ⟨x,xr,xy⟩ := (touch y ys).2
  have xh := rh xr
  have yh := (mem_sdiff.mp (sh ys)).1
  have xv : x ≠ v := fun e => (mem_sdiff.mp vb).2 (e ▸ xr)
  have xu : x ≠ u := fun e => mem_compl.mp ul (e ▸ xh)
  have cap := rich x xr
  constructor
  · have sub : G.neighborFinset v ∩ H ⊆ {x,y} := by
      intro z hz
      obtain ⟨vz,zh⟩ := mem_inter.mp hz
      by_contra out
      simp only [mem_insert,mem_singleton,not_or] at out
      exact no (takeMid55 min eq ord
        ⟨xy,yu,uv,(G.mem_neighborFinset _ _).mp vz,xu,xv,Ne.symm out.1,yv,Ne.symm out.2,
          fun e => mem_compl.mp ul (e.symm ▸ zh)⟩ xh zh (by omega) (mem_compl.mp ul))
    exact (card_le_card sub).trans (by rw [card_pair xy.ne])
  intro z zl zu vz
  have p : Chain55 G x y u v z := ⟨xy,yu,uv,vz,xu,xv,fun e => mem_compl.mp zl (e ▸ xh),
    yv,fun e => mem_compl.mp zl (e ▸ yh),zu.symm⟩
  let J := ({x,y,u,v,z} : Finset _)ᶜ ∩ H
  have few : degIn G J z ≤ 1 := by
    by_contra! many
    exact no (takeBack55 min eq ord p xh (mem_compl.mp ul) (mem_compl.mp zl) (by omega) many)
  let K := insert v (G.neighborFinset z ∩ J)
  have c : K.card ≤ 2 := (card_insert_le _ _).trans (Nat.add_le_add_right few 1)
  have lift (i) (hi : i ∈ G.neighborFinset z ∩ (H \ R)) (iy : i ≠ y) : i ∈ K := by
    obtain ⟨zi,h⟩ := mem_inter.mp hi
    obtain ⟨ih,ir⟩ := mem_sdiff.mp h
    have ix : i ≠ x := fun e => ir (e.symm ▸ xr)
    have iu : i ≠ u := fun e => mem_compl.mp ul (e ▸ ih)
    have iz : i ≠ z := fun e => mem_compl.mp zl (e ▸ ih)
    refine mem_insert.mpr (or_iff_not_imp_left.mpr fun iv => mem_inter.mpr
      ⟨zi,mem_inter.mpr ⟨mem_compl.mpr ?_,ih⟩⟩)
    simp [ix,iy,iu,iv,iz]
  constructor
  · have sub : G.neighborFinset z ∩ (H \ R) ⊆ insert y K :=
      fun i h => mem_insert.mpr (or_iff_not_imp_left.mpr (lift i h))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  intro ny
  exact (card_le_card (show G.neighborFinset z ∩ (H \ R) ⊆ K from
    fun i hi => lift i hi (fun e => ny (e ▸ ((G.mem_neighborFinset _ _).mp
      (mem_inter.mp hi).1).symm)))).trans c
end LKS.Spider
end
section
-- Thin55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

/-- A maximal selection of low columns of width at most two into B.
A saturated row pays for two incidences, so there are at most as
many saturated rows as selected columns. -/
theorem thin55 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B L : Finset (Fin n)) :
    ∃ M ⊆ L, ∃ D ⊆ B, D.card ≤ M.card ∧ (∀ y ∈ B, degIn G M y ≤ 2) ∧
      (∀ z ∈ M, degIn G B z ≤ 2) ∧
      ∀ z ∈ L, z ∉ M → degIn G B z ≤ 2 → ∃ y ∈ D, G.Adj z y := by
  classical
  let K := L.filter fun z => degIn G B z ≤ 2
  let F := K.powerset.filter fun M => ∀ i ∈ B, degIn G M i ≤ 2
  have empty : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [degIn]⟩
  obtain ⟨M,hm,mx⟩ := exists_max_image F card ⟨∅,empty⟩
  obtain ⟨ms,ok⟩ := mem_filter.mp hm
  have mk : M ⊆ K := mem_powerset.mp ms
  let D := B.filter fun y => 2 ≤ degIn G M y
  have db : D ⊆ B := filter_subset _ _
  have c : 2*D.card ≤ ∑ y ∈ D, degIn G M y := by
    rw [show 2*D.card=∑ _ ∈ D,2 by simp [mul_comm]]
    exact sum_le_sum fun i hi => (mem_filter.mp hi).2
  rw [sum_degIn_comm] at c
  have := c.trans (DoubleCut.cap _ (b:=2) fun i hi =>
    (degIn_mono G db i).trans (mem_filter.mp (mk hi)).2)
  refine ⟨M,mk.trans (filter_subset _ _),D,db,by omega,ok,fun i hi =>
    (mem_filter.mp (mk hi)).2,?_⟩
  intro z zl out small
  by_contra no
  have better : insert z M ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_filter.mpr ⟨zl,small⟩) mk),?_⟩
    intro y yb
    by_cases h : z ∈ G.neighborFinset y
    · have q : ¬ 2 ≤ degIn G M y := fun e => no ⟨y,mem_filter.mpr ⟨yb,e⟩,
        ((G.mem_neighborFinset _ _).mp h).symm⟩
      have := degStep G y z M
      omega
    unfold degIn
    rw [inter_insert_of_notMem h]
    exact ok y yb
  have := mx _ better
  rw [card_insert_of_notMem out] at this
  omega

theorem cover55 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (y : Fin n)
    (S B C : Finset (Fin n)) (sub : G.neighborFinset y ∩ S ⊆ B ∪ C) :
    degIn G S y ≤ degIn G B y + degIn G C y := by
  have i : G.neighborFinset y ∩ S ⊆ G.neighborFinset y ∩ B ∪ G.neighborFinset y ∩ C := by
    rw [←inter_union_distrib_left]
    exact subset_inter inter_subset_left sub
  exact (card_le_card i).trans (card_union_le _ _)
end LKS.Spider
end
section
-- Layer55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
variable {R U V M D L Y : Finset (Fin n)}
def wide55 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H R : Finset (Fin n)) :=
  Hᶜ.filter fun z => 4 ≤ degIn G (H \ R) z

def fringe55 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H R S D : Finset (Fin n)) :=
  S ∪ ((H \ R) \ D).filter fun v => ∃ y ∈ S, y ≠ v ∧ ∃ u ∈ Hᶜ, G.Adj y u ∧ G.Adj u v

theorem surround55 (ys : y ∈ S) (ul : u ∈ Hᶜ) (yu : G.Adj y u)
    (vb : v ∈ H \ R) (uv : G.Adj u v) (D : Finset (Fin n)) :
    v ∈ fringe55 G H R S D ∪ D := by
  by_cases vd : v ∈ D
  · exact mem_union_right _ vd
  refine mem_union_left _ ?_
  by_cases yv : y=v
  · exact mem_union_left _ (yv ▸ ys)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vb,vd⟩,y,ys,yv,u,ul,yu,uv⟩)
variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Access55 G H)
include min eq ord no
variable (rh : R ⊆ H) (rich : ∀ i ∈ R, 10 ≤ degIn G H i)
    (sh : S ⊆ H \ R) (touch : ∀ y ∈ S, degIn G H y ≤ 2 ∧ ∃ x ∈ R, G.Adj x y)
include rh rich sh touch

theorem quiet55 (ys : y ∈ S) (uw : u ∈ wide55 G H R) (yu : G.Adj y u)
    (vb : v ∈ H \ R) (yv : y ≠ v) (uv : G.Adj u v) :
    degIn G (wide55 G H R) v ≤ 1 := by
  have d := (near55 min eq ord no rh rich sh touch ys (mem_filter.mp uw).1 yu vb yv uv).2
  have sub : G.neighborFinset v ∩ wide55 G H R ⊆ {u} := by
    intro z hz
    obtain ⟨vz,zw⟩ := mem_inter.mp hz
    obtain ⟨zl,four⟩ := mem_filter.mp zw
    rw [mem_singleton]
    by_contra ne
    have := (d z zl ne ((G.mem_neighborFinset _ _).mp vz)).1
    omega
  exact (card_le_card sub).trans (by simp)

/-- Columns of width four or more touched by a multiply incident row
have a second, singly incident row. Count them on those witnesses. -/
theorem busy55 (D : Finset (Fin n)) (U : Finset (Fin n))
    (defu : U=S.filter fun y => 2 ≤ degIn G (wide55 G H R) y) :
    (∑ y ∈ U, degIn G (wide55 G H R) y) ≤ (fringe55 G H R S D).card+D.card := by
  subst U
  let L := wide55 G H R
  let K := S.filter fun y => 2 ≤ degIn G L y
  let F := fringe55 G H R S D ∪ D
  let I := F.filter fun v => degIn G L v ≤ 1
  have compare (u) (ul : u ∈ L) : degIn G K u ≤ degIn G I u := by
    by_cases h : (G.neighborFinset u ∩ K).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨uy,yk⟩ := mem_inter.mp hy
      have ys := (mem_filter.mp yk).1
      have yu := ((G.mem_neighborFinset _ _).mp uy).symm
      have one : G.neighborFinset u ∩ K ⊆ {y} := by
        intro v hv
        obtain ⟨uv,vk⟩ := mem_inter.mp hv
        obtain ⟨vs,large⟩ := mem_filter.mp vk
        rw [mem_singleton]
        by_contra vy
        have small : degIn G L v ≤ 1 := quiet55 min eq ord no rh rich sh touch ys ul yu
          (sh vs) (Ne.symm vy) ((G.mem_neighborFinset _ _).mp uv)
        omega
      obtain ⟨v,vb,out,uv⟩ := pick55 G u (H \ R) {y} (by
        rw [card_singleton];exact lt_of_lt_of_le (by decide : 1 < 4) (mem_filter.mp ul).2)
      have vf := surround55 ys (mem_filter.mp ul).1 yu vb uv D
      have vi : v ∈ I := mem_filter.mpr ⟨vf,quiet55 min eq ord no rh rich sh touch ys ul yu vb
        (fun e => out (mem_singleton.mpr e.symm)) uv⟩
      refine (card_le_card one).trans ?_
      rw [card_singleton]
      exact card_pos.mpr ⟨v,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,vi⟩⟩
    exact (show degIn G K u = 0 by unfold degIn;rw [not_nonempty_iff_eq_empty.mp h,card_empty]).le.trans
      (Nat.zero_le _)
  have q := sum_le_sum compare
  rw [sum_degIn_comm,sum_degIn_comm G L I] at q
  have r : (∑ i ∈ I, degIn G L i) ≤ 1*I.card :=
    DoubleCut.cap _ (fun i hi => (mem_filter.mp hi).2)
  rw [one_mul] at r
  exact q.trans (r.trans ((card_le_card (show I ⊆ F from filter_subset _ _)).trans (card_union_le _ _)))
end LKS.Spider
end
section
-- Bill55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
variable {R U V M D L Y : Finset (Fin n)}

def block55 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H R F : Finset (Fin n)) :=
  Hᶜ.filter fun z => degIn G (H \ R) z ≤ 3 ∧ G.neighborFinset z ∩ (H \ R) ⊆ F

theorem blockCap55 (min : IsMinimal T G) (eq : H=high G k) (R F : Finset (Fin n))
    (rp : R.Nonempty) : (block55 G H R F).card < 2*(R.card+F.card) := by
  have sub : block55 G H R F ⊆ privateLows G k (R ∪ F) := by
    intro z hz
    obtain ⟨zl,_,cl⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨by rwa [←eq],?_⟩
    intro i hi zi
    rw [←eq] at hi
    obtain ⟨ih,off⟩ := mem_sdiff.mp hi
    have ir : i ∉ R := fun h => off (mem_union_left _ h)
    exact off (mem_union_right _ (cl (mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr zi,mem_sdiff.mpr ⟨ih,ir⟩⟩)))
  have := (card_le_card sub).trans_lt (private_lt min _ (rp.mono subset_union_left))
  have := card_union_le R F
  omega
variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Access55 G H)
include min eq ord no
variable (rh : R ⊆ H) (rich : ∀ i ∈ R, 10 ≤ degIn G H i)
    (sh : S ⊆ H \ R) (touch : ∀ y ∈ S, degIn G H y ≤ 2 ∧ ∃ x ∈ R, G.Adj x y)
include rh rich sh touch

theorem bill55 (dh : D ⊆ H \ R)
    (hit : ∀ z ∈ Hᶜ, z ∉ M → degIn G (H \ R) z ≤ 2 → ∃ i ∈ D, G.Adj z i)
    (vw : v ∈ fringe55 G H R S D) :
    let P := block55 G H R (fringe55 G H R S D ∪ D)
    let U := S.filter fun y => 2 ≤ degIn G (wide55 G H R) y
    12 ≤ degIn G P v + degIn G M v + 1 + (if v ∈ U then degIn G (wide55 G H R) v else 0) := by
  intro P U
  have low (vh : v ∈ H) (small : degIn G H v ≤ 2) : 12 ≤ degIn G Hᶜ v := by
    have hi : 14 ≤ G.degree v := by rw [←ord];exact (mem_filter.mp (eq ▸ vh : v ∈ high G k)).2
    have := Nine.splitDegree G H v
    omega
  have localize (i) (is' : i ∈ S) (z) (zl : z ∈ Hᶜ) (iz : G.Adj i z)
      (few : degIn G (H \ R) z ≤ 3) : z ∈ P := by
    refine mem_filter.mpr ⟨zl,few,?_⟩
    intro j hj
    obtain ⟨zj,jb⟩ := mem_inter.mp hj
    exact surround55 is' zl iz jb ((G.mem_neighborFinset _ _).mp zj) D
  rcases mem_union.mp vw with vs|extra
  · have h := low (mem_sdiff.mp (sh vs)).1 (touch v vs).1
    have c := cover55 G v Hᶜ P (wide55 G H R) (by
      intro z hz
      obtain ⟨vz,zl⟩ := mem_inter.mp hz
      by_cases few : degIn G (H \ R) z ≤ 3
      · exact mem_union_left _ (localize v vs z zl ((G.mem_neighborFinset _ _).mp vz) few)
      exact mem_union_right _ (mem_filter.mpr ⟨zl,by omega⟩))
    by_cases i : v ∈ U
    · rw [if_pos i];omega
    have lim : ¬2 ≤ degIn G (wide55 G H R) v := fun e => i (mem_filter.mpr ⟨vs,e⟩)
    omega
  have ve := extra
  obtain ⟨vb,y,ys,yv,u,ul,yu,uv⟩ := mem_filter.mp extra
  obtain ⟨vr,vd⟩ := mem_sdiff.mp vb
  obtain ⟨small,con⟩ := near55 min eq ord no rh rich sh touch ys ul yu vr yv uv
  have h := low (mem_sdiff.mp vr).1 small
  have cover : G.neighborFinset v ∩ Hᶜ ⊆ insert u
      ((G.neighborFinset v ∩ P) ∪ (G.neighborFinset v ∩ M)) := by
    intro z hz
    obtain ⟨vz,zl⟩ := mem_inter.mp hz
    have e := (G.mem_neighborFinset _ _).mp vz
    by_cases zu : z=u
    · exact mem_insert.mpr (.inl zu)
    apply mem_insert_of_mem
    by_cases zm : z ∈ M
    · exact mem_union_right _ (mem_inter.mpr ⟨vz,zm⟩)
    refine mem_union_left _ (mem_inter.mpr ⟨vz,?_⟩)
    obtain ⟨three,two⟩ := con z zl zu e
    by_cases yz : G.Adj y z
    · exact localize y ys z zl yz three
    obtain ⟨i,id,zi⟩ := hit z zl zm (two yz)
    have vi : v ≠ i := fun g => vd (g.symm ▸ id)
    have sub : ({v,i} : Finset _) ⊆ G.neighborFinset z ∩ (H \ R) := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,vr⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zi,dh id⟩⟩
    have same := eq_of_subset_of_card_le sub (by rw [card_pair vi];exact two yz)
    refine mem_filter.mpr ⟨zl,three,?_⟩
    rw [←same,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_union_left _ (mem_union_right _ ve),mem_union_right _ id⟩
  have := (card_le_card cover).trans (card_insert_le _ _)
  have := card_union_le (G.neighborFinset v ∩ P) (G.neighborFinset v ∩ M)
  unfold degIn at *
  omega
end LKS.Spider
end
section
-- Cut55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
variable {R U V M D L Y : Finset (Fin n)}
variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Access55 G H)
include min eq ord no

/-- Failure of all four-edge bridges supplies a set of low columns
large enough to balance the cut, at a loss of at most two per row. -/
theorem cut55 (rh : R ⊆ H) (rich : ∀ i ∈ R, 10 ≤ degIn G H i) :
    ∃ M ⊆ Hᶜ, R.card ≤ M.card ∧ ∀ i ∈ H \ R, degIn G M i ≤ 2 := by
  obtain ⟨S,sh,size,touch⟩ := many55 min eq ord no rh rich
  obtain ⟨M,ml,D,dh,ds,ok,small,hit⟩ := thin55 G (H \ R) Hᶜ
  refine ⟨M,ml,?_,ok⟩
  by_contra! less
  let W := fringe55 G H R S D
  let P := block55 G H R (W ∪ D)
  let L := wide55 G H R
  let U := S.filter fun y => 2 ≤ degIn G L y
  have sw : S ⊆ W := subset_union_left
  have wh : W ⊆ H \ R := union_subset sh ((filter_subset _ _).trans sdiff_subset)
  have uw : U ⊆ W := (filter_subset _ _).trans sw
  have cost : 12*W.card ≤ (∑ i ∈ W, degIn G P i) + (∑ i ∈ W, degIn G M i) + W.card +
      ∑ i ∈ U, degIn G L i := by
    have h : 12*W.card ≤ ∑ i ∈ W,
        (degIn G P i + degIn G M i + 1 + if i ∈ U then degIn G L i else 0) := by
      rw [show 12*W.card=∑ _ ∈ W,12 by simp [mul_comm]]
      exact sum_le_sum fun i hi => bill55 min eq ord no rh rich sh touch dh hit hi
    have live : W.filter (fun i => i ∈ U)=U := by
      ext i
      rw [mem_filter]
      exact ⟨And.right,fun h => ⟨uw h,h⟩⟩
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_filter,live] at h
    simpa only [sum_const,smul_eq_mul,mul_one] using h
  have e : (∑ i ∈ W, degIn G P i) ≤ 3*P.card := by
    rw [sum_degIn_comm]
    exact DoubleCut.cap _ (fun i hi => (degIn_mono G wh i).trans (mem_filter.mp hi).2.1)
  have f : (∑ i ∈ W, degIn G M i) ≤ 2*M.card := by
    rw [sum_degIn_comm]
    exact DoubleCut.cap _ (fun i hi => (degIn_mono G wh i).trans (small i hi))
  have g : (∑ i ∈ U, degIn G L i) ≤ W.card+D.card :=
    busy55 min eq ord no rh rich sh touch D U rfl
  have p : P.card < 2*(R.card+(W ∪ D).card) :=
    blockCap55 min eq R (W ∪ D) (card_pos.mp (by omega))
  have := card_union_le W D
  have := card_le_card sw
  omega
end LKS.Spider
end
section
-- Access55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}

theorem access55 (min : IsMinimal T G) (eq : H=high G k) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (seven : A.card=7) (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    Access55 G H := by
  classical
  obtain ⟨hn,med,bad⟩ := min.1
  obtain ⟨_,_,ord,_,_,_,_,_⟩ := residual47 hn ht part two bal med many bad
  have ord : k=14 := by omega
  obtain ⟨Q,count,_,sel⟩ := Plus.roots52 hn ht part two bal med many seven bad
  rw [← eq] at med
  have hc := card_add_card_compl H
  rw [Fintype.card_fin] at hc
  have high (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ Minimal.high G k)).2
  let R := H.filter fun i => 8 ≤ degIn G H i
  have rh : R ⊆ H := filter_subset _ _
  by_contra no
  have rich (i) (ir : i ∈ R) : 10 ≤ degIn G H i :=
    jump55 min eq ord no (rh ir) (mem_filter.mp ir).2
  obtain ⟨M,ml,large,thin⟩ := cut55 min eq ord no rh rich
  have a := card_sdiff_add_card_eq_card rh
  have b := card_sdiff_add_card_eq_card ml
  have pay (i) (hi : i ∈ H \ R) :
      5 ≤ degIn G (Hᶜ \ M) i ∧ 14 ≤ degIn G H i + degIn G (Hᶜ \ M) i + 2 := by
    obtain ⟨hh,nr⟩ := mem_sdiff.mp hi
    have lim : ¬8 ≤ degIn G H i := fun v => nr (mem_filter.mpr ⟨hh,v⟩)
    have := thin i hi
    have := degIn_sdiff_add G ml i
    have := Nine.splitDegree G H i
    have := high i hh
    omega
  obtain ⟨S,sh,sz,_⟩ := many55 min eq ord no rh rich
  have := card_le_card sh
  obtain ⟨r,ra⟩ := card_pos.mp (show 0 < A.card by omega)
  apply bad
  refine PairCut.irregular (Q:=Q) (X₀:=H \ R) (Y₀:=Hᶜ \ M) ht part ?_
    ⟨r,ra,fun i ia d => ((two i ia).not_gt d).elim⟩ high sdiff_subset
    (disjoint_compl_right.mono_right sdiff_subset) (card_pos.mp (by omega)) (by omega) ?_ ?_
  · intro j jq
    obtain ⟨ja,d,_,_,_,_,l,jl,v⟩ := sel j jq
    exact ⟨ja,d,l,jl,v.le⟩
  · intro i hi
    have := (pay i hi).1
    omega
  intro i hi
  have := (pay i hi).2
  omega
end LKS.Spider
end
section
-- Join55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A U V D : Finset (Fin (k+1))} {r j o t₀ s : Fin (k+1)}
theorem join55 {u v : Fin n} {l m : ℕ} (ht : T.IsTree) (eq : H=high G k)
    (trp : Chain55 T r j o t₀ s)
    (left : Pile T r D [2,2]) (short : Arm T s U l) (long : Arm T s V m)
    (off : Disjoint (insert s (insert t₀ (insert o (insert j {r})))) (U ∪ (V ∪ D)))
    (a : Disjoint U (V ∪ D)) (b : Disjoint V D)
    (all : univ ⊆ insert s (insert t₀ (insert o (insert j {r}))) ∪ (U ∪ (V ∪ D)))
    (p₀ : Chain55 G x y u v z)
    (one : Draw G H ({z,v,u,y,x} : Finset _)ᶜ z l W)
    (two : Draw G H W z m B) (pay : Run G H x B [2,2]) : Nonempty (T.Copy G) := by
  obtain ⟨p,pr,par⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.parents ht r
  let f : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := fun _ h _ g _ => (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := fun _ h _ g e => (e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  have free : Free (univ.erase x) f := by simp [Free,f]
  have tr := mem_singleton_self r
  obtain ⟨g,gf,gp,gj,fg⟩ := move par (by simp [pr]) f free tr (by simp [trp.xy.ne.symm])
    trp.xy p₀.xy (mem_erase.mpr ⟨p₀.xy.ne.symm,mem_univ _⟩)
  obtain ⟨g₂,g₂f,g₂p,g₂o,g₁₂⟩ := move par gp g gf (mem_insert_self j _)
    (by simp [trp.yu.ne.symm,trp.xu.symm]) trp.yu (y:=u) (by rw [gj];exact p₀.yu)
    (by simp [p₀.yu.ne.symm,p₀.xu.symm])
  obtain ⟨g₃,g₃f,g₃p,g₃t,g₂₃⟩ := move par g₂p g₂ g₂f (mem_insert_self o _)
    (by simp [trp.uv.ne.symm,trp.yv.symm,trp.xv.symm]) trp.uv (y:=v)
    (by rw [g₂o];exact p₀.uv) (by simp [p₀.uv.ne.symm,p₀.yv.symm,p₀.xv.symm])
  obtain ⟨h,hf,hp,hs,gh⟩ := move par g₃p g₃ g₃f (mem_insert_self t₀ _)
    (by simp [trp.vz.ne.symm,trp.uz.symm,trp.yz.symm,trp.xz.symm]) trp.vz (y:=z)
    (by rw [g₃t];exact p₀.vz) (by simp [p₀.vz.ne.symm,p₀.uz.symm,p₀.yz.symm,p₀.xz.symm])
  have same : ({z,v,u,y,x} : Finset _)ᶜ = ((((univ.erase x).erase y).erase u).erase v).erase z := by
    ext i;simp
  rw [same] at one
  obtain ⟨d1,d23⟩ := disjoint_union_right.mp off
  obtain ⟨P,q,qf,sub,loc,qp,hq,first⟩ :=
    place par hp h hf (mem_insert_self s _) short d1 one hs
  have sep := (disjoint_union_left.mpr ⟨d23,a⟩).mono_left loc
  obtain ⟨d2,d3⟩ := disjoint_union_right.mp sep
  obtain ⟨R,v,vf,inc,bnd,vp,qv,second⟩ := place par qp q qf
    (sub (mem_insert_self _ _)) long d2 two ((hq _ (mem_insert_self _ _)).trans hs)
  have rr : r ∈ insert s (insert t₀ (insert o (insert j ({r} : Finset _)))) := by simp
  have rx : v.toFun r=x := by
    rw [qv r (sub rr),hq r rr,gh r (by simp),g₂₃ r (by simp),g₁₂ r (by simp),fg r tr]
  obtain ⟨Z,w,e,vw,last⟩ := realize par vp v vf (inc (sub rr)) left
    ((disjoint_union_left.mpr ⟨d3,b⟩).mono_left bnd) pay rx
  have done (i) (iz : i ∉ Z) : ∃ j ∈ Z, w.toFun j ∈ H ∧ ∀ u, T.Adj i u → u=j := by
    rcases mem_union.mp (all (mem_univ i)) with l|l
    · exact (iz (e (inc (sub l)))).elim
    rcases mem_union.mp l with u|l
    · exact ((first.grow53 inc qv).grow53 e vw) i u iz
    rcases mem_union.mp l with u|l
    · exact (second.grow53 e vw) i u iz
    exact last i l iz
  choose! j m e' t using done
  apply w.extendLeaves j m t
  intro i iz
  exact (mem_filter.mp (eq ▸ e' i iz : w.toFun (j i) ∈ high G k)).2
end LKS.Spider
end
section
-- Final55
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A U V D : Finset (Fin (k+1))} {r j o t₀ s : Fin (k+1)}

/-- P273. Two pendant pairs and arms of lengths one and five
at the other end of a four-edge bridge. -/
theorem p273_55 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7)
    (trp : Chain55 T r j o t₀ s)
    (left : Pile T r D [2,2]) (short : Arm T s U 1) (long : Arm T s V 5)
    (off : Disjoint (insert s (insert t₀ (insert o (insert j {r})))) (U ∪ (V ∪ D)))
    (a : Disjoint U (V ∪ D)) (b : Disjoint V D)
    (all : univ ⊆ insert s (insert t₀ (insert o (insert j {r}))) ∪ (U ∪ (V ∪ D))) : Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨m,J,dec,_,h⟩ := exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
  apply h.1.2.2
  obtain ⟨x,y,u,v,z,p,zh,B,go,pay⟩ := access55 h rfl ht part two bal seven many
  exact join55 ht rfl trp left short long off a b all p (.wait zh) go pay
end LKS.Spider
end
end Alt82
namespace Alt82
section
-- New56
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

/-- Two continuations of length three.  A lower free degree can be
compensated by an extra starting neighbour. -/
theorem two56 (min : IsMinimal T G) (eq : H=high G k)
    (miss : z ∉ S) (used : (H \ S).card ≤ 5)
    (deg : ∀ i ∈ S ∩ H, 7 ≤ degIn G S i)
    (start : 5 ≤ degIn G (S ∩ H) z)
    (more : 6 ≤ degIn G (S ∩ H) z ∨ ∀ i ∈ S ∩ H, 9 ≤ degIn G S i) :
    ∃ W B, Draw G H S z 3 W ∧ Draw G H W z 3 B ∧ (H \ B).card ≤ (H \ S).card+4 := by
  have go := rooted min eq miss used deg start (by decide) (t:=1) (by decide)
    (.inl ⟨by decide,by decide⟩)
  obtain ⟨W,p,h,d⟩ := reserve go (by decide)
  have step := mono49 p.sub G H z
  have next : Can G H W z 3 := by
    have miss' : z ∉ W := fun e => miss (p.sub e)
    rcases more with a|a
    · exact rooted min eq miss' (h:=7) (by omega) (d:=5) (fun i hi => by
        have := d i hi
        have := deg i (inter_subset_inter p.sub Subset.rfl hi)
        omega) (r:=4) (by omega) (by decide) (t:=1) (by decide) (.inl ⟨by decide,by decide⟩)
    exact rooted min eq miss' (h:=7) (by omega) (d:=7) (fun i hi => by
      have := d i hi
      have := a i (inter_subset_inter p.sub Subset.rfl hi)
      omega) (r:=3) (by omega) (by decide) (t:=1) (by decide) (.inl ⟨by decide,by decide⟩)
  obtain ⟨B,q,c,_⟩ := reserve next (by decide)
  exact ⟨W,B,p,q,by omega⟩

/-- One occupied high x can be ignored when counting private neighbours
at z if x and z have no common low neighbour. -/
def Save56 (G : SimpleGraph (Fin n)) (H S : Finset (Fin n)) (z : Fin n) (d : ℕ) :=
  ∃ F : Finset (Fin n), F.card ≤ d ∧
    ∀ y ∉ H, G.Adj z y → ∀ i ∈ H \ S, G.Adj y i → i ∈ F

omit [DecidableRel G.Adj] in
theorem Save56.erase56 (h : Save56 G H S z d) (a : Fin n) :
    Save56 G H (S.erase a) z (d+1) := by
  obtain ⟨F,c,w⟩ := h
  refine ⟨insert a F,(card_insert_le _ _).trans (by omega),fun y yl zy i hi yi => ?_⟩
  obtain ⟨ih,ix⟩ := mem_sdiff.mp hi
  exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
    w y yl zy i (mem_sdiff.mpr ⟨ih,fun e => ix (mem_erase.mpr ⟨ne,e⟩)⟩) yi)

omit [DecidableRel G.Adj] in
theorem Save56.low56 (h : Save56 G H S z d) (al : a ∉ H) :
    Save56 G H (S.erase a) z d := by
  unfold Save56
  rwa [sub49 al]

theorem few56 (min : IsMinimal T G) (eq : H=high G k) (_zh : z ∈ H)
    (save : Save56 G H S z d)
    (no : ∀ y ∈ S, y ∉ H → G.Adj z y → ∀ i ∈ S.erase z ∩ H, ¬G.Adj y i) :
    degIn G S z < degIn G (S ∩ H) z + 2*(d+1) := by
  obtain ⟨F,c,w⟩ := save
  have sub : (G.neighborFinset z ∩ S) \ H ⊆ privateLows G k (insert z F) := by
    intro y hy
    obtain ⟨h,yl⟩ := mem_sdiff.mp hy
    obtain ⟨zy,ys⟩ := mem_inter.mp h
    have e := (G.mem_neighborFinset _ _).mp zy
    refine mem_filter.mpr ⟨by rw [←eq];exact mem_compl.mpr yl,?_⟩
    intro i hi yi
    rw [←eq] at hi
    obtain ⟨ih,off⟩ := mem_sdiff.mp hi
    have out : i ∉ S := fun h => no y ys yl e i (mem_inter.mpr ⟨mem_erase.mpr ⟨fun f => off (mem_insert.mpr (.inl f)),h⟩,ih⟩) yi
    exact off (mem_insert_of_mem (w y yl e i (mem_sdiff.mpr ⟨ih,out⟩) yi))
  have := (card_le_card sub).trans_lt (private_lt min _ (insert_nonempty _ _))
  have := card_insert_le z F
  have e := card_sdiff_add_card_inter (G.neighborFinset z ∩ S) H
  rw [inter_assoc] at e
  unfold degIn
  omega
end LKS.Spider
end
section
-- Twin56
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

theorem eraseDeg56 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n) (S : Finset (Fin n)) : degIn G (S.erase z) z = degIn G S z := by
  unfold degIn
  congr 1
  exact Subset.antisymm (inter_subset_inter Subset.rfl (erase_subset _ _))
    (fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).1,mem_erase.mpr
      ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1).ne.symm,(mem_inter.mp hi).2⟩⟩)

theorem three56 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 4)
    (deg : ∀ i ∈ S ∩ H, 8 ≤ degIn G S i)
    (zh : z ∈ S ∩ H) (save : Save56 G H S z 3) :
    Can G H (S.erase z) z 3 := by
  by_contra no
  obtain ⟨C,c,zc,pc⟩ := component G H (mem_inter.mp zh).1
  have h : z ∈ C ∩ H := mem_inter.mpr ⟨zc,(mem_inter.mp zh).2⟩
  have e := surplus min eq c miss used ⟨z,zc⟩
  have f := short53 pc c.1 (inside47 c deg) zc ⟨z,h⟩ no
  have only : degIn G (S ∩ H) z = 0 := by
    rw [degIn,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨zi,ih⟩ := mem_inter.mp hi
    have a := (G.mem_neighborFinset _ _).mp zi
    obtain ⟨is',iH⟩ := mem_inter.mp ih
    have ic := c.2 _ zc i is' ⟨a,.inr iH⟩
    exact a.ne (card_le_one.mp (show (C ∩ H).card ≤ 1 by omega) _ h _
      (mem_inter.mpr ⟨ic,iH⟩))
  have lt := few56 min eq (mem_inter.mp zh).2 save (by
    intro y ys _ zy i hi yi
    exact no (.step zy (mem_erase.mpr ⟨zy.ne.symm,ys⟩)
      (.step yi (mem_erase.mpr ⟨yi.ne.symm,(mem_inter.mp hi).1⟩) (.endH (mem_inter.mp hi).2))))
  have := deg z zh
  omega

theorem split56 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 3)
    (deg : ∀ i ∈ S ∩ H, 10 ≤ degIn G S i)
    (zh : z ∈ S ∩ H) (save : Save56 G H S z 2 ∨ 9 ≤ degIn G H z) :
    ∃ W B, Draw G H (S.erase z) z 3 W ∧ Draw G H W z 3 B ∧
      (H \ B).card ≤ (H \ S).card+5 := by
  have zs := (mem_inter.mp zh).1
  have zH := (mem_inter.mp zh).2
  have cost := charge49 H S z
  have start (a : 5 ≤ degIn G (S ∩ H) z) :
      ∃ W B, Draw G H (S.erase z) z 3 W ∧ Draw G H W z 3 B ∧
        (H \ B).card ≤ (H \ S).card+5 := by
    have room (i) (hi : i ∈ S.erase z ∩ H) : 9 ≤ degIn G (S.erase z) i := by
      have e := degStep G i z (S.erase z)
      rw [insert_erase zs] at e
      have := deg i (inter_subset_inter (erase_subset _ _) Subset.rfl hi)
      omega
    rw [←eraseDeg56 G z (S ∩ H),←erase_inter] at a
    obtain ⟨W,B,p,q,h⟩ := two56 min eq (notMem_erase z S) (by omega)
      (fun i hi => by have := room i hi;omega) a (.inr room)
    exact ⟨W,B,p,q,by omega⟩
  rcases save with s|big
  · by_cases easy : ∃ a ∈ S, a ∉ H ∧ G.Adj z a ∧ ∃ b ∈ S.erase z ∩ H, G.Adj a b
    · obtain ⟨a,sa,al,za,b,bh,ab⟩ := easy
      have bs := (mem_erase.mp (mem_inter.mp bh).1).2
      have br := mem_erase.mpr ⟨ab.ne.symm,bs⟩
      let D := (S.erase a).erase b
      have small : (H \ D).card ≤ (H \ S).card+1 := by
        unfold D
        apply (charge49 H _ _).trans
        rw [sub49 al]
      have ds : D ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have zd : z ∈ D ∩ H := mem_inter.mpr ⟨mem_erase.mpr
        ⟨(mem_erase.mp (mem_inter.mp bh).1).1.symm,mem_erase.mpr ⟨za.ne,zs⟩⟩,zH⟩
      have room (i) (ih : i ∈ D ∩ H) : 8 ≤ degIn G D i := by
        have := deg i (inter_subset_inter ds Subset.rfl ih)
        have e := degStep G i a (S.erase a)
        have f := degStep G i b D
        rw [insert_erase sa] at e
        rw [show insert b D=S.erase a from insert_erase br] at f
        omega
      have go := three56 min eq (fun h => miss (ds h)) (by omega) room zd
        ((s.low56 al).erase56 b)
      obtain ⟨B,p,h,_⟩ := reserve go (by decide)
      have := charge49 H D z
      refine ⟨D.erase z,B,?_,p,by omega⟩
      rw [show D.erase z = ((S.erase z).erase a).erase b by ext; simp only [D,mem_erase];tauto]
      exact .next za (mem_erase.mpr ⟨za.ne.symm,sa⟩)
        (.next ab (mem_erase.mpr ⟨ab.ne.symm,(mem_inter.mp bh).1⟩) (.wait (mem_inter.mp bh).2))
    have lt := few56 min eq zH s (fun y ys yl zy i hi yi => easy ⟨y,ys,yl,zy,i,hi,yi⟩)
    have := deg z zh
    exact start (by omega)
  have := mono49 (subset_univ S) G H z
  rw [univ_inter] at this
  exact start (by omega)
end LKS.Spider
end
section
-- Gate56
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

/-- An initial rich vertex whose contacts through a low are also rich. -/
def Guard56 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ i ∈ H, x ≠ i → ∀ a ∉ H, G.Adj x a → G.Adj a i → 10 ≤ degIn G H i

def Gate56 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) : Prop :=
  ∃ x y u v z, Chain55 G x y u v z ∧ x ∈ H ∧
    let S : Finset _ := {v,u,y,x}
    (z ∈ H ∧ (S ∩ H).card ≤ 3 ∧ (S ∩ H).card + 6 ≤ degIn G H x ∧
      ((S ∩ H).card ≤ 2 ∨ Guard56 G H x)) ∨
    (z ∈ H ∧ 10 ≤ degIn G H x ∧ 10 ≤ degIn G H z) ∨
    (u ∉ H ∧ z ∉ H ∧ 10 ≤ degIn G H x ∧
      2 ≤ degIn G (({x,y,u,v,z} : Finset _)ᶜ ∩ H) z)

theorem guard56 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (no : ¬ Gate56 G H) (xh : x ∈ H) (rich : 8 ≤ degIn G H x) :
    Guard56 G H x := by
  intro u uh xu y yl xy yu
  let F := G.neighborFinset u ∩ Hᶜ
  have sub : F.erase y ⊆ privateLows G k {x,u} := by
    intro v hv
    obtain ⟨vy,hf⟩ := mem_erase.mp hv
    refine mem_filter.mpr ⟨by rw [←eq];exact (mem_inter.mp hf).2,?_⟩
    intro z hz vz
    rw [←eq] at hz
    obtain ⟨zh,out⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton,not_or] at out
    have vl := mem_compl.mp (mem_inter.mp hf).2
    have uv := (G.mem_neighborFinset _ _).mp (mem_inter.mp hf).1
    have p : Chain55 G x y u v z :=
      ⟨xy,yu,uv,vz,xu,fun e => vl (e ▸ xh),Ne.symm out.1,vy.symm,fun e => yl (e ▸ zh),Ne.symm out.2⟩
    have sm : (({v,u,y,x} : Finset _) ∩ H).card ≤ 2 := by
      have b : ({v,u,y,x} : Finset _) ∩ H ⊆ ({x,u} : Finset _) := by
        intro i hi
        simp only [mem_inter,mem_insert,mem_singleton] at hi ⊢
        grind
      exact (card_le_card b).trans (by rw [card_pair xu])
    exact no ⟨x,y,u,v,z,p,xh,.inl ⟨zh,by omega,by omega,.inl sm⟩⟩
  have l := (card_le_card sub).trans_lt (private_lt min _ (insert_nonempty _ _))
  rw [card_pair xu] at l
  have := card_erase_add_one (show y ∈ F from mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr yu.symm,mem_compl.mpr yl⟩)
  have hi : 14 ≤ G.degree u := by rw [←ord];exact (mem_filter.mp (eq ▸ uh : u ∈ high G k)).2
  have spl : degIn G H u + F.card = G.degree u := Nine.splitDegree G H u
  omega
theorem take56 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (no : ¬ Gate56 G H) (p : Chain55 G x y u v z) (xh : x ∈ H) (zh : z ∈ H)
    (cap : 9 ≤ degIn G H x ∨ (8 ≤ degIn G H x ∧ y ∉ H))
    (vl : v ∉ H) : Gate56 G H := by
  let S : Finset (Fin n) := {v,u,y,x}
  have h : (S ∩ H).card ≤ 3 ∧ (S ∩ H).card + 6 ≤ degIn G H x := by
    have sub : S ∩ H ⊆ insert u ({y,x} ∩ H) := by
      intro i hi
      obtain ⟨is',ih⟩ := mem_inter.mp hi
      rcases mem_insert.mp is' with e|w
      · exact (vl (e ▸ ih)).elim
      exact mem_insert.mpr ((mem_insert.mp w).imp_right fun iy => mem_inter.mpr ⟨iy,ih⟩)
    have f := (card_le_card sub).trans (card_insert_le _ _)
    rcases cap with a|⟨a,yl⟩
    · have := (card_le_card (inter_subset_left : ({y,x} : Finset _) ∩ H ⊆ {y,x})).trans
        (card_insert_le y {x})
      rw [card_singleton] at this
      omega
    rw [insert_inter_of_notMem yl] at f
    have := card_le_card (inter_subset_left : ({x} : Finset _) ∩ H ⊆ {x})
    rw [card_singleton] at this
    omega
  have g := guard56 min eq ord no xh (by rcases cap with a|a <;> omega)
  exact ⟨x,y,u,v,z,p,xh,.inl ⟨zh,h.1,h.2,.inr g⟩⟩

theorem takeMid56 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (no : ¬ Gate56 G H) (p : Chain55 G x y u v z) (xh : x ∈ H) (zh : z ∈ H)
    (cap : 9 ≤ degIn G H x) (ul : u ∉ H) : Gate56 G H := by
  let S : Finset (Fin n) := {v,u,y,x}
  have h : (S ∩ H).card ≤ 3 := by
    have sub : S ∩ H ⊆ ({v,y,x} : Finset _) := by
      intro i hi
      simp only [S,mem_inter,mem_insert,mem_singleton] at hi ⊢
      grind
    apply (card_le_card sub).trans
    simp [p.yv.symm,p.xv.symm,p.xy.ne.symm]
  have g := guard56 min eq ord no xh (by omega)
  exact ⟨x,y,u,v,z,p,xh,.inl ⟨zh,h,by change (S ∩ H).card+6 ≤ _;omega,.inr g⟩⟩

end LKS.Spider
end
section
-- Invert56
open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
/-- Reserve both high exits at z and build the long arm at x first.
Neither the degree nor the colour of z is prescribed. -/
theorem invert56 (min : IsMinimal T G) (eq : H=high G k)
    (cost : S.card+9 ≤ k) (used : (S ∩ H).card ≤ 3) (xh : x ∈ S ∩ H)
    (rich : 10 ≤ degIn G H x) (ends : 2 ≤ degIn G (Sᶜ ∩ H) z) :
    ∃ W B, Draw G H Sᶜ x 3 W ∧ Draw G H W x 3 B ∧ Run G H z B [2,2] := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) ends)
  have := card_erase_add_one hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((G.neighborFinset z ∩ (Sᶜ ∩ H)).erase i).card by
    unfold degIn at ends;omega)
  obtain ⟨zi,iw⟩ := mem_inter.mp hi
  obtain ⟨ji,jf⟩ := mem_erase.mp hj
  obtain ⟨zj,jw⟩ := mem_inter.mp jf
  obtain ⟨ii,ih⟩ := mem_inter.mp iw
  obtain ⟨jj,jh⟩ := mem_inter.mp jw
  let D := insert j (insert i S)
  have fee : (D ∩ H).card ≤ 5 := by
    unfold D
    rw [insert_inter_of_mem jh,insert_inter_of_mem ih]
    have := card_insert_le i (S ∩ H)
    exact (card_insert_le _ _).trans (by omega)
  have live : D.card + 7 ≤ k := by
    have := card_insert_le i S
    have : D.card ≤ (insert i S).card+1 := card_insert_le _ _
    omega
  have xd : x ∈ D ∩ H := mem_inter.mpr ⟨mem_insert_of_mem
    (mem_insert_of_mem (mem_inter.mp xh).1),(mem_inter.mp xh).2⟩
  have first := (span55 G H D x).2.2.2 xd
  have paid : (H \ Dᶜ).card ≤ 5 := by rwa [show H \ Dᶜ = D ∩ H by ext; simp [and_comm]]
  obtain ⟨W,P,p,t,_⟩ := two56 min eq (show x ∉ Dᶜ from fun h => mem_compl.mp h (mem_inter.mp xd).1)
    paid (room55 eq live) (by omega) (.inl (by omega))
  have notj : j ∉ Dᶜ := by simp [D]
  have noti : i ∉ Dᶜ := by simp [D]
  have q := p.insert54 notj
  have l := t.insert54 (fun h => notj (p.sub h))
  have right := l.insert54 (show i ∉ insert j W from fun h => noti (p.sub
    ((mem_insert.mp h).resolve_left (Ne.symm ji))))
  have e : insert j Dᶜ = Sᶜ.erase i := by
    ext v
    by_cases vj : v=j
    · subst v;simp [ji,mem_compl.mp jj]
    simp [D,vj]
  rw [e] at q
  have r := q.insert54 (notMem_erase i _)
  rw [insert_erase ii] at r
  exact ⟨_,_,r,right,.cons (.next ((G.mem_neighborFinset _ _).mp zi) (mem_insert_self _ _) (.wait ih))
    (.cons (.next ((G.mem_neighborFinset _ _).mp zj)
      (mem_erase.mpr ⟨ji,mem_insert_of_mem (mem_insert_self _ _)⟩) (.wait jh)) .nil)⟩
end LKS.Spider
end
section
-- Frame56

open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

theorem save56 (used : (H \ S).card ≤ 3)
    (xh : x ∈ H \ S) (zh : z ∈ S ∩ H)
    (cap : (H \ S).card ≤ 2 ∨ Guard56 G H x) :
    Save56 G H S z 2 ∨ 9 ≤ degIn G H z := by
  by_cases big : 9 ≤ degIn G H z
  · exact .inr big
  left
  rcases cap with sm|guard
  · exact ⟨_,sm,fun _ _ _ _ hi _ => hi⟩
  refine ⟨(H \ S).erase x,by have := card_erase_add_one xh;omega,?_⟩
  intro y yl zy i hi yi
  refine mem_erase.mpr ⟨?_,hi⟩
  rintro rfl
  have := guard z (mem_inter.mp zh).2 (fun e => (mem_sdiff.mp xh).2 (e.symm ▸ (mem_inter.mp zh).1)) y yl yi.symm zy.symm
  omega

def Fits56 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) : Prop :=
  ∃ x y u v z, Chain55 G x y u v z ∧
    ∃ W B, Draw G H ({z,v,u,y,x} : Finset _)ᶜ z 3 W ∧ Draw G H W z 3 B ∧ Run G H x B [2,2]

theorem fits56 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (gate : Gate56 G H) : Fits56 G H := by
  obtain ⟨x,y,u,v,z,p,xh,choice⟩ := gate
  let S : Finset _ := {v,u,y,x}
  have size : S.card ≤ 4 := by simp [S,p.yv.symm,p.xv.symm,p.xu.symm,p.xy.ne.symm,p.yu.ne.symm,p.uv.ne.symm]
  have out : x ∉ Sᶜ := by simp [S]
  have zz : z ∈ Sᶜ := by simp [S,p.vz.ne.symm,p.uz.symm,p.yz.symm,p.xz.symm]
  have h : H \ Sᶜ=S ∩ H := by ext;simp [and_comm]
  have e : ({z,v,u,y,x} : Finset _)ᶜ = Sᶜ.erase z := by ext;simp [S]
  have room := room55 eq (by omega : S.card+10 ≤ k)
  rcases choice with ⟨zh,small,rich,ok⟩|⟨zh,rich,last⟩|⟨ul,zl,rich,ends⟩
  · change (S ∩ H).card ≤ 3 at small
    change (S ∩ H).card+6 ≤ _ at rich
    rw [←h] at small rich
    have cap : (H \ Sᶜ).card ≤ 2 ∨ Guard56 G H x := by rw [h];exact ok
    have zg := mem_inter.mpr ⟨zz,zh⟩
    have save := save56 small (mem_sdiff.mpr ⟨xh,out⟩) zg cap
    obtain ⟨W,B,p1,p2,bill⟩ := split56 min eq out small room zg save
    refine ⟨x,y,u,v,z,p,W,B,?_,p2,pairs53 xh (by omega) (fun r => out (mem_erase.mp (p1.sub (p2.sub r))).2)⟩
    rwa [e]
  · let D := insert z S
    have cost : D.card+9 ≤ k := by have : D.card ≤ S.card+1 := card_insert_le _ _;omega
    have cap : (D ∩ H).card ≤ 5 := (card_le_card inter_subset_left).trans (by omega)
    have h0 : H \ Dᶜ=D ∩ H := by ext;simp [and_comm]
    have z0 : z ∈ D ∩ H := mem_inter.mpr ⟨mem_insert_self _ _,zh⟩
    have start := (span55 G H D z).2.2.2 z0
    have r := room55 eq cost
    obtain ⟨W,B,p1,p2,bill⟩ := two56 min eq
      (show z ∉ Dᶜ by simp [D]) (by rwa [h0])
      (fun i hi => by have := r i hi;omega) (by omega) (.inr r)
    rw [h0] at bill
    refine ⟨x,y,u,v,z,p,W,B,p1,p2,pairs53 xh (by omega) ?_⟩
    exact fun r => mem_compl.mp (p1.sub (p2.sub r)) (by simp [D,S])
  · let D : Finset _ := {x,y,u,v,z}
    have c : D.card ≤ 5 := by
      simp [D,p.xu,p.xv,p.xz,p.yv,p.yz,p.uz,p.xy.ne,p.yu.ne,p.uv.ne,p.vz.ne]
    have sm : (D ∩ H).card ≤ 3 := by
      have sub : D ∩ H ⊆ ({x,y,v} : Finset _) := by
        intro i hi
        simp only [D,mem_inter,mem_insert,mem_singleton] at hi ⊢
        grind
      apply (card_le_card sub).trans
      simp [p.yv,p.xv,p.xy.ne]
    exact ⟨z,v,u,y,x,⟨p.vz.symm,p.uv.symm,p.yu.symm,p.xy.symm,p.uz.symm,p.yz.symm,
      p.xz.symm,p.yv.symm,p.xv.symm,p.xu.symm⟩,
      invert56 min eq (by omega : D.card+9 ≤ k) sm (mem_inter.mpr ⟨by simp,xh⟩) rich ends⟩
end LKS.Spider

open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
variable {R U V M D L Y : Finset (Fin n)}
variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Gate56 G H)
include min eq ord no

/-- A two-step landing has only private low neighbours if no mixed
bridge works. A low intermediate vertex saves one further position. -/
theorem via56 (xh : x ∈ H) (uh : u ∈ H) (xy : G.Adj x y) (yu : G.Adj y u)
    (xu : x ≠ u) (cap : 9 ≤ degIn G H x ∨ (8 ≤ degIn G H x ∧ y ∉ H)) :
    9 ≤ degIn G H u ∧ (y ∉ H → 10 ≤ degIn G H u) := by
  let F := G.neighborFinset u ∩ Hᶜ
  have localize (v) (hv : v ∈ F) (vy : v ≠ y) (z) (zh : z ∈ H) (vz : G.Adj v z)
      (zy : z ≠ y) (zx : z ≠ x) (zu : z ≠ u) : False := by
    obtain ⟨uv,vl⟩ := mem_inter.mp hv
    have out := mem_compl.mp vl
    exact no (take56 min eq ord no
      ⟨xy,yu,(G.mem_neighborFinset _ _).mp uv,vz,xu,fun e => out (e ▸ xh),
        zx.symm,vy.symm,zy.symm,zu.symm⟩ xh zh cap out)
  have hi : 14 ≤ G.degree u := by rw [←ord];exact (mem_filter.mp (eq ▸ uh : u ∈ high G k)).2
  have spl : degIn G H u + F.card = G.degree u := Nine.splitDegree G H u
  by_cases yh : y ∈ H
  · have sub : F ⊆ privateLows G k {x,y,u} := by
      intro v hv
      refine mem_filter.mpr ⟨by rw [←eq];exact (mem_inter.mp hv).2,?_⟩
      intro z hz vz
      rw [←eq] at hz
      obtain ⟨zh,out⟩ := mem_sdiff.mp hz
      simp only [mem_insert,mem_singleton,not_or] at out
      exact localize v hv (fun e => mem_compl.mp (mem_inter.mp hv).2 (e.symm ▸ yh))
        z zh vz out.2.1 out.1 out.2.2
    have l := (card_le_card sub).trans_lt (private_lt min _ (insert_nonempty _ _))
    rw [show ({x,y,u} : Finset _).card=3 by simp [xy.ne,xu,yu.ne]] at l
    exact ⟨by omega,fun e => (e yh).elim⟩
  have sub : F.erase y ⊆ privateLows G k {x,u} := by
    intro v hv
    obtain ⟨vy,hf⟩ := mem_erase.mp hv
    refine mem_filter.mpr ⟨by rw [←eq];exact (mem_inter.mp hf).2,?_⟩
    intro z hz vz
    rw [←eq] at hz
    obtain ⟨zh,out⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton,not_or] at out
    exact localize v hf vy z zh vz (fun e => yh (e ▸ zh)) out.1 out.2
  have l := (card_le_card sub).trans_lt (private_lt min _ (insert_nonempty _ _))
  rw [card_pair xu] at l
  have := card_erase_add_one (show y ∈ F from mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr yu.symm,mem_compl.mpr yh⟩)
  exact ⟨by omega,fun _ => by omega⟩

theorem jump56 (xh : x ∈ H) (rich : 8 ≤ degIn G H x) : 10 ≤ degIn G H x := by
  by_cases h : ∃ y ∈ Hᶜ, G.Adj x y ∧ ∃ u ∈ H, u ≠ x ∧ G.Adj y u
  · obtain ⟨y,yl,xy,u,uh,ux,yu⟩ := h
    have v := (via56 min eq ord no xh uh xy yu ux.symm (.inr ⟨rich,mem_compl.mp yl⟩)).1
    exact (via56 min eq ord no uh xh yu.symm xy.symm ux (.inl v)).2 (mem_compl.mp yl)
  have sub : G.neighborFinset x ∩ Hᶜ ⊆ privateLows G k {x} := by
    intro y hy
    obtain ⟨xy,yl⟩ := mem_inter.mp hy
    refine mem_filter.mpr ⟨by rwa [←eq],?_⟩
    intro u hu yu
    rw [←eq] at hu
    exact h ⟨y,yl,(G.mem_neighborFinset _ _).mp xy,u,(mem_sdiff.mp hu).1,
      fun e => (mem_sdiff.mp hu).2 (mem_singleton.mpr e),yu⟩
  have l := (card_le_card sub).trans_lt (private_lt min _ (singleton_nonempty _))
  rw [card_singleton] at l
  have hi : 14 ≤ G.degree x := by rw [←ord];exact (mem_filter.mp (eq ▸ xh : x ∈ high G k)).2
  have := Nine.splitDegree G H x
  unfold degIn at *
  omega

theorem stop56 (p : Chain55 G x y u v z) (xh : x ∈ H) (uh : u ∈ H) (zh : z ∈ H)
    (rich : 10 ≤ degIn G H x) : False := by
  have m := (via56 min eq ord no xh uh p.xy p.yu p.xu (.inl (by omega))).1
  have l := (via56 min eq ord no uh zh p.uv p.vz p.uz (.inl m)).1
  exact no ⟨x,y,u,v,z,p,xh,.inr (.inl ⟨zh,rich,jump56 min eq ord no zh (by omega)⟩)⟩
end LKS.Spider

open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
variable {R U V M D L Y : Finset (Fin n)}
variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Gate56 G H)
include min eq ord no
theorem fan56 (xh : x ∈ H) (rich : 10 ≤ degIn G H x)
    (_yh : y ∈ H) (vh : v ∈ H) (xy : G.Adj x y) (xv : G.Adj x v)
    (hy : 3 ≤ degIn G H y) (hv : 3 ≤ degIn G H v) : y=v := by
  by_contra yv
  obtain ⟨u,uh,out,yu⟩ := pick55 G y H {x,v} (by rw [card_pair xv.ne];omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  have ur := (via56 min eq ord no xh uh xy yu (Ne.symm out.1) (.inl (by omega))).1
  have find : ∃ z ∈ H, z ≠ x ∧ z ≠ u ∧ z ≠ y ∧ G.Adj v z := by
    by_cases vy : G.Adj v y
    · have big := (via56 min eq ord no xh vh xy vy.symm xv.ne (.inl (by omega))).1
      obtain ⟨z,zh,ne,vz⟩ := pick55 G v H {x,u,y} (by
        rw [show ({x,u,y} : Finset _).card=3 by simp [(Ne.symm out.1),xy.ne,yu.ne.symm]]
        omega)
      simp only [mem_insert,mem_singleton,not_or] at ne
      exact ⟨z,zh,ne.1,ne.2.1,ne.2.2,vz⟩
    obtain ⟨z,zh,ne,vz⟩ := pick55 G v H {x,u} (by rw [card_pair (Ne.symm out.1)];omega)
    simp only [mem_insert,mem_singleton,not_or] at ne
    exact ⟨z,zh,ne.1,ne.2,fun e => vy (e ▸ vz),vz⟩
  obtain ⟨z,zh,zx,zu,zy,vz⟩ := find
  exact stop56 min eq ord no
    ⟨yu.symm,xy.symm,xv,vz,out.1,out.2,zu.symm,yv,zy.symm,zx.symm⟩ uh xh zh
      (jump56 min eq ord no uh (by omega))

/-- Each vertex in the dense set contributes at least nine contacts,
and each contact is shared by at most two dense vertices. -/
theorem many56 (rh : R ⊆ H) (rich : ∀ i ∈ R, 10 ≤ degIn G H i) :
    ∃ S ⊆ H \ R, 9*R.card ≤ 2*S.card ∧ ∀ y ∈ S,
      degIn G H y ≤ 2 ∧ ∃ x ∈ R, G.Adj x y := by
  let S := H.filter fun y => degIn G H y ≤ 2 ∧ ∃ x ∈ R, G.Adj x y
  have sh : S ⊆ H \ R := by
    intro i hi
    obtain ⟨ih,h,_⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨ih,fun ir => by have := rich i ir;omega⟩
  refine ⟨S,sh,?_,fun i h => (mem_filter.mp h).2⟩
  have cnt : 9*R.card ≤ ∑ i ∈ R, degIn G S i := by
    rw [show 9*R.card=∑ _ ∈ R,9 by simp [mul_comm]]
    apply sum_le_sum
    intro i ir
    let N := G.neighborFinset i ∩ H
    have one : (N \ S).card ≤ 1 := by
      apply card_le_one.mpr
      have f (y) (hy : y ∈ N \ S) : y ∈ H ∧ G.Adj i y ∧ 3 ≤ degIn G H y := by
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        obtain ⟨iy,yh⟩ := mem_inter.mp a
        have e := (G.mem_neighborFinset _ _).mp iy
        refine ⟨yh,e,?_⟩
        by_contra h
        exact b (mem_filter.mpr ⟨yh,by omega,i,ir,e⟩)
      intro y hy v hv
      obtain ⟨yh,iy,q⟩ := f y hy
      obtain ⟨vh,iv,p⟩ := f v hv
      exact fan56 min eq ord no (rh ir) (rich i ir) yh vh iy iv q p
    have := card_sdiff_add_card_inter N S
    have : 10 ≤ N.card := rich i ir
    have : (N ∩ S).card ≤ degIn G S i :=
      card_le_card (inter_subset_inter inter_subset_left (Subset.refl _))
    omega
  rw [sum_degIn_comm] at cnt
  exact cnt.trans (DoubleCut.cap _ (b:=2) (fun i hi =>
    (degIn_mono G rh i).trans (mem_filter.mp hi).2.1))
end LKS.Spider

open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
variable {R U V M D L Y : Finset (Fin n)}
variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Gate56 G H)
include min eq ord no
variable (rh : R ⊆ H) (rich : ∀ i ∈ R, 10 ≤ degIn G H i)
    (sh : S ⊆ H \ R) (touch : ∀ y ∈ S, degIn G H y ≤ 2 ∧ ∃ x ∈ R, G.Adj x y)
include rh rich sh touch
theorem near56 (ys : y ∈ S) (ul : u ∈ Hᶜ) (yu : G.Adj y u)
    (vb : v ∈ H \ R) (yv : y ≠ v) (uv : G.Adj u v) :
    degIn G H v ≤ 2 ∧ ∀ z ∈ Hᶜ, z ≠ u → G.Adj v z →
      degIn G (H \ R) z ≤ 3 ∧ (¬G.Adj y z → degIn G (H \ R) z ≤ 2) := by
  obtain ⟨x,xr,xy⟩ := (touch y ys).2
  have xh := rh xr
  have yh := (mem_sdiff.mp (sh ys)).1
  have xv : x ≠ v := fun e => (mem_sdiff.mp vb).2 (e ▸ xr)
  have xu : x ≠ u := fun e => mem_compl.mp ul (e ▸ xh)
  have cap := rich x xr
  constructor
  · have sub : G.neighborFinset v ∩ H ⊆ {x,y} := by
      intro z hz
      obtain ⟨vz,zh⟩ := mem_inter.mp hz
      by_contra out
      simp only [mem_insert,mem_singleton,not_or] at out
      exact no (takeMid56 min eq ord no
        ⟨xy,yu,uv,(G.mem_neighborFinset _ _).mp vz,xu,xv,Ne.symm out.1,yv,Ne.symm out.2,
          fun e => mem_compl.mp ul (e.symm ▸ zh)⟩ xh zh (by omega) (mem_compl.mp ul))
    exact (card_le_card sub).trans (by rw [card_pair xy.ne])
  intro z zl zu vz
  have p : Chain55 G x y u v z := ⟨xy,yu,uv,vz,xu,xv,fun e => mem_compl.mp zl (e ▸ xh),
    yv,fun e => mem_compl.mp zl (e ▸ yh),zu.symm⟩
  let J := ({x,y,u,v,z} : Finset _)ᶜ ∩ H
  have few : degIn G J z ≤ 1 := by
    by_contra! many
    exact no ⟨x,y,u,v,z,p,xh,.inr (.inr ⟨mem_compl.mp ul,mem_compl.mp zl,cap,many⟩)⟩
  let K := insert v (G.neighborFinset z ∩ J)
  have c : K.card ≤ 2 := (card_insert_le _ _).trans (Nat.add_le_add_right few 1)
  have lift (i) (hi : i ∈ G.neighborFinset z ∩ (H \ R)) (iy : i ≠ y) : i ∈ K := by
    obtain ⟨zi,h⟩ := mem_inter.mp hi
    obtain ⟨ih,ir⟩ := mem_sdiff.mp h
    have ix : i ≠ x := fun e => ir (e.symm ▸ xr)
    have iu : i ≠ u := fun e => mem_compl.mp ul (e ▸ ih)
    have iz : i ≠ z := fun e => mem_compl.mp zl (e ▸ ih)
    refine mem_insert.mpr (or_iff_not_imp_left.mpr fun iv => mem_inter.mpr
      ⟨zi,mem_inter.mpr ⟨mem_compl.mpr ?_,ih⟩⟩)
    simp [ix,iy,iu,iv,iz]
  constructor
  · have sub : G.neighborFinset z ∩ (H \ R) ⊆ insert y K :=
      fun i h => mem_insert.mpr (or_iff_not_imp_left.mpr (lift i h))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  intro ny
  exact (card_le_card (show G.neighborFinset z ∩ (H \ R) ⊆ K from
    fun i hi => lift i hi (fun e => ny (e ▸ ((G.mem_neighborFinset _ _).mp
      (mem_inter.mp hi).1).symm)))).trans c
end LKS.Spider

open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
variable {R U V M D L Y : Finset (Fin n)}
variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Gate56 G H)
include min eq ord no
variable (rh : R ⊆ H) (rich : ∀ i ∈ R, 10 ≤ degIn G H i)
    (sh : S ⊆ H \ R) (touch : ∀ y ∈ S, degIn G H y ≤ 2 ∧ ∃ x ∈ R, G.Adj x y)
include rh rich sh touch

theorem quiet56 (ys : y ∈ S) (uw : u ∈ wide55 G H R) (yu : G.Adj y u)
    (vb : v ∈ H \ R) (yv : y ≠ v) (uv : G.Adj u v) :
    degIn G (wide55 G H R) v ≤ 1 := by
  have d := (near56 min eq ord no rh rich sh touch ys (mem_filter.mp uw).1 yu vb yv uv).2
  have sub : G.neighborFinset v ∩ wide55 G H R ⊆ {u} := by
    intro z hz
    obtain ⟨vz,zw⟩ := mem_inter.mp hz
    obtain ⟨zl,four⟩ := mem_filter.mp zw
    rw [mem_singleton]
    by_contra ne
    have := (d z zl ne ((G.mem_neighborFinset _ _).mp vz)).1
    omega
  exact (card_le_card sub).trans (by simp)

/-- Columns of width four or more touched by a multiply incident row
have a second, singly incident row. Count them on those witnesses. -/
theorem busy56 (D : Finset (Fin n)) (U : Finset (Fin n))
    (defu : U=S.filter fun y => 2 ≤ degIn G (wide55 G H R) y) :
    (∑ y ∈ U, degIn G (wide55 G H R) y) ≤ (fringe55 G H R S D).card+D.card := by
  subst U
  let L := wide55 G H R
  let K := S.filter fun y => 2 ≤ degIn G L y
  let F := fringe55 G H R S D ∪ D
  let I := F.filter fun v => degIn G L v ≤ 1
  have compare (u) (ul : u ∈ L) : degIn G K u ≤ degIn G I u := by
    by_cases h : (G.neighborFinset u ∩ K).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨uy,yk⟩ := mem_inter.mp hy
      have ys := (mem_filter.mp yk).1
      have yu := ((G.mem_neighborFinset _ _).mp uy).symm
      have one : G.neighborFinset u ∩ K ⊆ {y} := by
        intro v hv
        obtain ⟨uv,vk⟩ := mem_inter.mp hv
        obtain ⟨vs,large⟩ := mem_filter.mp vk
        rw [mem_singleton]
        by_contra vy
        have small : degIn G L v ≤ 1 := quiet56 min eq ord no rh rich sh touch ys ul yu
          (sh vs) (Ne.symm vy) ((G.mem_neighborFinset _ _).mp uv)
        omega
      obtain ⟨v,vb,out,uv⟩ := pick55 G u (H \ R) {y} (by
        rw [card_singleton];exact lt_of_lt_of_le (by decide : 1 < 4) (mem_filter.mp ul).2)
      have vf := surround55 ys (mem_filter.mp ul).1 yu vb uv D
      have vi : v ∈ I := mem_filter.mpr ⟨vf,quiet56 min eq ord no rh rich sh touch ys ul yu vb
        (fun e => out (mem_singleton.mpr e.symm)) uv⟩
      refine (card_le_card one).trans ?_
      rw [card_singleton]
      exact card_pos.mpr ⟨v,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,vi⟩⟩
    exact (show degIn G K u = 0 by unfold degIn;rw [not_nonempty_iff_eq_empty.mp h,card_empty]).le.trans
      (Nat.zero_le _)
  have q := sum_le_sum compare
  rw [sum_degIn_comm,sum_degIn_comm G L I] at q
  have r : (∑ i ∈ I, degIn G L i) ≤ 1*I.card :=
    DoubleCut.cap _ (fun i hi => (mem_filter.mp hi).2)
  rw [one_mul] at r
  exact q.trans (r.trans ((card_le_card (show I ⊆ F from filter_subset _ _)).trans (card_union_le _ _)))
end LKS.Spider

open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
variable {R U V M D L Y : Finset (Fin n)}

variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Gate56 G H)
include min eq ord no
variable (rh : R ⊆ H) (rich : ∀ i ∈ R, 10 ≤ degIn G H i)
    (sh : S ⊆ H \ R) (touch : ∀ y ∈ S, degIn G H y ≤ 2 ∧ ∃ x ∈ R, G.Adj x y)
include rh rich sh touch

theorem bill56 (dh : D ⊆ H \ R)
    (hit : ∀ z ∈ Hᶜ, z ∉ M → degIn G (H \ R) z ≤ 2 → ∃ i ∈ D, G.Adj z i)
    (vw : v ∈ fringe55 G H R S D) :
    let P := block55 G H R (fringe55 G H R S D ∪ D)
    let U := S.filter fun y => 2 ≤ degIn G (wide55 G H R) y
    12 ≤ degIn G P v + degIn G M v + 1 + (if v ∈ U then degIn G (wide55 G H R) v else 0) := by
  intro P U
  have low (vh : v ∈ H) (small : degIn G H v ≤ 2) : 12 ≤ degIn G Hᶜ v := by
    have hi : 14 ≤ G.degree v := by rw [←ord];exact (mem_filter.mp (eq ▸ vh : v ∈ high G k)).2
    have := Nine.splitDegree G H v
    omega
  have localize (i) (is' : i ∈ S) (z) (zl : z ∈ Hᶜ) (iz : G.Adj i z)
      (few : degIn G (H \ R) z ≤ 3) : z ∈ P := by
    refine mem_filter.mpr ⟨zl,few,?_⟩
    intro j hj
    obtain ⟨zj,jb⟩ := mem_inter.mp hj
    exact surround55 is' zl iz jb ((G.mem_neighborFinset _ _).mp zj) D
  rcases mem_union.mp vw with vs|extra
  · have h := low (mem_sdiff.mp (sh vs)).1 (touch v vs).1
    have c := cover55 G v Hᶜ P (wide55 G H R) (by
      intro z hz
      obtain ⟨vz,zl⟩ := mem_inter.mp hz
      by_cases few : degIn G (H \ R) z ≤ 3
      · exact mem_union_left _ (localize v vs z zl ((G.mem_neighborFinset _ _).mp vz) few)
      exact mem_union_right _ (mem_filter.mpr ⟨zl,by omega⟩))
    by_cases i : v ∈ U
    · rw [if_pos i];omega
    have lim : ¬2 ≤ degIn G (wide55 G H R) v := fun e => i (mem_filter.mpr ⟨vs,e⟩)
    omega
  have ve := extra
  obtain ⟨vb,y,ys,yv,u,ul,yu,uv⟩ := mem_filter.mp extra
  obtain ⟨vr,vd⟩ := mem_sdiff.mp vb
  obtain ⟨small,con⟩ := near56 min eq ord no rh rich sh touch ys ul yu vr yv uv
  have h := low (mem_sdiff.mp vr).1 small
  have cover : G.neighborFinset v ∩ Hᶜ ⊆ insert u
      ((G.neighborFinset v ∩ P) ∪ (G.neighborFinset v ∩ M)) := by
    intro z hz
    obtain ⟨vz,zl⟩ := mem_inter.mp hz
    have e := (G.mem_neighborFinset _ _).mp vz
    by_cases zu : z=u
    · exact mem_insert.mpr (.inl zu)
    apply mem_insert_of_mem
    by_cases zm : z ∈ M
    · exact mem_union_right _ (mem_inter.mpr ⟨vz,zm⟩)
    refine mem_union_left _ (mem_inter.mpr ⟨vz,?_⟩)
    obtain ⟨three,two⟩ := con z zl zu e
    by_cases yz : G.Adj y z
    · exact localize y ys z zl yz three
    obtain ⟨i,id,zi⟩ := hit z zl zm (two yz)
    have vi : v ≠ i := fun g => vd (g.symm ▸ id)
    have sub : ({v,i} : Finset _) ⊆ G.neighborFinset z ∩ (H \ R) := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,vr⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zi,dh id⟩⟩
    have same := eq_of_subset_of_card_le sub (by rw [card_pair vi];exact two yz)
    refine mem_filter.mpr ⟨zl,three,?_⟩
    rw [←same,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_union_left _ (mem_union_right _ ve),mem_union_right _ id⟩
  have := (card_le_card cover).trans (card_insert_le _ _)
  have := card_union_le (G.neighborFinset v ∩ P) (G.neighborFinset v ∩ M)
  unfold degIn at *
  omega
end LKS.Spider

open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}
variable {R U V M D L Y : Finset (Fin n)}
variable (min : IsMinimal T G) (eq : H=high G k) (ord : k=14) (no : ¬ Gate56 G H)
include min eq ord no

/-- Failure of all four-edge bridges supplies a set of low columns
large enough to balance the cut, at a loss of at most two per row. -/
theorem cut56 (rh : R ⊆ H) (rich : ∀ i ∈ R, 10 ≤ degIn G H i) :
    ∃ M ⊆ Hᶜ, R.card ≤ M.card ∧ ∀ i ∈ H \ R, degIn G M i ≤ 2 := by
  obtain ⟨S,sh,size,touch⟩ := many56 min eq ord no rh rich
  obtain ⟨M,ml,D,dh,ds,ok,small,hit⟩ := thin55 G (H \ R) Hᶜ
  refine ⟨M,ml,?_,ok⟩
  by_contra! less
  let W := fringe55 G H R S D
  let P := block55 G H R (W ∪ D)
  let L := wide55 G H R
  let U := S.filter fun y => 2 ≤ degIn G L y
  have sw : S ⊆ W := subset_union_left
  have wh : W ⊆ H \ R := union_subset sh ((filter_subset _ _).trans sdiff_subset)
  have uw : U ⊆ W := (filter_subset _ _).trans sw
  have cost : 12*W.card ≤ (∑ i ∈ W, degIn G P i) + (∑ i ∈ W, degIn G M i) + W.card +
      ∑ i ∈ U, degIn G L i := by
    have h : 12*W.card ≤ ∑ i ∈ W,
        (degIn G P i + degIn G M i + 1 + if i ∈ U then degIn G L i else 0) := by
      rw [show 12*W.card=∑ _ ∈ W,12 by simp [mul_comm]]
      exact sum_le_sum fun i hi => bill56 min eq ord no rh rich sh touch dh hit hi
    have live : W.filter (fun i => i ∈ U)=U := by
      ext i
      rw [mem_filter]
      exact ⟨And.right,fun h => ⟨uw h,h⟩⟩
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_filter,live] at h
    simpa only [sum_const,smul_eq_mul,mul_one] using h
  have e : (∑ i ∈ W, degIn G P i) ≤ 3*P.card := by
    rw [sum_degIn_comm]
    exact DoubleCut.cap _ (fun i hi => (degIn_mono G wh i).trans (mem_filter.mp hi).2.1)
  have f : (∑ i ∈ W, degIn G M i) ≤ 2*M.card := by
    rw [sum_degIn_comm]
    exact DoubleCut.cap _ (fun i hi => (degIn_mono G wh i).trans (small i hi))
  have g : (∑ i ∈ U, degIn G L i) ≤ W.card+D.card :=
    busy56 min eq ord no rh rich sh touch D U rfl
  have p : P.card < 2*(R.card+(W ∪ D).card) :=
    blockCap55 min eq R (W ∪ D) (card_pos.mp (by omega))
  have := card_union_le W D
  have := card_le_card sw
  omega
end LKS.Spider

open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}

theorem access56 (min : IsMinimal T G) (eq : H=high G k) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (seven : A.card=7) (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    Gate56 G H := by
  classical
  obtain ⟨hn,med,bad⟩ := min.1
  obtain ⟨_,_,ord,_,_,_,_,_⟩ := residual47 hn ht part two bal med many bad
  have ord : k=14 := by omega
  obtain ⟨Q,count,_,sel⟩ := Plus.roots52 hn ht part two bal med many seven bad
  rw [← eq] at med
  have hc := card_add_card_compl H
  rw [Fintype.card_fin] at hc
  have high (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ Minimal.high G k)).2
  let R := H.filter fun i => 8 ≤ degIn G H i
  have rh : R ⊆ H := filter_subset _ _
  by_contra no
  have rich (i) (ir : i ∈ R) : 10 ≤ degIn G H i :=
    jump56 min eq ord no (rh ir) (mem_filter.mp ir).2
  obtain ⟨M,ml,large,thin⟩ := cut56 min eq ord no rh rich
  have a := card_sdiff_add_card_eq_card rh
  have b := card_sdiff_add_card_eq_card ml
  have pay (i) (hi : i ∈ H \ R) :
      5 ≤ degIn G (Hᶜ \ M) i ∧ 14 ≤ degIn G H i + degIn G (Hᶜ \ M) i + 2 := by
    obtain ⟨hh,nr⟩ := mem_sdiff.mp hi
    have lim : ¬8 ≤ degIn G H i := fun v => nr (mem_filter.mpr ⟨hh,v⟩)
    have := thin i hi
    have := degIn_sdiff_add G ml i
    have := Nine.splitDegree G H i
    have := high i hh
    omega
  obtain ⟨S,sh,sz,_⟩ := many56 min eq ord no rh rich
  have := card_le_card sh
  obtain ⟨r,ra⟩ := card_pos.mp (show 0 < A.card by omega)
  apply bad
  refine PairCut.irregular (Q:=Q) (X₀:=H \ R) (Y₀:=Hᶜ \ M) ht part ?_
    ⟨r,ra,fun i ia d => ((two i ia).not_gt d).elim⟩ high sdiff_subset
    (disjoint_compl_right.mono_right sdiff_subset) (card_pos.mp (by omega)) (by omega) ?_ ?_
  · intro j jq
    obtain ⟨ja,d,_,_,_,_,l,jl,v⟩ := sel j jq
    exact ⟨ja,d,l,jl,v.le⟩
  · intro i hi
    have := (pay i hi).1
    omega
  intro i hi
  have := (pay i hi).2
  omega
end LKS.Spider

open SimpleGraph Finset _root_.Alt82.LKS_H2
open _root_.Alt82.LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A U V D : Finset (Fin (k+1))} {r j o t₀ s : Fin (k+1)}

/-- P274. Two pendant pairs and arms of lengths three and three
at the other end of a four-edge bridge. -/
theorem p274_56 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7)
    (trp : Chain55 T r j o t₀ s)
    (left : Pile T r D [2,2]) (short : Arm T s U 3) (long : Arm T s V 3)
    (off : Disjoint (insert s (insert t₀ (insert o (insert j {r})))) (U ∪ (V ∪ D)))
    (a : Disjoint U (V ∪ D)) (b : Disjoint V D)
    (all : univ ⊆ insert s (insert t₀ (insert o (insert j {r}))) ∪ (U ∪ (V ∪ D))) : Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨m,J,dec,_,h⟩ := exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
  apply h.1.2.2
  have gate := access56 h rfl ht part two bal seven many
  have ord : k=14 := by
    have := card_add_card_compl A
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨x,y,u,v,z,p,W,B,first,go,pay⟩ := fits56 h rfl ord gate
  exact join55 ht rfl trp left short long off a b all p first go pay
end LKS.Spider
end
end Alt82


open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
abbrev V := Fin 15
abbrev I := Fin 5
abbrev X := Fin 5 ⊕ Fin 2
abbrev Y := Fin 4 ⊕ Fin 2 ⊕ Fin 2
abbrev R := X ⊕ Y
structure Code where
  s : Fin 3
  a : I
  b : I
  c : I
  d : I
  deriving DecidableEq
def parent (s : Fin 3) : Fin 4 → I :=
  if s=0 then prev79 else if s=1 then left78 else fun _ => 0
def pair (a b : I) (i : Fin 2) : I := if i=0 then a else b
def links (z : Code) (x : X) (y : Y) : Bool :=
  match x,y with
  | .inl u,.inl v => decide (u=parent z.s v ∨ u=v.succ)
  | .inl u,.inr (.inl i) => decide (u=pair z.a z.b i)
  | .inl u,.inr (.inr i) => decide (u=pair z.c z.d i)
  | .inr i,.inr (.inl j) => decide (i=j)
  | _,_ => false
def edge (z : Code) : R → R → Bool
  | .inl x,.inr y | .inr y,.inl x => links z x y
  | _,_ => false
def weight (z : Code) (u : I) (y : Y) : ℕ := (links z (.inl u) y).toNat
def count (z : Code) (u : I) : ℕ :=
  let w := weight z u
  w (.inl 0) + w (.inl 1) + w (.inl 2) + w (.inl 3) +
  w (.inr (.inl 0)) + w (.inr (.inl 1)) + w (.inr (.inr 0)) + w (.inr (.inr 1))
def valid (z : Code) : Bool :=
  count z z.a == 3 && count z z.b == 3 &&
  decide (∀ u : I, 2 ≤ count z u ∧ count z u ≤ 3)

theorem joinInj {α β γ : Type} {f : α → γ} {g : β → γ}
    (fi : Injective f) (gi : Injective g) (sep : ∀ x y, f x ≠ g y) :
    Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (fi h)
  · exact (sep x y h).elim
  · exact (sep y x h.symm).elim
  · exact congrArg Sum.inr (gi h)

set_option maxHeartbeats 3000000 in
theorem degree (T : SimpleGraph V) [DecidableRel T.Adj] (z : Code) (e : R ≃ V)
    (rel : ∀ i j, T.Adj (e i) (e j) ↔ edge z i j = true) (u : I) :
    T.degree (e (.inl (.inl u))) = count z u := by
  let v := e (.inl (.inl u))
  have a : T.neighborFinset v = univ.filter (T.Adj v) := by ext; simp
  rw [← card_neighborFinset_eq_degree,a,← Nat.cast_id (univ.filter (T.Adj v)).card,
    ← sum_boole]
  let w : R → ℕ := Sum.elim (fun _ => 0) (weight z u)
  have eq : (∑ i, w i) = ∑ i, if T.Adj v i then 1 else 0 := by
    apply Fintype.sum_equiv e
    rintro (x|y)
    · simp [v,rel,edge,w]
    · simp [v,rel,edge,w,weight]
      cases links z (.inl u) y <;> rfl
  rw [←eq,Fintype.sum_sum_type]
  have h4 : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  have h2 : (univ : Finset (Fin 2)) = {0,1} := by decide
  simp only [w,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add,Fintype.sum_sum_type,h4,h2]
  simp [Finset.sum_insert, count, add_assoc]
end LKS.Round87


open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 4800000 in
theorem extract {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph V) [DecidableRel T.Adj] (A : Finset V)
    (hn : 0 < n) (med : n ≤ 2 * (high G 14).card)
    (ac : A.card = 7) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    ∃ z : Code, valid z = true ∧ ∃ E : R ≃ V, ∀ i j, T.Adj (E i) (E j) ↔ edge z i j = true := by
  have bal : Aᶜ.card=A.card+1 := by
    have := card_add_card_compl A
    rw [Fintype.card_fin] at this
    omega
  have ma : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card := ac.symm ▸ many
  obtain ⟨four,r,_,t,_,_,dr,dt,bd⟩ :=
    Alt82.LKS.Spider.two53 (k:=14) (G:=G) hn ht part two bal med ma ac fail
  obtain ⟨Q,_,qh,qs⟩ := Alt82.LKS.Plus.roots52 (k:=14) (G:=G) hn ht part two bal med ma ac fail
  have upper (i) : T.degree i ≤ 3 := by
    by_cases x : i=r
    · exact x.symm ▸ dr.le
    by_cases y : i=t
    · exact y.symm ▸ dt.le
    exact (bd i x y).trans (by decide)
  have inst : Nontrivial (Fin (14+1)) := inferInstance
  obtain ⟨_,duo,three,sz⟩ := sizesParam79 (a:=7) (k:=14) ht (by decide) rfl ac part two four
  let inside := A.filter fun i => T.degree i ≠ 1
  obtain ⟨f,b,L,fi,im,shape,ad⟩ := sortedParam79 ht part (I:=inside) rfl sz
  have fm (i) : f i ∈ inside := im ▸ mem_image_of_mem f (mem_univ i)
  have fa (i) := (mem_filter.mp (fm i)).1
  obtain ⟨bi,pi,deg,hood,edges⟩ := middleParam79 part two f b L fi fa shape ad

  let e := (equivFinOfCardEq three).symm
  let l : Fin 2 → V := fun i => (e i).val
  have li : Injective l := Subtype.val_injective.comp e.injective
  have la (i) : l i ∈ A := (mem_filter.mp (e i).property).1
  have ld (i) : T.degree (l i)=1 := (mem_filter.mp (e i).property).2
  have lf (i u) : l i ≠ f u := fun h => (mem_filter.mp (fm u)).2 (h ▸ ld i)
  have find (v) (m : v ∈ A) (o : T.degree v=1) : ∃ i, l i=v := by
    obtain ⟨i,h⟩ := e.surjective ⟨v,mem_filter.mpr ⟨m,o⟩⟩
    exact ⟨i,congrArg Subtype.val h⟩
  have peel (i) : ∃ a, a ∉ A ∧ ∃ u, T.degree a=2 ∧ T.Adj (l i) a ∧
      T.neighborFinset a={l i,f u} ∧ Arm T (f u) {a,l i} 2 := by
    obtain ⟨a,ao,y,ya,yn,d,g,h,q⟩ := peelParam79 (k:=14) ht (by decide) part two _ (la i) (ld i)
    have yi : y ∈ inside := mem_filter.mpr ⟨ya,yn⟩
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
  have owner (i) : 3 ≤ T.degree (f (j i)) := by
    obtain ⟨_,_,w,_,big,adj,_⟩ := qs _ (qh _ (la i) (ld i) _ (prop i).2.1)
    have m := (T.mem_neighborFinset _ _).mpr adj.symm
    rw [(prop i).2.2.1,mem_insert,mem_singleton] at m
    rcases m with h|h
    · rw [h,ld] at big
      omega
    exact h ▸ big
  let et := (equivFinOfCardEq duo).symm
  let leaf : Fin 2 → V := fun i => (et i).val
  have ei : Injective leaf := Subtype.val_injective.comp et.injective
  have eo (i) : leaf i ∉ A := mem_compl.mp (mem_filter.mp (et i).property).1
  have ed (i) : T.degree (leaf i)=1 := (mem_filter.mp (et i).property).2
  have tip (i) : ∃ u, ∀ w, T.Adj (leaf i) w ↔ w=f u := by
    obtain ⟨w,a,h⟩ := degree_eq_one_iff_existsUnique_adj.mp (ed i)
    have wi : w ∈ inside := by
      refine mem_filter.mpr ⟨(part _ _ a.symm).mpr (eo i),fun dw => ?_⟩
      obtain ⟨v,rfl⟩ := find _ ((part _ _ a.symm).mpr (eo i)) dw
      obtain ⟨_,_,un⟩ := degree_eq_one_iff_existsUnique_adj.mp (ld v)
      have eq := (un _ a.symm).trans (un _ (prop v).2.1).symm
      have := ed i
      rw [eq,(prop v).1] at this
      contradiction
    rw [←im] at wi
    obtain ⟨u,_,rfl⟩ := mem_image.mp wi
    exact ⟨u,fun v => ⟨fun av => h v av,fun eq => eq.symm ▸ a⟩⟩
  choose w tw using tip
  let x : X → V := Sum.elim f l
  let y : Y → V := Sum.elim b (Sum.elim mid leaf)
  have xi : Injective x := joinInj fi li fun u i => (lf i u).symm
  have yi : Injective y := by
    apply joinInj bi (joinInj ai ei (fun i v h => by
      have z := ed v
      rw [←h,(prop i).1] at z
      contradiction))
    rintro u (i|i)
    · exact (ab i u).symm
    · change b u ≠ leaf i
      intro h
      have z := ed i
      rw [←h,deg] at z
      contradiction
  have xa : ∀ i, x i ∈ A := by rintro (i|i); exact fa i; exact la i
  have yo : ∀ i, y i ∉ A := by
    rintro (i|i|i)
    · exact (ad i).1
    · exact ao i
    · exact eo i
  have inj := joinInj xi yi (fun u i h => yo i (h ▸ xa u))
  let E := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simp [X,Y,V]⟩)
  obtain ⟨s,hs⟩ : ∃ s, L=parent s := by
    rcases shape with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  let z : Code := ⟨s,j 0,j 1,w 0,w 1⟩
  have pj (i) : pair z.a z.b i = j i := by fin_cases i <;> rfl
  have pw (i) : pair z.c z.d i = w i := by fin_cases i <;> rfl
  have cross : ∀ u v, T.Adj (y v) (x u) ↔ links z u v = true := by
    rintro (u|u) (v|v|v)
    · change T.Adj (b v) (f u) ↔ _
      rw [← T.mem_neighborFinset,hood,hs]
      simp [links,fi.eq_iff,show z.s=s from rfl]
    · change T.Adj (mid v) (f u) ↔ _
      rw [← T.mem_neighborFinset,(prop v).2.2.1]
      simp [links,pj,fi.eq_iff,Ne.symm (lf v u)]
    · change T.Adj (leaf v) (f u) ↔ _
      rw [tw]
      simp [links,pw,fi.eq_iff]
    · change T.Adj (b v) (l u) ↔ _
      rw [← T.mem_neighborFinset,hood]
      simp [links,lf]
    · change T.Adj (mid v) (l u) ↔ _
      rw [← T.mem_neighborFinset,(prop v).2.2.1]
      simp [links,li.eq_iff,lf]
    · change T.Adj (leaf v) (l u) ↔ _
      rw [tw]
      simp [links,lf]
  have rel : ∀ i j, T.Adj (E i) (E j) ↔ edge z i j = true := by
    rintro (u|u) (v|v)
    · exact iff_of_false (fun a => (part _ _ a).mp (xa u) (xa v)) (by simp [edge])
    · rw [adj_comm]; exact cross u v
    · exact cross v u
    · exact iff_of_false (fun a => yo u ((part _ _ a).mpr (yo v))) (by simp [edge])
  refine ⟨z,?_,E,rel⟩
  have d (i) : T.degree (f i) = count z i := degree T z E rel i
  have lim (i) : 2 ≤ count z i ∧ count z i ≤ 3 := by
    rw [←d]
    obtain ⟨v,av⟩ := ht.connected.preconnected.exists_adj_of_nontrivial (f i)
    have pos : 0 < T.degree (f i) := by
      rw [←card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨_,(T.mem_neighborFinset _ _).mpr av⟩
    have := (mem_filter.mp (fm i)).2
    exact ⟨by omega,upper _⟩
  have a (i) : count z (j i)=3 := by rw [←d];exact le_antisymm (upper _) (owner i)
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨a 0,a 1⟩,lim⟩
end LKS.Round87


open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
abbrev Table := V → Finset V
def Solved (t : Table) :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {T : SimpleGraph V} [DecidableRel T.Adj],
    0 < n → n ≤ 2 * (high G 14).card → T.IsTree →
    (∀ i, T.neighborFinset i = t i) → Nonempty (T.Copy G)
def Covered (z : Code) :=
  ∃ (t : Table) (p : V → R), Solved t ∧ Injective p ∧
    ∀ i j, edge z (p i) (p j) = true ↔ j ∈ t i

theorem transport {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hn : 0 < n) (med : n ≤ 2 * (high G 14).card) (ht : T.IsTree)
    {z : Code} (c : Covered z) (e : R ≃ V)
    (rel : ∀ i j, T.Adj (e i) (e j) ↔ edge z i j = true) : Nonempty (T.Copy G) := by
  obtain ⟨t,p,sol,pi,eq⟩ := c
  let g := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨pi, by simp [R,X,Y,V]⟩)
  let f := g.trans e
  let S := T.comap f
  classical
  let iso : S ≃g T := SimpleGraph.Iso.comap f T
  have tab : ∀ i, S.neighborFinset i = t i := by
    intro i
    ext j
    rw [S.mem_neighborFinset]
    exact (rel (p i) (p j)).trans (eq i j)
  obtain ⟨h⟩ := sol hn med (iso.isTree_iff.mpr ht) tab
  exact ⟨h.comp iso.symm.toCopy⟩

theorem solvedLine (h r : Fin 9)
    (hr : h=0 ∧ 0<r ∧ r.val%2=0 ∨ h=2 ∧ (r=4 ∨ r=6)) : Solved (table66 h r) := by
  intro n G d T d' hn med _ tab
  exact six69 hr tab hn med

theorem solvedEnd (f : Bool) : Solved (row65 f) := by
  intro n G d T d' hn med ht tab
  exact shapes65 hn ht f tab med
end LKS.Round87


open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
def fork21 : Table
  | 0 => {1,3,5}
  | 1 => {0,2}
  | 2 => {1}
  | 3 => {0,4}
  | 4 => {3}
  | 5 => {0,6}
  | 6 => {5,7,8}
  | 7 => {6}
  | 8 => {6,9}
  | 9 => {8,10}
  | 10 => {9,11}
  | 11 => {10,12}
  | 12 => {11,13}
  | 13 => {12,14}
  | 14 => {13}
set_option maxHeartbeats 5000000 in
theorem solvedfork21 : Solved fork21 := by
  intro n G _ T _ hn med ht tab
  have ed (i j) : T.Adj i j ↔ j ∈ fork21 i := by rw [←tab,T.mem_neighborFinset]
  have dg (i) : T.degree i = (fork21 i).card := by rw [←tab,card_neighborFinset_eq_degree]
  let A : Finset V := {0,2,4,6,9,11,13}
  have ac : A.card=7 := by unfold A; decide
  have part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A) := by
    simp only [ed]
    unfold A
    decide +kernel
  have two : ∀ j ∉ A, T.degree j ≤ 2 := by
    simp only [dg]
    unfold A
    decide
  have many : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card := by
    simp only [dg,ac]
    decide
  have pile : Alt82.LKS.Spider.Pile (k:=14) T 0 ({1,2} ∪ ({3,4} ∪ ∅)) [2,2] :=
    .cons (.more (w:=1) (S:={2}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))) (by decide) (.cons (.more (w:=3) (S:={4}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))) (by decide) .nil)
  have short : Alt82.LKS.Spider.Arm (k:=14) T 6 {7} 1 :=
    (.last (by rw [ed]; decide) (by rw [dg]; decide))
  have long : Alt82.LKS.Spider.Arm (k:=14) T 6 {8,9,10,11,12,13,14} 7 :=
    (.more (w:=8) (S:={9,10,11,12,13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=9) (S:={10,11,12,13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=10) (S:={11,12,13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=11) (S:={12,13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=12) (S:={13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=13) (S:={14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))))))))
  exact Alt82.LKS.Spider.double53 (k:=14) (G:=G) hn ht part two (by unfold A; decide)
    med many ac (j:=5) ((ed _ _).mpr (by decide)) ((ed _ _).mpr (by decide)) (by decide)
    pile short long (by decide) (by decide) (by decide) (by decide)

def fork23 : Table
  | 0 => {1,3,5}
  | 1 => {0,2}
  | 2 => {1}
  | 3 => {0,4}
  | 4 => {3}
  | 5 => {0,6}
  | 6 => {5,7,10}
  | 7 => {6,8}
  | 8 => {7,9}
  | 9 => {8}
  | 10 => {6,11}
  | 11 => {10,12}
  | 12 => {11,13}
  | 13 => {12,14}
  | 14 => {13}
set_option maxHeartbeats 5000000 in
theorem solvedfork23 : Solved fork23 := by
  intro n G _ T _ hn med ht tab
  have ed (i j) : T.Adj i j ↔ j ∈ fork23 i := by rw [←tab,T.mem_neighborFinset]
  have dg (i) : T.degree i = (fork23 i).card := by rw [←tab,card_neighborFinset_eq_degree]
  let A : Finset V := {0,2,4,6,8,11,13}
  have ac : A.card=7 := by unfold A; decide
  have part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A) := by
    simp only [ed]
    unfold A
    decide +kernel
  have two : ∀ j ∉ A, T.degree j ≤ 2 := by
    simp only [dg]
    unfold A
    decide
  have many : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card := by
    simp only [dg,ac]
    decide
  have pile : Alt82.LKS.Spider.Pile (k:=14) T 0 ({1,2} ∪ ({3,4} ∪ ∅)) [2,2] :=
    .cons (.more (w:=1) (S:={2}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))) (by decide) (.cons (.more (w:=3) (S:={4}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))) (by decide) .nil)
  have short : Alt82.LKS.Spider.Arm (k:=14) T 6 {7,8,9} 3 :=
    (.more (w:=7) (S:={8,9}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=8) (S:={9}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))))
  have long : Alt82.LKS.Spider.Arm (k:=14) T 6 {10,11,12,13,14} 5 :=
    (.more (w:=10) (S:={11,12,13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=11) (S:={12,13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=12) (S:={13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=13) (S:={14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))))))
  exact Alt82.LKS.Spider.p270_54 (k:=14) (G:=G) hn ht part two (by unfold A; decide)
    med many ac (j:=5) ((ed _ _).mpr (by decide)) ((ed _ _).mpr (by decide)) (by decide)
    pile short long (by decide) (by decide) (by decide) (by decide)

def fork41 : Table
  | 0 => {1,3,5}
  | 1 => {0,2}
  | 2 => {1}
  | 3 => {0,4}
  | 4 => {3}
  | 5 => {0,6}
  | 6 => {5,7}
  | 7 => {6,8}
  | 8 => {7,9,10}
  | 9 => {8}
  | 10 => {8,11}
  | 11 => {10,12}
  | 12 => {11,13}
  | 13 => {12,14}
  | 14 => {13}
set_option maxHeartbeats 5000000 in
theorem solvedfork41 : Solved fork41 := by
  intro n G _ T _ hn med ht tab
  have ed (i j) : T.Adj i j ↔ j ∈ fork41 i := by rw [←tab,T.mem_neighborFinset]
  have dg (i) : T.degree i = (fork41 i).card := by rw [←tab,card_neighborFinset_eq_degree]
  let A : Finset V := {0,2,4,6,8,11,13}
  have ac : A.card=7 := by unfold A; decide
  have part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A) := by
    simp only [ed]
    unfold A
    decide +kernel
  have two : ∀ j ∉ A, T.degree j ≤ 2 := by
    simp only [dg]
    unfold A
    decide
  have many : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card := by
    simp only [dg,ac]
    decide
  have pile : Alt82.LKS.Spider.Pile (k:=14) T 0 ({1,2} ∪ ({3,4} ∪ ∅)) [2,2] :=
    .cons (.more (w:=1) (S:={2}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))) (by decide) (.cons (.more (w:=3) (S:={4}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))) (by decide) .nil)
  have short : Alt82.LKS.Spider.Arm (k:=14) T 8 {9} 1 :=
    (.last (by rw [ed]; decide) (by rw [dg]; decide))
  have long : Alt82.LKS.Spider.Arm (k:=14) T 8 {10,11,12,13,14} 5 :=
    (.more (w:=10) (S:={11,12,13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=11) (S:={12,13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=12) (S:={13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=13) (S:={14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))))))
  have chain : Alt82.LKS.Spider.Chain55 T 0 5 6 7 8 :=
    ⟨(ed _ _).mpr (by decide),(ed _ _).mpr (by decide),(ed _ _).mpr (by decide),
      (ed _ _).mpr (by decide),by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact Alt82.LKS.Spider.p273_55 (k:=14) (G:=G) hn ht part two (by unfold A; decide)
    med many ac chain
    pile short long (by decide) (by decide) (by decide) (by decide)

def fork43 : Table
  | 0 => {1,3,5}
  | 1 => {0,2}
  | 2 => {1}
  | 3 => {0,4}
  | 4 => {3}
  | 5 => {0,6}
  | 6 => {5,7}
  | 7 => {6,8}
  | 8 => {7,9,12}
  | 9 => {8,10}
  | 10 => {9,11}
  | 11 => {10}
  | 12 => {8,13}
  | 13 => {12,14}
  | 14 => {13}
set_option maxHeartbeats 5000000 in
theorem solvedfork43 : Solved fork43 := by
  intro n G _ T _ hn med ht tab
  have ed (i j) : T.Adj i j ↔ j ∈ fork43 i := by rw [←tab,T.mem_neighborFinset]
  have dg (i) : T.degree i = (fork43 i).card := by rw [←tab,card_neighborFinset_eq_degree]
  let A : Finset V := {0,2,4,6,8,10,13}
  have ac : A.card=7 := by unfold A; decide
  have part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A) := by
    simp only [ed]
    unfold A
    decide +kernel
  have two : ∀ j ∉ A, T.degree j ≤ 2 := by
    simp only [dg]
    unfold A
    decide
  have many : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card := by
    simp only [dg,ac]
    decide
  have pile : Alt82.LKS.Spider.Pile (k:=14) T 0 ({1,2} ∪ ({3,4} ∪ ∅)) [2,2] :=
    .cons (.more (w:=1) (S:={2}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))) (by decide) (.cons (.more (w:=3) (S:={4}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))) (by decide) .nil)
  have short : Alt82.LKS.Spider.Arm (k:=14) T 8 {9,10,11} 3 :=
    (.more (w:=9) (S:={10,11}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=10) (S:={11}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))))
  have long : Alt82.LKS.Spider.Arm (k:=14) T 8 {12,13,14} 3 :=
    (.more (w:=12) (S:={13,14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.more (w:=13) (S:={14}) (by rw [ed]; decide) (by rw [dg]; decide) (by decide) (.last (by rw [ed]; decide) (by rw [dg]; decide))))
  have chain : Alt82.LKS.Spider.Chain55 T 0 5 6 7 8 :=
    ⟨(ed _ _).mpr (by decide),(ed _ _).mpr (by decide),(ed _ _).mpr (by decide),
      (ed _ _).mpr (by decide),by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact Alt82.LKS.Spider.p274_56 (k:=14) (G:=G) hn ht part two (by unfold A; decide)
    med many ac chain
    pile short long (by decide) (by decide) (by decide) (by decide)

end LKS.Round87


open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 8000000 in
theorem hit00014 : Covered ⟨0,0,0,1,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 0)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inr (.inr 0))
    | 8 => .inr (.inl 1)
    | 9 => .inl (.inl 2)
    | 10 => .inr (.inl 2)
    | 11 => .inl (.inl 3)
    | 12 => .inr (.inl 3)
    | 13 => .inl (.inl 4)
    | 14 => .inr (.inr (.inr 1))
  refine ⟨fork21,p,solvedfork21,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00024 : Covered ⟨0,0,0,2,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 0)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 1)
    | 8 => .inl (.inl 2)
    | 9 => .inr (.inr (.inr 0))
    | 10 => .inr (.inl 2)
    | 11 => .inl (.inl 3)
    | 12 => .inr (.inl 3)
    | 13 => .inl (.inl 4)
    | 14 => .inr (.inr (.inr 1))
  refine ⟨fork41,p,solvedfork41,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00034 : Covered ⟨0,0,0,3,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨row65 true,p,solvedEnd true,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00041 : Covered ⟨0,0,0,4,1⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 0)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inr (.inr 1))
    | 8 => .inr (.inl 1)
    | 9 => .inl (.inl 2)
    | 10 => .inr (.inl 2)
    | 11 => .inl (.inl 3)
    | 12 => .inr (.inl 3)
    | 13 => .inl (.inl 4)
    | 14 => .inr (.inr (.inr 0))
  refine ⟨fork21,p,solvedfork21,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00042 : Covered ⟨0,0,0,4,2⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 0)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 1)
    | 8 => .inl (.inl 2)
    | 9 => .inr (.inr (.inr 1))
    | 10 => .inr (.inl 2)
    | 11 => .inl (.inl 3)
    | 12 => .inr (.inl 3)
    | 13 => .inl (.inl 4)
    | 14 => .inr (.inr (.inr 0))
  refine ⟨fork41,p,solvedfork41,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00043 : Covered ⟨0,0,0,4,3⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨row65 true,p,solvedEnd true,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00044 : Covered ⟨0,0,0,4,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨row65 false,p,solvedEnd false,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00104 : Covered ⟨0,0,1,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 2,p,solvedLine 0 2 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00140 : Covered ⟨0,0,1,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 2,p,solvedLine 0 2 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00204 : Covered ⟨0,0,2,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 4,p,solvedLine 0 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00240 : Covered ⟨0,0,2,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 4,p,solvedLine 0 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00304 : Covered ⟨0,0,3,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 6,p,solvedLine 0 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00340 : Covered ⟨0,0,3,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 6,p,solvedLine 0 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00404 : Covered ⟨0,0,4,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 8,p,solvedLine 0 8 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit00440 : Covered ⟨0,0,4,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 8,p,solvedLine 0 8 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 15000000 in
theorem group00 (b c d : I) (ok : valid ⟨0,0,b,c,d⟩ = true) :
    Covered ⟨0,0,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨0,0,b,c,d⟩ = true → (b=0 ∧ c=1 ∧ d=4) ∨ (b=0 ∧ c=2 ∧ d=4) ∨ (b=0 ∧ c=3 ∧ d=4) ∨ (b=0 ∧ c=4 ∧ d=1) ∨ (b=0 ∧ c=4 ∧ d=2) ∨ (b=0 ∧ c=4 ∧ d=3) ∨ (b=0 ∧ c=4 ∧ d=4) ∨ (b=1 ∧ c=0 ∧ d=4) ∨ (b=1 ∧ c=4 ∧ d=0) ∨ (b=2 ∧ c=0 ∧ d=4) ∨ (b=2 ∧ c=4 ∧ d=0) ∨ (b=3 ∧ c=0 ∧ d=4) ∨ (b=3 ∧ c=4 ∧ d=0) ∨ (b=4 ∧ c=0 ∧ d=4) ∨ (b=4 ∧ c=4 ∧ d=0) := by
    decide +kernel
  rcases cert b c d ok with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact hit00014
  · exact hit00024
  · exact hit00034
  · exact hit00041
  · exact hit00042
  · exact hit00043
  · exact hit00044
  · exact hit00104
  · exact hit00140
  · exact hit00204
  · exact hit00240
  · exact hit00304
  · exact hit00340
  · exact hit00404
  · exact hit00440
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 8000000 in
theorem hit01004 : Covered ⟨0,1,0,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 2,p,solvedLine 0 2 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit01040 : Covered ⟨0,1,0,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 2,p,solvedLine 0 2 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit01204 : Covered ⟨0,1,2,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 2 4,p,solvedLine 2 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit01240 : Covered ⟨0,1,2,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 2 4,p,solvedLine 2 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit01304 : Covered ⟨0,1,3,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 2 6,p,solvedLine 2 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit01340 : Covered ⟨0,1,3,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 2 6,p,solvedLine 2 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit01404 : Covered ⟨0,1,4,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 6,p,solvedLine 0 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit01440 : Covered ⟨0,1,4,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 6,p,solvedLine 0 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 15000000 in
theorem group01 (b c d : I) (ok : valid ⟨0,1,b,c,d⟩ = true) :
    Covered ⟨0,1,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨0,1,b,c,d⟩ = true → (b=0 ∧ c=0 ∧ d=4) ∨ (b=0 ∧ c=4 ∧ d=0) ∨ (b=2 ∧ c=0 ∧ d=4) ∨ (b=2 ∧ c=4 ∧ d=0) ∨ (b=3 ∧ c=0 ∧ d=4) ∨ (b=3 ∧ c=4 ∧ d=0) ∨ (b=4 ∧ c=0 ∧ d=4) ∨ (b=4 ∧ c=4 ∧ d=0) := by
    decide +kernel
  rcases cert b c d ok with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact hit01004
  · exact hit01040
  · exact hit01204
  · exact hit01240
  · exact hit01304
  · exact hit01340
  · exact hit01404
  · exact hit01440
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 8000000 in
theorem hit02004 : Covered ⟨0,2,0,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 4,p,solvedLine 0 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit02040 : Covered ⟨0,2,0,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 4,p,solvedLine 0 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit02104 : Covered ⟨0,2,1,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 2 4,p,solvedLine 2 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit02140 : Covered ⟨0,2,1,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 2 4,p,solvedLine 2 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit02304 : Covered ⟨0,2,3,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 2 4,p,solvedLine 2 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit02340 : Covered ⟨0,2,3,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 2 4,p,solvedLine 2 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit02404 : Covered ⟨0,2,4,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 4,p,solvedLine 0 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit02440 : Covered ⟨0,2,4,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 4,p,solvedLine 0 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 15000000 in
theorem group02 (b c d : I) (ok : valid ⟨0,2,b,c,d⟩ = true) :
    Covered ⟨0,2,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨0,2,b,c,d⟩ = true → (b=0 ∧ c=0 ∧ d=4) ∨ (b=0 ∧ c=4 ∧ d=0) ∨ (b=1 ∧ c=0 ∧ d=4) ∨ (b=1 ∧ c=4 ∧ d=0) ∨ (b=3 ∧ c=0 ∧ d=4) ∨ (b=3 ∧ c=4 ∧ d=0) ∨ (b=4 ∧ c=0 ∧ d=4) ∨ (b=4 ∧ c=4 ∧ d=0) := by
    decide +kernel
  rcases cert b c d ok with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact hit02004
  · exact hit02040
  · exact hit02104
  · exact hit02140
  · exact hit02304
  · exact hit02340
  · exact hit02404
  · exact hit02440
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 8000000 in
theorem hit03004 : Covered ⟨0,3,0,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 6,p,solvedLine 0 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit03040 : Covered ⟨0,3,0,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 6,p,solvedLine 0 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit03104 : Covered ⟨0,3,1,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 2 6,p,solvedLine 2 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit03140 : Covered ⟨0,3,1,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 2 6,p,solvedLine 2 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit03204 : Covered ⟨0,3,2,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 2 4,p,solvedLine 2 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit03240 : Covered ⟨0,3,2,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 2 4,p,solvedLine 2 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit03404 : Covered ⟨0,3,4,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 2,p,solvedLine 0 2 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit03440 : Covered ⟨0,3,4,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 2,p,solvedLine 0 2 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 15000000 in
theorem group03 (b c d : I) (ok : valid ⟨0,3,b,c,d⟩ = true) :
    Covered ⟨0,3,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨0,3,b,c,d⟩ = true → (b=0 ∧ c=0 ∧ d=4) ∨ (b=0 ∧ c=4 ∧ d=0) ∨ (b=1 ∧ c=0 ∧ d=4) ∨ (b=1 ∧ c=4 ∧ d=0) ∨ (b=2 ∧ c=0 ∧ d=4) ∨ (b=2 ∧ c=4 ∧ d=0) ∨ (b=4 ∧ c=0 ∧ d=4) ∨ (b=4 ∧ c=4 ∧ d=0) := by
    decide +kernel
  rcases cert b c d ok with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact hit03004
  · exact hit03040
  · exact hit03104
  · exact hit03140
  · exact hit03204
  · exact hit03240
  · exact hit03404
  · exact hit03440
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 8000000 in
theorem hit04004 : Covered ⟨0,4,0,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 8,p,solvedLine 0 8 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04040 : Covered ⟨0,4,0,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 0)
    | 1 => .inr (.inl 0)
    | 2 => .inl (.inl 1)
    | 3 => .inr (.inl 1)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 3)
    | 8 => .inl (.inl 4)
    | 9 => .inr (.inr (.inl 1))
    | 10 => .inl (.inr 1)
    | 11 => .inr (.inr (.inl 0))
    | 12 => .inl (.inr 0)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 8,p,solvedLine 0 8 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04104 : Covered ⟨0,4,1,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 6,p,solvedLine 0 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04140 : Covered ⟨0,4,1,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 6,p,solvedLine 0 6 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04204 : Covered ⟨0,4,2,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 4,p,solvedLine 0 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04240 : Covered ⟨0,4,2,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 4,p,solvedLine 0 4 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04304 : Covered ⟨0,4,3,0,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨table66 0 2,p,solvedLine 0 2 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04340 : Covered ⟨0,4,3,4,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨table66 0 2,p,solvedLine 0 2 (by decide),?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04400 : Covered ⟨0,4,4,0,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨row65 false,p,solvedEnd false,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04401 : Covered ⟨0,4,4,0,1⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 1))
    | 14 => .inr (.inr (.inr 0))
  refine ⟨row65 true,p,solvedEnd true,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04402 : Covered ⟨0,4,4,0,2⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 3)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 2)
    | 8 => .inl (.inl 2)
    | 9 => .inr (.inr (.inr 1))
    | 10 => .inr (.inl 1)
    | 11 => .inl (.inl 1)
    | 12 => .inr (.inl 0)
    | 13 => .inl (.inl 0)
    | 14 => .inr (.inr (.inr 0))
  refine ⟨fork41,p,solvedfork41,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04403 : Covered ⟨0,4,4,0,3⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 3)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inr (.inr 1))
    | 8 => .inr (.inl 2)
    | 9 => .inl (.inl 2)
    | 10 => .inr (.inl 1)
    | 11 => .inl (.inl 1)
    | 12 => .inr (.inl 0)
    | 13 => .inl (.inl 0)
    | 14 => .inr (.inr (.inr 0))
  refine ⟨fork21,p,solvedfork21,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04410 : Covered ⟨0,4,4,1,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inl 3)
    | 2 => .inl (.inl 3)
    | 3 => .inr (.inl 2)
    | 4 => .inl (.inl 2)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inr (.inl 0))
    | 10 => .inl (.inr 0)
    | 11 => .inr (.inr (.inl 1))
    | 12 => .inl (.inr 1)
    | 13 => .inr (.inr (.inr 0))
    | 14 => .inr (.inr (.inr 1))
  refine ⟨row65 true,p,solvedEnd true,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04420 : Covered ⟨0,4,4,2,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 3)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inl 2)
    | 8 => .inl (.inl 2)
    | 9 => .inr (.inr (.inr 0))
    | 10 => .inr (.inl 1)
    | 11 => .inl (.inl 1)
    | 12 => .inr (.inl 0)
    | 13 => .inl (.inl 0)
    | 14 => .inr (.inr (.inr 1))
  refine ⟨fork41,p,solvedfork41,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit04430 : Covered ⟨0,4,4,3,0⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 3)
    | 6 => .inl (.inl 3)
    | 7 => .inr (.inr (.inr 0))
    | 8 => .inr (.inl 2)
    | 9 => .inl (.inl 2)
    | 10 => .inr (.inl 1)
    | 11 => .inl (.inl 1)
    | 12 => .inr (.inl 0)
    | 13 => .inl (.inl 0)
    | 14 => .inr (.inr (.inr 1))
  refine ⟨fork21,p,solvedfork21,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 15000000 in
theorem group04 (b c d : I) (ok : valid ⟨0,4,b,c,d⟩ = true) :
    Covered ⟨0,4,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨0,4,b,c,d⟩ = true → (b=0 ∧ c=0 ∧ d=4) ∨ (b=0 ∧ c=4 ∧ d=0) ∨ (b=1 ∧ c=0 ∧ d=4) ∨ (b=1 ∧ c=4 ∧ d=0) ∨ (b=2 ∧ c=0 ∧ d=4) ∨ (b=2 ∧ c=4 ∧ d=0) ∨ (b=3 ∧ c=0 ∧ d=4) ∨ (b=3 ∧ c=4 ∧ d=0) ∨ (b=4 ∧ c=0 ∧ d=0) ∨ (b=4 ∧ c=0 ∧ d=1) ∨ (b=4 ∧ c=0 ∧ d=2) ∨ (b=4 ∧ c=0 ∧ d=3) ∨ (b=4 ∧ c=1 ∧ d=0) ∨ (b=4 ∧ c=2 ∧ d=0) ∨ (b=4 ∧ c=3 ∧ d=0) := by
    decide +kernel
  rcases cert b c d ok with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact hit04004
  · exact hit04040
  · exact hit04104
  · exact hit04140
  · exact hit04204
  · exact hit04240
  · exact hit04304
  · exact hit04340
  · exact hit04400
  · exact hit04401
  · exact hit04402
  · exact hit04403
  · exact hit04410
  · exact hit04420
  · exact hit04430
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 15000000 in
theorem group10 (b c d : I) (ok : valid ⟨1,0,b,c,d⟩ = true) :
    Covered ⟨1,0,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨1,0,b,c,d⟩ = true → False := by
    decide +kernel
  exact (cert b c d ok).elim
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 15000000 in
theorem group11 (b c d : I) (ok : valid ⟨1,1,b,c,d⟩ = true) :
    Covered ⟨1,1,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨1,1,b,c,d⟩ = true → False := by
    decide +kernel
  exact (cert b c d ok).elim
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 8000000 in
theorem hit12234 : Covered ⟨1,2,2,3,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 2)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 0)
    | 7 => .inr (.inl 2)
    | 8 => .inl (.inl 3)
    | 9 => .inr (.inr (.inr 0))
    | 10 => .inr (.inl 0)
    | 11 => .inl (.inl 1)
    | 12 => .inr (.inl 3)
    | 13 => .inl (.inl 4)
    | 14 => .inr (.inr (.inr 1))
  refine ⟨fork23,p,solvedfork23,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit12243 : Covered ⟨1,2,2,4,3⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 2)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 1)
    | 6 => .inl (.inl 0)
    | 7 => .inr (.inl 2)
    | 8 => .inl (.inl 3)
    | 9 => .inr (.inr (.inr 1))
    | 10 => .inr (.inl 0)
    | 11 => .inl (.inl 1)
    | 12 => .inr (.inl 3)
    | 13 => .inl (.inl 4)
    | 14 => .inr (.inr (.inr 0))
  refine ⟨fork23,p,solvedfork23,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 15000000 in
theorem group12 (b c d : I) (ok : valid ⟨1,2,b,c,d⟩ = true) :
    Covered ⟨1,2,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨1,2,b,c,d⟩ = true → (b=2 ∧ c=3 ∧ d=4) ∨ (b=2 ∧ c=4 ∧ d=3) := by
    decide +kernel
  rcases cert b c d ok with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact hit12234
  · exact hit12243
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 8000000 in
theorem hit13324 : Covered ⟨1,3,3,2,4⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 3)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 0)
    | 7 => .inr (.inl 1)
    | 8 => .inl (.inl 2)
    | 9 => .inr (.inr (.inr 0))
    | 10 => .inr (.inl 0)
    | 11 => .inl (.inl 1)
    | 12 => .inr (.inl 3)
    | 13 => .inl (.inl 4)
    | 14 => .inr (.inr (.inr 1))
  refine ⟨fork23,p,solvedfork23,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit13342 : Covered ⟨1,3,3,4,2⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 3)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 2)
    | 6 => .inl (.inl 0)
    | 7 => .inr (.inl 1)
    | 8 => .inl (.inl 2)
    | 9 => .inr (.inr (.inr 1))
    | 10 => .inr (.inl 0)
    | 11 => .inl (.inl 1)
    | 12 => .inr (.inl 3)
    | 13 => .inl (.inl 4)
    | 14 => .inr (.inr (.inr 0))
  refine ⟨fork23,p,solvedfork23,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 15000000 in
theorem group13 (b c d : I) (ok : valid ⟨1,3,b,c,d⟩ = true) :
    Covered ⟨1,3,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨1,3,b,c,d⟩ = true → (b=3 ∧ c=2 ∧ d=4) ∨ (b=3 ∧ c=4 ∧ d=2) := by
    decide +kernel
  rcases cert b c d ok with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact hit13324
  · exact hit13342
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 8000000 in
theorem hit14423 : Covered ⟨1,4,4,2,3⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 3)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inl 1)
    | 10 => .inl (.inl 2)
    | 11 => .inr (.inr (.inr 0))
    | 12 => .inr (.inl 2)
    | 13 => .inl (.inl 3)
    | 14 => .inr (.inr (.inr 1))
  refine ⟨fork43,p,solvedfork43,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 8000000 in
theorem hit14432 : Covered ⟨1,4,4,3,2⟩ := by
  let p : V → R := fun i => match i with
    | 0 => .inl (.inl 4)
    | 1 => .inr (.inr (.inl 0))
    | 2 => .inl (.inr 0)
    | 3 => .inr (.inr (.inl 1))
    | 4 => .inl (.inr 1)
    | 5 => .inr (.inl 3)
    | 6 => .inl (.inl 1)
    | 7 => .inr (.inl 0)
    | 8 => .inl (.inl 0)
    | 9 => .inr (.inl 1)
    | 10 => .inl (.inl 2)
    | 11 => .inr (.inr (.inr 1))
    | 12 => .inr (.inl 2)
    | 13 => .inl (.inl 3)
    | 14 => .inr (.inr (.inr 0))
  refine ⟨fork43,p,solvedfork43,?_,?_⟩
  · have ok : ∀ i j, p i = p j → i=j := by unfold p; decide +kernel
    exact fun i j => ok i j
  · unfold p
    decide +kernel

set_option maxHeartbeats 15000000 in
theorem group14 (b c d : I) (ok : valid ⟨1,4,b,c,d⟩ = true) :
    Covered ⟨1,4,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨1,4,b,c,d⟩ = true → (b=4 ∧ c=2 ∧ d=3) ∨ (b=4 ∧ c=3 ∧ d=2) := by
    decide +kernel
  rcases cert b c d ok with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact hit14423
  · exact hit14432
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 15000000 in
theorem group20 (b c d : I) (ok : valid ⟨2,0,b,c,d⟩ = true) :
    Covered ⟨2,0,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨2,0,b,c,d⟩ = true → False := by
    decide +kernel
  exact (cert b c d ok).elim
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 15000000 in
theorem group21 (b c d : I) (ok : valid ⟨2,1,b,c,d⟩ = true) :
    Covered ⟨2,1,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨2,1,b,c,d⟩ = true → False := by
    decide +kernel
  exact (cert b c d ok).elim
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 15000000 in
theorem group22 (b c d : I) (ok : valid ⟨2,2,b,c,d⟩ = true) :
    Covered ⟨2,2,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨2,2,b,c,d⟩ = true → False := by
    decide +kernel
  exact (cert b c d ok).elim
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 15000000 in
theorem group23 (b c d : I) (ok : valid ⟨2,3,b,c,d⟩ = true) :
    Covered ⟨2,3,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨2,3,b,c,d⟩ = true → False := by
    decide +kernel
  exact (cert b c d ok).elim
end LKS.Round87
open SimpleGraph Finset Function LKS.Minimal LKS.Spider LKS.Round78
namespace LKS.Round87
set_option maxHeartbeats 15000000 in
theorem group24 (b c d : I) (ok : valid ⟨2,4,b,c,d⟩ = true) :
    Covered ⟨2,4,b,c,d⟩ := by
  have cert : ∀ b c d : I, valid ⟨2,4,b,c,d⟩ = true → False := by
    decide +kernel
  exact (cert b c d ok).elim
end LKS.Round87
namespace LKS.Round87
theorem classify (z : Code) (ok : valid z = true) : Covered z := by
  obtain ⟨s,a,b,c,d⟩ := z
  fin_cases s <;> fin_cases a
  · exact group00 b c d ok
  · exact group01 b c d ok
  · exact group02 b c d ok
  · exact group03 b c d ok
  · exact group04 b c d ok
  · exact group10 b c d ok
  · exact group11 b c d ok
  · exact group12 b c d ok
  · exact group13 b c d ok
  · exact group14 b c d ok
  · exact group20 b c d ok
  · exact group21 b c d ok
  · exact group22 b c d ok
  · exact group23 b c d ok
  · exact group24 b c d ok
end LKS.Round87



open SimpleGraph Finset LKS.Minimal
namespace LKS.Round87
theorem seven87 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin 15)) [DecidableRel T.Adj] (A : Finset (Fin 15))
    (hn : 0 < n) (med : n ≤ 2 * (high G 14).card)
    (ac : A.card = 7) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨z,ok,e,rel⟩ := extract G T A hn med ac ht part two many fail
  exact fail (transport hn med ht (classify z ok) e rel)

theorem p248 {n a : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    Nonempty (T.Copy G) := by
  by_cases h : a = 7
  · subst a
    exact seven87 G T A hn med ac ht part two many
  · exact LKS.Uniform.exceptSeven h G T A hn med ac ht part two many
end LKS.Round87

