import DFFan

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2

namespace OutwardFan
open OutwardChain OutwardCuts
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
open scoped Classical
set_option maxHeartbeats 1200000
variable {V : Type} [Fintype V] {A : V → V → Prop} {k d : ℕ}

/- Burr P5, DF. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   A root with two short internal arms and one arm of length two. -/
noncomputable def fee (A : V → V → Prop) (k : ℕ) (x : V) (i : ℕ) :=
  univ.filter fun y => A x y ∧ k ≤ deg A y + 2 + i ∧ (k ≤ deg A y + 2 → Active A k y)

def Trident (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ x y z t w, A x y ∧ A x z ∧ A x t ∧ A y w ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t ∧ z ≠ w ∧ t ≠ w ∧
    k ≤ deg A x + 2 ∧ k ≤ deg A y + 2 ∧ k ≤ deg A w + 3 ∧ k ≤ deg A z + 3 ∧
    k ≤ deg A t + 4 ∧ (k ≤ deg A w + 2 ∨ k ≤ deg A z + 2)

/-- With three paid exits but no trident the exits form a directed triangle.
Each vertex of that triangle has a single medium exit. -/
theorem blockedTriangle (ori : ∀ x y, A x y → ¬ A y x) (no : ¬ Trident A k)
    {x : V} (tx : k ≤ deg A x + 2) (two : ∃ y, A x y ∧ Active A k y)
    (one : 1 < (fee A k x 1).card) (three : 2 < (fee A k x 2).card) :
    ∀ v ∈ fee A k x 2, Active A k v ∧ (fee A k v 1).card ≤ 1 := by
  have pair : ∃ y z w, A x y ∧ A x z ∧ A y w ∧ y ≠ z ∧ z ≠ w ∧
      k ≤ deg A y + 2 ∧ k ≤ deg A w + 2 ∧ k ≤ deg A z + 3 := by
    obtain ⟨y,xy,hy,w,yw,hw⟩ := two
    obtain ⟨z,hz,yz⟩ : ∃ z ∈ fee A k x 1, y ≠ z := by
      by_contra! all
      exact (not_le.mpr one) (card_le_one.mpr fun i hi j hj => (all i hi).symm.trans (all j hj))
    obtain ⟨_,xz,mz,az⟩ := mem_filter.mp hz
    by_cases zw : z = w
    · subst z
      obtain ⟨_,u,wu,hu⟩ := az hw
      exact ⟨w,y,u,xz,xy,wu,yz.symm,fun h => ori _ _ yw (h.symm ▸ wu),hw,hu,by omega⟩
    exact ⟨y,z,w,xy,xz,yw,yz,zw,hy,hw,by omega⟩
  obtain ⟨y,z,w,xy,xz,yw,yz,zw,hy,hw,mz⟩ := pair
  have yw' : y ≠ w := by rintro rfl;exact ori _ _ yw yw
  have sub : fee A k x 2 ⊆ {y,z,w} := by
    intro t ht
    obtain ⟨_,xt,mt,_⟩ := mem_filter.mp ht
    by_contra bad
    simp at bad
    exact no ⟨x,y,z,t,w,xy,xz,xt,yw,yz,Ne.symm bad.1,Ne.symm bad.2.1,zw,
      bad.2.2,tx,hy,by omega,mz,by omega,.inl hw⟩
  have eq : fee A k x 2 = {y,z,w} :=
    eq_of_subset_of_card_le sub (by simp [yz,zw,yw'];omega)
  have atW := (mem_filter.mp (show w ∈ fee A k x 2 by simp [eq])).2
  obtain ⟨_,u,wu,hu⟩ := atW.2.2 hw
  have wyu : y ≠ u := fun h => ori _ _ yw (h.symm ▸ wu)
  have uz : u = z := by
    by_contra uz
    exact no ⟨x,w,y,z,u,atW.1,xy,xz,wu,yw'.symm,zw.symm,yz,wyu,Ne.symm uz,tx,hw,
      by omega,by omega,by omega,.inl hu⟩
  subst u
  have atZ := (mem_filter.mp (show z ∈ fee A k x 2 by simp [eq])).2.2.2 hu
  obtain ⟨_,p,zp,hp⟩ := atZ
  have py : p = y := by
    by_contra py
    exact no ⟨x,z,w,y,p,xz,atW.1,xy,zp,zw,yz.symm,yw'.symm,fun h => ori _ _ wu (h.symm ▸ zp),
      Ne.symm py,tx,hu,by omega,by omega,by omega,.inl hp⟩
  subst p
  have bound {a b c : V} (xa : A x a) (xb : A x b) (xc : A x c)
      (ab : A a b) (bc : A b c) (ca : A c a)
      (ha : k ≤ deg A a + 2) (hb : k ≤ deg A b + 2) (hc : k ≤ deg A c + 2) :
      Active A k a ∧ (fee A k a 1).card ≤ 1 := by
    have only {i} (hi : i ∈ fee A k a 1) : i = b := by
      obtain ⟨_,ai,mi,_⟩ := mem_filter.mp hi
      by_contra ne
      exact no ⟨x,a,b,c,i,xa,xb,xc,ai,(by rintro rfl;exact ori _ _ ab ab),
        (by rintro rfl;exact ori _ _ ca ca),(by rintro rfl;exact ori _ _ bc bc),
        Ne.symm ne,fun h => ori _ _ ca (h.symm ▸ ai),tx,ha,by omega,by omega,by omega,.inr hb⟩
    exact ⟨⟨ha,b,ab,hb⟩,card_le_one.mpr fun _ hi _ hj => (only hi).trans (only hj).symm⟩
  intro v hv
  simp only [eq,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact bound xy atW.1 xz yw wu zp hy hw hu
  · exact bound xz xy atW.1 zp yw wu hu hy hw
  exact bound atW.1 xz xy wu zp yw hw hu hy

theorem tridentColors (ori : ∀ x y, A x y → ¬ A y x) (hk : 5 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : Trident A k := by
  by_contra no
  let two (x : V) := ∃ y, A x y ∧ Active A k y
  let thin (x : V) := (fee A k x 1).card ≤ 1
  let thick (x : V) := (fee A k x 2).card ≤ 2
  let last (x : V) := two x ∧ ¬ thin x ∧ ¬ thick x
  let lo (x : V) := if k ≤ deg A x + 2 then (if Active A k x then (if last x then 4 else 1) else 0)
    else 2*(k-2-deg A x)
  let hi (x : V) := if k ≤ deg A x + 2 then (if Active A k x then
    (if two x then (if thin x then 3 else if thick x then 5 else 4) else 1) else 0) else 2*k-4
  let paid (x : V) := univ.filter fun y => A x y ∧ lo y ≤ hi x ∧ lo x ≤ hi y
  have cap (x : V) : hi x < 2*k-3 := by unfold hi;split_ifs <;> omega
  have cost (x : V) : lo x + 2 * (paid x).card ≤ hi x := by
    by_cases tx : k ≤ deg A x + 2
    · by_cases ax : Active A k x
      · have pos : 1 ≤ lo x := by simp only [lo,if_pos tx,if_pos ax];split <;> omega
        have sub (i : ℕ) (bound : hi x ≤ 2*i+1) : paid x ⊆ fee A k x i := by
          intro y h
          obtain ⟨_,e,l,r⟩ := mem_filter.mp h
          refine mem_filter.mpr ⟨mem_univ _,e,?_,?_⟩
          · by_cases ty : k ≤ deg A y + 2
            · omega
            simp only [lo,if_neg ty] at l
            omega
          intro ty
          by_contra ay
          simp only [hi,if_pos ty,if_neg ay] at r
          omega
        by_cases step : two x
        · by_cases s : thin x
          · have ct := (card_le_card (sub 1 (by simp [hi,tx,ax,step,s]))).trans s
            have ne : ¬ last x := fun h => h.2.1 s
            simp only [lo,hi,if_pos tx,if_pos ax,if_pos step,if_pos s,if_neg ne]
            omega
          by_cases b : thick x
          · have ct := (card_le_card (sub 2 (by simp [hi,tx,ax,step,s,b]))).trans b
            have ne : ¬ last x := fun h => h.2.2 b
            simp only [lo,hi,if_pos tx,if_pos ax,if_pos step,if_neg s,if_pos b,if_neg ne]
            omega
          have ne : last x := ⟨step,s,b⟩
          have nil : paid x = ∅ := by
            refine eq_empty_of_forall_notMem ?_
            intro y h
            have hy := sub 2 (by simp [hi,tx,ax,step,s,b]) h
            obtain ⟨ay,t⟩ := blockedTriangle ori no tx step (lt_of_not_ge s) (lt_of_not_ge b) y hy
            have sy : thin y := t
            have r := (mem_filter.mp h).2.2.2
            simp only [lo,hi,if_pos tx,if_pos ax,if_pos ne,if_pos ay.1,if_pos ay,if_pos sy] at r
            split at r <;> omega
          simp [lo,hi,tx,ax,step,s,b,ne,nil]
        have ne : ¬ last x := fun h => step h.1
        have nil : paid x = ∅ := by
          refine eq_empty_of_forall_notMem ?_
          intro y h
          obtain ⟨_,e,t,u⟩ := mem_filter.mp (sub 0 (by simp [hi,tx,ax,step]) h)
          exact step ⟨y,e,u (by omega)⟩
        simp [lo,hi,tx,ax,step,ne,nil]
      have nil : paid x = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        intro y h
        obtain ⟨_,e,l,_⟩ := mem_filter.mp h
        have ny : ¬ k ≤ deg A y + 2 := fun hy => ax ⟨tx,y,e,hy⟩
        simp only [lo,hi,if_pos tx,if_neg ax,if_neg ny] at l
        omega
      simp [lo,hi,tx,ax,nil]
    have h : (paid x).card ≤ deg A x :=
      card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)
    simp only [lo,hi,if_neg tx]
    omega
  have col := intervals ori (p := 2*k-3) (by omega) lo hi cap cost
  have h := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  have : 2*k-2 ≤ 2*k-3 := by exact_mod_cast h
  omega

variable {T : Digraph (Fin k)} {r : Fin k}

theorem tridentExpansion (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {a b c f : Fin k} (af : a ≠ f) (bf : b ≠ f) (rf : T.Adj r f) (ab : a ≠ b) (ra : T.Adj r a) (rb : T.Adj r b)
    (ac : T.Adj a c) (shape : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T = {r,a,b,c,f}) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have prior := parents tree root
  have nr : r ≠ a := by rintro rfl;exact tree.1 _ _ ra ra
  have nb : r ≠ b := by rintro rfl;exact tree.1 _ _ rb rb
  have nc : r ≠ c := by rintro rfl;exact prior.1 a ac
  have na : a ≠ c := by rintro rfl;exact tree.1 _ _ ac ac
  have bc : b ≠ c := by rintro rfl;exact nr (prior.2 _ _ _ rb ac)
  have nf : r ≠ f := by rintro rfl;exact tree.1 _ _ rf rf
  have cf : c ≠ f := by rintro rfl;exact nr (prior.2 _ _ _ rf ac)
  have hk : 5 ≤ k := by simpa [nr,nb,nc,ab,na,bc,nf,af,bf,cf] using card_le_univ ({r,a,b,c,f} : Finset _)
  obtain ⟨x,y,z,t,w,xy,xz,xt,yw,yz,yt,zt,zw,tw,hx,hy,hw,hz,ht,top⟩ := tridentColors ori hk chi
  have nxy : x ≠ y := by rintro rfl;exact ori _ _ xy xy
  have nxz : x ≠ z := by rintro rfl;exact ori _ _ xz xz
  have nyw : y ≠ w := by rintro rfl;exact ori _ _ yw yw
  have nxw : x ≠ w := by rintro rfl;exact ori _ _ xy yw
  have nxt : x ≠ t := by rintro rfl;exact ori _ _ xt xt
  let g (i : Fin k) := if i=r then x else if i=a then y else if i=b then z else if i=c then w else t
  have gr : g r = x := by simp [g]
  have ga : g a = y := by simp [g,nr.symm]
  have gb : g b = z := by simp [g,nb.symm,ab.symm]
  have gc : g c = w := by simp [g,nc.symm,na.symm,bc.symm]
  have gf : g f = t := by simp [g,nf.symm,af.symm,bf.symm,cf.symm]
  have casesCore (i) (hi : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : i=r ∨ i=a ∨ i=b ∨ i=c ∨ i=f := by simpa [shape] using hi
  have ok : Core A T g := by
    constructor
    · intro i hi j hj e
      rcases casesCore i hi with rfl|rfl|rfl|rfl|rfl <;>
        rcases casesCore j hj with rfl|rfl|rfl|rfl|rfl <;>
        simp [gr,ga,gb,gc,gf,nxt,yt,zt,tw,nxt.symm,yt.symm,zt.symm,tw.symm,nxy,nxz,nyw,nxw,yz,zw,nxy.symm,nxz.symm,nyw.symm,nxw.symm,yz.symm,zw.symm] at e ⊢
    intro i j e hj
    rcases casesCore j hj with h|h|h|h|h <;> subst j
    · exact (prior.1 _ e).elim
    · rwa [prior.2 _ _ _ e ra,gr,ga]
    · rwa [prior.2 _ _ _ e rb,gr,gb]
    · rwa [prior.2 _ _ _ e ac,ga,gc]
    rwa [prior.2 _ _ _ e rf,gr,gf]

  have leaf {i} (li : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) (ir : r ≠ i) (ia : a ≠ i) : ∃ l : Leaves T, T.Adj i l.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp li
    have out : j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
      intro hj
      rcases casesCore j hj with h|h|h|h|h <;> subst j
      · exact prior.1 _ e
      · exact ir (prior.2 _ _ _ ra e)
      · exact ir (prior.2 _ _ _ rb e)
      · exact ia (prior.2 _ _ _ ac e)
      exact ir (prior.2 _ _ _ rf e)
    exact ⟨⟨j,mem_compl.mpr out⟩,e⟩
  obtain ⟨u,bu⟩ := leaf (by simp [shape]) nb ab
  obtain ⟨v,cv⟩ := leaf (by simp [shape]) nc na
  have uv : u ≠ v := by rintro rfl;exact bc (prior.2 _ _ _ bu cv)
  let F := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g
  have floorAll (l : Leaves T) : Fintype.card (Leaves T) ≤ (F l).card + 2 := by
    have lr : l.val ≠ r := fun h => mem_compl.mp l.property (by rw [h,shape];simp)
    obtain ⟨i,_,il⟩ := (root l.val).cases_tail.resolve_left lr
    have hi : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := mem_filter.mpr ⟨mem_univ _,_,il⟩
    rcases casesCore i hi with h|h|h|h|h <;> subst i
    · apply leafBound ori tree root ok l il (n := 1) (.inl rfl)
      rw [gr];omega
    · apply leafBound ori tree root ok l il (n := 1) (.inl rfl)
      rw [ga];omega
    · apply leafBound ori tree root ok l il (n := 2) (.inr ⟨rfl,r,rb⟩)
      rw [gb];omega

    · apply leafBound ori tree root ok l il (n := 2) (.inr ⟨rfl,a,ac⟩)
      rw [gc];omega
    apply leafBound ori tree root ok l il (n := 2) (.inr ⟨rfl,r,rf⟩)
    rw [gf];omega
  have finish (p q : Leaves T) (sep : p ≠ q)
      (hp : Fintype.card (Leaves T) ≤ (F p).card + 0)
      (hq : Fintype.card (Leaves T) ≤ (F q).card + 1) :
      ∀ L : Finset (Leaves T), L.card ≤ (L.biUnion F).card := by
    refine gradedHall (d := 2) F floorAll (fun i => if i.val = 0 then p else q) ?_ ?_
    · intro i j he
      change (if i.val = 0 then p else q) = (if j.val = 0 then p else q) at he
      split_ifs at he <;> first | omega | exact (sep he).elim | exact (sep he.symm).elim
    intro i
    change Fintype.card (Leaves T) ≤ (F (if i.val = 0 then p else q)).card + i.val
    split
    · exact hp.trans (Nat.add_le_add_left (Nat.zero_le _) _)
    exact hq.trans (Nat.add_le_add_left (by omega) _)
  refine ⟨g,ok.1,ok.2,?_⟩
  rcases top with h|h
  · apply finish v u uv.symm
    · apply leafBound ori tree root ok v cv (n := 2) (.inr ⟨rfl,a,ac⟩)
      rw [gc];omega
    apply leafBound ori tree root ok u bu (n := 2) (.inr ⟨rfl,r,rb⟩)
    rw [gb];omega
  apply finish u v uv
  · apply leafBound ori tree root ok u bu (n := 2) (.inr ⟨rfl,r,rb⟩)
    rw [gb];omega
  apply leafBound ori tree root ok v cv (n := 2) (.inr ⟨rfl,a,ac⟩)
  rw [gc];omega
end OutwardFan
