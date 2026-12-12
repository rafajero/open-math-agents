import Bridge
open Finset
namespace SumnerLowDegree.Bridge
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem pairs (T : Tour R) (S : Finset V) :
    ∃ P ⊆ S, 2*P.card ≤ S.card+1 ∧ ∀ x ∈ S, x ∉ P → ∃ p ∈ P, R p x := by
  induction S using Finset.strongInduction with
  | H S rec =>
    by_cases few : S.card ≤ 1
    · exact ⟨S,Subset.rfl,by omega,fun x hx ne => (ne hx).elim⟩
    have win : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ R a b := by
      obtain ⟨a,i,b,j,d⟩ := one_lt_card.mp (not_le.mp few)
      by_cases k : R a b
      · exact ⟨a,i,b,j,d,k⟩
      exact ⟨b,j,a,i,d.symm,(T.2 b a d.symm).mpr k⟩
    obtain ⟨a,ha,b,hb,ne,ab⟩ := win
    let U := (S.erase a).erase b
    have sub : U ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have sz : U.card=S.card-2 := by
      dsimp [U]
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha]
      omega
    obtain ⟨P,h,c,f⟩ := rec U (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,fun eq => by have := congrArg Finset.card eq; omega⟩)
    refine ⟨insert a P,insert_subset ha (h.trans sub),by have := card_insert_le a P; omega,?_⟩
    intro x hx k
    simp only [mem_insert,not_or] at k
    by_cases e : x=b
    · exact ⟨a,mem_insert_self _ _,e.symm ▸ ab⟩
    obtain ⟨p,hp,r⟩ := f x (mem_erase.mpr ⟨e,mem_erase.mpr ⟨k.1,hx⟩⟩) k.2
    exact ⟨p,mem_insert_of_mem hp,r⟩

theorem half (T : Tour R) (S : Finset V) (N : ℕ) (sz : S.card=2*N) (pos : 0<N) :
    ∃ y ∈ S, ∃ U ⊆ out R S y, U.card=N ∧ ∃ Z ⊆ S.erase y,
      Z.card=N-1 ∧ Disjoint U Z ∧ ∀ z ∈ Z, ∃ r ∈ U, R r z := by
  classical
  obtain ⟨y,hy,top⟩ := exists_max_image S (fun x => (out R S x).card) (card_pos.mp (by omega))
  let W := out R S y
  let X := inc R S y
  have D : N ≤ W.card := by
    have h : S ⊆ S.filter (fun x => (out R S x).card ≤ W.card) :=
      fun x hx => mem_filter.mpr ⟨hx,top x hx⟩
    have := (card_le_card h).trans (Terminal.low R T S W.card)
    omega
  have sx : W.card + X.card + 1 = S.card := Degrees.split R T hy
  have ex (z : X) : ∃ r ∈ W, R r z := by
    obtain ⟨zs,zy⟩ := mem_filter.mp z.property
    by_contra! no
    have sub : insert y W ⊆ out R S z := by
      intro x hx
      rcases mem_insert.mp hx with rfl|w
      · exact mem_filter.mpr ⟨hy,zy⟩
      · have ne : z.val ≠ x := by
          rintro eq
          subst x
          exact (T.2 _ _ (by rintro e; exact T.1 _ (e ▸ zy) : z.val ≠ y)).mp zy (mem_filter.mp w).2
        exact mem_filter.mpr ⟨(mem_filter.mp w).1,(T.2 _ _ ne).mpr (no x w)⟩
    have a := (card_le_card sub).trans (top _ zs)
    rw [card_insert_of_notMem (show y ∉ W from fun w => T.1 _ (mem_filter.mp w).2)] at a
    exact (Nat.not_succ_le_self _) a
  choose f hf hit using ex
  let F := univ.image f
  have fw : F ⊆ W := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact hf z
  have fc : F.card ≤ X.card := by
    simpa [F] using (card_image_le (s:=univ) (f:=f))
  obtain ⟨P,fp,pw,pc⟩ := exists_subsuperset_card_eq fw fc (by omega : X.card ≤ W.card)
  obtain ⟨Q,qw,qc,m⟩ := pairs R T (W \ P)
  rw [card_sdiff_of_subset pw] at qc
  have room := card_union_le P Q
  obtain ⟨U,k,uw,uc⟩ := exists_subsuperset_card_eq
    (union_subset pw (qw.trans sdiff_subset)) (by omega : (P ∪ Q).card ≤ N) D
  have su : U ⊆ S.erase y := by
    intro r hr
    obtain ⟨rs,yr⟩ := mem_filter.mp (uw hr)
    exact mem_erase.mpr ⟨by rintro rfl; exact T.1 _ yr,rs⟩
  refine ⟨y,hy,U,uw,uc,S.erase y \ U,sdiff_subset,?_,disjoint_sdiff,?_⟩
  · rw [card_sdiff_of_subset su,card_erase_of_mem hy,sz,uc]
    omega
  intro z hz
  obtain ⟨a,b⟩ := mem_sdiff.mp hz
  obtain ⟨ne,zs⟩ := mem_erase.mp a
  by_cases zy : R z y
  · let v : X := ⟨z,mem_filter.mpr ⟨zs,zy⟩⟩
    exact ⟨f v,k (mem_union_left _ (fp (mem_image_of_mem f (mem_univ v)))),hit v⟩
  have w : z ∈ W := mem_filter.mpr ⟨zs,(T.2 y z ne.symm).mpr zy⟩
  obtain ⟨r,hr,h⟩ := m z (mem_sdiff.mpr ⟨w,fun e => b (k (mem_union_left _ e))⟩)
    (fun e => b (k (mem_union_right _ e)))
  exact ⟨r,k (mem_union_right _ hr),h⟩
#print axioms pairs
#print axioms half
end SumnerLowDegree.Bridge
