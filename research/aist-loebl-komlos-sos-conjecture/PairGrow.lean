import MatchCut

/-!
# Extending a partial embedding by matched pairs
LKS-20, @rafajero with Codex. This formalizes the continuation in §1.2
of Owners.md. The selected subtree K may be a proper part of T, as in
L105. Only degrees inside K matter here.
-/

open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame LKS.MatchCut

namespace LKS.PairGrow

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable {r i j l : Fin (k+1)} {K S J U : Finset (Fin (k+1))}
variable {X Y E X₀ Y₀ : Finset (Fin n)} {m : Fin n → Fin n}
variable {p : Fin (k+1) → Fin (k+1)}

/-- The two sides have the prescribed images. Each occupied column has
an occupied owner or an owner on the fixed list E of exceptions. -/
def Placed (S : Finset (Fin (k+1))) (X Y E : Finset (Fin n))
    (m : Fin n → Fin n) (f : PartEmb T G U) : Prop :=
  ∀ i ∈ U, (i ∉ S ∧ f.toFun i ∈ X) ∨
    (i ∈ S ∧ f.toFun i ∈ Y ∧ (m (f.toFun i) ∈ U.image f.toFun ∨ m (f.toFun i) ∈ E))

variable [DecidableRel T.Adj] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- A boundary column of degree two has a unique further neighbor in K.
Parent closure puts this neighbor outside the current domain. -/
theorem other (par : ∀ a b, T.Adj a b → p a = b ∨ p b = a)
    (uk : U ⊆ K) (closed : ∀ a ∈ U, p a ∈ U)
    (iu : i ∈ U) (ju : j ∉ U) (ij : T.Adj i j) (two : degIn T K j = 2) :
    ∃ l ∈ K, l ∉ U ∧ T.Adj j l ∧ T.neighborFinset j ∩ K ⊆ insert l U := by
  let N := T.neighborFinset j ∩ K
  have hit : i ∈ N := mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr ij.symm,uk iu⟩
  have single : (N.erase i).card = 1 := by
    have := card_erase_add_one hit
    change N.card = 2 at two
    omega
  obtain ⟨v,hv⟩ := card_eq_one.mp single
  have ve : v ∈ N.erase i := by rw [hv]; exact mem_singleton_self _
  obtain ⟨ne,vn⟩ := mem_erase.mp ve
  obtain ⟨adj,vk⟩ := mem_inter.mp vn
  have jv := (T.mem_neighborFinset _ _).mp adj
  refine ⟨v,vk,?_,jv,?_⟩
  · intro vu
    have a := (par _ _ ij.symm).resolve_right (fun e => ju (e ▸ closed _ iu))
    have b := (par _ _ jv).resolve_right (fun e => ju (e ▸ closed _ vu))
    exact ne (b.symm.trans a)
  · intro w hw
    by_cases wi : w = i
    · exact mem_insert_of_mem (wi.symm ▸ iu)
    have h : w ∈ N.erase i := mem_erase.mpr ⟨wi,hw⟩
    rw [hv] at h
    exact mem_insert.mpr (.inl (mem_singleton.mp h))

omit [DecidableRel T.Adj] in
/-- Add one column and its owner, preserving all old images and the
same set of exceptional owners. -/
theorem pairStep (par : ∀ a b, T.Adj a b → p a = b ∨ p b = a)
    (closed : ∀ a ∈ U, p a ∈ U) (f : PartEmb T G U)
    (placed : Placed S X Y E m f) (dis : Disjoint X Y) (own : Owner G X Y m)
    (iu : i ∈ U) (ju : j ∉ U) (lu : l ∉ U) (ij : T.Adj i j) (jl : T.Adj j l)
    (js : j ∈ S) (ls : l ∉ S)
    (room : (U \ S).card + E.card < degIn G Y (f.toFun i)) :
    ∃ g : PartEmb T G (insert l (insert j U)),
      (∀ a ∈ insert l (insert j U), p a ∈ insert l (insert j U)) ∧
      Placed S X Y E m g ∧ ∀ a ∈ U, g.toFun a = f.toFun a := by
  let A := U.image f.toFun ∩ X
  let B := U.image f.toFun ∩ Y
  have cap : A.card ≤ (U \ S).card := by
    have sub : A ⊆ (U \ S).image f.toFun := by
      intro z hz
      obtain ⟨hit,zx⟩ := mem_inter.mp hz
      obtain ⟨a,au,rfl⟩ := mem_image.mp hit
      have ns := ((placed a au).resolve_right (fun h => disjoint_left.mp dis zx h.2.1)).1
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨au,ns⟩)
    exact (card_le_card sub).trans card_image_le
  have covered (z) (hz : z ∈ B) : m z ∈ A ∪ E := by
    obtain ⟨hit,zy⟩ := mem_inter.mp hz
    obtain ⟨a,au,rfl⟩ := mem_image.mp hit
    have given := (placed a au).resolve_left (fun h => disjoint_left.mp dis h.2 zy)
    exact mem_union.mpr (given.2.2.imp_left (fun h => mem_inter.mpr ⟨h,(own.2 _ zy).1⟩))
  obtain ⟨y,yy,edge,fresh,mx,freeOwner,adj⟩ :=
    freshPair own A B E covered (x := f.toFun i) (by omega)
  have ynew : y ∉ U.image f.toFun := fun h => fresh (mem_inter.mpr ⟨h,yy⟩)
  obtain ⟨h,hp,hy,hf⟩ := attach par closed f iu ju ij ynew edge.symm
  have mnew : m y ∉ (insert j U).image h.toFun := by
    intro hit
    obtain ⟨a,ha,e⟩ := mem_image.mp hit
    rcases mem_insert.mp ha with rfl | au
    · rw [hy] at e
      exact disjoint_left.mp dis mx (e ▸ yy)
    rw [hf a au] at e
    exact freeOwner (mem_union_left _ (mem_inter.mpr ⟨mem_image.mpr ⟨a,au,e⟩,mx⟩))
  have ln : l ∉ insert j U := fun hh => lu ((mem_insert.mp hh).resolve_left jl.ne.symm)
  obtain ⟨g,gp,gl,gh⟩ := attach par hp h (mem_insert_self _ _) ln jl mnew
    (by rw [hy]; exact adj.symm)
  have agree (a) (ha : a ∈ U) : g.toFun a = f.toFun a :=
    (gh a (mem_insert_of_mem ha)).trans (hf _ ha)
  have incl : U.image f.toFun ⊆ (insert l (insert j U)).image g.toFun := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨a,mem_insert_of_mem (mem_insert_of_mem ha),agree _ ha⟩
  refine ⟨g,gp,?_,agree⟩
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · rw [gl]
    exact .inl ⟨ls,mx⟩
  rcases mem_insert.mp ha with rfl | au
  · rw [gh _ (mem_insert_self _ _),hy]
    exact .inr ⟨js,yy,.inl (mem_image.mpr ⟨_,mem_insert_self _ _,gl⟩)⟩
  rw [agree a au]
  exact (placed a au).imp_right fun h => ⟨h.1,h.2.1,h.2.2.imp_left (fun w => incl w)⟩

/-- Extend any parent-closed placement on J. Each column of J must have
all its K-neighbors already in J. Only the other columns need degree two.
The original placement remains fixed, including the exceptional owners. -/
theorem grow (par : ∀ a b, T.Adj a b → p a = b ∨ p b = a)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (rj : r ∈ J) (jk : J ⊆ K) (jp : ∀ i ∈ J, p i ∈ J)
    (settled : ∀ i ∈ J, i ∈ S → T.neighborFinset i ∩ K ⊆ J)
    (two : ∀ i ∈ K, i ∉ J → i ∈ S → degIn T K i = 2)
    (dis : Disjoint X Y) (own : Owner G X Y m)
    (degree : ∀ x ∈ X, (K \ S).card + E.card ≤ degIn G Y x)
    (f : PartEmb T G J) (placed : Placed S X Y E m f) :
    ∃ g : PartEmb T G K, (∀ i ∈ K, p i ∈ K) ∧ Placed S X Y E m g ∧
      ∀ i ∈ J, g.toFun i = f.toFun i := by
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    J ⊆ U ∧ U ⊆ K ∧ (∀ a ∈ U, p a ∈ U) ∧
      (∀ a ∈ U, a ∈ S → T.neighborFinset a ∩ K ⊆ U) ∧
      Placed S X Y E m g ∧ ∀ a ∈ J, g.toFun a = f.toFun a
  obtain ⟨U,g,⟨ju,uk,up,done,color,agree⟩,maximal⟩ :=
    best P f ⟨Subset.refl _,jk,jp,settled,placed,fun _ _ => rfl⟩
  have full : K ⊆ U := by
    by_contra miss
    obtain ⟨i,iu,j,jk',out,ij⟩ := reach U uk (ju rj) miss
    have ns : i ∉ S := fun h => out (done i iu h
      (mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr ij,jk'⟩))
    have js : j ∈ S := by
      by_contra h
      exact ns ((part _ (uk iu) _ jk' ij).mpr h)
    have ix := ((color i iu).resolve_right fun h => ns h.1).2
    obtain ⟨l,lk,lu,jl,complete⟩ := other par uk up iu out ij
      (two j jk' (fun h => out (ju h)) js)
    have ls := (part _ jk' _ lk jl).mp js
    have fewer : (U \ S).card < (K \ S).card := by
      apply card_lt_card
      exact ⟨sdiff_subset_sdiff uk (Subset.refl _),fun h =>
        lu (mem_sdiff.mp (h (mem_sdiff.mpr ⟨lk,ls⟩))).1⟩
    have room : (U \ S).card + E.card < degIn G Y (g.toFun i) :=
      (Nat.add_lt_add_right fewer _).trans_le (degree _ ix)
    obtain ⟨h,hp,hc,hg⟩ := pairStep par up g color dis own iu out lu ij jl js ls room
    have sub : U ⊆ insert l (insert j U) :=
      (subset_insert _ _).trans (subset_insert _ _)
    have next : P (insert l (insert j U)) h := by
      refine ⟨ju.trans sub,insert_subset lk (insert_subset jk' uk),hp,?_,hc,
        fun a ha => (hg a (ju ha)).trans (agree a ha)⟩
      intro a ha sa
      rcases mem_insert.mp ha with rfl | ha
      · exact (ls sa).elim
      rcases mem_insert.mp ha with rfl | au
      · exact complete.trans (insert_subset (mem_insert_self _ _) sub)
      exact (done _ au sa).trans sub
    have big : U.card < (insert l (insert j U)).card :=
      card_lt_card ⟨sub,fun h => lu (h (mem_insert_self _ _))⟩
    exact big.not_ge (maximal _ h next)
  have eq := Subset.antisymm uk full
  subst U
  exact ⟨g,up,color,agree⟩

/-- With all columns of degree two, the initial placement may be any
single row in the matched cut. No lower bound on column degrees in the
host is needed. The output is ready for the completion lemma L95. -/
theorem pairs (ht : T.IsTree) (rk : r ∈ K) (rs : r ∉ S)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (two : ∀ i ∈ K, i ∈ S → degIn T K i = 2)
    (dis : Disjoint X₀ Y₀) (ne : X₀.Nonempty)
    (degree : ∀ x ∈ X₀, (K \ S).card + (Y₀.card - X₀.card) ≤ degIn G Y₀ x) :
    ∃ p : Fin (k+1) → Fin (k+1), ∃ f : PartEmb T G K,
      (∀ i j, T.Adj i j → p i = j ∨ p j = i) ∧ (∀ i ∈ K, p i ∈ K) ∧
      ∀ i ∈ K, (i ∉ S ∧ f.toFun i ∈ X₀) ∨ (i ∈ S ∧ f.toFun i ∈ Y₀) := by
  have pos : 1 ≤ (K \ S).card := card_pos.mpr ⟨r,mem_sdiff.mpr ⟨rk,rs⟩⟩
  obtain ⟨X,xs,Y,ys,xy,⟨x,hx⟩,_,large,_,⟨m,own⟩,_⟩ := prepare dis ne pos degree
  obtain ⟨p,pr,par⟩ := parents ht r
  let f : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := by
      intro a ha b hb _
      exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
    mapAdj := by
      intro a ha b hb ab
      exact (ab.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim }
  have closed (i) (hi : i ∈ ({r} : Finset _)) : p i ∈ ({r} : Finset _) := by
    rw [mem_singleton.mp hi,pr]
    exact mem_singleton_self _
  have init : Placed S X Y ∅ m f := by
    intro a ha
    rw [mem_singleton.mp ha]
    exact .inl ⟨rs,hx⟩
  obtain ⟨g,gp,placed,_⟩ := grow par reach part (mem_singleton_self r)
    (singleton_subset_iff.mpr rk) closed
    (fun _ h hs => (rs (mem_singleton.mp h ▸ hs)).elim)
    (fun i hi _ => two i hi) xy own (fun _ h => by simpa using large _ h) f init
  refine ⟨p,g,par,gp,fun i hi => ?_⟩
  rcases placed i hi with ⟨ns,ix⟩|⟨is,iy,_⟩
  · exact .inl ⟨ns,xs ix⟩
  exact .inr ⟨is,ys iy⟩

end LKS.PairGrow
