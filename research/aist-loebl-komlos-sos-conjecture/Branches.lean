import PairGrow

/-!
# A common neighbor of the branching columns
LKS-21, @rafajero with Codex. This completes the first case of
Owners.md, Theorem 1, using the ranked row and pair extension of LKS-20.

We select the column images in reverse order. At each recursive call
one row of the pattern and one column of the host are reserved. On the
way back, each selected column has enough row neighbors to receive all
its remaining children and include its owner in the image.
-/

open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Frame
open SimpleGraph Finset LKS_H2 LKS.MatchCut LKS.PairGrow
namespace LKS.Branches
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {r : Fin (k+1)} {K S : Finset (Fin (k+1))}
variable {X Y : Finset (Fin n)} {m : Fin n → Fin n}

variable {p : Fin (k+1) → Fin (k+1)} {i : Fin (k+1)}
variable {J N R Q : Finset (Fin (k+1))} {B : Finset (Fin n)} {x z : Fin n}

omit [DecidableRel T.Adj] in
/-- Complete the neighborhood N of a placed position i, covering a
specified image z. The positions using X are counted in R. We need at
least one unplaced position in N to be able to guarantee coverage. -/
theorem fan (par : ∀ a b, T.Adj a b → p a = b ∨ p b = a)
    (ij : i ∈ J) (closed : ∀ a ∈ J, p a ∈ J)
    (neighbors : ∀ v ∈ N, T.Adj i v) (missing : ¬ N ⊆ J) (sub : N ⊆ R)
    (f : PartEmb T G J) (count : ∀ a ∈ J, f.toFun a ∈ X → a ∈ R)
    (room : R.card ≤ degIn G X (f.toFun i)) (zx : z ∈ X) (adj : G.Adj z (f.toFun i)) :
    ∃ U, ∃ g : PartEmb T G U, J ⊆ U ∧ N ⊆ U ∧ (∀ a ∈ U, p a ∈ U) ∧
      (∀ a ∈ U, a ∉ J → a ∈ N ∧ g.toFun a ∈ X) ∧
      (∀ a ∈ J, g.toFun a = f.toFun a) ∧ z ∈ U.image g.toFun := by
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    J ⊆ U ∧ (∀ a ∈ U, p a ∈ U) ∧ (∀ a ∈ U, a ∉ J → a ∈ N ∧ g.toFun a ∈ X) ∧
      (∀ a ∈ J, g.toFun a = f.toFun a) ∧ (z ∈ U.image g.toFun ∨ U = J)
  obtain ⟨U,g,⟨ju,up,extra,fixed,first⟩,maximal⟩ :=
    best P f ⟨Subset.refl _,closed,fun _ h out => (out h).elim,fun _ _ => rfl,.inr rfl⟩
  have full : N ⊆ U := by
    intro v vn
    by_contra vu
    have fewer : (U ∩ R).card < R.card :=
      card_lt_card ⟨inter_subset_right,fun h => vu (mem_inter.mp (h (sub vn))).1⟩
    have used (a) (au : a ∈ U) (ax : g.toFun a ∈ X) : a ∈ R := by
      by_cases aj : a ∈ J
      · rw [fixed _ aj] at ax
        exact count _ aj ax
      exact sub (extra a au aj).1
    have good : ∃ w ∈ X, w ∉ U.image g.toFun ∧ G.Adj w (g.toFun i) ∧
        (z ∈ U.image g.toFun ∨ z = w) := by
      by_cases hit : z ∈ U.image g.toFun
      · have enough : (U ∩ R).card < degIn G X (g.toFun i) := by
          rw [fixed i ij]
          exact fewer.trans_le room
        obtain ⟨w,wx,out,edge⟩ := free g used enough
        exact ⟨w,wx,out,edge,.inl hit⟩
      exact ⟨z,zx,hit,by rw [fixed i ij]; exact adj,.inr rfl⟩
    obtain ⟨w,wx,out,edge,paid⟩ := good
    obtain ⟨h,hp,hw,hg⟩ := attach par up g (ju ij) vu (neighbors _ vn) out edge
    have next : P (insert v U) h := by
      refine ⟨ju.trans (subset_insert _ _),hp,?_,
        fun a ha => (hg a (ju ha)).trans (fixed a ha),.inl ?_⟩
      · intro a ha aj
        rcases mem_insert.mp ha with eq | au
        · rw [eq,hw]
          exact ⟨vn,wx⟩
        rw [hg a au]
        exact extra a au aj
      rcases paid with hit | eq
      · obtain ⟨a,au,az⟩ := mem_image.mp hit
        exact mem_image.mpr ⟨a,mem_insert_of_mem au,(hg a au).trans az⟩
      exact mem_image.mpr ⟨v,mem_insert_self _ _,hw.trans eq.symm⟩
    have := maximal _ h next
    rw [card_insert_of_notMem vu] at this
    omega
  exact ⟨U,g,ju,full,up,extra,fixed,first.resolve_right (fun eq => missing (eq ▸ full))⟩

/-- Plant the common neighbor r and every column in Q with all its
neighbors in K. The host columns in B must be left unused. R can be any
set of positions containing r and the required neighbors of Q, disjoint
from Q. The images of all assigned owners are occupied. -/
theorem plant (par : ∀ a b, T.Adj a b → p a = b ∨ p b = a) (pr : p r = r)
    (dis : Disjoint X Y) (own : Owner G X Y m) (hx : x ∈ X) (rank : Ranked G X Y x)
    (root : r ∈ R) (sep : Disjoint R Q) (star : ∀ i ∈ Q, T.Adj r i)
    (two : ∀ i ∈ Q, 2 ≤ degIn T K i)
    (nbr : ∀ i ∈ Q, T.neighborFinset i ∩ K ⊆ R)
    (space : R.card + B.card ≤ degIn G Y x) :
    ∃ J, ∃ f : PartEmb T G J, r ∈ J ∧ f.toFun r = x ∧ Q ⊆ J ∧
      (∀ a ∈ J, p a ∈ J) ∧ (∀ i ∈ Q, T.neighborFinset i ∩ K ⊆ J) ∧
      ∀ a ∈ J, (a ∈ R ∧ f.toFun a ∈ X) ∨
        (a ∈ Q ∧ f.toFun a ∈ Y \ B ∧ m (f.toFun a) ∈ J.image f.toFun) := by
  induction Q using Finset.induction_on generalizing R B with
  | empty =>
    let f : PartEmb T G {r} := {
      toFun := fun _ => x
      injOn := by
        intro a ha b hb _
        exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
      mapAdj := by
        intro a ha b hb ab
        exact (ab.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim }
    refine ⟨{r},f,mem_singleton_self _,rfl,empty_subset _,?_,?_,?_⟩
    · intro a ha
      rw [mem_singleton.mp ha,pr]
      exact mem_singleton_self _
    · intro i hi
      exact (notMem_empty i hi).elim
    intro a ha
    rw [mem_singleton.mp ha]
    exact .inl ⟨root,hx⟩
  | @insert b Q bq ih =>
    have bi : b ∈ insert b Q := mem_insert_self _ _
    let D := T.neighborFinset b ∩ K
    have pos : 0 < (D.erase r).card := by
      have deg : 2 ≤ D.card := two b bi
      have := pred_card_le_card_erase (s := D) (a := r)
      omega
    obtain ⟨v,hv⟩ := card_pos.mp pos
    obtain ⟨vr,vd⟩ := mem_erase.mp hv
    have vin := nbr b bi vd
    have parent (i) (hi : i ∈ insert b Q) (e : T.Adj i v) : p v = i := by
      have ri := star i hi
      have pi := (par _ _ ri).resolve_left (fun h => ri.ne (pr.symm.trans h))
      exact (par _ _ e).resolve_left (fun h => vr (h.symm.trans pi))
    have pv := parent b bi ((T.mem_neighborFinset _ _).mp (mem_inter.mp vd).1)
    have keep (i) (hi : i ∈ Q) : T.neighborFinset i ∩ K ⊆ R.erase v := by
      intro a ha
      have hi' : i ∈ insert b Q := mem_insert_of_mem hi
      refine mem_erase.mpr ⟨?_,nbr i hi' ha⟩
      intro eq
      subst a
      have pi := parent i hi' ((T.mem_neighborFinset _ _).mp (mem_inter.mp ha).1)
      exact bq (pi.symm.trans pv ▸ hi)
    obtain ⟨y,yy,xy,yb,rich⟩ := richFree rank B (card_pos.mpr ⟨r,root⟩) space
    have remain : (R.erase v).card + (insert y B).card ≤ degIn G Y x := by
      rw [card_insert_of_notMem yb]
      have := card_erase_add_one vin
      omega
    obtain ⟨J,f,rj,fx,qj,jp,done,place⟩ := ih (mem_erase.mpr ⟨vr.symm,root⟩)
      (sep.mono (erase_subset _ _) (subset_insert _ _)) (fun i hi => star i (mem_insert_of_mem hi))
      (fun i hi => two i (mem_insert_of_mem hi)) keep remain
    have bj : b ∉ J := by
      intro h
      rcases place b h with h | h
      · exact disjoint_left.mp sep (mem_erase.mp h.1).2 bi
      exact bq h.1
    have vj : v ∉ J := by
      intro h
      rcases place v h with h | h
      · exact notMem_erase _ _ h.1
      exact disjoint_left.mp sep vin (mem_insert_of_mem h.1)
    have fresh : y ∉ J.image f.toFun := by
      intro h
      obtain ⟨a,aj,eq⟩ := mem_image.mp h
      rcases place a aj with row | col
      · exact disjoint_left.mp dis (eq ▸ row.2) yy
      exact (mem_sdiff.mp col.2.1).2 (mem_insert.mpr (.inl eq))
    obtain ⟨h,hp,hy,hf⟩ := attach par jp f rj bj (star b bi) fresh
      (by rw [fx]; exact xy.symm)
    have count (a) (ha : a ∈ insert b J) (ax : h.toFun a ∈ X) : a ∈ R := by
      rcases mem_insert.mp ha with eq | aj
      · rw [eq,hy] at ax
        exact (disjoint_left.mp dis ax yy).elim
      rw [hf a aj] at ax
      have row := (place a aj).resolve_right
        (fun c => disjoint_left.mp dis ax (mem_sdiff.mp c.2.1).1)
      exact (mem_erase.mp row.1).2
    have missing : ¬ D ⊆ insert b J := by
      intro all
      have vb : v ≠ b := fun eq => disjoint_left.mp sep vin (eq.symm ▸ bi)
      exact vj ((mem_insert.mp (all vd)).resolve_left vb)
    obtain ⟨mx,ym⟩ := own.2 y yy
    obtain ⟨U,g,sub,full,up,extra,gh,paid⟩ := fan par (mem_insert_self b J) hp
      (fun a ha => (T.mem_neighborFinset _ _).mp (mem_inter.mp ha).1)
      missing (nbr b bi) h count (by rw [hy]; exact rich) mx (by rw [hy]; exact ym.symm)
    have ju : J ⊆ U := (subset_insert _ _).trans sub
    have old (a) (aj : a ∈ J) : g.toFun a = f.toFun a :=
      (gh a (mem_insert_of_mem aj)).trans (hf a aj)
    have incl : J.image f.toFun ⊆ U.image g.toFun := by
      intro w hw
      obtain ⟨a,aj,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨a,ju aj,old a aj⟩
    refine ⟨U,g,ju rj,(old r rj).trans fx,insert_subset (sub (mem_insert_self _ _))
      (qj.trans ju),up,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with eq | iq
      · rw [eq]
        exact full
      exact (done i iq).trans ju
    intro a au
    by_cases ha : a ∈ insert b J
    · rcases mem_insert.mp ha with eq | aj
      · rw [eq,gh b (mem_insert_self _ _),hy]
        exact .inr ⟨bi,mem_sdiff.mpr ⟨yy,yb⟩,paid⟩
      rw [old a aj]
      rcases place a aj with row | col
      · exact .inl ⟨(mem_erase.mp row.1).2,row.2⟩
      obtain ⟨ay,ab⟩ := mem_sdiff.mp col.2.1
      exact .inr ⟨mem_insert_of_mem col.1,mem_sdiff.mpr ⟨ay,fun h' => ab (mem_insert_of_mem h')⟩,
        incl col.2.2⟩
    obtain ⟨ad,ax⟩ := extra a au ha
    exact .inl ⟨nbr b bi ad,ax⟩

/-- Owners.md, Theorem 1(1), on a cut already equipped with an assignment
and a ranked row. Branching means degree at least three within K. Each
used column has its owner occupied in the resulting placement. -/
theorem embed (ht : T.IsTree) (rk : r ∈ K) (rs : r ∉ S)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (two : ∀ i ∈ K, i ∈ S → 2 ≤ degIn T K i)
    (common : ∀ i ∈ K, i ∈ S → 3 ≤ degIn T K i → T.Adj r i)
    (dis : Disjoint X Y) (own : Owner G X Y m)
    (degree : ∀ x ∈ X, (K \ S).card ≤ degIn G Y x)
    (start : ∃ x ∈ X, Ranked G X Y x) :
    ∃ p : Fin (k+1) → Fin (k+1), ∃ f : PartEmb T G K,
      (∀ i j, T.Adj i j → p i = j ∨ p j = i) ∧
      (∀ i ∈ K, p i ∈ K) ∧ Placed S X Y ∅ m f := by
  obtain ⟨p,pr,par⟩ := parents ht r
  obtain ⟨x,hx,rank⟩ := start
  let Q := (K ∩ S).filter fun i => 3 ≤ degIn T K i
  have qk : Q ⊆ K := (filter_subset _ _).trans inter_subset_left
  have qs : Q ⊆ S := (filter_subset _ _).trans inter_subset_right
  have radial (i) (hi : i ∈ Q) : T.Adj r i :=
    common i (qk hi) (qs hi) (mem_filter.mp hi).2
  have rows (i) (hi : i ∈ Q) : T.neighborFinset i ∩ K ⊆ K \ S := by
    intro a ha
    obtain ⟨na,ak⟩ := mem_inter.mp ha
    have adj := (T.mem_neighborFinset _ _).mp na
    exact mem_sdiff.mpr ⟨ak,(part i (qk hi) a ak adj).mp (qs hi)⟩
  have sep : Disjoint (K \ S) Q := sdiff_disjoint.mono_right qs
  obtain ⟨J,f,rj,_,qj,jp,complete,color⟩ := plant par pr dis own hx rank
    (mem_sdiff.mpr ⟨rk,rs⟩) sep radial (fun i hi => two i (qk hi) (qs hi)) rows
    (B := ∅) (by simpa using degree x hx)
  have jk : J ⊆ K := by
    intro a ha
    rcases color a ha with row | col
    · exact (mem_sdiff.mp row.1).1
    exact qk col.1
  have settled (a) (ha : a ∈ J) (sa : a ∈ S) : T.neighborFinset a ∩ K ⊆ J :=
    complete a ((color a ha).resolve_left (fun row => (mem_sdiff.mp row.1).2 sa)).1
  have rest (a) (ak : a ∈ K) (aj : a ∉ J) (sa : a ∈ S) : degIn T K a = 2 := by
    have low : ¬ 3 ≤ degIn T K a :=
      fun h => aj (qj (mem_filter.mpr ⟨mem_inter.mpr ⟨ak,sa⟩,h⟩))
    have := two a ak sa
    omega
  have placed : Placed S X Y ∅ m f := by
    intro a ha
    rcases color a ha with row | col
    · exact .inl ⟨(mem_sdiff.mp row.1).2,row.2⟩
    exact .inr ⟨qs col.1,(mem_sdiff.mp col.2.1).1,.inl col.2.2⟩
  obtain ⟨g,closed,done,_⟩ := grow par reach part rj jk jp settled rest dis own
    (fun a ha => by simpa using degree a ha) f placed
  exact ⟨p,g,par,closed,done⟩

/-- The common-neighbor criterion directly on the original cut. As in
PairGrow.pairs, a surplus of columns is allowed with the indicated cost.
When the rows outnumber the columns or tie, the cost is zero. -/
theorem cut (ht : T.IsTree) (rk : r ∈ K) (rs : r ∉ S)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (two : ∀ i ∈ K, i ∈ S → 2 ≤ degIn T K i)
    (common : ∀ i ∈ K, i ∈ S → 3 ≤ degIn T K i → T.Adj r i)
    {X₀ Y₀ : Finset (Fin n)} (dis : Disjoint X₀ Y₀) (ne : X₀.Nonempty)
    (degree : ∀ x ∈ X₀, (K \ S).card + (Y₀.card - X₀.card) ≤ degIn G Y₀ x) :
    ∃ p : Fin (k+1) → Fin (k+1), ∃ f : PartEmb T G K,
      (∀ i j, T.Adj i j → p i = j ∨ p j = i) ∧ (∀ i ∈ K, p i ∈ K) ∧
      ∀ i ∈ K, (i ∉ S ∧ f.toFun i ∈ X₀) ∨ (i ∈ S ∧ f.toFun i ∈ Y₀) := by
  have pos : 1 ≤ (K \ S).card := card_pos.mpr ⟨r,mem_sdiff.mpr ⟨rk,rs⟩⟩
  obtain ⟨X,xs,Y,ys,xy,_,_,large,start,⟨m,own⟩,_⟩ := prepare dis ne pos degree
  obtain ⟨p,f,par,closed,place⟩ := embed ht rk rs reach part two common xy own large start
  refine ⟨p,f,par,closed,fun i hi => ?_⟩
  rcases place i hi with ⟨ns,ix⟩|⟨is,iy,_⟩
  · exact .inl ⟨ns,xs ix⟩
  exact .inr ⟨is,ys iy⟩

end LKS.Branches
