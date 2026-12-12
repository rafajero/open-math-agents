import Frontier
open Finset
namespace SumnerLowDegree.Triple
variable {V : Type} [DecidableEq V]

def Supply (S : Finset V) (a : ℕ) (A : Finset V → V → Prop) : Prop :=
  ∀ U ⊆ S, 2*a ≤ U.card → ∃ X ⊆ U, X.card=a ∧ ∃ x ∈ X, A X x

theorem diff_room (U X : Finset V) : U.card ≤ (U \ X).card + X.card :=
  card_le_card_sdiff_add_card

theorem pair {S : Finset V} {b c h : ℕ} {B C : Finset V → V → Prop}
    (sb : Supply S b B) (sc : Supply S c C)
    (col : V → Prop) (bad : V → V → Prop) (sym : ∀ x y, bad x y → bad y x)
    (thin : ∀ x ∈ S, ∃ E : Finset V, E.card ≤ h ∧ ∀ y ∈ S, bad x y → y ∈ E)
    (room : 2*b+2*c+2*h ≤ S.card) :
    ∃ X ⊆ S, ∃ Y ⊆ S, Disjoint X Y ∧ ∃ x ∈ X, ∃ y ∈ Y,
      B X x ∧ C Y y ∧ (col x ↔ col y) ∧ ¬bad x y := by
  classical
  obtain ⟨Y,ys,yc,y,hy,cy⟩ := sc S Subset.rfl (by omega)
  by_cases alt : ∃ Z ⊆ S, Z.card=c ∧ ∃ z ∈ Z, C Z z ∧ ¬(col z ↔ col y)
  · obtain ⟨Z,zs,zc,z,hz,cz,flip⟩ := alt
    obtain ⟨F,f,fy⟩ := thin y (ys hy)
    obtain ⟨G,g,gz⟩ := thin z (zs hz)
    let L := Y ∪ Z ∪ (F ∪ G)
    have ll : L.card ≤ 2*c+2*h := by
      have := (card_union_le (Y ∪ Z) (F ∪ G)).trans
        (Nat.add_le_add (card_union_le Y Z) (card_union_le F G))
      unfold L
      omega
    obtain ⟨X,xl,_,x,hx,bx⟩ := sb (S \ L) sdiff_subset (by have := diff_room S L; omega)
    have xs := xl.trans (show S \ L ⊆ S from sdiff_subset)
    have ex (v : V) (hv : v ∈ X) : v ∉ Y ∧ v ∉ Z ∧ v ∉ F ∧ v ∉ G := by
      have := (mem_sdiff.mp (xl hv)).2
      simp only [L,mem_union] at this
      tauto
    by_cases matchY : col x ↔ col y
    · exact ⟨X,xs,Y,ys,disjoint_left.mpr fun _ t => (ex _ t).1,x,hx,y,hy,bx,cy,matchY,
        fun e => (ex x hx).2.2.1 (fy x (xs hx) (sym _ _ e))⟩
    exact ⟨X,xs,Z,zs,disjoint_left.mpr fun _ t => (ex _ t).2.1,x,hx,z,hz,bx,cz,by tauto,
      fun e => (ex x hx).2.2.2 (gz x (xs hx) (sym _ _ e))⟩
  let U := S.filter fun v => (col v ↔ col y)
  have us : U ⊆ S := filter_subset _ _
  have only (Z : Finset V) (zs : Z ⊆ S) (zc : Z.card=c) (z : V) (hz : z ∈ Z) (cz : C Z z) :
      z ∈ U := mem_filter.mpr ⟨zs hz,by by_contra k; exact alt ⟨Z,zs,zc,z,hz,cz,k⟩⟩
  have small : (S \ U).card < 2*c := by
    by_contra! big
    obtain ⟨Z,zs,zc,z,hz,cz⟩ := sc (S \ U) sdiff_subset big
    exact (mem_sdiff.mp (zs hz)).2 (only Z (zs.trans sdiff_subset) zc z hz cz)
  obtain ⟨X,xu,xc,x,hx,bx⟩ := sb U us (by have := diff_room S U; omega)
  have xs := xu.trans us
  obtain ⟨F,f,fx⟩ := thin x (xs hx)
  obtain ⟨Z,zs,zc,z,hz,cz⟩ := sc (S \ (X ∪ F)) sdiff_subset
    (by have := diff_room S (X ∪ F); have := card_union_le X F; omega)
  have sub := zs.trans (show S \ (X ∪ F) ⊆ S from sdiff_subset)
  exact ⟨X,xs,Z,sub,disjoint_left.mpr fun _ a b => (mem_sdiff.mp (zs b)).2 (mem_union_left _ a),
    x,hx,z,hz,bx,cz,(mem_filter.mp (xu hx)).2.trans
      (mem_filter.mp (only Z sub zc z hz cz)).2.symm,
    fun e => (mem_sdiff.mp (zs hz)).2 (mem_union_right _ (fx z (sub hz) e))⟩

#print axioms pair
end SumnerLowDegree.Triple
