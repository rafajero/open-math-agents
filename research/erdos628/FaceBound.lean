import FaceFan
import FixedScene
namespace E628.Faces76
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W Q T B C A X U : Finset V} {h b u x y z : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {f : V → Fin 5} {S : Finset (Fin 5)} {J L I : Finset (Finset V)} {g : V → ℕ}
open E628.Sync
variable [Fintype V] {c : V → Fin 5}
variable (d : Frame G W Q A C) (pc : TihanySeparator.Proper G C c)
include d
theorem edgeInside (sys : System G W 5 3 P F) (q : x ∈ Q) :
    ∃ v ∈ C, ∃ w ∈ C, G.Adj x v ∧ G.Adj x w ∧ G.Adj v w := by
  have ne : (Q.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem q,d.tri.2.2];decide)
  obtain ⟨y,l⟩ := ne
  obtain ⟨n,t⟩ := mem_erase.mp l
  obtain ⟨z,m⟩ := card_pos.mp (show 0 < (F Q).card by rw [sys.count Q d.tri];decide)
  have az : z ∈ A := by rw [d.whole]; exact sys.inside Q d.tri m
  have tri := (turned G d t az).1
  obtain ⟨v,u⟩ := card_pos.mp (show 0 < ((F (insert z (Q.erase y))).erase y).card by
    have a := card_le_card (show F (insert z (Q.erase y)) ⊆ insert y ((F (insert z (Q.erase y))).erase y) from fun x h => by by_cases e : x = y <;> simp [e,h])
    have l := card_insert_le y ((F (insert z (Q.erase y))).erase y)
    have b := sys.count _ tri
    omega)
  obtain ⟨i,r⟩ := mem_erase.mp u
  have a := sys.inside _ tri r
  have vc := satellite G d t az a i
  have k := (commonMem G).mp a
  have vx := k.2 x (mem_insert_of_mem (mem_erase.mpr ⟨n.symm,q⟩))
  have t' : v ∈ common G W (Q.erase y) := (commonMem G).mpr
    ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp k.1).1,fun p => (mem_sdiff.mp k.1).2 (mem_insert_of_mem p)⟩,
      fun p h => k.2 _ (mem_insert_of_mem h)⟩
  let T := insert v (Q.erase y)
  have tr : Target G W 3 T := by
    have vd := mem_sdiff.mp ((commonMem G).mp t').1
    exact ⟨insert_subset vd.1 ((erase_subset _ _).trans d.tri.1),
      cliqueAdd G (fun _ a _ b => d.tri.2.1 (mem_erase.mp a).2 (mem_erase.mp b).2) t',
      by unfold T;rw [card_insert_of_notMem vd.2,card_erase_of_mem t,d.tri.2.2]⟩
  have ym : y ∉ T := by simp [T,i.symm]
  have ex : ¬ F T ⊆ A := by
    intro su
    have ya : y ∈ common G W (F T) := (commonMem G).mpr
      ⟨mem_sdiff.mpr ⟨d.tri.1 t,fun p => (star G d t).2.1 (su p)⟩,fun _ p => (star G d t).2.2 _ (su p)⟩
    exact ym ((simultaneous G sys tr tr).1 ▸ ya)
  obtain ⟨w,p⟩ := sdiff_nonempty.mpr ex
  have r := (commonMem G).mp (sys.inside T tr (mem_sdiff.mp p).1)
  have wv := r.2 v (mem_insert_self _ _)
  have wq : w ∉ Q := by
    intro b
    by_cases e : w = y
    · exact (star G d (show w ∈ Q from b)).1 (by
        have vn : v ∈ A := by
          rw [d.whole]
          refine (commonMem G).mpr ⟨d.cut ▸ mem_union_left A vc,?_⟩
          intro j l
          by_cases h : j = y
          · exact h.symm ▸ e ▸ wv.symm
          exact ((commonMem G).mp t').2 _ (mem_erase.mpr ⟨h,l⟩)
        exact (disjoint_left.mp d.dj vc vn).elim)
    exact (mem_sdiff.mp r.1).2 (mem_insert_of_mem (mem_erase.mpr ⟨e,b⟩))
  have wc : w ∈ C := (mem_union.mp (show w ∈ C ∪ A by
    rw [d.cut];exact mem_sdiff.mpr ⟨(mem_sdiff.mp r.1).1,wq⟩)).resolve_right (mem_sdiff.mp p).2
  exact ⟨v,vc,w,wc,vx.symm,(r.2 x (mem_insert_of_mem (mem_erase.mpr ⟨n.symm,q⟩))).symm,wv.symm⟩

include pc
theorem faceCap (sys : System G W 5 3 P F) (R : Finset (V × V))
    (s : ∀ r ∈ R, r.1 ∈ Q ∧ r.2 ∈ A ∧ ∃ i, Reach G C A c r.1 r.2 i) :
    R.card ≤ 3 := by
  classical
  have pair (r) (u : r ∈ R) (t) (w : t ∈ R) : r.1 = t.1 ∨ r.2 = t.2 := by
    obtain ⟨q,m,_,l⟩ := s r u
    obtain ⟨k,_,_,e⟩ := s t w
    exact cross G d pc q m l k e
  by_cases a : ∀ r ∈ R, ∀ t ∈ R, r.2 = t.2
  · have sub : R.image Prod.fst ⊆ Q := image_subset_iff.mpr fun r u => (s r u).1
    have inj : Set.InjOn Prod.fst (↑R : Set (V × V)) :=
      fun r u t v e => Prod.ext e (a r u t v)
    have l := card_le_card sub
    rw [card_image_iff.mpr inj,d.tri.2.2] at l
    omega
  push Not at a
  obtain ⟨r,u,t,v,ne⟩ := a
  have e := (pair r u t v).resolve_right ne
  have k (w) (l : w ∈ R) : w.1 = r.1 :=
    by
      rcases pair w l r u with i|i
      · exact i
      exact ((pair w l t v).resolve_right (fun z => ne (i.symm.trans z))).trans e.symm
  obtain ⟨p,m,p₂,m₂,b,b₂,edge⟩ := edgeInside G d sys (s r u).1
  have ex (w) (l : w ∈ R) : ∃ i, Reach G C A c r.1 w.2 i := by
    rw [← k w l]
    exact (s w l).2.2
  choose! f a using ex
  have sub : R.image f ⊆ ((univ : Finset (Fin 5)).erase (c p)).erase (c p₂) := by
    exact image_subset_iff.mpr fun w l => mem_erase.mpr
      ⟨(allowed G).mp (a w l).1 p₂ m₂ b₂,mem_erase.mpr ⟨(allowed G).mp (a w l).1 p m b,mem_univ _⟩⟩
  have inj : Set.InjOn f (↑R : Set (V × V)) := by
    intro y i z j h
    have eq : f y = f z := h
    exact Prod.ext ((k y i).trans (k z j).symm)
      (sameLeaf G d pc (s r u).1 (s y i).2.1 (a y i) (eq.symm ▸ a z j))
  have l := card_le_card sub
  rw [card_image_iff.mpr inj,card_erase_of_mem (mem_erase.mpr ⟨(pc p m p₂ m₂ edge).symm,mem_univ _⟩),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at l
  exact l
#print axioms edgeInside
#print axioms faceCap
end E628.Faces76
