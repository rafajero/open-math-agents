import Profile
/- Erdős 628 P39. Rafael Jerônimo (@rafajero) with Codex.
   Variant of Upper.pentagon using the second conclusion of E628-26. -/
namespace E628.NoCover
open Finset E628.Block E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W P Q T A B L R : Finset V} {v p q x y t : V} {a : ℕ}

theorem pentagon (rank : rk G W = a + 2) (ns : ¬ Split G W a 3)
    (vw : v ∈ W) (pw : p ∈ W) (qw : q ∈ W) (xw : x ∈ W) (yw : y ∈ W)
    (vp : G.Adj v p) (vq : G.Adj v q) (px : G.Adj p x) (qy : G.Adj q y)
    (py : ¬ G.Adj p y) (qx : ¬ G.Adj q x)
    (xy : G.Adj x y)
    (catchAll : ∀ z ∈ W, G.Adj v z → (G.Adj z p ∨ G.Adj z y) →
      (G.Adj z x ∨ G.Adj z q) → z ∈ T) (tw : t ∈ W) (tv : t ≠ v) (tp : t ≠ p)
    (tq : t ≠ q) (tx : t ≠ x) (ty : t ≠ y) : ∃ z ∈ T, ¬ G.Adj t z := by
  let D : Finset V := {p,y}
  let E : Finset V := {x,q}
  let K := D ∪ E
  have pk : p ∈ K := by simp [K,D]
  have qk : q ∈ K := by simp [K,E]
  have xk : x ∈ K := by simp [K,E]
  have yk : y ∈ K := by simp [K,D]
  have kw : K ⊆ W :=
    union_subset (insert_subset pw (singleton_subset_iff.mpr yw))
      (insert_subset xw (singleton_subset_iff.mpr qw))
  have vk : v ∉ K := by
    have a₁ : v ≠ x := fun h => qx (h ▸ vq.symm)
    have a₂ : v ≠ y := fun h => py (h ▸ vp.symm)
    simp [K,D,E,vp.ne,vq.ne,a₁,a₂]
  have big : 3 ≤ rk G (insert v K) := by
    by_contra! low
    obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 2) univ
      (S:=insert v K) (by rw [card_univ,Fintype.card_fin]; exact Nat.le_of_lt_succ low)
    have m := mem_insert_self v K
    have mp : p ∈ insert v K := mem_insert_of_mem pk
    have mq : q ∈ insert v K := mem_insert_of_mem qk
    have mx : x ∈ insert v K := mem_insert_of_mem xk
    have my : y ∈ insert v K := mem_insert_of_mem yk
    have h1 := hf _ m _ mp vp
    have h2 := hf _ m _ mq vq
    have h3 := hf _ mp _ mx px
    have h4 := hf _ mq _ my qy
    have h5 := hf _ mx _ my xy
    omega
  have ds : Disjoint D E := by
    simp [D,E,px.ne.symm,xy.ne,qy.ne,show q ≠ p from fun h => qx (h.symm ▸ px)]
  let g : V → ℕ := fun z => if z ∈ D then 0 else 1
  have ge {z : V} (e : z ∈ E) : g z = 1 := if_neg (disjoint_left.mp ds.symm e)
  have hg : Proper G K g := by
    intro r hr s hs rs
    rcases mem_union.mp hr with u|u <;> rcases mem_union.mp hs with w|w
    · simp only [D,mem_insert,mem_singleton] at u w
      rcases u with rfl|rfl <;> rcases w with rfl|rfl <;>
        first | exact False.elim (rs.ne rfl) | exact False.elim (py rs) | exact False.elim (py rs.symm)
    · rw [ge w,show g r = 0 from if_pos u]; decide
    · rw [ge u,show g s = 0 from if_pos w]; decide
    · simp only [E,mem_insert,mem_singleton] at u w
      rcases u with rfl|rfl <;> rcases w with rfl|rfl <;>
        first | exact False.elim (rs.ne rfl) | exact False.elim (qx rs) | exact False.elim (qx rs.symm)
  have sz : (K.image g).card < 3 := by
    have sub : K.image g ⊆ {0,1} := by
      intro t ht
      obtain ⟨z,_,rfl⟩ := mem_image.mp ht
      by_cases m : z ∈ D <;> simp [g,m]
    exact (card_le_card sub).trans_lt (by decide)
  have hx := (completeMem G).mpr ⟨mem_sdiff.mpr ⟨vw,vk⟩,big⟩
  have h := (visibleNeighbors G (by omega : a + 3 = rk G W + 1) kw hx hg sz
    (lowOutside G ns (insert_subset vw kw) big)).2
  obtain ⟨z,hz,no⟩ := h t (mem_sdiff.mpr ⟨tw,by simp [K,D,E,tv,tp,tq,tx,ty]⟩)
  refine ⟨z,?_,no⟩
  obtain ⟨zs,vz⟩ := (nbMem G).mp hz
  obtain ⟨zw,hit⟩ := (sigMem G).mp zs
  apply catchAll z (mem_sdiff.mp zw).1 vz
  · obtain ⟨w,wk,zw',eq⟩ := hit 0 (mem_image.mpr ⟨p,pk,if_pos (by simp [D])⟩)
    have wd : w ∈ D := by by_contra n; simp [g,n] at eq
    rcases mem_insert.mp wd with rfl|m
    · exact Or.inl zw'
    · exact Or.inr ((mem_singleton.mp m) ▸ zw')
  · obtain ⟨w,wk,zw',eq⟩ := hit 1 (mem_image.mpr ⟨x,xk,ge (by simp [E])⟩)
    have we := (mem_union.mp wk).resolve_left (by intro m; simp [g,m] at eq)
    rcases mem_insert.mp we with rfl|m
    · exact Or.inl zw'
    · exact Or.inr ((mem_singleton.mp m) ▸ zw')
#print axioms pentagon
open E628.UniformCut
variable {S : Finset V}

theorem escapePair (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (vw : v ∈ W) (eq : S = nb G W v) (st : Stable G S)
    (xw : x ∈ W) (yw : y ∈ W) (xy : G.Adj x y)
    (inc : ¬ holes G S x ⊆ holes G S y) (rev : ¬ holes G S y ⊆ holes G S x)
    (tw : t ∈ W \ {v}) (ts : t ∉ S) (tx : t ≠ x) (ty : t ≠ y) :
    ¬ holes G S t ⊆ holes G S x ∪ holes G S y := by
  obtain ⟨q,hq,nq⟩ := not_subset.mp inc
  obtain ⟨p,hp,np⟩ := not_subset.mp rev
  obtain ⟨ps,py⟩ := (holeMem G).mp hp
  obtain ⟨qs,qx⟩ := (holeMem G).mp hq
  obtain ⟨pw,vp⟩ := (nbMem G).mp (eq ▸ ps)
  obtain ⟨qw,vq⟩ := (nbMem G).mp (eq ▸ qs)
  have px : G.Adj p x := by
    by_contra no
    exact np ((holeMem G).mpr ⟨ps,fun e => no e.symm⟩)
  have qy : G.Adj q y := by
    by_contra no
    exact nq ((holeMem G).mpr ⟨qs,fun e => no e.symm⟩)
  let T := S \ (holes G S x ∪ holes G S y)
  obtain ⟨s,hs,miss⟩ := pentagon G (a:=6) rank ns vw pw qw xw yw vp vq px qy
    (fun e => py e.symm) (fun e => qx e.symm) xy (T:=T) (by
      intro r rw vr b c
      have rs : r ∈ S := eq ▸ (nbMem G).mpr ⟨rw,vr⟩
      refine mem_sdiff.mpr ⟨rs,?_⟩
      intro u
      rcases mem_union.mp u with h|h
      · exact ((holeMem G).mp h).2 (c.resolve_right (st _ rs _ qs)).symm
      · exact ((holeMem G).mp h).2 (b.resolve_left (st _ rs _ ps)).symm)
    (mem_sdiff.mp tw).1 (fun e => (mem_sdiff.mp tw).2 (mem_singleton.mpr e))
    (fun e => ts (e ▸ ps)) (fun e => ts (e ▸ qs)) tx ty
  exact fun sub => (mem_sdiff.mp hs).2 (sub ((holeMem G).mpr ⟨(mem_sdiff.mp hs).1,miss⟩))
#print axioms escapePair
end E628.NoCover
