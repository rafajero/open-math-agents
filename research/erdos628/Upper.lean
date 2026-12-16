import Eleven
import Degree
/- Erdős 628 P36. Rafael Jerônimo (@rafajero) with Codex.
   A sufficient upper cut certificate, not an assertion of its existence.
   Uses E628-25/26 (Partners), TihanySeparator.paint (@rautej1, R3 of
   @yuka30240) and E628-125. All neighbourhoods are relative to W. -/
namespace E628.Upper
open Finset E628.Block E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W P Q T A B L R : Finset V} {v p q x y : V} {a : ℕ}

theorem pentagon (rank : rk G W = a + 2) (ns : ¬ Split G W a 3)
    (vw : v ∈ W) (pw : p ∈ W) (qw : q ∈ W) (xw : x ∈ W) (yw : y ∈ W)
    (vp : G.Adj v p) (vq : G.Adj v q) (px : G.Adj p x) (qy : G.Adj q y)
    (py : ¬ G.Adj p y) (qx : ¬ G.Adj q x)
    (xy : G.Adj x y)
    (catchAll : ∀ z ∈ W, G.Adj v z → (G.Adj z p ∨ G.Adj z y) →
      (G.Adj z x ∨ G.Adj z q) → z ∈ T) : a - 1 ≤ T.card := by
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
    (lowOutside G ns (insert_subset vw kw) big)).1
  apply h.trans
  apply card_le_card
  intro z hz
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

/-- An outer vertex touches P, misses Q, and has a contact in P with
few common neighbours in P. No adjacency between outer vertices is tested. -/
def Wing (W P Q : Finset V) (b : ℕ) (x : V) : Prop :=
  x ∈ W ∧ (∀ q ∈ Q, ¬ G.Adj q x) ∧
    ∃ p ∈ P, G.Adj p x ∧ (nb G P p ∩ nb G P x).card ≤ b

noncomputable def side (W P Q : Finset V) (b : ℕ) : Finset V := by
  classical
  exact P ∪ (W.filter (Wing G W P Q b))

omit [Fintype V] in
theorem sideMem {b : ℕ} : x ∈ side G W P Q b ↔ x ∈ P ∨ Wing G W P Q b x := by
  classical
  simp only [side,mem_union,mem_filter]
  exact or_congr Iff.rfl ⟨And.right,fun m => ⟨m.1,m⟩⟩

variable {i j : ℕ}
theorem noBridge (rank : rk G W = a + 2) (ns : ¬ Split G W a 3)
    (vw : v ∈ W) (ps : P ⊆ nb G W v) (qs : Q ⊆ nb G W v)
    (cover : nb G W v ⊆ P ∪ Q ∪ T)
    (anti : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q)
    (cost : T.card + i + j < a - 1)
    (xl : Wing G W P Q i x) (yr : Wing G W Q P j y) : ¬ G.Adj x y := by
  rintro xy
  obtain ⟨xw,xq,p,hp,px,sp⟩ := xl
  obtain ⟨yw,yp,q,hq,qy,sq⟩ := yr
  obtain ⟨pw,vp⟩ := (nbMem G).mp (ps hp)
  obtain ⟨qw,vq⟩ := (nbMem G).mp (qs hq)
  let D := nb G P p ∩ nb G P x
  let E := nb G Q q ∩ nb G Q y
  have low : a - 1 ≤ (T ∪ D ∪ E).card := by
    apply pentagon G rank ns vw pw qw xw yw vp vq px qy (yp _ hp) (xq _ hq) xy
    intro z zw vz left right
    rcases mem_union.mp (cover ((nbMem G).mpr ⟨zw,vz⟩)) with m | zt
    · rcases mem_union.mp m with zp | zq
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
          ⟨(nbMem G).mpr ⟨zp,(left.resolve_right (yp z zp)).symm⟩,
           (nbMem G).mpr ⟨zp,(right.resolve_right (anti z zp q hq)).symm⟩⟩))
      · exact mem_union_right _ (mem_inter.mpr
          ⟨(nbMem G).mpr ⟨zq,(right.resolve_left (xq z zq)).symm⟩,
           (nbMem G).mpr ⟨zq,(left.resolve_left (fun e => anti _ hp _ zq e.symm)).symm⟩⟩)
    · exact mem_union_left _ (mem_union_left _ zt)
  have h := card_union_le (T ∪ D) E
  have k := card_union_le T D
  change D.card ≤ i at sp
  change E.card ≤ j at sq
  omega

/-- The constructed sides and their actual vertex boundary. -/
def CutAtMost (W : Finset V) (n : ℕ) : Prop :=
  ∃ A ⊆ W, ∃ B ⊆ W, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∧ (W \ (A ∪ B)).card ≤ n

theorem upper (rank : rk G W = a + 2) (ns : ¬ Split G W a 3)
    (vw : v ∈ W) (ps : P ⊆ nb G W v) (qs : Q ⊆ nb G W v)
    (cover : nb G W v ⊆ P ∪ Q ∪ T) (dis : Disjoint P Q)
    (pn : P.Nonempty) (qn : Q.Nonempty)
    (anti : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q)
    (cost : T.card + i + j < a - 1) :
    CutAtMost G W (W \ (side G W P Q i ∪ side G W Q P j)).card := by
  have sub {D E : Finset V} {b : ℕ} (h : D ⊆ nb G W v) : side G W D E b ⊆ W := by
    intro x hx
    exact ((sideMem G).mp hx).elim (fun m => ((nbMem G).mp (h m)).1) And.left
  have non {D E : Finset V} {b : ℕ} (h : D.Nonempty) : (side G W D E b).Nonempty :=
    h.imp fun _ m => (sideMem G).mpr (Or.inl m)
  refine ⟨side G W P Q i,sub ps,side G W Q P j,sub qs,non pn,non qn,?_,?_,le_rfl⟩
  · apply disjoint_left.mpr
    intro x l r
    rcases (sideMem G).mp l with h|h <;> rcases (sideMem G).mp r with g|g
    · exact disjoint_left.mp dis h g
    · obtain ⟨q,hq,e,_⟩ := g.2.2
      exact anti x h q hq e.symm
    · obtain ⟨p,hp,e,_⟩ := h.2.2
      exact anti p hp x g e
    · obtain ⟨p,hp,e,_⟩ := h.2.2
      exact g.2.1 p hp e
  · intro x l y r e
    rcases (sideMem G).mp l with h|h <;> rcases (sideMem G).mp r with g|g
    · exact anti x h y g e
    · exact g.2.1 x h e
    · exact h.2.1 y g e.symm
    · exact noBridge G rank ns vw ps qs cover anti cost h g e

theorem contradict (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4) (mn : E628.Eight.Minimal W)
    (cut : CutAtMost G W 10) : False := by
  obtain ⟨_,aw,_,bw,an,bn,d,h,sz⟩ := cut
  exact (Nat.not_succ_le_self 10) ((Eleven.eleven G rank ns cap mn aw bw an bn d h).trans sz)
#print axioms noBridge
#print axioms upper
#print axioms contradict

/-- A local test using only the centre, its neighbourhood graph and
incidence between that neighbourhood and the remaining vertices. -/
theorem splitAt (rank : rk G W = 8)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : E628.Eight.Minimal W)
    (vw : v ∈ W) (ps : P ⊆ nb G W v) (qs : Q ⊆ nb G W v)
    (cover : nb G W v ⊆ P ∪ Q ∪ T) (dis : Disjoint P Q)
    (pn : P.Nonempty) (qn : Q.Nonempty)
    (anti : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q)
    (cost : T.card + i + j ≤ 4)
    (few : (W \ (side G W P Q i ∪ side G W Q P j)).card ≤ 10) : Split G W 6 3 := by
  by_contra ns
  have h := upper G (a:=6) rank ns vw ps qs cover dis pn qn anti (i:=i) (j:=j) (by omega)
  apply contradict G rank ns cap mn
  obtain ⟨A,aw,B,bw,an,bn,d,e,c⟩ := h
  exact ⟨A,aw,B,bw,an,bn,d,e,c.trans few⟩

/-- Outlying vertices meeting both groups or neither. -/
noncomputable def costSet (W P Q : Finset V) (v : V) : Finset V := by
  classical
  exact ((W \ (P ∪ Q)).erase v).filter fun x =>
    ((∃ p ∈ P, G.Adj p x) ↔ ∃ q ∈ Q, G.Adj q x)

omit [Fintype V] in
theorem capture (ps : P ⊆ nb G W v)
    (st : Stable G (nb G W v)) (xw : x ∈ W)
    (yes : ∃ p ∈ P, G.Adj p x) (no : ¬ ∃ q ∈ Q, G.Adj q x) :
    x ∈ side G W P Q 0 := by
  obtain ⟨r,rp,e⟩ := yes
  refine (sideMem G).mpr (Or.inr ⟨xw,fun q h a => no ⟨q,h,a⟩,r,rp,e,?_⟩)
  have z : nb G P r = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
    st r (ps rp) y (ps ((nbMem G).mp hy).1) ((nbMem G).mp hy).2
  simp [z]

/-- A nontrivial bipartition of a stable neighbourhood forces at least
ten vertices beyond the closed neighbourhood seeing both sides or neither. -/
theorem expansion (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : E628.Eight.Minimal W)
    (vw : v ∈ W) (st : Stable G (nb G W v))
    (eq : P ∪ Q = nb G W v) (dis : Disjoint P Q)
    (pn : P.Nonempty) (qn : Q.Nonempty) :
    10 ≤ (costSet G W P Q v).card := by
  classical
  have ps : P ⊆ nb G W v := eq ▸ subset_union_left
  have qs : Q ⊆ nb G W v := eq ▸ subset_union_right
  have inc : W \ (side G W P Q 0 ∪ side G W Q P 0) ⊆ insert v (costSet G W P Q v) := by
    intro x hx
    obtain ⟨xw,miss⟩ := mem_sdiff.mp hx
    by_cases xv : x = v
    · exact mem_insert.mpr (Or.inl xv)
    have none : x ∉ P ∪ Q := fun h => miss ((mem_union.mp h).elim
      (fun m => mem_union_left _ ((sideMem G).mpr (Or.inl m)))
      (fun m => mem_union_right _ ((sideMem G).mpr (Or.inl m))))
    apply mem_insert_of_mem
    unfold costSet
    apply mem_filter.mpr
    refine ⟨mem_erase.mpr ⟨xv,mem_sdiff.mpr ⟨xw,none⟩⟩,?_,?_⟩
    · intro hit
      by_contra no
      exact miss (mem_union_left _ (capture G ps st xw hit no))
    · intro hit
      by_contra no
      exact miss (mem_union_right _ (capture G qs st xw hit no))
  by_contra! few
  apply ns
  apply splitAt G rank cap mn vw ps qs (T:=∅) (by simp [eq]) dis pn qn
    (fun _ h _ m => st _ (ps h) _ (qs m)) (i:=0) (j:=0) (by simp)
  exact (card_le_card inc).trans ((card_insert_le _ _).trans (by omega))

theorem lowDegree (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : E628.Eight.Minimal W)
    (vw : v ∈ W) (deg : (nb G W v).card ≤ 14)
    (eq : P ∪ Q = nb G W v) (dis : Disjoint P Q)
    (pn : P.Nonempty) (qn : Q.Nonempty) :
    10 ≤ (costSet G W P Q v).card :=
  expansion G rank ns cap mn vw (Degree.stableBelow G rank ns cap vw (by omega)) eq dis pn qn
#print axioms sideMem
#print axioms capture
#print axioms splitAt
#print axioms expansion
#print axioms lowDegree
end E628.Upper
