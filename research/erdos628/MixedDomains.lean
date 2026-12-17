import GlobalResult
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

/-- One orientation per unordered mixed pair. -/
def pairs (S : Finset (Fin 5)) := S ×ˢ (univ \ S)
theorem twelve (n : S.card = 3) :
    (pairs S).card + (pairs S).card = 12 := by
  rw [pairs,card_product,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,n]

theorem opposite : Trio.overlap G W K u f i j = Trio.overlap G W K u f j i := by
  exact inter_comm _ _

theorem otherColour (n : S.card = 3) (a : j ∉ S) (e : k ∉ S) (d : k ≠ j)
    (c : l ∉ S) (z : l ≠ j) : k = l := by
  have eq : ({k,j} : Finset (Fin 5)) = univ \ S :=
    eq_of_subset_of_card_le
      (insert_subset (mem_sdiff.mpr ⟨mem_univ _,e⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,a⟩)))
      (by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,n,card_pair d])
  have m : l ∈ ({k,j} : Finset (Fin 5)) := eq.symm ▸ mem_sdiff.mpr ⟨mem_univ _,c⟩
  exact ((mem_insert.mp m).resolve_right (fun v => z (mem_singleton.mp v))).symm

omit [Fintype V] in
theorem inStrip (p : x ∈ strip W K u f S) :
    x ∈ (W \ K).erase u ∧ f x ∈ S := by
  obtain ⟨w,d⟩ := mem_sdiff.mp p
  exact ⟨mem_erase.mpr ⟨fun a => d (mem_filter.mpr ⟨w,Or.inl a⟩),w⟩,
    Classical.byContradiction fun a => d (mem_filter.mpr ⟨w,Or.inr a⟩)⟩

theorem forbidden (ur : u ∈ common G W K)
    (t : T ∈ charged G W (Trio.overlap G W K u f i j)) (m : x ∈ T)
    (o : x ∉ K) : x ∈ (W \ K).erase u ∧ (f x = i ∨ f x = j) := by
  obtain ⟨tr,d,_⟩ := (chargeMem G).mp t
  have w := mem_sdiff.mpr ⟨tr.1 m,o⟩
  have z := fun p => (mem_sdiff.mp (d ((overlapMem G ur).mpr ⟨w,p⟩))).2 m
  refine ⟨mem_erase.mpr ⟨fun e => z (Or.inl e),w⟩,?_⟩
  by_contra! neg
  exact z (Or.inr neg)

/-- Every charged triangle uses a base endpoint. -/
theorem endpoint (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (t : T ∈ charged G W (Trio.overlap G W K u f i j)) : (T ∩ K).Nonempty := by
  by_contra no
  have a : ∀ x ∈ T, x ∈ (W \ K).erase u ∧ (f x = i ∨ f x = j) :=
    fun x m => forbidden G ur t m (fun y => no ⟨x,mem_inter.mpr ⟨m,y⟩⟩)
  have tr := ((chargeMem G).mp t).1
  have inj : Set.InjOn f (T : Set V) := fun x m y p e =>
    Classical.byContradiction fun ne => hf _ (a x m).1 _ (a y p).1 (tr.2.1 m p ne) e
  have s : T.image f ⊆ {i,j} := by
    intro x m
    obtain ⟨y,v,rfl⟩ := mem_image.mp m
    simpa using (a y v).2
  have c := card_le_card s
  rw [card_image_of_injOn inj,tr.2.2] at c
  have l := card_insert_le i ({j} : Finset (Fin 5))
  rw [card_singleton] at l
  omega

#print axioms twelve
#print axioms opposite
#print axioms otherColour
#print axioms inStrip
#print axioms forbidden
#print axioms endpoint
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

/-- All domains use one base colouring. No criticality is part of Scene. -/
structure Scene (W : Finset V) (h b u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (L : Finset (Finset V)) : Prop where
  cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4
  base : Target G W 2 {h,b}
  ur : u ∈ common G W {h,b}
  hf : TihanySeparator.Proper G ((W \ {h,b}).erase u) f
  sd : Side G W {h,b} u f S h L
  n : S.card = 3

variable (d : Scene G W h b u f S L)
include d

theorem baseEdge : G.Adj b h := by
  have n : b ≠ h := by
    intro e
    have p := d.base.2.2
    simp [e] at p
  exact d.base.2.1 (by simp) (by simp) n

theorem outsideQ (q : Q ∈ L) : b ∈ W \ Q := by
  refine mem_sdiff.mpr ⟨d.base.1 (by simp),fun i => ?_⟩
  exact (mem_sdiff.mp (mem_sdiff.mp ((d.sd Q q).2.1 i)).1).2 (by simp)

theorem endAt (t : T ∈ charged G W (Trio.overlap G W {h,b} u f i j))
    (m : x ∈ region G W h L) (v : x ∈ common G W T) :
    h ∉ T ∧ b ∈ T ∧ G.Adj x b := by
  have no : h ∉ T := fun p =>
    (location G d.cap d.sd d.ur d.hf d.n m).2.2.1 (((commonMem G).mp v).2 _ p)
  obtain ⟨w,a⟩ := endpoint G d.ur d.hf t
  obtain ⟨w₁,w₂⟩ := mem_inter.mp a
  have eq := mem_singleton.mp ((mem_insert.mp w₂).resolve_left fun l => no (l ▸ w₁))
  subst w
  exact ⟨no,w₁,((commonMem G).mp v).2 b w₁⟩

theorem remaining (t : T ∈ charged G W (Trio.overlap G W {h,b} u f i j))
    (m : x ∈ region G W h L) (v : x ∈ common G W T) :
    f x ∉ S ∧ f x ≠ j := by
  obtain ⟨_,out,_,_,Q,q,w⟩ := location G d.cap d.sd d.ur d.hf d.n m
  have r := transfer G d.cap d.ur d.hf d.sd d.n q t (Subset.refl _) (Subset.refl _)
    (mem_inter.mpr ⟨v,w⟩)
  exact ⟨out,r.2.2.1⟩

theorem shape (t : T ∈ charged G W (Trio.overlap G W {h,b} u f i j))
    (m : x ∈ region G W h L) (v : x ∈ common G W T) :
    ∃ y z, T = {b,y,z} ∧ y ∈ (W \ {h,b}).erase u ∧ z ∈ (W \ {h,b}).erase u ∧
      f y = i ∧ f z = j := by
  obtain ⟨no,bt,_⟩ := endAt G d t m v
  have tr := ((chargeMem G).mp t).1
  obtain ⟨y,z,yz,e⟩ := card_eq_two.mp
    (show (T.erase b).card = 2 by rw [card_erase_of_mem bt,tr.2.2])
  have yt : y ∈ T.erase b := by rw [e];simp
  have zt : z ∈ T.erase b := by rw [e];simp
  have a (p : V) (k' : p ∈ T.erase b) := forbidden G d.ur t (mem_erase.mp k').2
    (show p ∉ ({h,b} : Finset V) from fun o => (mem_insert.mp o).elim
      (fun l => no (l ▸ (mem_erase.mp k').2)) (fun l => (mem_erase.mp k').1 (mem_singleton.mp l)))
  obtain ⟨p,q⟩ := a y yt
  obtain ⟨r,s⟩ := a z zt
  have ne := d.hf y p z r (tr.2.1 (mem_erase.mp yt).2 (mem_erase.mp zt).2 yz)
  have eq : T = {b,y,z} := by rw [← e,insert_erase bt]
  rcases q with l|l
  · exact ⟨y,z,eq,p,r,l,s.resolve_left fun o => ne (l.trans o.symm)⟩
  exact ⟨z,y,by rw [pair_comm z y,eq],r,p,s.resolve_right fun o => ne (l.trans o.symm),l⟩

#print axioms baseEdge
#print axioms outsideQ
#print axioms endAt
#print axioms remaining
#print axioms shape
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

/-- Physically possible contacts. The first coordinate is in S.
Each unordered pair is counted only once here. -/
noncomputable def contacts (W : Finset V) (h b u : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) (A : Finset V) :=
  (pairs S).filter fun p => ((charged G W (Trio.overlap G W {h,b} u f p.1 p.2)).filter
    fun T => A ⊆ common G W T).Nonempty

theorem contactMem : (i,j) ∈ contacts G W h b u f S A ↔
    i ∈ S ∧ j ∉ S ∧ ∃ T ∈ charged G W (Trio.overlap G W {h,b} u f i j),
      A ⊆ common G W T := by
  simp only [contacts,pairs,mem_filter,mem_product,mem_sdiff,mem_univ,true_and,
    Finset.Nonempty,and_assoc]

variable (d : Scene G W h b u f S L)
include d

theorem oneBand (m : x ∈ region G W h L) (v : y ∈ region G W h L)
    (r : (i,j) ∈ contacts G W h b u f S A)
    (xa : x ∈ A) (ya : y ∈ A) :
    G.Adj x b ∧ f x = f y ∧ ¬ G.Adj x y := by
  obtain ⟨_,o,T,t,a⟩ := (contactMem G).mp r
  have ha := remaining G d t m (a xa)
  have hb := remaining G d t v (a ya)
  have e := otherColour d.n o ha.1 ha.2 hb.1 hb.2
  exact ⟨(endAt G d t m (a xa)).2.2,e,fun adj => d.hf _
    (location G d.cap d.sd d.ur d.hf d.n m).1 _
    (location G d.cap d.sd d.ur d.hf d.n v).1 adj e⟩

theorem oneColumn (m : x ∈ region G W h L)
    (r : (i,j) ∈ contacts G W h b u f S A)
    (s : (k,l) ∈ contacts G W h b u f S C) (xa : x ∈ A) (xc : x ∈ C) : j = l := by
  obtain ⟨_,o,T,t,a⟩ := (contactMem G).mp r
  obtain ⟨_,p,R,v,c⟩ := (contactMem G).mp s
  have ha := remaining G d t m (a xa)
  have hc := remaining G d v m (c xc)
  exact otherColour d.n ha.1 o (Ne.symm ha.2) p (Ne.symm hc.2)

theorem firstBound (a : A ⊆ region G W h L) (ne : A.Nonempty) :
    (contacts G W h b u f S A).card ≤ 3 := by
  obtain ⟨x,r⟩ := ne
  let C := contacts G W h b u f S A
  have inj : Set.InjOn Prod.fst (C : Set (Fin 5 × Fin 5)) := by
    rintro ⟨i,j⟩ p ⟨k,l⟩ q e
    exact Prod.ext e (oneColumn G d (a r) p q r r)
  have sub : C.image Prod.fst ⊆ S := by
    intro i m
    obtain ⟨⟨k,l⟩,p,rfl⟩ := mem_image.mp m
    exact ((contactMem G).mp p).1
  have w := card_le_card sub
  rwa [card_image_of_injOn inj,d.n] at w

#print axioms contactMem
#print axioms oneBand
#print axioms oneColumn
#print axioms firstBound
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

/-- Lock on *all* colourings witnessing the four prescribed vertices. -/
theorem lock (w : Witness G W Q B g) (p : insert h A ⊆ B) (n : A.card = 3)
    (o : h ∉ A) (bw : b ∈ W \ Q) (e : G.Adj b h) (v : ∀ a ∈ A, G.Adj b a)
    (zw : z ∈ W \ Q) (zb : G.Adj z b) (za : ∀ a ∈ A, G.Adj z a) : g z = g h := by
  have inj : Set.InjOn g (B : Set V) := card_image_iff.mp (by rw [w.full,w.size,w.count])
  have sub : B ⊆ W \ Q := fun _ i => ((commonMem G).mp (w.inside i)).1
  have r : g b ∉ (insert h A).image g := by
    intro m
    obtain ⟨x,i,t⟩ := mem_image.mp m
    apply w.proper _ bw _ (sub (p i)) _ t.symm
    rcases mem_insert.mp i with rfl|l
    · exact e
    exact v x l
  have j : Set.InjOn g (↑(insert h A) : Set V) := fun _ l _ k => inj (p l) (p k)
  have full : insert (g b) ((insert h A).image g) = (W \ Q).image g :=
    eq_of_subset_of_card_le (insert_subset (mem_image_of_mem _ bw)
      (image_subset_image (p.trans sub)))
      (by rw [card_insert_of_notMem r,card_image_of_injOn j,card_insert_of_notMem o,n,w.size])
  have m := mem_image_of_mem g zw
  rw [← full] at m
  obtain ⟨x,i,l⟩ := mem_image.mp ((mem_insert.mp m).resolve_left (w.proper _ zw _ bw zb))
  rcases mem_insert.mp i with rfl|i
  · exact l.symm
  exact (w.proper _ zw _ (sub (p (mem_insert_of_mem i))) (za _ i) l.symm).elim

noncomputable def coreAt (W : Finset V) (h b : V) (A : Finset V) :=
  common G W {h,b} ∩ common G W A

variable (d : Scene G W h b u f S L)
include d

theorem lockAt (q : Q ∈ L) (w : Witness G W Q B g) (p : insert h A ⊆ B)
    (a : A ⊆ region G W h L) (n : A.card = 3) (v : ∀ x ∈ A, G.Adj x b)
    (zw : z ∈ W \ Q) (zb : G.Adj z b) (za : ∀ x ∈ A, G.Adj z x) :
    g z = g h := by
  have o : h ∉ A := fun a' => (location G d.cap d.sd d.ur d.hf d.n (a a')).2.2.2.1 rfl
  exact lock G w p n o (outsideQ G d q) (baseEdge G d) (fun x k => (v x k).symm) zw zb za

theorem fixedCore (q : Q ∈ support G W L (insert h A))
    (a : A ⊆ region G W h L) (n : A.card = 3) (v : ∀ x ∈ A, G.Adj x b) :
    coreAt G W h b A = Q ∩ common G W {h,b} := by
  obtain ⟨i,B,m,p⟩ := (suppMem G).mp q
  obtain ⟨g,w⟩ := witnessOf G m
  apply Subset.antisymm
  · intro z j
    obtain ⟨zh,za⟩ := mem_inter.mp j
    refine mem_inter.mpr ⟨?_,zh⟩
    by_contra zq
    obtain ⟨r,e⟩ := (commonMem G).mp zh
    have zw := mem_sdiff.mpr ⟨(mem_sdiff.mp r).1,zq⟩
    have l := lockAt G d i w p a n v zw (e b (by simp)) ((commonMem G).mp za).2
    exact w.proper _ zw _ ((commonMem G).mp (w.inside (p (mem_insert_self h A)))).1
      (e h (by simp)) l
  have s : A ⊆ common G W Q := fun _ x => w.inside (p (mem_insert_of_mem x))
  exact subset_inter inter_subset_right (inter_subset_left.trans
    (reverseMem G s (d.sd Q i).1.1))

theorem coreSize (q : Q ∈ support G W L (insert h A))
    (a : A ⊆ region G W h L) (n : A.card = 3) (v : ∀ x ∈ A, G.Adj x b) :
    (coreAt G W h b A).card ≤ 2 := by
  rw [fixedCore G d q a n v]
  have i := ((suppMem G).mp q).1
  have l := d.sd Q i
  by_contra! big
  have eq : Q ∩ common G W {h,b} = Q :=
    eq_of_subset_of_card_le inter_subset_left (l.1.2.2.trans_le big)
  have c : b ∈ common G W Q := by
    refine (commonMem G).mpr ⟨outsideQ G d i,fun z m => ?_⟩
    have k : z ∈ Q ∩ common G W {h,b} := eq.symm ▸ m
    exact (((commonMem G).mp (mem_inter.mp k).2).2 _ (by simp : b ∈ ({h,b} : Finset V))).symm
  have e : b ∈ common G W Q ∩ ({h,b} : Finset V) := mem_inter.mpr ⟨c,by simp⟩
  rw [l.2.2] at e
  exact (baseEdge G d).ne (mem_singleton.mp e)

#print axioms lock
#print axioms lockAt
#print axioms fixedCore
#print axioms coreSize
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

variable (d : Scene G W h b u f S L)
include d

/-- The inside vertex is determined, even for other colourings realizing the pin. -/
theorem mustHit (q : Q ∈ support G W L (insert h A))
    (a : A ⊆ region G W h L) (n : A.card = 3) (out : j ∉ S)
    (t : T ∈ charged G W (Trio.overlap G W {h,b} u f i j))
    (c : A ⊆ common G W T) :
    ∃ y ∈ coreAt G W h b A, f y = i ∧ T ∩ Q = {y} ∧
      ∃ z, T = {b,y,z} ∧ f z = j ∧
        ∀ B g, Witness G W Q B g → insert h A ⊆ B → g z = g h := by
  obtain ⟨x,k⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨l,B,m,p⟩ := (suppMem G).mp q
  obtain ⟨g,w⟩ := witnessOf G m
  obtain ⟨y,z,e,yo,zo,yi,zj⟩ := shape G d t (a k) (c k)
  have tr := ((chargeMem G).mp t).1
  have yt : y ∈ T := by rw [e];simp
  have zt : z ∈ T := by rw [e];simp
  have bt : b ∈ T := by rw [e];simp
  have yb : y ≠ b := fun r => (mem_sdiff.mp (mem_erase.mp yo).2).2 (by simp [r])
  have zb : z ≠ b := fun r => (mem_sdiff.mp (mem_erase.mp zo).2).2 (by simp [r])
  have nz : z ∉ Q := fun r => out (zj ▸ (inStrip ((d.sd Q l).2.1 r)).2)
  have v : ∀ x ∈ A, G.Adj x b := fun _ r => ((commonMem G).mp (c r)).2 _ bt
  have adj (r) (i' : r ∈ T) := ((commonMem G).mp (reverseMem G c tr.1 i')).2
  have force : ∀ B g, Witness G W Q B g → insert h A ⊆ B → g z = g h :=
    fun _ _ w' p' => lockAt G d l w' p' a n v (mem_sdiff.mpr ⟨tr.1 zt,nz⟩)
      (tr.2.1 zt bt zb) (adj _ zt)
  have yq : y ∈ Q := by
    by_contra r
    have l' := lockAt G d l w p a n v (mem_sdiff.mpr ⟨tr.1 yt,r⟩)
      (tr.2.1 yt bt yb) (adj _ yt)
    have ne : y ≠ z := by
      intro eq
      have bad := tr.2.2
      rw [e,eq] at bad
      simp only [insert_eq_of_mem (mem_singleton_self z)] at bad
      rw [card_pair zb.symm] at bad
      contradiction
    exact w.proper y (mem_sdiff.mpr ⟨tr.1 yt,r⟩) z (mem_sdiff.mpr ⟨tr.1 zt,nz⟩)
      (tr.2.1 yt zt ne) (l'.trans (force B g w p).symm)
  have hc : h ∈ common G W Q ∩ ({h,b} : Finset V) := by rw [(d.sd Q l).2.2];simp
  have cy : y ∈ common G W {h,b} := by
    refine (commonMem G).mpr ⟨(mem_erase.mp yo).2,?_⟩
    intro u' j'
    rcases mem_insert.mp j' with rfl|r
    · exact (((commonMem G).mp (mem_inter.mp hc).1).2 _ yq).symm
    rw [mem_singleton.mp r]
    exact tr.2.1 yt bt yb
  refine ⟨y,by rw [fixedCore G d q a n v];exact mem_inter.mpr ⟨yq,cy⟩,yi,?_,z,e,zj,force⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨yt,yq⟩))
  intro r j'
  obtain ⟨rt,rq⟩ := mem_inter.mp j'
  rw [e] at rt
  rcases mem_insert.mp rt with rfl|j'
  · exact ((mem_sdiff.mp (outsideQ G d l)).2 rq).elim
  rcases mem_insert.mp j' with rfl|j'
  · exact mem_singleton_self _
  exact (nz (mem_singleton.mp j' ▸ rq)).elim

theorem twoRows (q : Q ∈ support G W L (insert h A))
    (a : A ⊆ region G W h L) (n : A.card = 3) :
    (contacts G W h b u f S A).card ≤ 2 := by
  obtain ⟨x,r⟩ := card_pos.mp (show 0 < A.card by omega)
  let C := contacts G W h b u f S A
  by_cases nc : C.Nonempty
  · obtain ⟨⟨i,j⟩,m⟩ := nc
    have v : ∀ y ∈ A, G.Adj y b := fun y p => (oneBand G d (a p) (a p) m p p).1
    have inj : Set.InjOn Prod.fst (C : Set (Fin 5 × Fin 5)) := by
      rintro ⟨i,j⟩ p ⟨k,l⟩ l' e
      exact Prod.ext e (oneColumn G d (a r) p l' r r)
    have sub : C.image Prod.fst ⊆ (coreAt G W h b A).image f := by
      intro i m
      obtain ⟨⟨k,l⟩,p,rfl⟩ := mem_image.mp m
      obtain ⟨_,o,T,t,c⟩ := (contactMem G).mp p
      obtain ⟨y,e,s,_⟩ := mustHit G d q a n o t c
      exact mem_image.mpr ⟨y,e,s⟩
    have w := (card_le_card sub).trans (card_image_le.trans (coreSize G d q a n v))
    rwa [card_image_of_injOn inj] at w
  change C.card ≤ 2
  rw [not_nonempty_iff_eq_empty.mp nc]
  simp

theorem exclude (a : A ⊆ region G W h L) (n : A.card = 3)
    (m : 3 ≤ (contacts G W h b u f S A).card) :
    support G W L (insert h A) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro Q q
  have l := twoRows G d q a n
  omega

#print axioms mustHit
#print axioms twoRows
#print axioms exclude
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

variable (d : Scene G W h b u f S L)
include d

/-- Switch from {b,y,z} to the other faces {b,y,x} of the four-cliques.
The new triangle is charged in the opposite mixed column and it cannot
see *any* common neighbour of Q. -/
theorem turned (sys : System G W 5 3 P F) (q : Q ∈ L)
    (t : T ∈ charged G W (Trio.overlap G W {h,b} u f i j))
    (eq : T = {b,y,z}) (yi : f y = i) (_zj : f z = j)
    (m : x ∈ common G W Q) (w : x ∈ common G W T) :
    let R := (insert x T).erase z
    R ∈ charged G W (Trio.overlap G W {h,b} u f i (f x)) ∧
      z ∈ common G W R ∧ Disjoint (common G W R) (common G W Q) ∧
      f x ∉ S ∧ f x ≠ j := by
  intro R
  have tr := ((chargeMem G).mp t).1
  have big := Turn.complete G tr w
  have zt : z ∈ T := by rw [eq];simp
  have bt : b ∈ T := by rw [eq];simp
  have yt : y ∈ T := by rw [eq];simp
  have hq : h ∈ common G W Q ∩ ({h,b} : Finset V) := by rw [(d.sd Q q).2.2];simp
  have ne : x ≠ h := fun e => (mem_sdiff.mp ((overlapMem G d.ur).mp
    (((chargeMem G).mp t).2.2.1 w)).1).2 (by simp [e])
  have r : x ∈ region G W h L := mem_biUnion.mpr ⟨Q,q,mem_erase.mpr ⟨ne,m⟩⟩
  have xo := (location G d.cap d.sd d.ur d.hf d.n r).1
  have zh := endAt G d t r w
  have sides := remaining G d t r w
  have xz := (((commonMem G).mp w).2 z zt).ne
  have bz : b ≠ z := by
    intro e
    have bad := tr.2.2
    rw [eq,← e] at bad
    have c : ({b,y,b} : Finset V) ⊆ {b,y} := by intro l; simp only [mem_insert,mem_singleton];tauto
    have v := card_le_card c
    have p := card_insert_le b ({y} : Finset V)
    rw [card_singleton] at p
    omega
  have yz : y ≠ z := by
    intro e
    have bad := tr.2.2
    rw [eq,e] at bad
    simp [bz] at bad
  have yo := (forbidden G d.ur t yt (show y ∉ ({h,b} : Finset V) from by
    intro a
    rcases mem_insert.mp a with l|l
    · exact zh.1 (l ▸ yt)
    have l' := mem_singleton.mp l
    have bad := tr.2.2
    rw [eq,l'] at bad
    simp [bz] at bad)).1
  have xr : x ∈ R := mem_erase.mpr ⟨xz,mem_insert_self _ _⟩
  have yr : y ∈ R := mem_erase.mpr ⟨yz,mem_insert_of_mem yt⟩
  obtain ⟨tr',zc,_⟩ := facet G sys d.cap big (mem_insert_of_mem zt)
  have dis : Disjoint (common G W R) (common G W Q) := by
    apply disjoint_left.mpr
    intro a p v
    have tq := (d.sd Q q).1
    exact Ink.stable G tq.1 tq.2.1 tq.2.2 d.cap a v x m (((commonMem G).mp p).2 _ xr)
  refine ⟨pay G sys d.cap tr' ?_ ?_,zc,dis,sides⟩
  · intro l p
    obtain ⟨a,v⟩ := (overlapMem G d.ur).mp p
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,fun k => ?_⟩
    obtain ⟨nz,e⟩ := mem_erase.mp k
    rcases mem_insert.mp e with rfl|o
    · exact (v.resolve_left (mem_erase.mp xo).1).2 rfl
    rw [eq] at o
    rcases mem_insert.mp o with rfl|o
    · exact (mem_sdiff.mp a).2 (by simp)
    rcases mem_insert.mp o with rfl|o
    · exact (v.resolve_left (mem_erase.mp yo).1).1 yi
    exact nz (mem_singleton.mp o)
  intro l p
  obtain ⟨a,v⟩ := (commonMem G).mp p
  have no : l ∉ ({h,b} : Finset V) := by
    intro k
    rcases mem_insert.mp k with e|e
    · exact disjoint_left.mp dis p (e.symm ▸ (mem_inter.mp hq).1)
    exact (mem_sdiff.mp a).2 ((mem_singleton.mp e).symm ▸
      (show b ∈ R from mem_erase.mpr ⟨bz,mem_insert_of_mem bt⟩))
  have lk := mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,no⟩
  apply (overlapMem G d.ur).mpr
  refine ⟨lk,?_⟩
  by_cases e : l = u
  · exact Or.inl e
  have ld := mem_erase.mpr ⟨e,lk⟩
  exact Or.inr ⟨fun a => d.hf _ ld _ yo (v _ yr) (a.trans yi.symm),
    d.hf _ ld _ xo (v _ xr)⟩

#print axioms turned
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

/-- A new five-colouring need not realize the old prescribed set.
There is always an exact choice retaining h. -/
theorem repin (rank : rk G W = 8)
    (cap : ∀ R ⊆ W, G.IsClique (R : Set V) → R.card ≤ 4)
    (t : Target G W 3 Q) (hc : h ∈ common G W Q)
    (p : Proper G (W \ Q) g) (n : ((W \ Q).image g).card ≤ 5) :
    ∃ B, Witness G W Q B g ∧ h ∈ B ∧ B ∈ feasible G W Q := by
  obtain ⟨a,d⟩ := Cross.allLabels G (s:=5) rank t.1 t.2.1 t.2.2 p n
  obtain ⟨C,s,w,e⟩ := Ink.select (show ((common G W Q).image g).Nonempty by
    rw [← card_pos,d,a];decide)
  rw [d] at w e
  obtain ⟨B,b,i⟩ := replaceLabel G (show Witness G W Q C g from ⟨s,w.trans a,p,a,e⟩) hc
  exact ⟨B,b,i,fromWitness G cap t b⟩

theorem kempeChoice (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (t : Target G W 3 Q) (hc : h ∈ common G W Q) (w : Witness G W Q B g)
    {r s : ℕ} (ir : r ∈ (W \ Q).image g) (is' : s ∈ (W \ Q).image g)
    (R : V → Prop) [DecidablePred R]
    (col : ∀ x, R x → g x = r ∨ g x = s)
    (cl : ∀ x y, R x → Kempe.Step G (W \ Q) g r s x y → R y) :
    let g' := fun x => if R x then Equiv.swap r s (g x) else g x
    ∃ C, Witness G W Q C g' ∧ h ∈ C ∧ C ∈ feasible G W Q := by
  obtain ⟨p,l⟩ := Kempe.switch G w.proper ir is' R col cl
  exact repin G rank cap t hc p ((card_le_card l).trans w.size.le)

/-- Equalities under a retained pin propagate along every two-colour
switch preserving that pin. Moving just one of the two destroys it. -/
theorem brokenPin (d : Scene G W h b u f S L) (q : Q ∈ L)
    (a : A ⊆ region G W h L) (n : A.card = 3) (v : ∀ x ∈ A, G.Adj x b)
    (zw : z ∈ W \ Q) (zb : G.Adj z b) (za : ∀ x ∈ A, G.Adj z x)
    {g' : V → ℕ} (sep : g' z ≠ g' h) :
    ∀ C, Witness G W Q C g' → ¬ insert h A ⊆ C :=
  fun _ w p => sep (lockAt G d q w p a n v zw zb za)

theorem unused (w : Witness G W Q B g) (_pin : h ∈ B) (bw : b ∈ W \ Q)
    (e : G.Adj b h) :
    ∃ x ∈ B.erase h, ¬ G.Adj x b ∧ g x = g b := by
  have m := mem_image_of_mem g bw
  rw [← w.full] at m
  obtain ⟨x,i,l⟩ := mem_image.mp m
  have no : ¬ G.Adj x b := fun r => w.proper x ((commonMem G).mp (w.inside i)).1 b bw r l
  have ne : x ≠ h := fun r => no (r.symm ▸ e.symm)
  exact ⟨x,mem_erase.mpr ⟨ne,i⟩,no,l⟩

#print axioms repin
#print axioms kempeChoice
#print axioms brokenPin
#print axioms unused
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

/-- Triples invisible to every mixed charge. Count capacities, not triples alone. -/
noncomputable def quiet (W : Finset V) (h b u : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) (L : Finset (Finset V)) :=
  (powersetCard 3 (region G W h L)).filter fun A => contacts G W h b u f S A = ∅

noncomputable def reserve (W : Finset V) (h b u : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) (L : Finset (Finset V)) :=
  ∑ A ∈ quiet G W h b u f S L, (support G W L (insert h A)).card

omit [Fintype V] in
theorem threeOfFour (n : X.card = 4) (m : x ∈ X) :
    ((powersetCard 3 X).filter fun A => x ∈ A).card = 3 := by
  have eq : (powersetCard 3 X).filter (fun A => x ∉ A) = powersetCard 3 (X.erase x) := by
    ext A
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨s,c⟩,v⟩
      exact ⟨fun y a => mem_erase.mpr ⟨fun e => v (e ▸ a),s a⟩,c⟩
    rintro ⟨s,c⟩
    exact ⟨⟨s.trans (erase_subset _ _),c⟩,fun i => (mem_erase.mp (s i)).1 rfl⟩
  have h := card_filter_add_card_filter_not (s:=powersetCard 3 X) (fun A => x ∈ A)
  rw [eq,card_powersetCard,card_powersetCard,card_erase_of_mem m,n] at h
  change _ + 1 = 4 at h
  omega

variable (d : Scene G W h b u f S L)
include d

theorem silent (a : A ⊆ region G W h L) (m : x ∈ A) (v : ¬ G.Adj x b) :
    contacts G W h b u f S A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨i,j⟩ l
  exact v (oneBand G d (a m) (a m) l m m).1

theorem reserveBound (ok : ∀ Q ∈ L, ∃ B ∈ feasible G W Q, h ∈ B) :
    3 * L.card ≤ reserve G W h b u f S L := by
  classical
  choose! F l r using ok
  let J := quiet G W h b u f S L
  let X := fun Q => (F Q).erase h
  have lower (Q) (q : Q ∈ L) : 3 ≤ (J.filter fun A => A ⊆ X Q).card := by
    obtain ⟨g,w⟩ := witnessOf G (l Q q)
    have sub : X Q ⊆ region G W h L :=
      fun _ j => mem_biUnion.mpr ⟨Q,q,erase_subset_erase h w.inside j⟩
    have n : (X Q).card = 4 := by unfold X;rw [card_erase_of_mem (r Q q),w.count]
    obtain ⟨x,k,v,_⟩ := unused G w (r Q q) (outsideQ G d q) (baseEdge G d)
    have c := threeOfFour n k
    rw [← c]
    apply card_le_card
    intro A p
    obtain ⟨a,o⟩ := mem_filter.mp p
    obtain ⟨s,n'⟩ := mem_powersetCard.mp a
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨s.trans sub,n'⟩,
      silent G d (s.trans sub) o v⟩,s⟩
  have up (A) (_ : A ∈ J) :
      (L.filter fun Q => A ⊆ X Q).card ≤ (support G W L (insert h A)).card := by
    apply card_le_card
    intro Q i
    obtain ⟨q,s⟩ := mem_filter.mp i
    exact (suppMem G).mpr ⟨q,F Q,l Q q,insert_subset (r Q q) (s.trans (erase_subset _ _))⟩
  refine le_trans ?_ (sum_le_sum up)
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  have sm := sum_le_sum lower
  simpa [Nat.mul_comm] using sm

theorem reserveWin (rank : rk G W = 8) (big : 22 ≤ L.card)
    (small : reserve G W h b u f S L ≤ 65) :
    ∃ Q ∈ L, ¬ (feasible G W Q).Nonempty := by
  by_contra! all
  have ok : ∀ Q ∈ L, ∃ B ∈ feasible G W Q, h ∈ B := by
    intro Q i
    have hc : h ∈ common G W Q ∩ ({h,b} : Finset V) := by rw [(d.sd Q i).2.2];simp
    have t := (d.sd Q i).1
    exact (exactAnchor G rank d.cap t (mem_inter.mp hc).1).mpr
      ((exactRank G rank d.cap t).mp (all Q i))
  have m := reserveBound G d ok
  omega

#print axioms threeOfFour
#print axioms silent
#print axioms reserveBound
#print axioms reserveWin
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

variable (d : Scene G W h b u f S L)
include d
theorem pivot : Scene G W h u b f S L := by
  have uh := ((commonMem G).mp d.ur).2 h (by simp)
  have ub := ((commonMem G).mp d.ur).2 b (by simp)
  have bh := baseEdge G d
  have bw : b ∈ W := d.base.1 (by simp)
  have hw : h ∈ W := d.base.1 (by simp)
  have uw := (mem_sdiff.mp ((commonMem G).mp d.ur).1).1
  have bp : b ∈ common G W {h,u} := by
    refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨bw,by simp [bh.ne,ub.ne.symm]⟩,?_⟩
    intro x m
    rcases mem_insert.mp m with rfl|r
    · exact bh
    rw [mem_singleton.mp r]
    exact ub.symm
  have eq : (W \ {h,u}).erase b = (W \ {h,b}).erase u := by
    ext x
    simp only [mem_erase,mem_sdiff,mem_insert,mem_singleton]
    tauto
  refine ⟨d.cap,⟨insert_subset hw (singleton_subset_iff.mpr uw),EdgeHull.pair G uh.symm,
    card_pair uh.ne.symm⟩,bp,by rw [eq];exact d.hf,?_,d.n⟩
  intro Q q
  obtain ⟨t,sub,c⟩ := d.sd Q q
  have hc : h ∈ common G W Q := (mem_inter.mp (show h ∈ common G W Q ∩ ({h,b} : Finset V)
    by rw [c];simp)).1
  refine ⟨t,?_,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc,by simp⟩))⟩
  · intro x m
    obtain ⟨r,e⟩ := inStrip (sub m)
    rw [← eq] at r
    exact mem_sdiff.mpr ⟨(mem_erase.mp r).2,fun l =>
      (mem_filter.mp l).2.elim (mem_erase.mp r).1 (fun o => o e)⟩
  intro x m
  obtain ⟨i,l⟩ := mem_inter.mp m
  rcases mem_insert.mp l with rfl|e
  · simp
  have v := mem_singleton.mp e
  exact (Ink.stable G t.1 t.2.1 t.2.2 d.cap _ i _ hc (v.symm ▸ uh)).elim

/-- The same L, the same f and the same capacities on both edges.
No minimum hypothesis is imposed on the second edge. -/
theorem exclusive (q : Q ∈ support G W L (insert h A))
    (a : A ⊆ region G W h L) (n : A.card = 3) :
    ¬ ((∀ x ∈ A, G.Adj x b) ∧ (∀ x ∈ A, G.Adj x u)) := by
  rintro ⟨r,s⟩
  obtain ⟨l,B,m,p⟩ := (suppMem G).mp q
  obtain ⟨g,w⟩ := witnessOf G m
  have dp := pivot G d
  have uw := outsideQ G dp l
  have ub := ((commonMem G).mp d.ur).2 b (by simp)
  have lock' := lockAt G d l w p a n r uw ub (fun x i => (s x i).symm)
  exact w.proper u uw h ((commonMem G).mp (w.inside (p (mem_insert_self h A)))).1
    (baseEdge G dp) lock'

theorem joint (q : Q ∈ support G W L (insert h A))
    (a : A ⊆ region G W h L) (n : A.card = 3) :
    (contacts G W h b u f S A).card + (contacts G W h u b f S A).card ≤ 2 := by
  have dp := pivot G d
  by_cases v : ∀ x ∈ A, G.Adj x b
  · have r : ¬ ∀ x ∈ A, G.Adj x u := fun p => exclusive G d q a n ⟨v,p⟩
    push Not at r
    obtain ⟨x,m,e⟩ := r
    rw [silent G dp a m e,card_empty,Nat.add_zero]
    exact twoRows G d q a n
  push Not at v
  obtain ⟨x,m,e⟩ := v
  rw [silent G d a m e,card_empty,Nat.zero_add]
  exact twoRows G dp q a n

#print axioms pivot
#print axioms exclusive
#print axioms joint
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

noncomputable def refuge (W : Finset V) (h b u : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) (L : Finset (Finset V)) :=
  ∑ A ∈ quiet G W h b u f S L ∩ quiet G W h u b f S L,
    (support G W L (insert h A)).card

omit [Fintype V] in
theorem twoOfFour (n : X.card = 4) (m : x ∈ X) (o : y ∈ X) :
    2 ≤ (((powersetCard 3 X).filter fun A => x ∈ A) ∩
          ((powersetCard 3 X).filter fun A => y ∈ A)).card := by
  let J := powersetCard 3 X
  let H := J.filter fun A => x ∈ A
  let I := J.filter fun A => y ∈ A
  have sz : J.card = 4 := by unfold J; rw [card_powersetCard,n];rfl
  have v := (card_le_card (show H ∪ I ⊆ J from
    union_subset (filter_subset _ _) (filter_subset _ _))).trans sz.le
  have e := card_union_add_card_inter H I
  have w : H.card = 3 := threeOfFour n m
  have r : I.card = 3 := threeOfFour n o
  change 2 ≤ (H ∩ I).card
  omega

variable (d : Scene G W h b u f S L)
include d

theorem refugeBound (ok : ∀ Q ∈ L, ∃ B ∈ feasible G W Q, h ∈ B) :
    2 * L.card ≤ refuge G W h b u f S L := by
  classical
  choose! F l r using ok
  let J := quiet G W h b u f S L ∩ quiet G W h u b f S L
  let X := fun Q => (F Q).erase h
  have lower (Q) (q : Q ∈ L) : 2 ≤ (J.filter fun A => A ⊆ X Q).card := by
    obtain ⟨g,w⟩ := witnessOf G (l Q q)
    have sub : X Q ⊆ region G W h L :=
      fun _ j => mem_biUnion.mpr ⟨Q,q,erase_subset_erase h w.inside j⟩
    have n : (X Q).card = 4 := by unfold X;rw [card_erase_of_mem (r Q q),w.count]
    have dp := pivot G d
    obtain ⟨x,k,v,_⟩ := unused G w (r Q q) (outsideQ G d q) (baseEdge G d)
    obtain ⟨y,m,o,_⟩ := unused G w (r Q q) (outsideQ G dp q) (baseEdge G dp)
    apply le_trans (twoOfFour n k m)
    apply card_le_card
    intro A p
    obtain ⟨l',r'⟩ := mem_inter.mp p
    obtain ⟨a,i⟩ := mem_filter.mp l'
    obtain ⟨s,n'⟩ := mem_powersetCard.mp a
    have t := mem_powersetCard.mpr ⟨s.trans sub,n'⟩
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨t,silent G d (s.trans sub) i v⟩,
      mem_filter.mpr ⟨t,silent G dp (s.trans sub) (mem_filter.mp r').2 o⟩⟩,s⟩
  have up (A) (_ : A ∈ J) :
      (L.filter fun Q => A ⊆ X Q).card ≤ (support G W L (insert h A)).card := by
    apply card_le_card
    intro Q i
    obtain ⟨q,s⟩ := mem_filter.mp i
    exact (suppMem G).mpr ⟨q,F Q,l Q q,insert_subset (r Q q) (s.trans (erase_subset _ _))⟩
  refine le_trans ?_ (sum_le_sum up)
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  simpa [Nat.mul_comm] using sum_le_sum lower

#print axioms twoOfFour
#print axioms refugeBound
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

/-- A necessary test using geometry and the already charged triangles only.
It does not call the exact-list solver on Q. -/
def possible (W : Finset V) (h b u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (A Q : Finset V) : Prop :=
  A ⊆ common G W Q ∧ Stable G A ∧
  ¬ ((∀ x ∈ A, G.Adj x b) ∧ (∀ x ∈ A, G.Adj x u)) ∧
  (contacts G W h b u f S A).card + (contacts G W h u b f S A).card ≤ 2 ∧
  (∀ t ∈ ({b,u} : Finset V), (∀ x ∈ A, G.Adj x t) →
    coreAt G W h t A = Q ∩ common G W {h,t}) ∧
  (∀ T ∈ triangles G W, A ⊆ common G W T → (T ∩ Q).Nonempty)

noncomputable def ceilingAt (W : Finset V) (h b u : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) (L : Finset (Finset V)) (A : Finset V) := by
  classical
  exact (L.filter (possible G W h b u f S A)).card

noncomputable def ceilingSum (W : Finset V) (h b u : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) (L J : Finset (Finset V)) :=
  ∑ A ∈ J, ceilingAt G W h b u f S L A

theorem hitsEvery (w : Witness G W Q B g) (n : A.card = 3) (p : A ⊆ B)
    (t : T ∈ triangles G W) (c : A ⊆ common G W T) : (T ∩ Q).Nonempty := by
  have tc := (triangleMem G).mp t
  have m := costDistances G (costOfWitness G w) w.count T t
  have v := card_le_card (subset_inter p c)
  have a := card_sdiff_add_card_inter B (common G W T)
  have l := card_sdiff_add_card_inter T Q
  rw [w.count] at a
  rw [tc.2.2] at l
  apply card_pos.mp
  omega

variable (d : Scene G W h b u f S L)
include d

theorem admissible (q : Q ∈ support G W L (insert h A))
    (a : A ⊆ region G W h L) (n : A.card = 3) :
    possible G W h b u f S A Q := by
  obtain ⟨i,B,m,p⟩ := (suppMem G).mp q
  obtain ⟨g,w⟩ := witnessOf G m
  have tr := (d.sd Q i).1
  have ab : A ⊆ B := fun _ v => p (mem_insert_of_mem v)
  have s := ab.trans w.inside
  refine ⟨s,fun x v y r => Ink.stable G tr.1 tr.2.1 tr.2.2 d.cap _ (s v) _ (s r),
    exclusive G d q a n,joint G d q a n,?_,fun _ t => hitsEvery G w n ab t⟩
  intro t o
  rcases mem_insert.mp o with e|e
  · rw [e]
    exact fixedCore G d q a n
  rw [mem_singleton.mp e]
  exact fixedCore G (pivot G d) q a n

theorem effective (a : A ⊆ region G W h L) (n : A.card = 3) :
    (support G W L (insert h A)).card ≤ ceilingAt G W h b u f S L A := by
  classical
  apply card_le_card
  intro Q q
  exact mem_filter.mpr ⟨((suppMem G).mp q).1,admissible G d q a n⟩

theorem upper (j : J ⊆ powersetCard 3 (region G W h L)) :
    (∑ A ∈ J, (support G W L (insert h A)).card) ≤ ceilingSum G W h b u f S L J :=
  sum_le_sum fun _ i => effective G d (mem_powersetCard.mp (j i)).1 (mem_powersetCard.mp (j i)).2

#print axioms hitsEvery
#print axioms admissible
#print axioms effective
#print axioms upper
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

/-- Vertices available after deleting the opposite corner b.
For a mixed charge they lie in only the two unused inside colours. -/
noncomputable def pool (W : Finset V) (h b u : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) (i : Fin 5) (T : Finset V) := by
  classical
  exact (strip W {h,b} u f (S.erase i)).filter fun v =>
    ¬ G.Adj v b ∧ ∀ y ∈ T.erase b, G.Adj v y

variable (d : Scene G W h b u f S L)
include d
theorem sideFace (sys : System G W 5 3 P F)
    (pin : ∀ R, Target G W 3 R → b ∈ common G W R → b ∈ F R)
    (t : T ∈ charged G W (Trio.overlap G W {h,b} u f i j))
    (_inside : i ∈ S) (outside : j ∉ S)
    (m : x ∈ region G W h L) (c : x ∈ common G W T) :
    let R := (insert x T).erase b
    Target G W 3 R ∧ b ∈ F R ∧ (F R).erase b ⊆ pool G W h b u f S i T := by
  classical
  intro R
  have tr := ((chargeMem G).mp t).1
  obtain ⟨_,bt,_⟩ := endAt G d t m c
  obtain ⟨y,z,e,yo,zo,yi,zj⟩ := shape G d t m c
  have big := Turn.complete G tr c
  obtain ⟨r,bc,_⟩ := facet G sys d.cap big (mem_insert_of_mem bt)
  have yr : y ∈ R := mem_erase.mpr ⟨fun l =>
    (mem_sdiff.mp (mem_erase.mp yo).2).2 (by simp [l]),mem_insert_of_mem (by rw [e];simp)⟩
  have zr : z ∈ R := mem_erase.mpr ⟨fun l =>
    (mem_sdiff.mp (mem_erase.mp zo).2).2 (by simp [l]),mem_insert_of_mem (by rw [e];simp)⟩
  have xr : x ∈ R := mem_erase.mpr ⟨(endAt G d t m c).2.2.ne,mem_insert_self _ _⟩
  refine ⟨r,pin R r bc,?_⟩
  intro v p
  obtain ⟨ne,vf⟩ := mem_erase.mp p
  have vc := sys.inside R r vf
  have no := Ink.stable G r.1 r.2.1 r.2.2 d.cap v vc b bc
  obtain ⟨vw,adj⟩ := (commonMem G).mp vc
  have vu : v ≠ u := fun l => no (l.symm ▸ ((commonMem G).mp d.ur).2 _ (by simp : b ∈ ({h,b} : Finset V)))
  have vo : v ∈ W \ ({h,b} : Finset V) := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp vw).1,?_⟩
    intro l
    rcases mem_insert.mp l with eq|eq
    · exact no (eq.symm ▸ (baseEdge G d).symm)
    exact ne (mem_singleton.mp eq)
  have vp := mem_erase.mpr ⟨vu,vo⟩
  have vi : f v ≠ i := fun l => d.hf _ vp _ yo (adj _ yr) (l.trans yi.symm)
  have vj : f v ≠ j := fun l => d.hf _ vp _ zo (adj _ zr) (l.trans zj.symm)
  have rem := remaining G d t m c
  have vs : f v ∈ S := by
    by_contra n
    exact d.hf _ vp _ (location G d.cap d.sd d.ur d.hf d.n m).1 (adj _ xr)
      (otherColour d.n outside n vj rem.1 rem.2)
  have l := mem_erase.mpr ⟨vi,vs⟩
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨vo,fun k =>
    (mem_filter.mp k).2.elim vu (fun a => a l)⟩,no,?_⟩
  intro w j'
  exact adj _ (mem_erase.mpr ⟨(mem_erase.mp j').1,mem_insert_of_mem (mem_erase.mp j').2⟩)

theorem faceFive (sys : System G W 5 3 P F)
    (a : A ⊆ region G W h L) (n : A.card = 3)
    (t : T ∈ charged G W (Trio.overlap G W {h,b} u f i j))
    (inside : i ∈ S) (outside : j ∉ S) (c : A ⊆ common G W T) :
    5 ≤ (pool G W h b u f S i T).card := by
  obtain ⟨F',s,p⟩ := Shared.pin G sys b
  obtain ⟨x,r⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨z,v⟩ := card_pos.mp (show 0 < (A.erase x).card by rw [card_erase_of_mem r,n];decide)
  obtain ⟨ne,zr⟩ := mem_erase.mp v
  let X := (insert x T).erase b
  let Y := (insert z T).erase b
  obtain ⟨xt,bx,u'⟩ := sideFace G d s p t inside outside (a r) (c r)
  obtain ⟨zt,bz,l⟩ := sideFace G d s p t inside outside (a zr) (c zr)
  have diff : F' X ≠ F' Y := by
    intro eq
    have same : X = Y := by
      exact (recover G xt.1 (s.inside X xt) (s.proper X xt) (s.full X xt)).symm.trans
        ((congrArg (common G W) eq).trans
          (recover G zt.1 (s.inside Y zt) (s.proper Y zt) (s.full Y zt)))
    have o : z ∈ Y := mem_erase.mpr ⟨(endAt G d t (a zr) (c zr)).2.2.ne,mem_insert_self _ _⟩
    rw [← same] at o
    exact (mem_sdiff.mp ((commonMem G).mp (c zr)).1).2
      ((mem_insert.mp (mem_erase.mp o).2).resolve_left ne)
  by_contra! small
  have left := eq_of_subset_of_card_le u' (by rw [card_erase_of_mem bx,s.count X xt];omega)
  have right := eq_of_subset_of_card_le l (by rw [card_erase_of_mem bz,s.count Y zt];omega)
  have eq := congrArg (insert b) (left.trans right.symm)
  rw [insert_erase bx,insert_erase bz] at eq
  exact diff eq

#print axioms sideFace
#print axioms faceFive
end E628.Mixed

/- Erdős 628 P68. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}

variable (d : Scene G W h b u f S L)
include d

theorem anchors (rank : rk G W = 8) (all : ∀ Q ∈ L, (feasible G W Q).Nonempty) :
    ∀ Q ∈ L, ∃ B ∈ feasible G W Q, h ∈ B := by
  intro Q i
  have hc : h ∈ common G W Q ∩ ({h,b} : Finset V) := by rw [(d.sd Q i).2.2];simp
  have t := (d.sd Q i).1
  exact (exactAnchor G rank d.cap t (mem_inter.mp hc).1).mpr
    ((exactRank G rank d.cap t).mp (all Q i))

/-- Simultaneous estimates. Floor is used ONLY on the original edge. -/
theorem simultaneous (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (fl : Floor G W (common G W {h,b}).card) (big : 22 ≤ L.card) :
    504 ≤ subtotal G W {h,b} u f ∧ subtotal G W {h,b} u f ≤ score G W {h,b} u f ∧
    88 ≤ total G W h L ∧ 66 ≤ reserve G W h b u f S L ∧
    66 ≤ reserve G W h u b f S L ∧ 44 ≤ refuge G W h b u f S L ∧
    ∀ A ∈ powersetCard 3 (region G W h L),
      (support G W L (insert h A)).card ≤ ceilingAt G W h b u f S L A := by
  obtain ⟨l,r⟩ := filtered504 G rank ns d.cap d.base fl d.ur d.hf
  obtain ⟨P,F,s⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have ok := anchors G d rank (fun Q i => ⟨_, truePass G s d.cap (d.sd Q i).1⟩)
  have m := budget G ok
  have v := reserveBound G d ok
  have z := reserveBound G (pivot G d) ok
  have k := refugeBound G d ok
  exact ⟨l,r,by omega,by omega,by omega,by omega,
    fun _ i => effective G d (mem_powersetCard.mp i).1 (mem_powersetCard.mp i).2⟩

/-- Any one of the three shortfalls gives a concrete deletion. -/
theorem shortage (rank : rk G W = 8) (big : 22 ≤ L.card)
    (low : ceilingSum G W h b u f S L (powersetCard 3 (region G W h L)) ≤ 87 ∨
      ceilingSum G W h b u f S L (quiet G W h b u f S L) ≤ 65 ∨
      ceilingSum G W h b u f S L
        (quiet G W h b u f S L ∩ quiet G W h u b f S L) ≤ 43) :
    ∃ Q ∈ L, 6 ≤ rk G (W \ Q) := by
  have aq (Q) (q : Q ∈ L) : Target G W 3 Q ∧ h ∈ common G W Q := by
    have j : h ∈ common G W Q ∩ ({h,b} : Finset V) := by rw [(d.sd Q q).2.2];simp
    exact ⟨(d.sd Q q).1,(mem_inter.mp j).1⟩
  apply (alternative G rank d.cap aq big).mp
  have sub : quiet G W h b u f S L ⊆ powersetCard 3 (region G W h L) := filter_subset _ _
  rcases low with t|t|t
  · exact Or.inr ((upper G d (Subset.refl _)).trans t)
  · exact Or.inl (reserveWin G d rank big ((upper G d sub).trans t))
  left
  by_contra! all
  have w : refuge G W h b u f S L ≤ 43 := (upper G d (inter_subset_left.trans sub)).trans t
  have e := refugeBound G d (anchors G d rank all)
  omega

#print axioms anchors
#print axioms simultaneous
#print axioms shortage
end E628.Mixed

