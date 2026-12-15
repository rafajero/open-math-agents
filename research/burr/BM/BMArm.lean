import BMList
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

omit [DecidableRel A] in
/-- O braço inferior novo ocupa postos consecutivos em [3,r+3].
A ponta baixa e todo o trecho do pivô à origem ficam fora dessa faixa. -/
theorem rebranch {v z : V} (fr : Loose A f s r p w) (hr : 4≤r.val)
    (br : A (p r) v) (vp : 0<f v) (vl : f v≤2) (high : ∀ i, r.val+3<f (p i))
    (good : PairStage.Good A f) (exit : A (p r) z)
    (zl : r.val+2≤f z) (zh : f z≤r.val+3) :
    ∃ q, Loose A f s r q v ∧ (∀ i : Fin c, r.val≤ i.val → q i=p i) ∧
      (∀ i : Fin c, i.val<r.val → f (q i)=f z-r.val+i.val+1) ∧
      (∀ i, 2<f (q i)) := by
  obtain ⟨l,lz,lr,la⟩ :=
    traceRank _ _ _ _ (PairStage.rankValid good) (f z-1) z (by omega)
  let q (i : Fin c) := if i.val<r.val then l (f z-r.val+i.val) else p i
  have lo (i : Fin c) (h : i.val<r.val) : f (q i)=f z-r.val+i.val+1 := by
    unfold q
    rw [if_pos h,lr _ (by omega)]
  have hi (i : Fin c) (h : r.val≤ i.val) : q i=p i := if_neg (by omega)
  have top (i : Fin c) (h : r.val≤ i.val) : r.val+3<f (q i) := by rw [hi i h];exact high i
  have positive (i : Fin c) : 2<f (q i) := by
    rcases lt_or_ge i.val r.val with h|h
    · have := lo i h;omega
    have := top i h;omega
  refine ⟨q,⟨vp,by omega,?_,fun i => by have := positive i;omega,?_,?_,?_,?_⟩,hi,lo,positive⟩
  · intro i
    rcases lt_or_ge i.val r.val with h|h
    · have := lo i h;have := fr.cap i;have := high i;omega
    rw [hi i h];exact fr.cap i
  · intro i j ij
    rcases lt_or_ge j.val r.val with h|h
    · rw [lo i (by omega),lo j h];omega
    rcases lt_or_ge i.val r.val with g|g
    · have := top j h;rw [lo i g];omega
    rw [hi i g,hi j h];exact fr.mono _ _ ij
  · intro i e
    have := positive i;rw [e] at this;omega
  · intro i j ij
    rcases lt_or_ge i.val r.val with h|h
    · rcases lt_or_ge j.val r.val with g|g
      · unfold q
        rw [if_pos h,if_pos g,←ij,←Nat.add_assoc]
        exact la _ (by omega)
      rw [show j=r from Fin.ext (by omega),hi r le_rfl]
      unfold q
      rw [if_pos h,show f z-r.val+i.val=f z-1 by omega,lz]
      exact exit
    rw [hi i h,hi j (by omega)];exact fr.path _ _ ij
  rw [hi r le_rfl];exact br

#print axioms rebranch

/-- Aplicar a cobrança de listas aos dois braços força cada entrada
do pivô a vir do trecho comum, estritamente acima do pivô. -/
theorem upperOnly {v z : V} (ori : ∀ x y,A x y → ¬ A y x)
    (rich : PairStage.Full A m f) (bd : c+d=m+2)
    (fr : Loose A f s r p w) (cost : r.val+s<c) (room : r.val+1<c)
    (hr : 4≤r.val) (tt : (tips u).card=t) (one : Cross.Single r u)
    (mc : ArcBand.copies u r=1) (unit : d=t+2) (no : ¬Trio.FitsHere A r u)
    (br : A (p r) v) (vp : 0<f v) (vl : f v≤2) (high : ∀ i, r.val+3<f (p i))
    (good : PairStage.Good A f) (exit : A (p r) z)
    (zl : r.val+2≤f z) (zh : f z≤r.val+3) :
    ∀ y, A y (p r) → ∃ i : Fin c, r.val< i.val ∧ p i=y := by
  obtain ⟨q,alt,hi,lo,pos⟩ := rebranch fr hr br vp vl high good exit zl zh
  intro y edge
  obtain ⟨i,iy⟩ := noExternal ori rich bd fr cost room hr tt one mc unit no br vp vl
    (fun i => by have := high i;omega) y edge
  obtain ⟨j,jy⟩ := noExternal ori rich bd alt cost room hr tt one mc unit no alt.br vp vl pos
    y (by rw [hi r le_rfl];exact edge)
  have above : r.val≤ j.val := by
    by_contra! below
    have h := high i
    rw [iy,←jy,lo j below] at h
    omega
  rw [hi j above] at jy
  refine ⟨j,?_,jy⟩
  rcases above.eq_or_lt with eq|lt
  · rw [←Fin.ext eq] at jy
    rw [←jy] at edge
    exact False.elim (ori _ _ edge edge)
  exact lt

#print axioms upperOnly

end BurrP1.Twin.Spine.Packing
