import ShortSide
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   A five-colouring obstruction sharpens P34. -/
namespace E628.Fourteen
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R : Finset V} {z : V}

/-- If only seven vertices remain outside the neighbourhood of z,
a full five-colour palette on that neighbourhood cannot extend to R-z. -/
theorem obstruction (h : Rich G R 6) (thin : Thin G R)
    (zr : z ∈ R) (size : R.card ≤ 13) (small : (R \ nb G R z).card ≤ 7)
    (f : V → Fin 5) (hf : TihanySeparator.Proper G (R.erase z) f)
    (all : ∀ i, ∃ x ∈ R, G.Adj z x ∧ f x = i) : False := by
  obtain ⟨s,sr,sz,zs,dis⟩ := remote G h thin zr size small
  obtain ⟨y,yr,zy,fy⟩ := all (f s)
  have ys : y ≠ s := fun e => zs (e ▸ zy)
  obtain ⟨b,hb,yb⟩ := (h s sr).2 y yr ys
  obtain ⟨br,sb⟩ := (nbMem G).mp hb
  have bz : b ≠ z := fun e => zs (e ▸ sb.symm)
  have off := hf s (mem_erase.mpr ⟨sz,sr⟩) b (mem_erase.mpr ⟨bz,br⟩) sb
  obtain ⟨x,xr,zx,fx⟩ := all (f b)
  have xb : ¬ G.Adj x b := fun e => hf x (mem_erase.mpr ⟨zx.ne.symm,xr⟩)
    b (mem_erase.mpr ⟨bz,br⟩) e fx
  let T := R \ nb G R z
  have st : s ∈ T := mem_sdiff.mpr ⟨sr,fun e => zs ((nbMem G).mp e).2⟩
  have bt : b ∈ T.erase s := mem_erase.mpr ⟨sb.ne.symm,mem_sdiff.mpr
    ⟨br,fun e => disjoint_left.mp dis e hb⟩⟩
  have few : ((T.erase s).erase b).card ≤ 5 := by
    rw [card_erase_of_mem bt,card_erase_of_mem st]
    change T.card ≤ 7 at small
    omega
  have inc : ∀ w ∈ R, G.Adj z w → ¬ G.Adj w b →
      nb G R w ⊆ (T.erase s).erase b := by
    intro w wr zw wb p hp
    have wp := ((nbMem G).mp hp).2
    have ps : p ≠ s := by
      rintro rfl
      exact disjoint_left.mp dis ((nbMem G).mpr ⟨wr,zw⟩) ((nbMem G).mpr ⟨wr,wp.symm⟩)
    exact mem_erase.mpr ⟨fun e => wb (e ▸ wp),mem_erase.mpr ⟨ps,
      mem_sdiff.mpr ⟨included G hp,fun e => disjoint_left.mp (apart G thin zr wr zw) e hp⟩⟩⟩
  have eq := ShortSide.unique G h xr yr (inc x xr zx xb) (inc y yr zy yb) few
  exact off (fy.symm.trans ((congrArg f eq.symm).trans fx))

/-- Finset form of the handshaking identity, for the local nb interface. -/
theorem parity (S : Finset V) : ∃ n : ℕ, ∑ x ∈ S, (nb G S x).card = n + n := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨n,hn⟩ := ih
    have base : nb G (insert x S) x = nb G S x := by
      ext v
      rw [nbMem,nbMem,mem_insert]
      by_cases e : v = x
      · simp [e]
      simp [e]
    have per (v : V) : (nb G (insert x S) v).card =
        (nb G S v).card + if G.Adj x v then 1 else 0 := by
      by_cases a : G.Adj x v
      · have eq : nb G (insert x S) v = insert x (nb G S v) := by
          ext y
          rw [nbMem,mem_insert,mem_insert,nbMem]
          by_cases e : y = x
          · simp [e,a.symm]
          simp [e]
        rw [eq,card_insert_of_notMem (fun h => hx (included G h)),if_pos a]
      · have eq : nb G (insert x S) v = nb G S v := by
          ext y
          rw [nbMem,nbMem,mem_insert]
          by_cases e : y = x
          · have b : ¬ G.Adj v x := fun r => a r.symm
            simp [e,b]
          simp [e]
        rw [eq,if_neg a,add_zero]
    refine ⟨n + (nb G S x).card,?_⟩
    rw [sum_insert hx,base,sum_congr rfl (fun v _ => per v),sum_add_distrib,hn,
      ← sum_filter,sum_const,smul_eq_mul,mul_one]
    have q : S.filter (fun v => G.Adj x v) = nb G S x := by
      ext v
      rw [mem_filter,nbMem]
    rw [q]
    omega

theorem size (h : Rich G R 6) (thin : Thin G R) (ne : R.Nonempty)
    (palette : ∀ z ∈ R, ∃ f : V → Fin 5, TihanySeparator.Proper G (R.erase z) f ∧
      ∀ i, ∃ x ∈ R, G.Adj z x ∧ f x = i) : 14 ≤ R.card := by
  by_contra! sm
  have all : ∀ z ∈ R, (nb G R z).card = 5 ∧ R.card = 13 := by
    intro z zr
    obtain ⟨f,hf,p⟩ := palette z zr
    have l : 7 < (R \ nb G R z).card := lt_of_not_ge
      (fun s => obstruction G h thin zr (by omega) s f hf p)
    rw [card_sdiff_of_subset (included G)] at l
    have d := (h z zr).1
    omega
  obtain ⟨v,vr⟩ := ne
  obtain ⟨m,hm⟩ := parity G R
  rw [sum_congr rfl (fun x hx => (all x hx).1),sum_const,smul_eq_mul,(all v vr).2] at hm
  omega

variable [Fintype V] {W K : Finset V}

theorem bound (rank : rk G W = 8)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ne : (common G W K).Nonempty)
    (bad : ∀ z ∈ common G W K, rk G (W \ insert z K) < 6) :
    14 ≤ (common G W K).card := by
  have h := commonRich G (a:=6) (b:=3) (by omega) kw ck (by omega) bad
  apply size G h (noTriangle G (b:=3) kw ck (by omega) cap) ne
  intro z zr
  have low := bad z zr
  rw [← PinnedEdge.remove] at low
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G (k:=5) (by decide) univ (S:=(W \ K).erase z)
    (by rw [card_univ,Fintype.card_fin];change rk G _ ≤ 5;omega)
  have sub : (common G W K).erase z ⊆ (W \ K).erase z :=
    fun _ i => mem_erase.mpr ⟨(mem_erase.mp i).1,((commonMem G).mp (mem_erase.mp i).2).1⟩
  exact ⟨f,fun _ i _ j => hf _ (sub i) _ (sub j),AllCores.force G rank kw ck two zr hf⟩

theorem success (rank : rk G W = 8)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ne : (common G W K).Nonempty) (sm : (common G W K).card ≤ 13) :
    ∃ z ∈ common G W K, 6 ≤ rk G (W \ insert z K) := by
  by_contra! bad
  have l := bound G rank cap kw ck two ne bad
  omega
#print axioms obstruction
#print axioms parity
#print axioms size
#print axioms bound
#print axioms success
end E628.Fourteen
