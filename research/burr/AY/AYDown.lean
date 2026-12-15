import AYLoose
namespace BurrP1.Twin.Spine.Rebook
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach
variable {s C : ℕ}
omit [Fintype V] [DecidableRel A] in
theorem forbid (b : Loose A f s r p w) (lex : Optimal A f s C r p w)
    (h : Down A f w (p i) n) (j : Fin c) (gap : i.val+1<j.val) (lim : j.val≤n+1)
    (cheap : f (p i)≤C) (small : n<r.val) : ¬ A (p j) (p i) := by
  intro edge
  obtain ⟨Q,top,po,st,step,sep⟩ := h
  let k : Fin c := ⟨j.val-1,by omega⟩
  have kv : k.val+1=j.val := by dsimp [k];omega
  let z (l : ℕ) := n-k.val+l
  have mx : Q (z k.val)=p i := by dsimp [z];rwa [show n-k.val+k.val=n by omega]
  apply replaceBelow b lex k j (by omega) kv (fun l => Q (z l))
  · intro l hl;exact po _ (by dsimp [z];omega)
  · intro l t h1 h2;exact st _ _ (by dsimp [z];omega) (by dsimp [z];omega)
  · intro l hl;exact step (z l) (by dsimp [z];omega)
  · intro l hl;exact sep _ (by dsimp [z];omega)
  · rwa [mx]
  · rwa [mx]
  rw [mx];exact b.mono i k (by omega)

omit [Fintype V] [DecidableRel A] in
theorem along (b : Loose A f s r p w) (o : Fin c) (oz : o.val=0)
    (base : Down A f w (p o) n) (i : Fin c) : Down A f w (p i) (n+i.val) := by
  induction h : i.val generalizing i with
  | zero => rw [show i=o by omega];exact base
  | succ k ih =>
    let j : Fin c := ⟨k,by omega⟩
    have v : j.val=k := rfl
    exact prepend (b.path j i (by omega)) (b.mono j i (by omega)) (b.sep i) (ih j v)

omit [Fintype V] [DecidableRel A] in
theorem longest (good : Wide.Good A f) (b : Loose A f s r p w) (i : Fin c) :
    ∃ L, Down A f w (p i) L ∧ i.val≤L ∧ L<f (p i) ∧ f (p i)≤L+f w ∧
      (∀ n, Down A f w (p i) n → n≤L) ∧
      (L=i.val → ∀ o : Fin c, o.val=0 → f (p o)=1) := by
  let o : Fin c := ⟨0,by have := i.isLt;omega⟩
  have hi := along b o rfl (Prefix.zeroDown (b.pos o) (b.sep o)) i
  rw [Nat.zero_add] at hi
  let S := (range (f (p i))).filter (Down A f w (p i))
  have mem (n) (h : Down A f w (p i) n) : n∈S :=
    mem_filter.mpr ⟨mem_range.mpr (Prefix.boundDown h),h⟩
  obtain ⟨L,hl,mx⟩ := S.exists_max_image id ⟨_,mem _ hi⟩
  have maxd (n) (h : Down A f w (p i) n) : n≤L := mx n (mem _ h)
  have dl := (mem_filter.mp hl).2
  refine ⟨L,dl,maxd _ hi,Prefix.boundDown dl,?_,maxd,?_⟩
  · by_contra! h
    have := maxd (f (p i)-f w) (Prefix.above good b.wp (b.sep i) (by omega))
    omega
  intro eq z hz
  have := b.pos z
  by_contra n
  obtain ⟨y,ed,po,lt,sep⟩ := Notch.lower good (p z) w (by omega)
  have := maxd _ (along b z hz (prepend ed lt (b.sep z) (Prefix.zeroDown po sep)) i)
  omega

#print axioms forbid
#print axioms along
#print axioms longest

end BurrP1.Twin.Spine.Rebook
