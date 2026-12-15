import AVLex
import NineStair
namespace BurrP1.Twin.Spine.Prefix
open Finset SimpleGraph Wide Notch Tier Reach Nine
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L j q R M s : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f g : V → ℕ} {w : V} {P : ℕ → V}
variable {r i top : Fin c} {u : Fin d → Wide.Base c} {y z : Fin d} {p : Fin c → V}
set_option maxHeartbeats 4400000

omit [DecidableRel A] in
theorem uptoTip (good : Wide.Good A f) {x : V} (ne : x≠w) (small : f x ≤ f w) (len : n<f x) :
    Down A f w x n := by
  obtain ⟨Q,t,rank,step⟩ := traceRank _ _ _ _ (valid good) (f x-1) x (by omega)
  let z (j : ℕ) := f x-1-n+j
  have bound (j) (hj : j≤n) : f (Q (z j))=z j+1 := rank _ (by dsimp [z];omega)
  refine ⟨fun j => Q (z j),by dsimp [z];rw [show f x-1-n+n=f x-1 by omega,t],?_,?_,?_,?_⟩
  · intro i h;rw [bound i h];omega
  · intro i j u v;rw [bound i (by omega),bound j v];dsimp [z];omega
  · intro j h;exact step (z j) (by dsimp [z];omega)
  intro j h eq
  dsimp only at eq
  have hlt : j<n := by
    by_contra notlt
    apply ne
    rwa [show j=n by omega,show z n=f x-1 by dsimp [z];omega,t] at eq
  have := bound _ h;rw [eq] at this;dsimp [z] at this;omega

omit [Fintype V] [DecidableRel A] in
theorem forbid (b : Frame A f r p w) (lex : Optimal A f r p w)
    (h : Down A f w (p i) n) (j : Fin c) (gap : i.val+1<j.val) (lim : j.val≤n+1)
    (small : n<r.val) : ¬ A (p j) (p i) := by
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
  rw [mx];exact b.mono i k (by omega)

#print axioms uptoTip
#print axioms forbid

omit [Fintype V] [DecidableRel A] in
theorem zeroDown {x : V} (po : 0<f x) (ne : x≠w) : Down A f w x 0 :=
  ⟨fun _ => x,rfl,fun _ _ => po,by intros;omega,by intros;omega,fun _ _ => ne⟩

omit [Fintype V] [DecidableRel A] in
theorem above (good : Wide.Good A f) (pw : 0<f w) {x : V} (ne : x≠w)
    (e : f x=f w+n) : Down A f w x n := by
  induction n generalizing x with
  | zero => exact zeroDown (by omega) ne
  | succ n ih =>
    by_cases h : n=0
    · subst n
      obtain ⟨y,ed,po,lt,sep⟩ := Notch.lower good x w (by omega)
      exact prepend ed lt ne (zeroDown po sep)
    obtain ⟨y,ed,hy⟩ := (good x (by omega)).1
    exact prepend ed (by omega : f y<f x) ne (ih (by rintro rfl;omega) (by omega))

omit [Fintype V] [DecidableRel A] in
theorem along (b : Frame A f r p w) (o : Fin c) (oz : o.val=0)
    (base : Down A f w (p o) n) (i : Fin c) : Down A f w (p i) (n+i.val) := by
  induction h : i.val generalizing i with
  | zero => rw [show i=o by omega];exact base
  | succ k ih =>
    let j : Fin c := ⟨k,by omega⟩
    have v : j.val=k := rfl
    exact prepend (b.path j i (by omega)) (b.mono j i (by omega)) (b.sep i) (ih j v)

omit [Fintype V] [DecidableRel A] in
theorem boundDown {x : V} (h : Down A f w x n) : n<f x := by
  obtain ⟨Q,top,po,st,_,_⟩ := h
  have h1 := Descent.gap (f:=fun k => f (Q k)) st 0 n (by omega) le_rfl
  have := po 0 (by omega)
  rw [top] at h1
  omega

omit [Fintype V] [DecidableRel A] in
theorem longest (good : Wide.Good A f) (b : Frame A f r p w) (i : Fin c) :
    ∃ L, Down A f w (p i) L ∧ i.val≤L ∧ L<f (p i) ∧ f (p i)≤L+f w ∧
      (∀ n, Down A f w (p i) n → n≤L) ∧
      (L=i.val → ∀ o : Fin c, o.val=0 → f (p o)=1) := by
  let o : Fin c := ⟨0,by have := i.isLt;omega⟩
  have hi := along b o rfl (zeroDown (b.pos o) (b.sep o)) i
  rw [Nat.zero_add] at hi
  let S := (range (f (p i))).filter (Down A f w (p i))
  have mem (n) (h : Down A f w (p i) n) : n∈S :=
    mem_filter.mpr ⟨mem_range.mpr (boundDown h),h⟩
  obtain ⟨L,hl,mx⟩ := S.exists_max_image id ⟨_,mem _ hi⟩
  have maxd (n) (h : Down A f w (p i) n) : n≤L := mx n (mem _ h)
  have dl := (mem_filter.mp hl).2
  refine ⟨L,dl,maxd _ hi,boundDown dl,?_,maxd,?_⟩
  · by_contra! h
    have := maxd (f (p i)-f w) (above good b.wp (b.sep i) (by omega))
    omega
  intro eq z hz
  have := b.pos z
  by_contra n
  obtain ⟨y,ed,po,lt,sep⟩ := Notch.lower good (p z) w (by omega)
  have := maxd _ (along b z hz (prepend ed lt (b.sep z) (zeroDown po sep)) i)
  omega
#print axioms zeroDown
#print axioms above
#print axioms along
#print axioms boundDown
#print axioms longest
end BurrP1.Twin.Spine.Prefix
