import ArmBound
namespace BurrP1.Twin.Spine.Arm
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d m s L : ℕ}

-- Doubled loss in the number of available predecessors.
def charge (r j : Fin c) : ℕ :=
  if j.val=0 then r.val+2 else
  min (Jump.loss r.val j.val) (if j=r then c-(j.val+2) else c-j.val)

def weight (r : Fin c) : Wide.Base c → ℕ := Sum.elim (charge r) (fun _ => r.val+2)

set_option maxHeartbeats 1800000 in
theorem outside (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r K : Fin c) (len : c=r.val+1+L) (pos : 0 < K.val) (arm : 0 < L)
    (budget : c+d=m+2) (p : Fin c → V) (w : V) (branch : A (p r) w)
    (cnt : 2*m+3 ≤ 2*(inc A univ (p K) \ prefixSet K p).card+r.val+K.val+L) :
    2*d ≤ 2*(inc A univ (p K) \ insert w (univ.image p)).card+
      (if K=r then c-(K.val+2) else c-K.val) := by
  let D := univ.filter fun i : Fin c => K.val < i.val
  let U := inc A univ (p K) \ insert w (univ.image p)
  let T := if K=r then (∅ : Finset V) else {w}
  have dc : D.image Fin.val ⊆ Ico (K.val+1) c := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact mem_Ico.mpr ⟨(mem_filter.mp hj).2,j.isLt⟩
  have ct := card_le_card dc
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at ct
  have cd : (D.image p).card ≤ D.card := card_image_le
  have sub : inc A univ (p K) \ prefixSet K p ⊆ (U ∪ D.image p) ∪ T := by
    intro v hv
    obtain ⟨mem,out⟩ := mem_sdiff.mp hv
    by_cases b : v ∈ insert w (univ.image p)
    · rcases mem_insert.mp b with e|e
      · subst v
        by_cases k : K=r
        · subst K;exact False.elim (ori _ _ branch (mem_filter.mp mem).2)
        exact mem_union_right _ (by simp [T,k])
      obtain ⟨j,hj,rfl⟩ := mem_image.mp e
      have l : K.val < j.val := by
        by_contra! no
        exact out (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,no⟩,rfl⟩)
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,l⟩,rfl⟩))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem,b⟩))
  have sum := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le U (D.image p)
  change 2*d ≤ 2*U.card+_
  split
  next eq => have t : T.card=0 := by simp [T,eq]
             omega
  next ne => have t : T.card=1 := by simp [T,ne]
             omega
#print axioms outside

set_option maxHeartbeats 2400000 in
theorem lists (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (pos : 0 < r.val) (more : r.val+1<c)
    (budget : c+d=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, c+r.val-1 ≤ f v) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ j, p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      ∀ x : Wide.Base c, 2*d ≤
        2*(inc A univ (Sum.elim p (fun _ => w) x) \ insert w (univ.image p)).card+weight r x := by
  let L := c-(r.val+1)
  have len : c=r.val+1+L := by unfold L;omega
  obtain ⟨p,w,gi,sep,path,br,wp,wh,ceil,positive,mono,pi,back⟩ := ranked A r len pos (by omega) f ok reach
  let B := insert w (univ.image p)
  have fit (i) : 0 < f (p i) ∧ f (p i) ≤ c+r.val-1 := ⟨positive i,by have := ceil i;omega⟩
  have sz : B.card ≤ c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
  have bhi : ∀ x ∈ B, 0 < f x ∧ f x < c+r.val := by
    intro x hx
    rcases mem_insert.mp hx with e|e
    · subst x;omega
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    have := fit i;omega
  have coarse (x) (mem : x ∈ B) : 2*d ≤ 2*(inc A univ x \ B).card+r.val+2 :=
    by simpa using Jump.reserve A ori f ok.safe B sz (capPool f p w pi fit) bhi x mem (a:=0) (d:=d) (by omega)
  have incl (j) : p j ∈ univ.image p := mem_image_of_mem p (mem_univ j)
  refine ⟨p,w,gi,sep,path,br,?_⟩
  rintro (j|v)
  · change 2*d ≤ 2*(inc A univ (p j) \ B).card+charge r j
    have lo := coarse (p j) (mem_insert_of_mem (incl j))
    unfold charge
    split
    · omega
    next nz =>
      have fine := outside A ori r j len (by omega) (by omega) budget p w br
        (interior A ori r j (by omega) (by omega) f ok p ceil positive mono path pi back)
      have other : 2*d ≤ 2*(inc A univ (p j) \ B).card+Jump.loss r.val j.val := by
        by_cases sm : j.val < 2
        · rw [Jump.loss,if_pos sm];omega
        let y : Fin c := ⟨j.val-1,by omega⟩
        let z : Fin c := ⟨j.val-2,by omega⟩
        have Y : y.val+1=j.val := by dsimp [y];omega
        have Z : z.val+1=y.val := by dsimp [z,y];omega
        have full := Jump.inside A ori f ok.safe p pi fit (p j) (p y) (p z) w
          (incl j) (incl y) (incl z) (path _ _ Y)
          (mono z y (by omega)) (mono y j (by omega)) (a:=0) (d:=d) (by omega)
        rw [Jump.loss,if_neg sm]
        by_cases piv : j.val=r.val
        · rw [if_pos piv]
          have ew : A (p j) w := by rw [show j=r from Fin.ext piv];exact br
          have up : 2*(0+d)+2 ≤ 2*(inc A univ (p j) \ B).card+r.val := full.2 ew
          omega
        rw [if_neg piv]
        simpa only [Nat.zero_add] using full.1
      unfold B at other ⊢
      omega
  change 2*d ≤ 2*(inc A univ w \ B).card+(r.val+2)
  have := coarse w (mem_insert_self _ _)
  omega
#print axioms lists
end BurrP1.Twin.Spine.Arm
