import DriftGap
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide Jump
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s c a d l : ℕ}


-- A full list at i covers all requests in any Hall set meeting i.
-- The other lists may spend the number of requests at i.
def Span (r i a d l : ℕ) : Prop :=
  loss r i ≤ 1 ∨
  (0<a ∧ d+loss r i/2 ≤ a ∧ r+(d+loss r i/2-1) ≤ i+2*l+2) ∨
  (Room (loss r i) a d ∧ r+(a+2*d) ≤ i+2*l+2)

set_option maxHeartbeats 3300000 in
include ori in
theorem anchor (r i : Fin c) (hr : 2 ≤ r.val) (ri : r.val ≤ i.val)
    (size : c=i.val+1+a) (support : r.val+1 ≤ 2*l) (cost : Span r.val i.val a d l)
    (budget : c+d ≤ m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, (c+a+2*d)+r.val-1 ≤ f v) :
    ∃ (p : Fin c → V) (w : V) (T : Finset V), Function.Injective p ∧ (∀ j, p j ≠ w) ∧
      (∀ j k, j.val+1=k.val → A (p k) (p j)) ∧ A (p r) w ∧
      (∀ j, p j ∈ T) ∧ w ∈ T ∧
      d ≤ (inc A univ (p i) \ T).card ∧
      ∀ x ∈ T, d ≤ (inc A univ x \ T).card+l := by
  let n := c+a+2*d
  let R : Fin n := ⟨r.val,by unfold n;omega⟩
  obtain ⟨g,w,gi,sep,path,branch,rank,fw,tw,mono,_⟩ := forkTrace A ok.path R (show 0 < r.val by omega) reach
  change f w < 2*r.val at tw
  have inj : Function.Injective g := Function.Injective.of_comp gi
  let h := fun j : Fin (i.val+1) => (⟨j.val,by unfold n;omega⟩ : Fin n)
  let u := g ∘ h
  let B := insert w (univ.image u)
  let t : Fin n := ⟨i.val,by unfold n;omega⟩
  have fit (j : Fin (i.val+1)) : 0 < f (u j) ∧ f (u j) ≤ i.val+1+r.val-1 := by
    obtain ⟨b,k,_⟩ := rank (h j)
    exact ⟨b, k.trans (by change j.val+r.val ≤ _;omega)⟩
  have ui : Function.Injective (f ∘ u) := by
    intro j k b
    exact Fin.ext (congrArg (@Fin.val n) (gi (show (f ∘ g) (h j)=(f ∘ g) (h k) from b)))
  have sz : B.card ≤ i.val+1+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin (i.val+1))).card ≤ i.val+1)) _)
  have bhi : ∀ x ∈ B, 0 < f x ∧ f x < i.val+1+r.val := by
    intro x hx
    rcases mem_insert.mp hx with e|e
    · subst x;omega
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    have := fit j;omega
  have mem (j : Fin n) (l : j.val ≤ i.val) : g j ∈ B :=
    mem_insert_of_mem (mem_image.mpr ⟨⟨j.val,by omega⟩,mem_univ _,rfl⟩)
  have supply (j : Fin n) (jl : j.val ≤ i.val) :
      2*(a+d) ≤ 2*(inc A univ (g j) \ B).card + loss r.val j.val := by
    by_cases lo : j.val < 2
    · rw [loss,if_pos lo,← Nat.add_assoc]
      exact reserve A ori f ok.safe B sz (capPool f u w ui fit) bhi (g j) (mem j jl)
        (a:=a) (d:=d) (by omega)
    let y : Fin n := ⟨j.val-1,by omega⟩
    let z : Fin n := ⟨j.val-2,by omega⟩
    have incl (v : Fin n) (b : v.val ≤ i.val) : g v ∈ univ.image u :=
      mem_image.mpr ⟨⟨v.val,by omega⟩,mem_univ _,rfl⟩
    have Y : y.val+1=j.val := by dsimp [y];omega
    have Z : z.val+1=y.val := by dsimp [z,y];omega
    have full := inside A ori f ok.safe u ui fit (g j) (g y) (g z) w
      (incl j jl) (incl y (by omega)) (incl z (by omega)) (path _ _ Y)
      (mono z y (by omega)) (mono y j (by omega)) (a:=a) (d:=d) (by omega)
    rw [loss,if_neg lo]
    by_cases br : j.val=r.val
    · rw [if_pos br]
      have ew : A (g j) w := by rw [show j=R from Fin.ext br];exact branch
      have up : 2*(a+d)+2 ≤ 2*(inc A univ (g j) \ B).card+r.val := full.2 ew
      omega
    rw [if_neg br]
    exact full.1
  let Q (v : ℕ) : Fin n := if k : i.val+1+v<n then ⟨i.val+1+v,k⟩ else t
  let q := g ∘ Q
  have qv (v) (l : v < 2*a+2*d) : (Q v).val=i.val+1+v := by
    have b : i.val+1+v<n := by unfold n;omega
    simp [Q,b]
  have qfree (v) (l : v < 2*a+2*d) : q v ∉ B := by
    intro hit
    rcases mem_insert.mp hit with e|e
    · exact sep _ e
    obtain ⟨j,_,e⟩ := mem_image.mp e
    have e' : j.val=(Q v).val := congrArg Fin.val (inj (show g (h j) = g (Q v) from e))
    have := qv v l
    omega
  have qinj (v z) (l : v < 2*a+2*d) (b : z < 2*a+2*d) (e : q v=q z) : v=z := by
    have : (Q v).val=(Q z).val := congrArg Fin.val (inj e)
    rw [qv v l,qv z b] at this;omega
  have pick : ∃ b ≤ a+2*d, (0<a → A (q b) (g t)) ∧
      d ≤ (inc A univ (g t) \ (B ∪ (Ico b (b+a)).image q)).card ∧ r.val+b ≤ i.val+2*l+2 := by
    have st (ha : 0<a) : A (q 0) (g t) := path t (Q 0) (by rw [qv _ (by omega)])
    have all := supply t le_rfl
    change 2*(a+d) ≤ 2*(inc A univ (g t) \ B).card+loss r.val i.val at all
    rcases cost with lo|⟨pos,fit,dist⟩|⟨room,dist⟩
    · refine ⟨0,by omega,st,?_,by omega⟩
      have sub : inc A univ (g t) \ B ⊆ (inc A univ (g t) \ (B ∪ (Ico 0 (0+a)).image q)) ∪
          (Ico 0 (0+a)).image q := by
        intro x hx
        obtain ⟨v,k⟩ := mem_sdiff.mp hx
        by_cases h : x ∈ (Ico 0 (0+a)).image q
        · exact mem_union_right _ h
        exact mem_union_left _ (mem_sdiff.mpr ⟨v,fun e => (mem_union.mp e).elim k h⟩)
      have := (card_le_card sub).trans (card_union_le _ _)
      have ub : ((Ico 0 (0+a)).image q).card ≤ a := card_image_le.trans (by rw [Nat.card_Ico];omega)
      omega
    · obtain ⟨b,lim,e,slots⟩ := Drift.choose A B (g t) q pos fit (st pos)
        (fun v _ => qfree v (by omega)) (fun v z _ _ => qinj v z (by omega) (by omega)) (by omega)
      exact ⟨b,by omega,fun _ => e,slots,by omega⟩
    obtain ⟨b,lim,e,slots⟩ := Jump.choose A B (g t) q room st qfree qinj all
    exact ⟨b,lim,e,slots,by omega⟩
  obtain ⟨b,cap,link,free,dist⟩ := pick
  let jmp (j : Fin c) : Fin n := ⟨if j.val ≤ i.val then j.val else j.val+b,by unfold n;split <;> omega⟩
  have sm (j : Fin c) (v : j.val ≤ i.val) : (jmp j).val=j.val := if_pos v
  have lg (j : Fin c) (v : i.val < j.val) : (jmp j).val=j.val+b := if_neg (by omega)
  have jt : jmp i=t := Fin.ext (sm i le_rfl)
  let T := B ∪ (Ico b (b+a)).image q
  refine ⟨g ∘ jmp,w,T,inj.comp ?_,fun j => sep _,?_,?_,?_,mem_union_left _ (mem_insert_self _ _),
    by simpa only [Function.comp_apply,jt] using free,
    ?_⟩
  · intro j k e
    have eq := congrArg Fin.val e
    simp only [jmp] at eq
    apply Fin.ext;split_ifs at eq <;> omega
  · intro j k e
    by_cases v : j=i
    · subst j
      have eq : jmp k=Q b := Fin.ext (by rw [lg k (by omega),qv _ (by omega)];omega)
      simp only [Function.comp_apply,jt,eq]
      exact link (by omega)
    apply path
    have ne : j.val ≠ i.val := fun h' => v (Fin.ext h')
    simp only [jmp];split_ifs <;> omega
  · have e : jmp r=R := Fin.ext (sm r ri)
    simpa only [Function.comp_apply,e] using branch
  case refine_4 =>
    intro j
    by_cases l : j.val ≤ i.val
    · exact mem_union_left _ (mem _ ((sm j l).le.trans l))
    let v := j.val+b-(i.val+1)
    have eq : Q v=jmp j := Fin.ext (by rw [qv _ (by unfold v;omega),lg j (by omega)];unfold v;omega)
    exact mem_union_right _ (mem_image.mpr ⟨v,mem_Ico.mpr (by unfold v;omega),congrArg g eq⟩)
  let W := (Ico b (b+a)).image q
  have ws : W.card ≤ a := card_image_le.trans (by rw [Nat.card_Ico];omega)
  have hi : ∀ x ∈ W, 0 < f x ∧ f x < c+r.val+b := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have := mem_Ico.mp hv
    have bd := rank (Q v)
    rw [qv _ (by omega), show R.val=r.val from rfl] at bd
    exact ⟨bd.1,bd.2.1.trans_lt (by omega)⟩
  have wi : Set.InjOn f W := by
    intro x hx y hy eq
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact congrArg g (gi (show (f ∘ g) (Q v)=(f ∘ g) (Q z) from eq))
  exact gap A ori f ok.safe B W sz ws (capPool f u w ui fit) bhi hi wi size budget support dist
#print axioms anchor
end BurrP1.Twin.Spine.Drift
