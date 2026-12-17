import Ternary

/-!
Erdős 743, P11. Local elimination and gluing across a one-dimensional interface.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
These are auxiliary theorems. No existence assertion for arbitrary trees.
-/
namespace E743.Poles
open E743.Ternary
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def tri (x y z : F) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem missing : ∀ a b c : F, tri a b c ↔ a ≠ b ∧ c = -(a+b) := by
  unfold tri
  decide

theorem recover (a b c d w z p : F) :
    tri a b w ∧ tri c d z ∧ tri w z p ↔
    a ≠ b ∧ c ≠ d ∧ a+b ≠ c+d ∧ w = -(a+b) ∧ z = -(c+d) ∧ p = a+b+(c+d) := by
  simp only [missing]
  constructor
  · rintro ⟨⟨ab,rfl⟩,⟨cd,rfl⟩,ne,rfl⟩
    exact ⟨ab,cd,fun e => ne (congrArg Neg.neg e),rfl,rfl,by simp [add_comm]⟩
  · rintro ⟨ab,cd,ne,rfl,rfl,rfl⟩
    exact ⟨⟨ab,rfl⟩,⟨cd,rfl⟩,fun e => ne (neg_injective e),by simp [add_comm]⟩

theorem six (a b c d e f w z p u : F)
    (ha : tri a b w) (hc : tri c d z) (hr : tri w z p) (hu : tri e f u) :
    (u = w ∨ u = z) ↔ a+b+(c+d)+(e+f) ≠ 0 := by
  obtain ⟨_,_,_,_,_,r⟩ := (recover a b c d w z p).mp ⟨ha,hc,hr⟩
  obtain ⟨wz,wp,zp⟩ := hr
  rw [twoTips p w z u (Ne.symm wp) (Ne.symm zp) wz, r, (missing _ _ _).mp hu |>.2,
    ne_eq, ne_eq, eq_comm, eq_neg_iff_add_eq_zero]

theorem loop : ∀ a b s : F, (s-s=a+a+b) ↔ a=b := by decide

theorem sat : ∀ a b : F, (∃ t : F, t ≠ 0 ∧ t ≠ a ∧ t ≠ b) ↔
    a*b*(a-b)=0 := by decide

theorem cubic {I : Type} (v : I → F) (i : I) (hi : v i = 0) :
    (∃ t, ∀ j, t ≠ v j) ↔ ∀ j k, v j*v k*(v j-v k)=0 := by
  constructor
  · rintro ⟨t,h⟩ j k
    exact (sat _ _).mp ⟨t,hi ▸ h i,h j,h k⟩
  · intro h
    by_cases hn : ∃ j, v j = 1
    · obtain ⟨j,hj⟩ := hn
      refine ⟨2,fun k hk => ?_⟩
      have r := h j k
      rw [hj,← hk] at r
      exact (by decide : (1:F)*2*(1-2) ≠ 0) r
    · exact ⟨1,fun k hk => hn ⟨k,hk.symm⟩⟩

theorem collapse : ∀ a b c t : F, a+b+c=0 → t ≠ a → t ≠ b → t ≠ c →
    a=b ∧ b=c := by decide

theorem equalityBranch : ∀ a b c : F,
    (∃ t : F, t ≠ a ∧ t ≠ b ∧ t ≠ c) ↔ a=b ∨ b=c ∨ a=c := by decide

theorem onSlice : ∀ a b : F, a*b*(a-b) ≠ 0 ↔
    (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) := by decide

theorem reverseSign : ∀ a b x y : F, b ≠ 0 →
    (a=b → x+y=0) → (a= -b → x-y=0) → (a=0 → x=0) →
    x = -(y*b)*a := by decide

/-- A linear functional annihilating compatible pairs factors through the interface
on the two homogeneous local solution sets. The two span assumptions lift it. -/
theorem glue {X Y : Type} (A : X → Prop) (B : Y → Prop)
    (a u : X → F) (b v : Y → F)
    (xa : X) (yb : Y) (ha : A xa) (hb : B yb) (aa : a xa = 1) (bb : b yb = 1)
    (sx : ∀ c : F, (∀ x, A x → u x = c*a x) → ∀ x, u x = c*a x)
    (sy : ∀ c : F, (∀ y, B y → v y = c*b y) → ∀ y, v y = c*b y)
    (hz : ∀ x, A x → a x=0 → u x=0) (hw : ∀ y, B y → b y=0 → v y=0)
    (pos : ∀ x y, A x → B y → a x=b y → u x+v y=0)
    (neg : ∀ x y, A x → B y → a x= -b y → u x-v y=0) :
    ∀ x y, a x=b y → u x+v y=0 := by
  have l := sx (-(v yb*b yb)) (fun x hx =>
    reverseSign _ _ _ _ (by rw [bb];decide) (pos x yb hx hb) (neg x yb hx hb) (hz x hx))
  have r := sy (-(u xa*a xa)) (fun y hy =>
    reverseSign _ _ _ _ (by rw [aa];decide)
     (fun h => (add_comm _ _).trans (pos xa y ha hy h.symm))
     (fun h => sub_eq_zero.mpr (sub_eq_zero.mp (neg xa y ha hy (by rw [h,neg_neg]))).symm)
     (hw y hy))
  intro x y eq
  rw [l x,r y,aa,bb,mul_one,mul_one,l xa,aa,bb,mul_one,mul_one,neg_neg,eq,neg_mul,neg_add_cancel]

def ok (a b c u v : F) : Prop := u ≠ 0 ∧ v ≠ 0 ∧ tri (a+u) (b-v) c

theorem monochrome : ∀ a c u v : F, ok a a c u v ↔
    c = a ∧ u = v ∧ u ≠ 0 := by
  unfold ok tri
  decide

theorem boundary : ∀ a b c u v : F, a ≠ b → (ok a b c u v ↔
    u = (if c=b then a-b else b-a) ∧ v = (if c=a then a-b else b-a)) := by
  unfold ok tri
  decide

theorem binary : ∀ a b c u v : F, a ≠ 2 → b ≠ 2 → c ≠ 2 → ok a b c u v →
    ((u=1+a ∧ v=1+b ∧ c=a) ∨ (u= -(1+a) ∧ v= -(1+b) ∧ c=b)) := by
  unfold ok tri
  decide

theorem solveEdge : ∀ a b c u : F,
    ok a b c u (u+(a+b+c)) ↔ u ≠ 0 ∧ u ≠ c-a ∧ u+(a+b+c) ≠ 0 := by
  unfold ok tri
  decide

theorem chain (a b c d e u v w : F) :
    ok a b c u v ∧ ok b d e v w ↔
    v = u+(a+b+c) ∧ w = v+(b+d+e) ∧ u ≠ 0 ∧ u ≠ c-a ∧ v ≠ 0 ∧ v ≠ e-b ∧ w ≠ 0 := by
  have step : ∀ i j k r s : F, ok i j k r s ↔
      s=r+(i+j+k) ∧ r ≠ 0 ∧ r ≠ k-i ∧ s ≠ 0 := by
    unfold ok tri
    decide
  rw [step,step]
  exact ⟨fun ⟨⟨l,x,y,z⟩,r,t,k,h⟩ => ⟨l,r,x,y,z,k,h⟩,
    fun ⟨l,r,x,y,z,k,h⟩ => ⟨⟨l,x,y,z⟩,r,z,k,h⟩⟩

theorem twoAxes : ∀ a b : F, a = b ∨ a = 0 ∨ b = 0 ∨ a = -b := by decide

theorem binaryPerm : ∀ a u : F, a ≠ 2 → u ≠ 0 →
    ((u=1+a ∧ a+u=1-a ∧ a-u=2) ∨ (u= -(1+a) ∧ a+u=2 ∧ a-u=1-a)) := by decide

theorem fourRays : ∀ x y : F,
    (∃ t : F, t ≠ 0 ∧ t ≠ x ∧ t ≠ y) →
    (∃ t : F, t ≠ 0 ∧ t ≠ x ∧ t ≠ y-x) →
    (∃ t : F, t ≠ 0 ∧ t ≠ y ∧ t ≠ x-y) → x = y := by decide

theorem lossNat (v t k a b : ℕ) (hv : v = a+k) (ht : t = b+k) :
    a-b = v-t := by omega

theorem demand (t f s h u : ℕ) (hs : h ≤ s) (hu : s+u=(t+f)*h) :
    (t+2)*(s-h)+2*h+u = (t+1)*s+f*h := by
  rw [Nat.mul_sub,Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul]
  rw [Nat.add_mul] at hu
  have := Nat.mul_le_mul_left t hs
  omega

/-- Fibre count for a choice of representatives of the image.
Take P = V or P = V intersect the inverse image of H(U). -/
theorem cardinal {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (P : X → Prop) (B : Y → Prop) (K : X → Prop) (h : X → Y)
    (cl : ∀ x z, P x → P z → P (x-z))
    (plus : ∀ x z, P x → K z → P (x+z))
    (ker : ∀ z, K z ↔ P z ∧ h z = 0)
    (sub : ∀ x z, h (x-z) = h x - h z)
    (add : ∀ x z, h (x+z) = h x + h z)
    (into : ∀ x, P x → B (h x)) (s : {y // B y} → X)
    (sel : ∀ y, P (s y)) (sec : ∀ y, h (s y) = y.val)
    [Fintype {x // P x}] [Fintype {y // B y}] [Fintype {z // K z}] :
    Fintype.card {x // P x} = Fintype.card {y // B y} * Fintype.card {z // K z} := by
  let f : {x // P x} → {y // B y} := fun x => ⟨h x.val,into _ x.property⟩
  let e : {x // P x} ≃ {y // B y} × {z // K z} := {
    toFun := fun x => (f x, ⟨x.val-s (f x), (ker _).mpr
      ⟨cl _ _ x.property (sel _),by rw [sub,sec]; exact sub_self _⟩⟩)
    invFun := fun q => ⟨s q.1+q.2.val,plus _ _ (sel _) q.2.property⟩
    left_inv := fun x => Subtype.ext (add_sub_cancel _ _)
    right_inv := by
      rintro ⟨y,z⟩
      have r : f ⟨s y + z.val,plus _ _ (sel _) z.property⟩ = y :=
        Subtype.ext (show h (s y+z.val) = y.val by
          rw [add,sec,((ker _).mp z.property).2,add_zero])
      apply Prod.ext
      · exact r
      · apply Subtype.ext
        change s y + z.val - s (f ⟨_,_⟩) = z.val
        rw [r,add_sub_cancel_left] }
  exact (Fintype.card_congr e).trans (Fintype.card_prod _ _)

theorem preimage {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (h : X → Y) (U V : X → Prop) (incl : ∀ z, U z → V z)
    (cl : ∀ x z, V x → V z → V (x-z))
    (sub : ∀ x z, h (x-z) = h x - h z)
    (add : ∀ x z, h (x+z) = h x + h z) (x : X) (hx : V x) :
    (∃ u, U u ∧ h u = h x) ↔ ∃ u k, U u ∧ V k ∧ h k = 0 ∧ x = u+k := by
  constructor
  · rintro ⟨u,hu,eq⟩
    exact ⟨u,x-u,hu,cl _ _ hx (incl _ hu),by rw [sub,eq,sub_self],(add_sub_cancel _ _).symm⟩
  · rintro ⟨u,k,hu,_,hk,rfl⟩
    exact ⟨u,hu,by rw [add,hk,add_zero]⟩

/-- A difference anywhere on the union suffices, even if the sets overlap. -/
theorem payment {I : Type} (D L : I → Prop) (g w z : I → F)
    (d i : I) (hd : D d) (hi : L i) (h : ∀ j, L j → tri (g j) (w j) (z j))
    (x y : I) (hx : D x ∨ L x) (hy : D y ∨ L y) (hne : g x ≠ g y) :
    ∃ r t, D r ∧ L t ∧ r ≠ t ∧ (g r = w t ∨ g r = z t) := by
  by_contra no
  have cross : ∀ r t, D r → L t → g r = g t := by
    intro r t hr ht
    by_contra ne
    obtain ⟨a,b,c⟩ := h t ht
    exact no ⟨r,t,hr,ht,fun e => ne (congrArg g e),(twoTips _ _ _ _ a b c).mpr ne⟩
  have same : ∀ r, D r ∨ L r → g r = g i := by
    intro r hr
    rcases hr with hr | hr
    · exact cross r i hr hi
    · exact (cross d r hd hr).symm.trans (cross d i hd hi)
  exact hne ((same x hx).trans (same y hy).symm)

theorem projected (v t k a b : ℕ) (hv : 3^v = 3^a * 3^k) (ht : 3^t = 3^b * 3^k) :
    a-b = v-t := by
  rw [← pow_add] at hv ht
  exact lossNat v t k a b (Nat.pow_right_injective (by decide : 1 < 3) hv)
    (Nat.pow_right_injective (by decide : 1 < 3) ht)

end E743.Poles
