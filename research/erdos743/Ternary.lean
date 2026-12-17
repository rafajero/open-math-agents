import ThreeSites
import Mathlib.Data.ZMod.Basic

/-!
Erdős 743 P10. Ternary certificates and simultaneous payment tests.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The auxiliary statements below concern linear systems, not the existence of a packing.
Scalars are in the field ZMod 3, independent of the Fin 3 site enumeration.
-/
namespace E743.Ternary

abbrev F := ZMod 3

variable {V I : Type} [AddCommGroup V] [Module F V]

def Lin (q : V → F) : Prop :=
  ∀ (x y : V) (t : F), q (x - t • y) = q x - t * q y

theorem normalized (q e : V → F) (K : V → Prop)
    (closed : ∀ x y : V, ∀ t : F, K x → K y → K (x - t • y))
    (hq : Lin q) (he : Lin e) (a : V) (ha : K a) (qa : q a = 1) (ea : e a = 1) :
    (∀ x, K x → e x = 0 → q x = 0) ↔ (∀ x, K x → q x = e x) := by
  constructor
  · intro h x hx
    have z := h _ (closed x a (e x) hx ha) (by rw [he, ea, mul_one, sub_self])
    rwa [hq, qa, mul_one, sub_eq_zero] at z
  · intro h x hx hz
    exact (h x hx).trans hz

theorem tripleCancel : ∀ a b : F, b ≠ 0 → a * b * b = a := by decide

theorem rowCertificate (M : I → V → F) (hm : ∀ i, Lin (M i)) (S : Finset I)
    (q : V → F) (hq : Lin q) :
    (∀ x, (∀ i ∈ S, M i x = 0) → q x = 0) ↔
      ∃ c : I → F, ∀ x, q x = ∑ i ∈ S, c i * M i x := by
  classical
  constructor
  · induction S using Finset.induction_on generalizing q with
    | empty =>
      intro h
      exact ⟨fun _ => 0, fun x => by simpa using h x (by simp)⟩
    | @insert i S hi ih =>
      intro h
      obtain ⟨b, hb⟩ : ∃ b : F, ∀ x, (∀ j ∈ S, M j x = 0) → q x = b * M i x := by
        by_cases he : ∃ a, (∀ j ∈ S, M j a = 0) ∧ M i a ≠ 0
        · obtain ⟨a, ha, ne⟩ := he
          refine ⟨q a * M i a, ?_⟩
          intro x hx
          have hz := h (x - (M i x * M i a) • a) (by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · rw [hm, tripleCancel _ _ ne, sub_self]
            · rw [hm, hx j hj, ha j hj, mul_zero, sub_zero])
          rw [hq, sub_eq_zero] at hz
          rw [hz]
          ac_rfl
        · exact ⟨0, fun x hx => by
            rw [zero_mul]
            apply h x
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · by_contra hn
              exact he ⟨x,hx,hn⟩
            · exact hx j hj⟩
      have hl : Lin (fun x => q x - b * M i x) := by
        intro x y t
        simp only [hq x y t, hm i x y t, mul_sub, mul_left_comm b t, sub_sub_sub_comm]
      obtain ⟨c, hc⟩ := ih _ hl (fun x hx => sub_eq_zero.mpr (hb x hx))
      refine ⟨Function.update c i b, fun x => ?_⟩
      rw [Finset.sum_insert hi, Function.update_self, add_comm, ← sub_eq_iff_eq_add]
      exact (hc x).trans (Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (by rintro rfl; exact hi hj)])
  · rintro ⟨c,hc⟩ x hx
    rw [hc]
    exact Finset.sum_eq_zero fun i hi => by rw [hx i hi, mul_zero]

theorem translate (E : V → F) (hE : Lin E) (q : I → V → F)
    (hq : ∀ i, Lin (q i)) (x y : V) (hy : E y ≠ 0) (h : ∀ i, q i y = 0) :
    ∃ z, E z = 0 ∧ ∀ i, q i z = q i x := by
  refine ⟨x - (E x * E y) • y, ?_, fun i => ?_⟩
  · rw [hE, tripleCancel _ _ hy, sub_self]
  · rw [hq i, h i, mul_zero, sub_zero]

theorem sign : ∀ a : F, a ≠ 0 ↔ a = 1 ∨ a = 1 + 1 := by decide

theorem plus (q : V → F) (h : Lin q) (x y : V) :
    q (x + y) = q x + q y := by simpa using h x y (-1)

theorem escapeTwo (p q : V → F) (hp : Lin p) (hq : Lin q)
    (u v : V) (hu : p u ≠ 0) (hv : q v ≠ 0) :
    ∃ x, p x ≠ 0 ∧ q x ≠ 0 := by
  by_cases h : q u = 0
  · by_cases k : p v = 0
    · exact ⟨u+v, by rwa [plus p hp,k,add_zero], by rwa [plus q hq,h,zero_add]⟩
    · exact ⟨v,k,hv⟩
  · exact ⟨u,hu,h⟩

theorem escapeThree (p q r : V → F) (hp : Lin p) (hq : Lin q) (hr : Lin r)
    (u v w : V) (hu : p u ≠ 0) (hv : q v ≠ 0) (hw : r w ≠ 0) :
    ∃ x, p x ≠ 0 ∧ q x ≠ 0 ∧ r x ≠ 0 := by
  obtain ⟨x,hx,hx'⟩ := escapeTwo p q hp hq u v hu hv
  obtain ⟨y,hy,hy'⟩ := escapeTwo p r hp hr u w hu hw
  by_cases h : r x = 0
  · by_cases k : q y = 0
    · have t : ∃ a : F, a ≠ 0 ∧ p x - a * p y ≠ 0 :=
        (by decide : ∀ b c : F, b ≠ 0 → ∃ a : F, a ≠ 0 ∧ b - a * c ≠ 0) _ _ hx
      obtain ⟨a,na,pa⟩ := t
      refine ⟨x - a • y, by rwa [hp], by simpa [hq x y a, k] using hx', ?_⟩
      rw [hr,h]
      exact (by decide : ∀ b c : F, b ≠ 0 → c ≠ 0 → 0 - b*c ≠ 0) _ _ na hy'
    · exact ⟨y,hy,k,hy'⟩
  · exact ⟨x,hx,hx',h⟩

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem grid : ∀ a b c d e f : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    (∀ i j : F, i ≠ 0 → j ≠ 0 → e-i*a-j*b=0 ∨ f-i*c-j*d=0) →
    e = 0 ∧ f = 0 ∧ a*d ≠ b*c := by decide

theorem pencil (p q r s : V → F) (hp : Lin p) (hq : Lin q) (hr : Lin r) (hs : Lin s)
    (u v w t : V) (hu : p u ≠ 0) (hv : q v ≠ 0) (hw : r w ≠ 0) (ht : s t ≠ 0)
    (h : ∀ z, p z = 0 ∨ q z = 0 ∨ r z = 0 ∨ s z = 0) :
    ∃ a b c d : F, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a*d ≠ b*c ∧
      ∀ z, r z = a * p z + b * q z ∧ s z = c * p z + d * q z := by
  obtain ⟨x,px,rx,sx⟩ := escapeThree p r s hp hr hs u w t hu hw ht
  obtain ⟨y,qy,ry,sy⟩ := escapeThree q r s hq hr hs v w t hv hw ht
  have qx := ((h x).resolve_left px).resolve_right (not_or.mpr ⟨rx,sx⟩)
  have py := (h y).resolve_right (not_or.mpr ⟨qy,not_or.mpr ⟨ry,sy⟩⟩)
  have l (z : V) (pz : p z = 0) (qz : q z = 0) :
      r z = 0 ∧ s z = 0 ∧ r x*s y ≠ r y*s x := by
    apply grid _ _ _ _ _ _ rx ry sx sy
    intro i j hi hj
    have nn : ∀ a b : F, a ≠ 0 → b ≠ 0 → 0 - a*b ≠ 0 := by decide
    have h' := h (z - i • x - j • y)
    rw [hp,hp,hq,hq,hr,hr,hs,hs,pz,qz,qx,py,mul_zero,sub_zero,mul_zero,sub_zero] at h'
    exact (h'.resolve_left (nn _ _ hi px)).resolve_left (nn _ _ hj qy)
  have h0 := l (x - (1 : F) • x) (by rw [hp,one_mul,sub_self]) (by rw [hq,one_mul,sub_self])
  have nn : ∀ a b : F, a ≠ 0 → b ≠ 0 → a*b ≠ 0 := by decide
  refine ⟨r x*p x,r y*q y,s x*p x,s y*q y,nn _ _ rx px,nn _ _ ry qy,
    nn _ _ sx px,nn _ _ sy qy,?_,?_⟩
  · intro hn
    have k := congrArg (fun b : F => b * p x * q y) hn
    apply h0.2.2
    calc
      _ = r x * s y * p x * p x * q y * q y := by rw [tripleCancel _ _ qy,tripleCancel _ _ px]
      _ = _ := by
        change r x*p x*(s y*q y)*p x*q y = r y*q y*(s x*p x)*p x*q y at k
        rw [show r x*s y*p x*p x*q y*q y = r x*p x*(s y*q y)*p x*q y by ac_rfl,k]
        rw [show r y*q y*(s x*p x)*p x*q y = r y*s x*p x*p x*q y*q y by ac_rfl,
            tripleCancel _ _ qy,tripleCancel _ _ px]
  · intro z
    have k := l (z - (p z * p x) • x - (q z * q y) • y)
      (by rw [hp,hp,py,mul_zero,sub_zero,tripleCancel _ _ px,sub_self])
      (by rw [hq,hq,qx,mul_zero,sub_zero,tripleCancel _ _ qy,sub_self])
    obtain ⟨a,b,_⟩ := k
    rw [hr,hr,sub_sub,sub_eq_zero] at a
    rw [hs,hs,sub_sub,sub_eq_zero] at b
    rw [a,b]
    constructor <;> ac_rfl

variable {G : Type} [AddCommGroup G]

def Atom (g : I → G) (S : Finset I) : Prop :=
  S.Nonempty ∧ (∑ i ∈ S, g i) = 0 ∧ ∀ T ⊂ S, T.Nonempty → (∑ i ∈ T, g i) ≠ 0

theorem atomInside (g : I → G) (c : I → F) (S : Finset I)
    (hz : (∑ i ∈ S, g i) = 0) (hn : (∑ i ∈ S, c i) ≠ 0) :
    ∃ A ⊆ S, Atom g A ∧ (∑ i ∈ A, c i) ≠ 0 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      intro h
      simp [h] at hn)
    by_cases h : Atom g S
    · exact ⟨S,Finset.Subset.refl S,h,hn⟩
    have f : ¬ ∀ T ⊂ S, T.Nonempty → (∑ i ∈ T, g i) ≠ 0 :=
      fun h' => h ⟨ne,hz,h'⟩
    push Not at f
    obtain ⟨T,ht,nT,zt⟩ := f
    by_cases hT : (∑ i ∈ T, c i) = 0
    · have u := Finset.sdiff_ssubset ht.1 nT
      obtain ⟨A,ha,k⟩ := ih _ u
        (by simpa [zt,hz] using Finset.sum_sdiff (f:=g) ht.1)
        (by rw [← Finset.sum_sdiff ht.1,hT,add_zero] at hn; exact hn)
      exact ⟨A,ha.trans u.1,k⟩
    · obtain ⟨A,ha,k⟩ := ih T ht zt hT
      exact ⟨A,ha.trans ht.1,k⟩

theorem blockExit (g : I → G) (c : I → F) :
    (∃ S : Finset I, (∑ i ∈ S, g i) = 0 ∧ (∑ i ∈ S, c i) = 2) ↔
    (∃ A, Atom g A ∧ (∑ i ∈ A, c i) = 2) ∨
    (∃ A B, Atom g A ∧ Atom g B ∧ Disjoint A B ∧
      (∑ i ∈ A, c i) = 1 ∧ (∑ i ∈ B, c i) = 1) := by
  classical
  constructor
  · rintro ⟨S,hg,hc⟩
    have split : ∀ a : F, a ≠ 0 → a ≠ 2 → a = 1 := by decide
    by_cases h : ∃ A, Atom g A ∧ (∑ i ∈ A, c i) = 2
    · exact Or.inl h
    have val : ∀ A, Atom g A → (∑ i ∈ A, c i) ≠ 0 → (∑ i ∈ A, c i) = 1 :=
      fun A ha na => split _ na (fun h2 => h ⟨A,ha,h2⟩)
    obtain ⟨A,ha,aa,na⟩ := atomInside g c S hg (by rw [hc]; decide)
    have k := val A aa na
    rw [← Finset.sum_sdiff ha,k] at hc
    obtain ⟨B,hb,ab,nb⟩ := atomInside g c (S \ A)
      (by simpa [aa.2.1,hg] using Finset.sum_sdiff (f:=g) ha)
      (fun hz => by rw [hz] at hc; exact (by decide : (0 : F)+1 ≠ 2) hc)
    exact Or.inr ⟨A,B,aa,ab,Finset.disjoint_left.mpr
      (fun _ i j => (Finset.mem_sdiff.mp (hb j)).2 i),k,val B ab nb⟩
  · rintro (⟨A,ha,h⟩|⟨A,B,ha,hb,d,a,b⟩)
    · exact ⟨A,ha.2.1,h⟩
    · exact ⟨A ∪ B,by rw [Finset.sum_union d,ha.2.1,hb.2.1,add_zero],
        by rw [Finset.sum_union d,a,b]; decide⟩

theorem rectangle (a b c d t : F) :
    t*(a-c) + t*(b-d) = t*(a-d) + t*(b-c) := by
  rw [← mul_add,← mul_add,sub_add_sub_comm,sub_add_sub_comm a d b c,add_comm c d]

theorem rigidBit : ∀ a b c d : F, a ≠ 2 → b ≠ 2 → c ≠ 2 → d ≠ 2 →
    a+d=b+c → a = b ∧ c = d ∨ a = c ∧ b = d := by decide

theorem rigid {J U : Type} [DecidableEq U] (f : I → J → U)
    (h : ∀ i k j l u, (if f i j = u then (1:F) else 0) +
      (if f k l = u then 1 else 0) = (if f i l = u then 1 else 0) +
      (if f k j = u then 1 else 0)) :
    (∀ i j l, f i j = f i l) ∨ (∀ j i k, f i j = f k j) := by
  classical
  have alt (i k : I) (j l : J) : f i j = f i l ∨ f i j = f k j := by
    by_contra! hn
    have he := h i k j l (f i j)
    rw [if_pos rfl,if_neg (Ne.symm hn.1),if_neg (Ne.symm hn.2)] at he
    split at he <;> revert he <;> decide
  by_cases hc : ∀ i j l, f i j = f i l
  · exact Or.inl hc
  push Not at hc
  obtain ⟨i,j,l,ne⟩ := hc
  have col (b : J) (k : I) : f i b = f k b := by
    by_cases t : f i b = f i j
    · exact (alt i k b l).resolve_left (fun eq => ne (t.symm.trans eq))
    · exact (alt i k b j).resolve_left t
  exact Or.inr fun b k m => (col b k).symm.trans (col b m)

/-- Check equations and a normalized demand in slope coordinates. -/
theorem commonExit [Fintype I] (g : I → G) (c : I → F)
    (h1 : (∑ i, c i) = 1)
    (h0 : (∑ i, g i) = 0) :
    (∃ s : I → F, (∀ i, s i ≠ 0) ∧
      (∑ i, if s i = 1 then g i else g i + g i) = 0 ∧
      (∑ i, s i * c i) = 0) ↔
    (∃ S : Finset I, (∑ i ∈ S, g i) = 0 ∧ (∑ i ∈ S, c i) = 2) := by
  classical
  have key (s : I → F) (hs : ∀ i, s i ≠ 0) :
      ((∑ i, if s i = 1 then g i else g i + g i) = 0 ∧
       (∑ i, s i * c i) = 0) ↔
      ((∑ i ∈ Finset.univ.filter (fun i => s i ≠ 1), g i) = 0 ∧
       (∑ i ∈ Finset.univ.filter (fun i => s i ≠ 1), c i) = 2) := by
    have v (i : I) : (if s i = 1 then g i else g i + g i) =
        g i + (if s i ≠ 1 then g i else 0) := by by_cases h : s i = 1 <;> simp [h]
    have w (i : I) : s i * c i = c i + (if s i ≠ 1 then c i else 0) := by
      rcases (sign _).mp (hs i) with h|h
      · simp [h]
      · rw [if_pos (by rw [h]; decide),h,add_mul,one_mul]
    simp only [v,w,Finset.sum_filter,Finset.sum_add_distrib,h0,h1,zero_add]
    exact and_congr_right fun _ => (by decide : ∀ a : F, 1+a=0 ↔ a=2) _
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨_,(key s hs).mp h⟩
  · rintro ⟨S,h⟩
    let s : I → F := fun i => if i ∈ S then 2 else 1
    have hs (i : I) : s i ≠ 0 := by unfold s; split <;> decide
    refine ⟨s,hs,(key s hs).mpr ?_⟩
    have t : Finset.univ.filter (fun i => s i ≠ 1) = S := by
      ext i
      by_cases h' : i ∈ S <;> simp [s,h',show (2:F) ≠ 1 by decide]
    rwa [t]

/-- A residual endpoint together with a donor site and a mobile leaf.
All donor tokens and all payer tokens are forced to their respective single colours.
The diagonal in a rectangle is already separated by row injectivity. -/
theorem anchored {J : Type} (A : I → F) (B : J → F) (u : F) (i : I) (j : J)
    (da : ∀ d, A d ≠ u) (db : ∀ b, B b ≠ u)
    (ab : ∀ d b, A d ≠ B b) :
    (∀ d, A d = A i) ∧ (∀ b, B b = B j) ∧ u + A i + B j = 0 := by
  have tri : ∀ a b c : F, b ≠ a → c ≠ a → b ≠ c → a+b+c = 0 := by decide
  have H (d : I) (b : J) := tri u (A d) (B b) (da d) (db b) (ab d b)
  exact ⟨fun d => add_left_cancel (add_right_cancel ((H d j).trans (H i j).symm)),
    fun b => add_left_cancel ((H i b).trans (H i j).symm),H i j⟩

set_option synthInstance.maxSize 4096 in
/-- A donor can meet one of two mobile leaves in a second row
iff its image differs from the missing site of that row. -/
theorem twoTips : ∀ a b c d : F, a ≠ b → a ≠ c → b ≠ c →
    (d = b ∨ d = c ↔ d ≠ a) := by decide

/-- The rank test on arbitrary generating families, including zero-sum atoms. -/
theorem generatorTest {J : Type} (v : J → V) (p q : V → F) (hp : Lin p) (hq : Lin q)
    (span : ∀ R : V → Prop, (∀ j, R (v j)) →
      (∀ x y : V, ∀ t : F, R x → R y → R (x - t • y)) → ∀ x, R x) :
    (∀ j, p (v j) = q (v j)) ↔ ∀ x, p x = q x := by
  refine ⟨fun h => span (fun x => p x = q x) h ?_, fun h j => h (v j)⟩
  intro x y t hx hy
  rw [hp,hq,hx,hy]

end E743.Ternary

namespace E743.Ternary

set_option synthInstance.maxSize 8192 in
theorem mirrorBit : ∀ a b c d : F, a ≠ 2 → b ≠ 2 → c ≠ 2 → d ≠ 2 →
    a+c=b+d → a ≠ b → c=b ∧ d=a := by decide

/-- Opposite denominators when two distinct sites are donors against the last site. -/
theorem mirrorEquation (a b c d t : F) :
    t*(a-c) + (-(t))*(b-c) = t*(a-d) + (-(t))*(b-d) := by
  rw [neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg,← mul_sub,← mul_sub,
    sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]

/-- Distinct labels on one side force the other side to swap the two labels.
This compares two sites within one fixed partition, not two partitions. -/
theorem mirror {U : Type} [DecidableEq U] (a b c d : U)
    (h : ∀ u, (if a = u then (1 : F) else 0) + (if c = u then 1 else 0) =
      (if b = u then 1 else 0) + (if d = u then 1 else 0))
    (ne : a ≠ b) : c = b ∧ d = a := by
  constructor
  · have k := h b
    rw [if_neg ne,if_pos rfl] at k
    by_contra hn
    rw [if_neg hn] at k
    split at k <;> revert k <;> decide
  · have k := h a
    rw [if_pos rfl,if_neg (Ne.symm ne)] at k
    by_contra hn
    rw [if_neg hn] at k
    split at k <;> revert k <;> decide
end E743.Ternary

namespace E743.Ternary
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 4000 in
theorem edgeEquation : ∀ a b c u v : F,
    ((a+u)+(b-v)+c = 0 ∧ a+u ≠ c) ↔ (v-u=a+b+c ∧ u ≠ c-a) := by decide

theorem component : ∀ a b c : F,
    (∃ x : F, x ≠ a ∧ x ≠ b ∧ x ≠ c) ↔ (a=b ∨ a=c ∨ b=c) := by decide

/-- If the test on every generator agrees, the two images must agree on
every zero-sum set. Apply with the difference of the two normalized demands. -/
theorem allBlocks {I G : Type} [AddCommGroup G] (g : I → G) (c : I → F)
    (h : ∀ A, Atom g A → (∑ i ∈ A, c i) = 0)
    (S : Finset I) (z : (∑ i ∈ S, g i) = 0) : (∑ i ∈ S, c i) = 0 := by
  by_contra hn
  obtain ⟨A,_,ha,ne⟩ := atomInside g c S z hn
  exact ne (h A ha)

end E743.Ternary

/-!
Application and independent reproduction of the finite obstructions.

Fix p and mobile leaves w,z of one row i. For d a donor at p, compare d(p)
with i(p). If they differ in one legal colouring then d(p) equals i(w) or
i(z), which pays by i. The converse is exact. If the difference does not
kill the kernel of the slope map, translate the identity. Otherwise, it
induces a functional on slopes, zero on the all-ones vector. Extend it to
the coordinate space. By allBlocks a single minimal zero-sum indicator
suffices whenever a solution exists. Thus one can test every donor against
all rows with both tips without testing covers one at a time.

For all occupied p, fix the same graph on rows, joining the owners of wv
and zv for each v outside w,z. For v=p reverse the edge when using the
internal triangle. Add the holder edge if both w,z have holders. In a row
write the colours of p,w,z as g,g+s,g-s. An edge from i to j with p-token k
has s(j)-s(i)=g(i)+g(j)+g(k), s(i) != g(k)-g(i) by edgeEquation.
Here k owns pv for ordinary v, wz for the internal edge, and is the holder
of p on the holder edge. Thus cycle equations use one underlying graph.
Only the direction at p and labels change. Each component has one additive
constant left, subject to the forbidden values above and nonzero slopes.
For just two holders include their separate inequality.

Finite data below: [edge rows, marks], null = unmarked gap. K13 and K15.
Colour every token in each row on X by a permutation of X. Test external
and internal triangles and holders as in ThreeSites.lean. Include identity.
In A take X = [7,10,12], identify row 0 site 7 and row 10 site 10.
Normalize one difference per triangle, then merge identical functionals
on the kernel. Order triangles by rows, increasing external vertex, internal,
then holders. Retain first representatives. There are 15 coordinates.
The active minimal binary supports as little-endian masks are 17040,13920,
15584. They meet pairwise and have empty total intersection.
In B take X = [0,1,12]. Donors at 12 (rows 2,5,9) avoid payers at 0
(rows 6,9,10) for every legal colouring. Two legal row permutations below
give different directions of variation. Other pairs in X can pay.
In C no successful X uses one residual endpoint and two different sites
of nonauxiliary mobile leaves. There are 29 successful X without that rule.
These are local obstructions only. All examples have favourable triples.
A
[[[2,7]],[[0,4],[4,8]],[[9,12],[0,9],[5,9]],[[2,11],[3,9],[1,9],[9,11]],[[6,10],[1,6],[7,8],[6,7],[8,12]],[[10,11],[0,7],[7,11],[0,8],[3,11],[1,8]],[[3,8],[4,10],[11,12],[4,11],[1,11],[0,3],[0,10]],[[10,12],[5,12],[5,7],[3,6],[6,9],[6,8],[2,9],[2,10]],[[2,12],[1,12],[2,3],[0,1],[4,6],[3,4],[5,8],[0,5],[5,10]],[[4,7],[3,7],[2,5],[2,8],[6,12],[5,6],[8,10],[1,10],[1,4],[0,6]],[[9,10],[1,7],[7,9],[1,3],[3,12],[2,4],[0,2],[4,5],[0,12],[8,9],[5,11]],[[0,11],[4,12],[7,12],[1,2],[1,5],[8,11],[6,11],[2,6],[4,9],[3,10],[7,10],[3,5]]]
[null,4,5,2,12,1,8,7,6,3,11,9]
B
[[[4,5]],[[1,9],[1,7]],[[6,12],[8,12],[10,12]],[[4,12],[3,12],[3,8],[3,10]],[[2,6],[2,11],[0,6],[2,9],[0,10]],[[7,12],[5,11],[5,12],[4,11],[9,12],[0,4]],[[8,11],[1,11],[0,2],[1,2],[2,7],[8,10],[9,10]],[[0,1],[0,9],[5,9],[3,11],[3,4],[3,7],[4,8],[1,8]],[[5,7],[0,7],[5,10],[0,8],[1,3],[1,10],[6,9],[6,11],[6,8]],[[4,9],[8,9],[2,5],[0,12],[4,10],[2,12],[6,7],[7,10],[5,6],[11,12]],[[3,9],[5,8],[3,5],[7,8],[7,11],[1,6],[6,10],[1,4],[10,11],[0,3],[2,4]],[[2,8],[1,5],[0,5],[4,6],[4,7],[2,10],[2,3],[3,6],[1,12],[9,11],[0,11],[7,9]]]
[null,1,6,4,10,0,9,5,3,8,2,12]
[1, 2, 0, 0, 1, 2, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 0]
[1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0]
C
[[[10,14]],[[5,7],[1,7]],[[6,9],[3,9],[2,9]],[[7,10],[5,12],[7,12],[6,12]],[[3,11],[6,11],[6,13],[4,11],[8,13]],[[3,14],[9,11],[1,9],[5,9],[2,14],[2,11]],[[1,11],[7,14],[7,8],[4,8],[5,11],[5,14],[3,8]],[[1,4],[1,8],[6,10],[0,10],[2,12],[4,6],[3,12],[8,12]],[[2,10],[0,2],[10,13],[5,6],[12,13],[4,12],[1,12],[3,6],[0,3]],[[2,4],[2,5],[13,14],[0,1],[0,6],[0,5],[4,9],[9,12],[11,12],[11,13]],[[6,7],[1,10],[3,10],[1,14],[3,5],[4,5],[2,7],[7,13],[0,11],[0,14],[4,13]],[[1,6],[1,3],[10,12],[8,10],[0,4],[0,9],[4,14],[9,13],[12,14],[5,8],[3,13],[2,8]],[[4,7],[5,10],[10,11],[0,13],[0,8],[1,5],[7,9],[9,14],[3,7],[6,14],[2,6],[1,2],[8,11]],[[1,13],[9,10],[4,10],[0,12],[0,7],[6,8],[8,9],[7,11],[5,13],[2,3],[2,13],[11,14],[8,14],[3,4]]]
[null,7,9,10,8,3,1,0,5,14,11,6,13,12]
-/
