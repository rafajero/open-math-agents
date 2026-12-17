import Marked

/-!
# Erdős 743 P6. A one-edge colour and a moving vacancy.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Local graph and matching statements only. No global packing assertion.
-/
namespace E743.Slide
open Finset
open scoped Classical
variable {I V : Type} [DecidableEq I] [DecidableEq V]

-- Neighbour sets of the embedded rows. Marks are on individual rows.
structure Move (N : I → V → Finset V) (P : I → V → Prop) (r i : I) (y w z : V) : Prop where
  diff : i ≠ r
  yw : y ≠ w
  zy : z ≠ y
  zw : z ≠ w
  symm : ∀ j u v, u ∈ N j v ↔ v ∈ N j u
  cover : ∀ u v, u ≠ v → ∃! j, u ∈ N j v
  leaf : N i y = {z}
  absent : N i w = ∅
  unit : N r w = {z}
  miss : N r y = ∅
  larger : 1 < (N i z).card
  free : ∀ j, j = i ∨ j = r → ¬ P j y ∧ ¬ P j w

variable {N : I → V → Finset V} {P : I → V → Prop} {r i : I} {y w z : V}
def perm (r i : I) (y w : V) (j : I) : Equiv.Perm V :=
  if j = i ∨ j = r then Equiv.swap y w else Equiv.refl _

def nextN (N : I → V → Finset V) (r i : I) (y w : V) (j : I) (v : V) :=
  (N j (perm r i y w j v)).image (perm r i y w j)

def flip (r i : I) (y w v : V) : Equiv.Perm I :=
  if v = y ∨ v = w then Equiv.swap i r else Equiv.refl _

noncomputable def mobile (N : I → V → Finset V) (P : I → V → Prop) (j : I) (v : V) :=
  (N j v).filter (fun u => (N j u).card = 1 ∧ ¬ P j u)

theorem twice (r i : I) (y w : V) (j : I) (v : V) :
    perm r i y w j (perm r i y w j v) = v := by
  unfold perm; split <;> simp

theorem degree (j : I) (v : V) :
    (nextN N r i y w j v).card = (N j (perm r i y w j v)).card :=
  card_image_of_injective _ (perm r i y w j).injective

namespace Move
variable (h : Move N P r i y w z)
include h
theorem marks (j : I) (v : V) : P j (perm r i y w j v) ↔ P j v := by
  unfold perm; split
  next a =>
    obtain ⟨l,t⟩ := h.free j a
    by_cases b : v = y
    · simp [b,l,t]
    by_cases c : v = w
    · simp [c,l,t]
    rw [Equiv.swap_apply_of_ne_of_ne b c]
  rfl

theorem labels (j : I) (v : V) :
    (nextN N r i y w j v).card = (N (flip r i y w v j) v).card ∧
    (P (flip r i y w v j) v ↔ P j v) := by
  rw [degree]
  have b := h.free i (Or.inl rfl)
  have c := h.free r (Or.inr rfl)
  by_cases a : v = y ∨ v = w
  · by_cases d : j = i ∨ j = r
    · rcases d with rfl|rfl <;> rcases a with rfl|rfl <;>
        simp [perm,flip,h.leaf,h.absent,h.unit,h.miss,b.1,b.2,c.1,c.2]
    rw [flip, if_pos a, Equiv.swap_apply_of_ne_of_ne (not_or.mp d).1 (not_or.mp d).2]
    simp [perm,d]
  rw [flip,if_neg a]
  unfold perm; split
  · rw [Equiv.swap_apply_of_ne_of_ne (not_or.mp a).1 (not_or.mp a).2]; simp
  simp

theorem movable (j : I) (v : V) (jr : j ≠ r) :
    (mobile (nextN N r i y w) P j v).card = (mobile N P j v).card := by
  let e := perm r i y w j
  have im : mobile (nextN N r i y w) P j v = (mobile N P j (e v)).image e := by
    ext u
    rw [mobile,mem_filter,nextN,mem_image,mem_image]
    simp only [mobile,mem_filter,nextN]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,a,b⟩
      rw [card_image_of_injective _ (perm r i y w j).injective,twice] at a
      exact ⟨x,⟨hx,a,fun p => b ((h.marks j x).mpr p)⟩,rfl⟩
    rintro ⟨x,⟨hx,a,b⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_,fun p => b ((h.marks j x).mp p)⟩
    unfold e; rw [card_image_of_injective _ (perm r i y w j).injective,twice,a]
  rw [im,card_image_of_injective _ e.injective]
  by_cases a : j = i
  · subst j
    have empty : mobile N P i y = ∅ := by
      have t : (N i z).card ≠ 1 := (h.larger).ne'
      simp [mobile,h.leaf,t]
    have vac : mobile N P i w = ∅ := by simp [mobile,h.absent]
    by_cases l : v = y
    · simp [l,e,perm,vac,empty]
    by_cases t : v = w
    · simp [t,e,perm,vac,empty]
    simp [e,perm,Equiv.swap_apply_of_ne_of_ne l t]
  simp [e,perm,a,jr]

theorem owner (u v : V) (ne : u ≠ v) :
    ∃! j, u ∈ nextN N r i y w j v := by
  have sw (j : I) : u ∈ nextN N r i y w j v ↔
      perm r i y w j u ∈ N j (perm r i y w j v) := by
    rw [nextN,mem_image]
    constructor
    · rintro ⟨a,p,rfl⟩; rwa [twice]
    exact fun p => ⟨_,p,twice ..⟩
  have pair (a b : V) :
      (∃ j, (j = i ∨ j = r) ∧ a ∈ N j b) ↔
      (∃ j, (j = i ∨ j = r) ∧ Equiv.swap y w a ∈ N j (Equiv.swap y w b)) := by
    have cut (t : V) : (t ∈ N i y ∨ t ∈ N r y) ↔ t = z := by simp [h.leaf,h.miss]
    have cut' (t : V) : (t ∈ N i w ∨ t ∈ N r w) ↔ t = z := by simp [h.absent,h.unit]
    have fix : Equiv.swap y w z = z := Equiv.swap_apply_of_ne_of_ne h.zy h.zw
    have f (x : V) : Equiv.swap y w x = z ↔ x = z := by
      exact ⟨fun e => (Equiv.swap y w).injective (e.trans fix.symm), by rintro rfl; exact fix⟩
    simp only [or_and_right, exists_or, exists_eq_left]
    by_cases q : b = y
    · rw [q,Equiv.swap_apply_left,cut,cut',f]
    by_cases p : b = w
    · rw [p,Equiv.swap_apply_right,cut',cut,f]
    rw [Equiv.swap_apply_of_ne_of_ne q p]
    by_cases l : a = y
    · rw [l,Equiv.swap_apply_left,h.symm i w,h.symm r w,h.symm i y,h.symm r y,cut,cut']
    by_cases t : a = w
    · rw [t,Equiv.swap_apply_right,h.symm i w,h.symm r w,h.symm i y,h.symm r y,cut,cut']
    rw [Equiv.swap_apply_of_ne_of_ne l t]
  let e := Equiv.swap y w
  obtain ⟨a,ha,ua⟩ := h.cover u v ne
  obtain ⟨b,hb,ub⟩ := h.cover (e u) (e v) (e.injective.ne ne)
  have iff : (a = i ∨ a = r) ↔ (b = i ∨ b = r) := by
    constructor
    · intro l; obtain ⟨j,q,s⟩ := (pair u v).mp ⟨a,l,ha⟩; rwa [← ub j s]
    intro l; obtain ⟨j,q,s⟩ := (pair u v).mpr ⟨b,l,hb⟩; rwa [← ua j s]
  by_cases l : a = i ∨ a = r
  · refine ⟨b,(sw b).mpr (by simpa only [perm,if_pos (iff.mp l)] using hb),?_⟩
    intro j hj; rw [sw,perm] at hj
    split at hj
    · exact ub j hj
    next f => exact (f ((ua j hj).symm ▸ l)).elim
  refine ⟨a,(sw a).mpr (by rw [perm,if_neg l]; exact ha),?_⟩
  intro j hj; rw [sw,perm] at hj
  split at hj
  next f => exact (l (iff.mpr ((ub j hj) ▸ f))).elim
  exact ua j hj
end Move
end E743.Slide
namespace E743.Slide
open Finset
open scoped Classical
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {N : I → V → Finset V} {P : I → V → Prop} {r i : I} {y w z : V}

/-- Exact sum at v for a specified donor, with marks fixed. -/
def Pay (N : I → V → Finset V) (P : I → V → Prop) (v : V) (d : I) (a : ℕ) :=
  ∃ B : Finset I, (∀ j ∈ B, ¬ P j v) ∧
    (∑ j ∈ B, (N j v).card) = a + if d ∈ B then 1 else 0

def Good (N : I → V → Finset V) (P : I → V → Prop) (v : V) (a : ℕ) :=
  ∃ d, (N d v).card = 1 ∧ ¬ P d v ∧ Pay N P v d a

def Direct (N : I → V → Finset V) (P : I → V → Prop) (r : I) (v : V) (a : ℕ) :=
  ∃ d, d ≠ r ∧ 1 < (N d v).card ∧ (mobile N P d v).Nonempty ∧ Pay N P v d a

omit [DecidableEq V] in
theorem substitute {v : V} {a : ℕ} (h : Good N P v a) (d : I) (hd : 1 < (N d v).card) :
    Pay N P v d a := by
  obtain ⟨u,k,f,B,p,t⟩ := h
  have ne : d ≠ u := by rintro rfl; omega
  let C := B.erase u
  have out : u ∉ C := notMem_erase _ _
  have ok : ∀ j ∈ C, ¬ P j v := fun j hj => p j (mem_of_mem_erase hj)
  have eq : ∑ j ∈ C, (N j v).card = a := by
    by_cases e : u ∈ B
    · rw [if_pos e] at t
      have q := sum_erase_add _ (fun j => (N j v).card) e
      unfold C; omega
    simpa [C,erase_eq_of_notMem e,e] using t
  by_cases l : d ∈ C
  · refine ⟨insert u C,?_,?_⟩
    · intro j hj; rcases mem_insert.mp hj with rfl|g
      · exact f
      exact ok j g
    rw [sum_insert out,eq,k,if_pos (mem_insert_of_mem l),add_comm]
  exact ⟨C,ok,by simp [eq,l]⟩

omit [DecidableEq V] in
theorem exchange {N' : I → V → Finset V} {v : V} {d : I} {a : ℕ}
    (e : Equiv.Perm I)
    (h : ∀ j, (N' j v).card = (N (e j) v).card ∧ (P (e j) v ↔ P j v))
    (p : Pay N' P v d a) : Pay N P v (e d) a := by
  obtain ⟨B,k,t⟩ := p
  refine ⟨B.image e,?_,?_⟩
  · intro j hj
    obtain ⟨l,g,rfl⟩ := mem_image.mp hj
    exact fun b => k l g ((h l).2.mp b)
  rw [sum_image e.injective.injOn]
  simpa only [e.injective.mem_finset_image, ← fun j => (h j).1] using t

namespace Move
variable (h : Move N P r i y w z)
include h
theorem sums (v : V) (d : I) (a : ℕ) :
    Pay (nextN N r i y w) P v d a ↔ Pay N P v (flip r i y w v d) a := by
  let e := flip r i y w v
  refine ⟨exchange e (fun j => h.labels j v),fun p => ?_⟩
  have b (j : I) : (N j v).card = (nextN N r i y w (e.symm j) v).card ∧
      (P (e.symm j) v ↔ P j v) := by
    have z1 := h.labels (e.symm j) v
    change _ = (N (e (e.symm j)) v).card ∧ (P (e (e.symm j)) v ↔ _) at z1
    rw [e.apply_symm_apply] at z1
    exact ⟨z1.1.symm,z1.2.symm⟩
  have q := exchange e.symm b p
  rw [show flip r i y w v = e from rfl,e.symm_apply_apply] at q
  exact q

theorem good (v : V) (a : ℕ) :
    Good (nextN N r i y w) P v a ↔ Good N P v a := by
  constructor
  · rintro ⟨d,m,n,p⟩
    exact ⟨_,(h.labels d v).1.symm.trans m,fun b => n ((h.labels d v).2.mp b),(h.sums v d a).mp p⟩
  rintro ⟨d,m,n,p⟩
  obtain ⟨j,rfl⟩ := (flip r i y w v).surjective d
  exact ⟨j,(h.labels j v).1.trans m,fun b => n ((h.labels j v).2.mpr b),(h.sums v j a).mpr p⟩

theorem direct (v : V) (a : ℕ) :
    Direct (nextN N r i y w) P r v a ↔ Direct N P r v a := by
  have f (d : I) (ne : d ≠ r) :
      (1 < (nextN N r i y w d v).card ∧ (mobile (nextN N r i y w) P d v).Nonempty ∧
        Pay (nextN N r i y w) P v d a) ↔
      (1 < (N d v).card ∧ (mobile N P d v).Nonempty ∧ Pay N P v d a) := by
    rw [← card_pos,← card_pos,h.movable d v ne,h.sums,(h.labels d v).1]
    by_cases b : v = y ∨ v = w
    · rw [flip,if_pos b]
      by_cases c : d = i
      · subst d
        rcases b with rfl|rfl <;> simp [h.miss,h.unit,h.leaf,h.absent]
      rw [Equiv.swap_apply_of_ne_of_ne c ne]
    rw [flip,if_neg b]; rfl
  exact exists_congr (fun d => and_congr_right (f d))
end Move
end E743.Slide
namespace E743.Slide
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V] {r : I} {P : I → V → Prop}
variable {N F : I → V → Finset V}
def Edge (P : I → V → Prop) (r : I) (N F : I → V → Finset V) :=
  ∃ i y w z, Move N P r i y w z ∧ F = nextN N r i y w

theorem component (p : Relation.ReflTransGen (Edge P r) N F) (v : V) (a : ℕ) :
    (Direct F P r v a ↔ Direct N P r v a) ∧ (Good F P v a ↔ Good N P v a) := by
  induction p with
  | refl => simp
  | tail _ h ih =>
    obtain ⟨i,y,w,z,m,rfl⟩ := h
    exact ⟨(m.direct v a).trans ih.1,(m.good v a).trans ih.2⟩

omit [DecidableEq V] in
theorem unitPay (v : V) (a : ℕ) (e : (N r v).card = 1) (m : ¬ P r v) :
    Good N P v a ↔ Pay N P v r a := by
  refine ⟨?_,fun p => ⟨r,e,m,p⟩⟩
  rintro ⟨u,h,l,B,k,t⟩
  by_cases s : u = r
  · exact ⟨B,k,by rwa [s] at t⟩
  let f := Equiv.swap r u
  have b (j : I) : (N j v).card = (N (f j) v).card ∧ (P (f j) v ↔ P j v) := by
    by_cases x : j = r
    · simp [x,f,e,h,m,l]
    by_cases y : j = u
    · simp [y,f,e,h,m,l]
    rw [show f j = j from Equiv.swap_apply_of_ne_of_ne x y]; simp
  have q := exchange (d := u) f b (show Pay N P v u a from ⟨B,k,t⟩)
  simpa only [f,Equiv.swap_apply_right] using q

theorem criterion (N : I → V → Finset V) (P : I → V → Prop) (r : I) (a : ℕ)
    (free : ∀ v, ¬ P r v) :
    (∃ F, Relation.ReflTransGen (Edge P r) N F ∧ ∃ v,
      Direct F P r v a ∨ (F r v).card = 1 ∧ Pay F P v r a) ↔
    (∃ v, Direct N P r v a) ∨
      ∃ v, Good N P v a ∧ ∃ F, Relation.ReflTransGen (Edge P r) N F ∧ (F r v).card = 1 := by
  constructor
  · rintro ⟨F,h,v,p|⟨e,t⟩⟩
    · exact Or.inl ⟨v,(component h v a).1.mp p⟩
    exact Or.inr ⟨v,(component h v a).2.mp ⟨r,e,free v,t⟩,F,h,e⟩
  rintro (⟨v,p⟩|⟨v,g,F,h,e⟩)
  · exact ⟨N,.refl,v,Or.inl p⟩
  exact ⟨F,h,v,Or.inr ⟨e,(unitPay v a e (free v)).mp ((component h v a).2.mpr g)⟩⟩
end E743.Slide
/-!
# Reachability of a single vacancy with fixed slots
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Erdős 743 P6.
-/
namespace E743.Vacancy
open Function
variable {I V : Type} [DecidableEq I] {A : I → V → Prop}
  {f : I → V} {t : V}

structure Valid (A : I → V → Prop) (f : I → V) (t : V) : Prop where
  inj : Injective f
  allowed : ∀ i, A i (f i)
  empty : ∀ i, f i ≠ t
  full : ∀ v, v ≠ t → ∃ i, f i = v

inductive Run (A : I → V → Prop) (f : I → V) (t : V) : (I → V) → V → Prop
| start : Run A f t f t
| step {g x} (p : Run A f t g x) (i : I) (ok : A i x) :
    Run A f t (update g i x) (g i)

theorem valid (h : Valid A f t) {g x} (p : Run A f t g x) : Valid A g x := by
  induction p with
  | start => exact h
  | @step g x p i ok ih =>
    constructor
    · intro j k e
      by_cases a : j = i <;> by_cases b : k = i
      · exact a.trans b.symm
      · rw [a,update_self,update_of_ne b] at e; exact (ih.empty k e.symm).elim
      · rw [b,update_self,update_of_ne a] at e; exact (ih.empty j e).elim
      rw [update_of_ne a,update_of_ne b] at e
      exact ih.inj e
    · intro j
      by_cases a : j = i
      · rwa [a,update_self]
      rw [update_of_ne a]; exact ih.allowed j
    · intro j
      by_cases a : j = i
      · rw [a,update_self]; exact Ne.symm (ih.empty i)
      rw [update_of_ne a]; exact ih.inj.ne a
    intro v hv
    by_cases a : v = x
    · exact ⟨i, by rw [a,update_self]⟩
    obtain ⟨j,b⟩ := ih.full v a
    have c : j ≠ i := fun e => hv (b.symm.trans (congrArg g e))
    exact ⟨j, by rw [update_of_ne c,b]⟩

def Arc (A : I → V → Prop) (f : I → V) (x y : V) := ∃ i, A i x ∧ f i = y

def Vacant (A : I → V → Prop) (f : I → V) (t x : V) := ∃ g, Run A f t g x

theorem oldVacant {g x} (p : Run A f t g x) (i : I) (h : g i ≠ f i) :
    Vacant A f t (f i) := by
  induction p with
  | start => exact (h rfl).elim
  | @step g x p j ok ih =>
    by_cases e : g i = f i
    · by_cases d : i = j
      · subst j
        rw [← e]
        exact ⟨_,Run.step p i ok⟩
      exact (h (by rw [update_of_ne d,e])).elim
    exact ih e

theorem reachable (v : V) :
    Vacant A f t v ↔ Relation.ReflTransGen (Arc A f) t v := by
  constructor
  · rintro ⟨g,p⟩
    induction p with
    | start => exact .refl
    | @step g x p i ok ih =>
      suffices q : ∀ j, g j ≠ f j → Relation.ReflTransGen (Arc A f) t (g j) by
        by_cases e : g i = f i
        · rw [e]; exact ih.tail ⟨i,ok,rfl⟩
        exact q i e
      clear ih
      have aux {k w} (r : Run A f t k w) :
          Relation.ReflTransGen (Arc A f) t w ∧
          ∀ j, k j ≠ f j → Relation.ReflTransGen (Arc A f) t (k j) := by
        induction r with
        | start => exact ⟨.refl,fun _ b => (b rfl).elim⟩
        | @step k w r l s z =>
          constructor
          · by_cases e : k l = f l
            · rw [e]; exact z.1.tail ⟨l,s,rfl⟩
            exact z.2 l e
          intro j
          by_cases a : j = l
          · rw [a,update_self]; exact fun _ => z.1
          rw [update_of_ne a]; exact z.2 j
      exact (aux p).2
  intro r
  induction r with
  | refl => exact ⟨_,.start⟩
  | tail _ a ih =>
    obtain ⟨i,b,rfl⟩ := a
    obtain ⟨g,p⟩ := ih
    by_cases e : g i = f i
    · rw [← e]; exact ⟨_,.step p i b⟩
    exact oldVacant p i e

theorem tight (h : Valid A f t) (x : V) (hx : ¬ Vacant A f t x) :
    ∃ S : Set I, ∃ B : Set V, x ∈ B ∧ t ∉ B ∧ Set.BijOn f S B ∧
      ∀ i ∈ S, ∀ y, A i y → y ∈ B := by
  let B := {y | ¬ Vacant A f t y}
  have ht : t ∉ B := fun e => e ⟨_,.start⟩
  refine ⟨f ⁻¹' B,B,hx,ht,⟨fun _ a => a,h.inj.injOn,?_⟩,?_⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := h.full v (fun e => ht (e ▸ hv))
    exact ⟨i,hv,rfl⟩
  intro i hi y a b
  apply hi
  exact (reachable (A := A) (f := f) (t := t) _).mpr (((reachable (A := A) (f := f) (t := t) y).mp b).tail ⟨i,a,rfl⟩)
end E743.Vacancy
namespace E743.Slide
open scoped Classical
open Finset
variable {I V : Type} [DecidableEq I] {N : I → V → Finset V}
  {P : I → V → Prop} {r d : I} {v : V} {a : ℕ}

/-- A movable pendant at an unprotected centre of the required degree. -/
theorem single (ne : d ≠ r) (free : ¬ P d v) (pos : 0 < a)
    (h : (N d v).card = a+1) (u : (mobile N P d v).Nonempty) :
    Direct N P r v a := by
  refine ⟨d,ne,by omega,u,{d},?_,?_⟩
  · simpa using free
  simp [h]

theorem two [DecidableEq V] (d : I) (ne : d ≠ r) (x y : V) (xy : x ≠ y) (pos : 0 < a)
    (mark : ∀ u w, P d u → P d w → u = w)
    (both : ∀ v ∈ ({x,y} : Finset V), (N d v).card = a+1 ∧ (mobile N P d v).Nonempty) :
    ∃ v, Direct N P r v a := by
  have hx := both x (by simp)
  have hy := both y (by simp)
  by_cases h : P d x
  · exact ⟨y,single ne (fun e => xy (mark x y h e)) pos hy.1 hy.2⟩
  exact ⟨x,single ne h pos hx.1 hx.2⟩

/- For a target of one, a move is already enough: the auxiliary row
supplies the unit to the non-unit donor at its fixed endpoint. -/
theorem immediate {i : I} {y w z : V} (h : Move N P r i y w z)
    (aux : N r z = {w}) (unmarked : ¬ P r z) : Direct N P r z 1 := by
  refine ⟨i,h.diff,h.larger,⟨y,?_⟩,{r},?_,?_⟩
  · rw [mobile,mem_filter,h.symm,h.leaf]
    simp [(h.free i (Or.inl rfl)).1]
  · simpa using unmarked
  simp [aux,h.diff]
end E743.Slide

namespace E743.Vacancy
open Function
variable {I V : Type} [DecidableEq I] {A : I → V → Prop}
  {f : I → V} {t : V}

/-- Legal imposes an arbitrary extra predicate on the entire assignment. -/
inductive Legal (A : I → V → Prop) (C : (I → V) → Prop) (f : I → V) (t : V) :
    (I → V) → V → Prop
| start (c : C f) : Legal A C f t f t
| step {g x} (p : Legal A C f t g x) (i : I) (ok : A i x) (c : C (update g i x)) :
    Legal A C f t (update g i x) (g i)

theorem upper {C : (I → V) → Prop} {g : I → V} {x : V} (l : Legal A C f t g x) :
    Run A f t g x := by
  induction l with
  | start => exact .start
  | step _ i h _ ih => exact .step ih i h

/-- Slots that change are confined to the alternating region.
Outside it both the old and the new edge are frozen. -/
theorem frozen {g : I → V} {x : V} (p : Run A f t g x) (i : I) :
    g i = f i ∨ (Vacant A f t (f i) ∧ Vacant A f t (g i)) := by
  by_cases e : g i = f i
  · exact Or.inl e
  refine Or.inr ⟨oldVacant p i e,?_⟩
  induction p with
  | start => exact (e rfl).elim
  | @step g x p j _ ih =>
    by_cases d : i = j
    · rw [d,update_self]; exact ⟨_,p⟩
    rw [update_of_ne d] at e ⊢
    exact ih e

theorem guarded (C : (I → V) → Prop) (h : Valid A f t)
    (safe : ∀ g x, Valid A g x →
      (∀ i, g i = f i ∨ (Vacant A f t (f i) ∧ Vacant A f t (g i))) → C g)
    (v : V) :
    (∃ g, Legal A C f t g v) ↔ Relation.ReflTransGen (Arc A f) t v := by
  rw [← reachable]
  constructor
  · rintro ⟨g,l⟩; exact ⟨g,upper l⟩
  rintro ⟨g,p⟩
  suffices q : Legal A C f t g v from ⟨g,q⟩
  induction p with
  | start => exact .start (safe _ _ h (fun _ => Or.inl rfl))
  | step p i a ih =>
    have r := Run.step p i a
    exact .step ih i a (safe _ _ (valid h r) (frozen r))
end E743.Vacancy
namespace E743.Slide
open Finset
variable {I V : Type} [DecidableEq I] {N : I → V → Finset V}
  {P : I → V → Prop} {r d : I} {v : V} {a : ℕ}

theorem supply (S : Finset I) (size : a ≤ S.card) (nd : d ∉ S)
    (leaf : ∀ j ∈ S, (N j v).card = 1 ∧ ¬ P j v) :
    Pay N P v d a := by
  obtain ⟨B,s,l⟩ := exists_subset_card_eq size
  refine ⟨B,fun j e => (leaf j (s e)).2,?_⟩
  have e : d ∉ B := fun h => nd (s h)
  rw [sum_congr (s₂ := B) (g := fun _ => 1) rfl (fun j h => (leaf j (s h)).1)]
  simp [e,l]

/-- Failure for a side of size one forces each endpoint of the residual
to avoid both mobile leaves and their parents, simultaneously in all rows. -/
theorem endpoint (unit : (N r v).card = 1) (free : ¬ P r v)
    (fail : ¬(Direct N P r v 1 ∨ Pay N P v r 1)) (j : I) (ne : j ≠ r) :
    ((N j v).card = 1 → P j v) ∧
    (1 < (N j v).card → ¬ (mobile N P j v).Nonempty) := by
  constructor
  · intro deg
    by_contra h
    apply fail
    right
    exact supply {j} (by simp) (by simp [ne.symm]) (by simpa using And.intro deg h)
  intro deg u
  apply fail
  left
  exact ⟨j,ne,deg,u,supply {r} (by simp) (by simp [ne]) (by simpa using And.intro unit free)⟩
end E743.Slide

/-
Applications, written proofs (scope beyond the local Lean declarations).
Use Marked.lean at d5f5fa1da50158bbd4107ea3aa41cfb746dbcae4 and its imports.
Old rows are embedded trees of sizes 2,...,m covering K_m. Row r of size 2
is unmarked. Either there are no marks or one mark per larger row with
distinct images. All statements about slides keep these representatives fixed.

E743-045. For vacancy zw and mobile leaf y at z in row i missing w,
swap y,w in rows i and r. This is injective in each colour. Only yz and
zw change owners. The mark of neither row moves. The operation is reversible.
Move.owner checks exact cover. Move.labels gives a permutation of the degrees
with their protection bits at each vertex. Move.movable counts available leaves
per nonunit row and centre. At y and w the moving row has degree at most one
and cannot have a movable neighbour since the neighbour has degree at least two.

At v, to use a donor d with mobile leaf z, move z to fresh x in d, swap v,x
in rows B as in E743-040. The number of available leaves at v is the sum
of degrees in B minus one if d belongs to B. This is Pay. For the ordinary
top try a or b (a+b=m-2). In the marked extension (a+b=m-1), prune at x,
mark x, and try both choices of the side at x. Keep the colour marked at v
out of B. A protected row prevents a general complement argument.
Good removes any available unit of degree one in an unprotected row.
At an endpoint of r this is equivalent to using r. At a nonunit donor v
the lost unit can instead pay for reducing the donor's weight (substitute).
Thus criterion gives an exact test for arbitrary slides followed by this
particular extension. It does not quantify over changes of pruning or marks.

Slots. With one fixed endpoint z, freeze all but the movable leaves at z.
Use a labelled slot per such leaf and one position per available tip, including
the free one. Allow tips outside the retained vertices of that row. The
assignment occupies all positions but one. Injectivity is sufficient since
all slots have the same anchor. Run.step is exactly one legal exchange.
Theorem reachable computes every vacancy using arcs from eligible tips to
original tips. Theorem tight gives a saturated Hall block around each excluded tip.

For both ends, take as positions all mobile edges plus the vacancy. A slot
anchored at z can take edge zw if w is outside the frozen core of its colour.
Keep every internal vertex and every immobile leaf in the core. Additionally
require distinct tips within each colour. This is Legal with a collision guard.
Now freeze slots whose initial positions are outside the alternating region.
If no two remaining slots of the same colour at distinct anchors can take
distinct edges of the region with the same tip, and frozen tips are avoided,
guarded gives exact reachability. A simple sufficient check is to restrict
each active slot to the region and check all pairs, including inactive
slots with their singleton original domains. Whenever it fails this is
only a relaxation. Freezing availability at the initial state instead can
both miss and invent reachable edges.

Parametric consequences. For a target side a, a donor has an immediate
payment if a other unprotected rows have degree one there. A single donor
of degree a+1 with unmarked centre also suffices. If an earlier ORIGINAL
tree in the marked prefix has two distinct supports of degrees in {a+1,b+1}
each with a pendant leaf, at least one survives pruning untouched and
unmarked in that colour. Use the corresponding target. This includes
two degree-two supports when a=1, with no assumption on T4.
For failure on side a let D be the nonunit mobile-leaf parents and L the
number of nonunit movable leaves counted with multiplicity. At each v in D
at most a-1 movable leaves can end, else use supply. Those ending outside
D use distinct edges of the cut. Hence L <= |D|*(m-|D|+a-1).
For a=1 both endpoints of r must avoid all movable leaves AND their parents
by endpoint. No slide can then start. The cut sharpens to
L <= |D|*(m-2-|D|) <= floor((m-2)^2/4).
In particular if each internal vertex of the spanning ORIGINAL tree of
the marked prefix has at least two leaf neighbours, its pruned core alone
covers every vertex by mobile leaves and their parents. This also forces
extension. These sufficient families leave general existence open.
-/

/-
In the marked case L = sum over original prefix orders 4,...,m+1 of
(leaves(T_i)-1), independent of the pruning. The removed leaf disappears
and the only possible new leaf is its parent, which is marked. All other
old leaves are mobile. Maximizing the displayed quadratic in |D| therefore
gives a sufficient extension condition on the original trees alone.
-/
