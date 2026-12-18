import Blocks

/-!
Erdős 743, AB02. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
A moving terminal in the reflection test. Auxiliary results, conditional on
a marked base. A deleted column is omitted by label, even for parallel edges.
-/
namespace E743.PivotCut
open E743.Blocks
variable {I V : Type}

def Closed (K : I → I → Prop) (S : I → Prop) :=
  ∀ i j, K i j → (S i ↔ S j)

def Link (K : I → I → Prop) (i j : I) :=
  ∀ S, Closed K S → (S i ↔ S j)

variable {K : I → I → Prop} {a b d s h : I}

theorem component (v : I) : Closed K (Link K v) := by
  intro i j e
  exact ⟨fun t S c => (t S c).trans (c i j e),
    fun t S c => (t S c).trans (c i j e).symm⟩

def Bank (K : I → I → Prop) (s h i : I) := Link K s i ∨ Link K h i

theorem bank_closed : Closed K (Bank K s h) := by
  intro i j e
  exact or_congr (component s i j e) (component h i j e)

def Cut (K : I → I → Prop) (a s h b d : I) :=
  ∃ S, Closed K S ∧ ¬ S a ∧ S s ∧ S h ∧ (S b ↔ S d)

/-- A single added edge, with arbitrary coincidences among the vertices. -/
theorem exactCut :
    Cut K a s h b d ↔ ¬ Bank K s h a ∧
      ¬ (Link K a b ∧ Bank K s h d) ∧ ¬ (Link K a d ∧ Bank K s h b) := by
  classical
  constructor
  · rintro ⟨S,c,na,ss,sh,e⟩
    have sub : ∀ i, Bank K s h i → S i := by
      rintro i (v|v)
      · exact (v S c).mp ss
      · exact (v S c).mp sh
    exact ⟨fun t => na (sub a t), fun ⟨u,v⟩ => na ((u S c).mpr (e.mpr (sub d v))),
      fun ⟨u,v⟩ => na ((u S c).mpr (e.mp (sub b v)))⟩
  · rintro ⟨na,nb,nd⟩
    by_cases w : Bank K s h b ∨ Bank K s h d
    · have avoid : ∀ i, Bank K s h i → ¬ Link K a i := by
        intro i hi l
        exact na ((l _ bank_closed).mpr hi)
      have u : ¬ Link K a b := w.elim (avoid b) (fun t l => nb ⟨l,t⟩)
      have v : ¬ Link K a d := w.elim (fun t l => nd ⟨l,t⟩) (avoid d)
      exact ⟨fun i => ¬ Link K a i, fun i j e => not_congr (component a i j e),
        fun f => f (fun _ _ => Iff.rfl), fun l => na (.inl (fun S c => (l S c).symm)),
        fun l => na (.inr (fun S c => (l S c).symm)), iff_of_true u v⟩
    · exact ⟨Bank K s h,bank_closed,na,.inl (fun _ _ => Iff.rfl),
        .inr (fun _ _ => Iff.rfl),iff_of_false (fun t => w (.inl t)) (fun t => w (.inr t))⟩

/-- Under old blockage the new terminal bank itself works whenever any cut works. -/
theorem mobile (old : ¬ Cut K a b h s d) :
    Cut K a s h b d ↔ ¬ Bank K s h a ∧ ¬ Bank K s h b ∧ ¬ Bank K s h d := by
  constructor
  · rintro ⟨S,c,na,ss,sh,e⟩
    have nb : ¬ S b := fun t => old ⟨S,c,na,t,sh,iff_of_true ss (e.mp t)⟩
    have sub : ∀ i, Bank K s h i → S i := by
      rintro i (v|v)
      · exact (v S c).mp ss
      · exact (v S c).mp sh
    exact ⟨fun t => na (sub a t), fun t => nb (sub b t), fun t => nb (e.mpr (sub d t))⟩
  · rintro ⟨na,nb,nd⟩
    exact ⟨Bank K s h,bank_closed,na,.inl (fun _ _ => Iff.rfl),
      .inr (fun _ _ => Iff.rfl),iff_of_false nb nd⟩

theorem bridge (old : ¬ Cut K a b h s d) (win : Cut K a s h b d) :
    ¬ Link K s d ∧ b ≠ h ∧ (Link K a b ∨ Link K a d) := by
  obtain ⟨na,nb,nd⟩ := (mobile old).mp win
  refine ⟨fun t => nd (.inl t),fun e => nb (.inr (e ▸ fun _ _ => Iff.rfl)),?_⟩
  by_contra bad
  have ns : ¬ Link K a s := fun t => na (.inl (fun S c => (t S c).symm))
  exact old ⟨fun i => ¬ Link K a i,fun i j e => not_congr (component a i j e),
    fun t => t (fun _ _ => Iff.rfl),fun t => bad (.inl t),
    fun t => na (.inr (fun S c => (t S c).symm)),iff_of_true ns (fun t => bad (.inr t))⟩

/-- Simultaneous obstruction. A single positive cut traps any successful
column whose second new endpoint already belongs to the anchor component. -/
theorem forced (old : ¬ Cut K a b h s d) (win : Cut K a s h b d)
    (sep : ¬ Link K a b) : Link K a d :=
  (bridge old win).2.2.resolve_left sep

end E743.PivotCut

namespace E743.PivotCut
open E743.Blocks
variable {I V E : Type}

/-- The untouched columns of a two-terminal reflection. -/
def Rest (C : V → V → I) (p x y r : V) (i j : I) :=
  ∃ v, v ≠ p ∧ v ≠ x ∧ v ≠ y ∧ v ≠ r ∧ C v x = i ∧ C v y = j

/-- Reorienting any intact column has no effect. -/
theorem intact {C D : V → V → I} {p x y r : V}
    (eq : ∀ v, v ≠ p → v ≠ x → v ≠ y → v ≠ r →
      (C v x = D v x ∧ C v y = D v y) ∨ (C v x = D v y ∧ C v y = D v x))
    (S : I → Prop) : Closed (Rest C p x y r) S ↔ Closed (Rest D p x y r) S := by
  constructor <;> intro c i j e
  · obtain ⟨v,h,k,l,u,rfl,rfl⟩ := e
    have t := c _ _ ⟨v,h,k,l,u,rfl,rfl⟩
    rcases eq v h k l u with ⟨w,z⟩|⟨w,z⟩ <;> rw [w,z] at t
    exact t
    exact t.symm
  · obtain ⟨v,h,k,l,u,rfl,rfl⟩ := e
    have t := c _ _ ⟨v,h,k,l,u,rfl,rfl⟩
    rcases eq v h k l u with ⟨w,z⟩|⟨w,z⟩ <;> rw [w,z]
    exact t
    exact t.symm

section
variable [DecidableEq I] [DecidableEq V] {a b d s h : I} {p x y z r : V}

/-- A preparation followed by the one-hinge theorem, on the original rows.
The preparation can be an arbitrary length chain. No equality s = h required. -/
theorem finish (C D : V → V → I) (q : I → Option V)
    (F : I → Equiv.Perm V)
    (iso : ∀ i u v, Row C i u v ↔ Row D i (F i u) (F i v))
    (fixed : ∀ i, (q i).map (F i) = q i)
    (sym : ∀ u v, D u v = D v u)
    (py : p ≠ y) (px : p ≠ x) (hy : D p y = a) (hx : D p x = s)
    (rx : D r x = b) (ry : D r y = d)
    (eq : ∀ v, v ≠ p → v ≠ x → v ≠ y → v ≠ r →
      (C v x = D v x ∧ C v y = D v y) ∨ (C v x = D v y ∧ C v y = D v x))
    {f : Equiv.Perm V} (ha : Reflects D a p y x f)
    (qa : q a = some x) (qh : q h = some y)
    (other : ∀ i, i ≠ a → i ≠ h → q i ≠ some x ∧ q i ≠ some y)
    (free : ∀ i, q i ≠ some z)
    (tip : ∀ u, CutRow D a p y y u ↔ u = z)
    (test : Cut (Rest C p x y r) a s h b d) :
    ∃ (J : V → V → I) (P : I → Equiv.Perm V),
      (∀ u v, J u v = J v u) ∧
      (∀ i u v, Row C i u v ↔ Row J i (P i u) (P i v)) ∧
      (∀ i, (q i).map (P i) = q (Equiv.swap a h i)) ∧
      (∀ i, q (Equiv.swap a h i) ≠ some z) ∧
      (∀ u, Row J a y u ↔ u = z) := by
  obtain ⟨S,c,na,ss,sh,e⟩ := test
  have cut : ∀ v, v ≠ p → v ≠ x → v ≠ y → (S (D v x) ↔ S (D v y)) := by
    intro v vp vx vy
    by_cases t : v = r
    · rwa [t,rx,ry]
    exact (intact eq S).mp c _ _ ⟨v,vp,vx,vy,t,rfl,rfl⟩
  have ne : a ≠ s := fun t => na (t.symm ▸ ss)
  obtain ⟨J,G,j,rows,marks,_,fr,tip'⟩ :=
    oneHinge sym ne py px hy hx ha q qa qh other free tip S na ss sh cut
  refine ⟨J,fun i => (F i).trans (G i),j,?_,?_,fr,tip'⟩
  · exact fun i u v => (iso i u v).trans (rows i _ _)
  · intro i
    change (q i).map (G i ∘ F i) = _
    rw [← Option.map_map,fixed,marks]
end

/-- Two rotations of packets give a partition by the original rooted rows.
Here edge transport can be induced by a permutation of the sites. -/
theorem transport (L P R : I → E → Prop) (f g : Equiv.Perm I)
    (old : Separate (Join (Join L P 1) R 1))
    (d : ∀ i t, L i t → ¬ P i t)
    (e : ∀ i t, Join L P 1 i t → ¬ R i t)
    (u : I → Equiv.Perm E) (q : I → Option V) (v : I → Equiv.Perm V)
    (marks : ∀ i, (q i).map (v i) = q i)
    (keep : ∀ i t, L i t ↔ L i (u i t))
    (pay : ∀ i t, P i t ∨ R i t ↔ P (f i) (u i t) ∨ R (g i) (u i t)) :
    Separate (Join (Join L P f) R g) ∧
    (∀ t, (∃ i, Join (Join L P f) R g i t) ↔ ∃ i, Join (Join L P 1) R 1 i t) ∧
    ∀ i, (q i).map (v i) = q i ∧
      ∀ t, Join (Join L P 1) R 1 i t ↔ Join (Join L P f) R g i (u i t) := by
  have w := twoPackets L P R f g old d e
  refine ⟨w.1,w.2.1,fun i => ⟨marks i,?_⟩⟩
  intro t
  simp only [Join,Equiv.Perm.one_apply,or_assoc]
  exact or_congr (keep i t) (pay i t)

end E743.PivotCut

namespace E743.PivotCut
open Finset
variable {I : Type} [DecidableEq I]

/-- The donor is already discounted. The weight omitted by protection may
be larger than two. The available rows together with the donor suffice. -/
theorem protectedInterval (w : I → ℕ) (B : Finset I) (i : I)
    (hi : i ∈ B) (one : w i = 1) (cap : ∀ j ∈ B, w j ≤ 2)
    (q : ℕ) (small : q ≤ ∑ j ∈ B, w j) :
    ∃ A ⊆ B, ∑ j ∈ A, w j = q := by
  have eq := sum_erase_add _ w hi
  rw [one] at eq
  obtain ⟨A,sub,u,hu,tot⟩ := E743.Wheel.interval w (B.erase i)
    (fun j hj => cap j (mem_of_mem_erase hj)) q (small.trans_eq eq.symm)
  have ab := sub.trans (erase_subset i B)
  by_cases z : u = 0
  · exact ⟨A,ab,by omega⟩
  have na : i ∉ A := fun a => (mem_erase.mp (sub a)).1 rfl
  exact ⟨insert i A,insert_subset hi ab,by rw [sum_insert na,one]; omega⟩

theorem allSides (w : I → ℕ) (B : Finset I) (i : I)
    (hi : i ∈ B) (one : w i = 1) (cap : ∀ j ∈ B, w j ≤ 2)
    (m a b : ℕ) (order : 8 ≤ m) (sides : a + b + 1 = m) (small : a ≤ b)
    (total : m ≤ (∑ j ∈ B, w j) + 5) :
    ∃ A ⊆ B, ∑ j ∈ A, w j = a :=
  protectedInterval w B i hi one cap a (by omega)

/-- The previous remote endpoint misses the entire retained interval.
The left inequality is for even hosts, the right for odd hosts. -/
theorem remote (l k : ℤ) (hi : k ≤ 2*l - 2) :
    -l < 1 - k/2 ∧ (k-2)/2 < l - 1 ∧ k - 1 ≤ 2*l - 3 := by
  omega

/-- Generic residual ledger, applicable to repeated exchanges. At each step
the marked centre gains the gap and its row releases the next gap. -/
theorem ledger {E : Type} [DecidableEq E] (e t : E) (L : Finset E)
    (gap : e ∉ L) (last : t ∈ L) :
    t ∉ insert e (L.erase t) ∧
    insert t (insert e (L.erase t)) = insert e L ∧
    (insert e (L.erase t)).card = L.card := by
  have ne : t ≠ e := fun h => gap (h ▸ last)
  have n : e ∉ L.erase t := fun p => gap (mem_of_mem_erase p)
  refine ⟨by simp [ne],?_,?_⟩
  · rw [insert_comm,insert_erase last]
  · rw [card_insert_of_notMem n,card_erase_add_one last]

end E743.PivotCut

namespace E743.PivotCut
open Finset
variable {J : Type} [DecidableEq J]

/-- Include the hinge as a column demanding a one. A minimal relaxed repair
pairs all mismatches by disjoint exchanges. The new positions of zeroes
are determined by those of ones, even with repeated owners. -/
theorem pairDefects (X Y : Finset J) (eq : X.card = Y.card) :
    ∃ e : (↥(X \ Y)) ≃ (↥(Y \ X)), ∀ u, (e u).val ≠ u.val := by
  have h : (X \ Y).card = (Y \ X).card := by
    rw [card_sdiff_comm eq]
  let f := Fintype.equivOfCardEq (α := ↥(X \ Y)) (β := ↥(Y \ X)) (by simpa using h)
  refine ⟨f,fun u t => ?_⟩
  have hy := (mem_sdiff.mp (f u).property).1
  rw [t] at hy
  exact (mem_sdiff.mp u.property).2 hy

theorem coverDefects (X Y : Finset J) (f : Equiv.Perm J)
    (payment : ∀ j, f j ∈ X ↔ j ∈ Y) :
    X.card = Y.card ∧ ∀ j ∈ (X \ Y) ∪ (Y \ X), f j ≠ j := by
  constructor
  · symm
    apply card_bij (fun i _ => f i)
    · exact fun i h => (payment i).mpr h
    · exact fun _ _ _ _ e => f.injective e
    · intro j hj
      refine ⟨f.symm j,(payment _).mp ?_,f.apply_symm_apply j⟩
      simpa using hj
  · intro j hj fixed
    have eq := payment j
    rw [fixed] at eq
    simp only [mem_union,mem_sdiff] at hj
    tauto

end E743.PivotCut

namespace E743.PivotCut
open Finset
variable {I J : Type} [Fintype J] [DecidableEq J]
open scoped Classical

/-- In a fixed attachment template the target slot j has colour want j.
All branches are placed together, including those with no old defect. -/
noncomputable def allowed (L : J → Finset J) (own : J → I)
    (side : I → Prop) (want : J → Prop) (j : J) : Finset J :=
  (L j).filter fun v => (side (own j) ↔ want v)

theorem template (L : J → Finset J) (own : J → I)
    (side : I → Prop) (want : J → Prop) :
    (∃ f : Equiv.Perm J, ∀ j, f j ∈ L j ∧ (side (own j) ↔ want (f j))) ↔
      ∀ X : Finset J, X.card ≤ (X.biUnion (allowed L own side want)).card := by
  have hall := all_card_le_biUnion_card_iff_existsInjective' (allowed L own side want)
  constructor
  · rintro ⟨f,h⟩
    exact hall.mpr ⟨f,f.injective,fun j => mem_filter.mpr (h j)⟩
  · intro good
    obtain ⟨f,hf,h⟩ := hall.mp good
    exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,
      fun j => mem_filter.mp (h j)⟩

end E743.PivotCut
