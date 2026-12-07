import RowPivot
import SixRealize
open Digraph Finset SumnerUniversalTournamentConjecture Sumner.Round54 Sumner.Round55 Sumner.Eight.Helpers Sumner.Repeated
open private degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open Sumner.Round56 Sumner.Round55
namespace Sumner.Round59
def vertex {m : Nat} : Fin m ⊕ Fin 6 → Nat := Sum.elim Fin.val (fun x => m+x.val)
theorem vertex_inj {m} : Function.Injective (@vertex m) := by
  rintro (x|x) (y|y) eq <;> simp [vertex] at eq ⊢
  · exact Fin.ext eq
  · have := x.isLt; omega
  · have := y.isLt; omega
  · exact Fin.ext eq
def cut6 (c : Cut) (m : Nat) (E : Edges) (v d : Nat) : Bool :=
  let tags := (List.range (m+6)).map c.tag
  tags.contains 0 && decide tags.Nodup && tags.all c.safe &&
    E.all (fun e => c.allowed (c.tag e.1) (c.tag e.2)) &&
    (List.range 6).all (fun j =>
      let k := (unpack6 v)[j]?.getD 0
      if k%2=1 then c.allowed (c.tag (k/2)) (c.tag (m+j))
      else c.allowed (c.tag (m+j)) (c.tag (k/2))) &&
    decide (c.left.h+d<20 ∧ c.right.h≤d)

theorem sound6 {c : Cut} {m : Nat} {E : Edges} {v d : Nat} (ok : cut6 c m E v d=true) :
    c.left.h+d<20 ∧ c.right.h≤d ∧ Nonempty (Pivot (sixGraph m E v) c.left.h c.right.h) := by
  simp only [cut6,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨zero,nodup⟩,safe⟩,core⟩,leaf⟩,lo,hi⟩ := ok
  let T (w : Fin m ⊕ Fin 6) := c.tag (vertex w)
  have lt (w : Fin m ⊕ Fin 6) : vertex w<m+6 := by
    cases w with
    | inl x => change x.val<m+6; have := x.isLt; omega
    | inr x => change m+x.val<m+6; have := x.isLt; omega
  have inj : Function.Injective T := by
    intro x y eq
    apply vertex_inj
    exact (List.nodup_map_iff_inj_on List.nodup_range).mp nodup _ (List.mem_range.mpr (lt x)) _ (List.mem_range.mpr (lt y)) eq
  obtain ⟨z,hz,ez⟩ := List.mem_map.mp zero
  have zl := List.mem_range.mp hz
  let root : Fin m ⊕ Fin 6 := if h : z<m then .inl ⟨z,h⟩ else .inr ⟨z-m,by omega⟩
  have rz : T root=0 := by
    dsimp [root,T,vertex]; split
    · exact ez
    · change c.tag (m+(z-m))=0; rwa [show m+(z-m)=z by omega]
  have nz {w} : w≠root ↔ T w≠0 := by rw [←rz]; exact inj.ne_iff.symm
  have arc {i j} (e : (sixGraph m E v).Adj i j) : c.allowed (T i) (T j)=true := by
    rcases i with x|l <;> rcases j with y|k
    · exact core _ e
    · have a := leaf k.val k.isLt
      change (unpack6 v)[k.val]?.getD 0=2*x.val+1 at e
      simpa [e,T,vertex,show (x.val*2+1)/2=x.val by omega,Nat.mul_comm] using a
    · have a := leaf l.val l.isLt
      change (unpack6 v)[l.val]?.getD 0=2*y.val at e
      simpa [e,T,vertex,Nat.mul_comm] using a
    · contradiction
  let s (i : Fin m ⊕ Fin 6) := c.side (T i)
  refine ⟨lo,hi,⟨⟨root,s,?_,?_,?_,?_⟩⟩⟩
  · intro i j ni nj e
    have a := arc e
    simp [Cut.allowed,nz.mp ni,nz.mp nj] at a
    exact a.1
  · intro i e
    have a := arc e
    rw [rz] at a
    by_cases h : T i=0
    · simp [Cut.allowed,h] at a
    · refine ⟨nz.mpr h,?_⟩
      simp [Cut.allowed,h] at a
      simp [s,Cut.side, Nat.not_le.mpr a]
  · intro j e
    have a := arc e
    rw [rz] at a
    simp [Cut.allowed] at a
    exact ⟨nz.mpr (by omega),by simp [s,Cut.side,a]⟩
  · intro b
    let S := univ.filter (fun w => w≠root ∧ s w=b)
    have mem (i : ↥S) := (mem_filter.mp i.property).2
    have room (i : ↥S) : c.idx (T i.val)<(c.forest b).n := by
      have a := safe _ (List.mem_map.mpr ⟨_,List.mem_range.mpr (lt i.val),rfl⟩)
      have si : c.side (T i.val)=b := (mem i).2
      simpa [Cut.safe,nz.mp (mem i).1,si,T] using a
    let f (i : ↥S) : Fin (c.forest b).n := ⟨_,room i⟩
    have fi : Function.Injective f := by
      intro i j eq
      apply Subtype.ext
      apply inj
      have same : c.side (T i.val)=c.side (T j.val) := (mem i).2.trans (mem j).2.symm
      have nums : c.idx (T i.val)=c.idx (T j.val) := congrArg Fin.val eq
      have ni := nz.mp (mem i).1
      have nj := nz.mp (mem j).1
      simp only [Cut.side,decide_eq_decide] at same
      unfold Cut.idx at nums
      split at nums <;> split at nums <;> omega
    let fm : (restrict (sixGraph m E v) S) →g graph (c.forest b).n (c.forest b).bits := by
      refine ⟨f,fun {i j} e => ?_⟩
      have a := arc (i:=i.val) (j:=j.val) e
      have si : c.side (T i.val)=b := (mem i).2
      simp only [Cut.allowed,if_neg (nz.mp (mem i).1),if_neg (nz.mp (mem j).1),si,Bool.and_eq_true] at a
      exact a.2
    have bd : Bound (restrict (sixGraph m E v) S) (c.forest b).h := fun G _ t sz =>
      transportBound fm fi (c.forest b).valid G t sz
    intro V _ _ G _ t sz
    cases b <;> exact bd G t sz
end Sumner.Round59
