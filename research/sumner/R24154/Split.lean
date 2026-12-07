import DoubleBroom
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Repeated
open private tour from CopyHall
namespace Sumner.Round54
/-- Digraph restricted to the indicated finite set. -/
def restrict (G : Digraph V) (A : Finset V) : Digraph ↥A := ⟨fun x y => G.Adj x.val y.val⟩

/-- Independent branch embeddings in the two neighborhoods combine with the pivot. -/
theorem splitEmbedding {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (G : Digraph V) [DecidableRel G.Adj] (t : G.IsTournament)
    (r : W) (x : V) (side : W → Bool)
    (same : ∀ {u v}, u≠r → v≠r → D.Adj u v → side u=side v)
    (incoming : ∀ {u}, D.Adj u r → u≠r ∧ side u=false)
    (outgoing : ∀ {v}, D.Adj r v → v≠r ∧ side v=true)
    (branches : ∀ b, Embeds (restrict D (univ.filter (fun w => w≠r ∧ side w=b)))
                         (restrict G (univ.filter ((signed G b).Adj x)))) : Embeds D G := by
  classical
  let P (b : Bool) := univ.filter (fun w => w≠r ∧ side w=b)
  let N (b : Bool) := univ.filter ((signed G b).Adj x)
  choose f fi using branches
  let v (u : W) (ne : u≠r) : ↥(P (side u)) := ⟨u,mem_filter.mpr ⟨mem_univ _,ne,rfl⟩⟩
  let F (u : W) := if h : u=r then x else ((f (side u)) (v u h)).val
  have maps {u : W} (ne : u≠r) : F u∈N (side u) := by
    simpa only [F,dif_neg ne] using (f (side u) (v u ne)).property
  have avoid {u : W} (ne : u≠r) : F u≠x := by
    intro e
    have h := (mem_filter.mp (maps ne)).2
    rw [e] at h
    exact (tour t (side u)).1 x h
  have unique {u v : W} (nu : u≠r) (nv : v≠r) (eq : F u=F v) : side u=side v := by
    have a := (mem_filter.mp (maps nu)).2
    have b := (mem_filter.mp (maps nv)).2
    rw [←eq] at b
    have neq := (avoid nu).symm
    cases hu : side u <;> cases hv : side v <;> simp [hu,hv] at a b ⊢
    · exact ((t.2 x _ neq).mp b a)
    · exact ((t.2 x _ neq).mp a b)
  have onSide {u : W} (ne : u≠r) {b : Bool} (h : side u=b) :
      F u=(f b ⟨u,mem_filter.mpr ⟨mem_univ _,ne,h⟩⟩).val := by subst b; simp [F,ne,v]
  refine ⟨⟨F,?_⟩,?_⟩
  · intro u w e
    by_cases nu : u=r
    · subst u
      obtain ⟨nw,b⟩ := outgoing e
      have a := (mem_filter.mp (maps nw)).2
      simpa [F,signed,b] using a
    by_cases nw : w=r
    · subst w
      obtain ⟨_,b⟩ := incoming e
      have a := (mem_filter.mp (maps nu)).2
      simpa [F,signed,b] using a
    have h := same nu nw e
    rw [onSide nu h,onSide nw rfl]
    exact (f (side w)).map_adj' (u:=⟨u,mem_filter.mpr ⟨mem_univ _,nu,h⟩⟩)
      (v:=⟨w,mem_filter.mpr ⟨mem_univ _,nw,rfl⟩⟩) e
  · intro u w eq
    change F u=F w at eq
    by_cases nu : u=r
    · subst u
      by_contra nw
      exact avoid (Ne.symm nw) (by simpa [F] using eq.symm)
    by_cases nw : w=r
    · subst w
      exact (avoid nu (by simpa [F] using eq)).elim
    have h := unique nu nw eq
    rw [onSide nu h,onSide nw rfl] at eq
    exact congrArg Subtype.val (fi (side w) (Subtype.ext eq))
end Sumner.Round54
