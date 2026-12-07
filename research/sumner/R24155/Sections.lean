import Orbit
namespace Sumner.Round55
def tailOK (bk : Book) (m a b : ℕ) := (words (2*m) 3 b).all fun xs =>
    let ks := a::b::xs
    !filled (tips m bk.arcs) ks || bk.moves.any (bk.hit ks)
def headOK (bk : Book) (m a : ℕ) := (List.range (2*m-a)).all fun j => tailOK bk m a (a+j)
theorem ofHeads {bk : Book} {m : ℕ}
    (moves : bk.moves.all (fun p => p.valid m bk.arcs bk.arcs)=true)
    (all : ∀ i : Fin (2*m), headOK bk m i.val=true) : bk.covers m=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨moves,List.all_eq_true.mpr ?_⟩
  intro ks h
  obtain ⟨a,ha,j⟩ := List.mem_flatMap.mp h
  obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp j
  obtain ⟨b,hb,j⟩ := List.mem_flatMap.mp ht
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp j
  simp only [Nat.zero_add] at *
  have hh := List.all_eq_true.mp (all ⟨a,by simpa using ha⟩) b hb
  exact List.all_eq_true.mp hh xs hx
end Sumner.Round55
