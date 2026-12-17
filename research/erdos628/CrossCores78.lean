import PrivateSwap
namespace E628.Trans78
open Finset E628.Block E628.Partners
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C D E I P Q R S U X Y : Finset V} {x y v w z : V}
theorem coreMeet (a : Slot G C R S z D) (b : B ⊆ R) (h : Critical G B 5)
    (n : z ∉ B) : ∃ v ∈ B, v ∈ D := by
  have c : B ⊆ R.erase z := fun _ l =>
    mem_erase.mpr ⟨fun t => n (t ▸ l),b l⟩
  exact (transversal G (k:=5)).mp (Nat.lt_succ_of_le a.2.2.2) _ c h

theorem between (u : Sole G C R S z D) (a : Slot G C R S w E) (ne : E ≠ D) :
    ∃ B ⊆ R.erase z \ E, Critical G B 5 ∧ w ∈ B ∧ ∃ v ∈ B, v ∈ D \ E := by
  have hi := trade G u a.1 a.2.1 a.2.2.1 ne
  obtain ⟨B,b,c,d⟩ := E628.CoreIntersection.extract G hi
  have l : B ⊆ R.erase z \ E := fun _ t => mem_sdiff.mpr ⟨b t,disjoint_left.mp d t⟩
  have r := b.trans (erase_subset z R)
  obtain ⟨v,m,k⟩ := coreMeet G u.1 r c (fun m => (mem_erase.mp (b m)).1 rfl)
  refine ⟨B,l,c,?_,v,m,mem_sdiff.mpr ⟨k,disjoint_left.mp d m⟩⟩
  by_contra nn
  obtain ⟨y,f,g⟩ := coreMeet G a r c nn
  exact disjoint_left.mp d f g

theorem crossEdge (u : Sole G C R S z D) (a : Slot G C R S w E) (ne : E ≠ D)
    (v : Sole G C R S w E) :
    ∃ p ∈ D \ E, ∃ q ∈ E \ D, G.Adj p q := by
  obtain ⟨_,_,_,_,p,_,m⟩ := between G u a ne
  obtain ⟨h,k⟩ := mem_sdiff.mp m
  obtain ⟨q,b,e⟩ := demands G v (u.1.1 h) k (fun _ l => u.1.2.2.1 _ l _ h)
  exact ⟨p,m,q,mem_sdiff.mpr ⟨b,fun t => u.1.2.1 _ h _ t e⟩,e⟩

#print axioms coreMeet
#print axioms between
#print axioms crossEdge
end E628.Trans78
