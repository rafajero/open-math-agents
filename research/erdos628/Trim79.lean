import SideLock79
namespace E628.Six79
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W S K U E : Finset V} {x v : V} {k : ℕ}

def trim (x : V) (S : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ (i = x → j ∈ S) ∧ (j = x → i ∈ S)
  symm := by constructor; rintro i j ⟨h,a,b⟩;exact ⟨h.symm,b,a⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [DecidableEq V] in
theorem smaller (U : Finset V) : rk (trim G x S) U ≤ rk G U := by
  obtain ⟨f,h,r⟩ := (OMA.R_Erdos628_erdos_628_R2.color_minimum G U).1
  apply (OMA.R_Erdos628_erdos_628_R2.color_minimum (trim G x S) U).2
  exact ⟨f,fun i a j b e => h i a j b e.1,r⟩

omit [DecidableEq V] in
theorem away (n : x ∉ U) : rk (trim G x S) U = rk G U := by
  refine le_antisymm (smaller G _) ?_
  obtain ⟨f,h,r⟩ := (OMA.R_Erdos628_erdos_628_R2.color_minimum (trim G x S) U).1
  apply (OMA.R_Erdos628_erdos_628_R2.color_minimum G U).2
  exact ⟨f,fun i a j b e => h i a j b
    ⟨e,fun eq => False.elim (n (eq ▸ a)),fun eq => False.elim (n (eq ▸ b))⟩,r⟩

theorem centre (cr : Critical (trim G x S) K (k+1)) (sub : K ⊆ W \ E)
    (low : rk G ((W \ E).erase x) ≤ k) (size : (S \ E).card = k) :
    x ∈ K ∧ nb (trim G x S) K x = S \ E ∧ S \ E ⊆ K := by
  have h := (smaller G ((W \ E).erase x) (x:=x) (S:=S)).trans low
  have m := pin _ (Nat.lt_succ_of_le h) sub cr.1.ge
  have inc : nb (trim G x S) K x ⊆ S \ E := by
    intro y hy
    obtain ⟨a,_,b,_⟩ := (nbMem _).mp hy
    exact mem_sdiff.mpr ⟨b rfl,(mem_sdiff.mp (sub a)).2⟩
  have d := minDegree _ cr m
  have eq := eq_of_subset_of_card_le inc (by omega)
  exact ⟨m,eq,fun y u => ((nbMem _).mp (eq.symm ▸ u : y ∈ nb (trim G x S) K x)).1⟩

theorem retain (cr : Critical (trim G x S) K (k+1)) (sub : K ⊆ W \ E)
    (low : rk G ((W \ E).erase v) ≤ k) : v ∈ K :=
  pin _ (Nat.lt_succ_of_le ((smaller G _).trans low)) sub cr.1.ge

#print axioms smaller
#print axioms away
#print axioms centre
#print axioms retain
end E628.Six79
