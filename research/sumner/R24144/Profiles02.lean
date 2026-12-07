import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys20 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (5,false), (5,false), (5,false)]
theorem covered20 : Certified keys20 := by
  refine ⟨(5,false),Or.inl ?_⟩
  decide +kernel
def keys21 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (4,true), (5,false), (5,true)]
theorem covered21 : Certified keys21 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys22 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (4,true), (5,false), (5,false)]
theorem covered22 : Certified keys22 := by
  refine ⟨(5,false),Or.inl ?_⟩
  decide +kernel
def keys23 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (4,true), (4,true), (4,true)]
theorem covered23 : Certified keys23 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys24 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (4,false), (5,false), (5,false)]
theorem covered24 : Certified keys24 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys25 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (4,false), (4,true), (4,true)]
theorem covered25 : Certified keys25 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys26 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (4,false), (4,false), (4,true)]
theorem covered26 : Certified keys26 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys27 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (4,false), (4,false), (4,false)]
theorem covered27 : Certified keys27 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys28 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (4,true), (4,true), (5,false)]
theorem covered28 : Certified keys28 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys29 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (4,true), (4,true), (4,true)]
theorem covered29 : Certified keys29 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
