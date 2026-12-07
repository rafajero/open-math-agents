import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys120 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,false), (3,false), (3,false), (3,false), (3,false)]
theorem covered120 : Certified keys120 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys121 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,true), (3,false), (3,false), (3,true)]
theorem covered121 : Certified keys121 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys122 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,true), (3,false), (3,false), (3,false)]
theorem covered122 : Certified keys122 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys123 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,true), (2,true), (2,true), (2,true)]
theorem covered123 : Certified keys123 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys124 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,false), (3,false), (3,false), (3,false)]
theorem covered124 : Certified keys124 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys125 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,false), (2,true), (2,true), (2,true)]
theorem covered125 : Certified keys125 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys126 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,false), (2,false), (2,true), (2,true)]
theorem covered126 : Certified keys126 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys127 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,false), (2,false), (2,false), (2,true)]
theorem covered127 : Certified keys127 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys128 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,false), (2,false), (2,false), (2,false)]
theorem covered128 : Certified keys128 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys129 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (3,true), (3,true), (4,false)]
theorem covered129 : Certified keys129 := by
  refine ⟨(1,true),Or.inr ⟨true,0,2,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
end Sumner.ProfileAudit
