import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys30 : Fin 8 → Fin 7 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (4,false), (5,false), (6,false)]
theorem covered30 : Certified keys30 := by
  refine ⟨(3,true),Or.inr ⟨false,4,5,6,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def keys31 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (4,false), (5,false), (5,true)]
theorem covered31 : Certified keys31 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys32 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (4,false), (5,false), (5,false)]
theorem covered32 : Certified keys32 := by
  refine ⟨(5,false),Or.inl ?_⟩
  decide +kernel
def keys33 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (4,false), (4,true), (4,true)]
theorem covered33 : Certified keys33 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys34 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (4,false), (4,false), (4,true)]
theorem covered34 : Certified keys34 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys35 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (4,false), (4,false), (4,false)]
theorem covered35 : Certified keys35 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys36 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (3,true), (4,false), (5,false)]
theorem covered36 : Certified keys36 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys37 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (3,true), (4,false), (4,true)]
theorem covered37 : Certified keys37 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys38 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (3,true), (4,false), (4,false)]
theorem covered38 : Certified keys38 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys39 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (3,true), (3,true), (4,false)]
theorem covered39 : Certified keys39 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
