import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys60 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,false), (3,false), (3,true), (3,true)]
theorem covered60 : Certified keys60 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys61 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,false), (3,false), (3,false), (3,true)]
theorem covered61 : Certified keys61 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys62 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,false), (3,false), (3,false), (3,false)]
theorem covered62 : Certified keys62 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys63 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,true), (3,true), (4,true), (4,true)]
theorem covered63 : Certified keys63 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys64 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,true), (3,true), (4,false), (5,false)]
theorem covered64 : Certified keys64 := by
  refine ⟨(2,true),Or.inr ⟨true,0,1,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def keys65 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,true), (3,true), (4,false), (4,true)]
theorem covered65 : Certified keys65 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys66 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,true), (3,true), (4,false), (4,false)]
theorem covered66 : Certified keys66 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys67 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,true), (3,true), (3,true), (4,false)]
theorem covered67 : Certified keys67 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys68 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,true), (3,true), (3,true), (3,true)]
theorem covered68 : Certified keys68 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys69 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (4,false), (5,false), (5,true)]
theorem covered69 : Certified keys69 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
