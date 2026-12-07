import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys40 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (3,true), (3,true), (3,true)]
theorem covered40 : Certified keys40 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys41 : Fin 8 → Fin 7 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (5,false), (6,false), (6,true)]
theorem covered41 : Certified keys41 := by
  refine ⟨(0,true),Or.inr ⟨false,3,4,5,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def keys42 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (5,false), (5,true), (5,true)]
theorem covered42 : Certified keys42 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys43 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (5,false), (5,false), (5,true)]
theorem covered43 : Certified keys43 := by
  refine ⟨(5,false),Or.inl ?_⟩
  decide +kernel
def keys44 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (5,false), (5,false), (5,false)]
theorem covered44 : Certified keys44 := by
  refine ⟨(5,false),Or.inl ?_⟩
  decide +kernel
def keys45 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (4,true), (5,false), (5,true)]
theorem covered45 : Certified keys45 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys46 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (4,true), (5,false), (5,false)]
theorem covered46 : Certified keys46 := by
  refine ⟨(5,false),Or.inl ?_⟩
  decide +kernel
def keys47 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (4,true), (4,true), (4,true)]
theorem covered47 : Certified keys47 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys48 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (4,false), (5,false), (5,false)]
theorem covered48 : Certified keys48 := by
  refine ⟨(4,false),Or.inr ⟨true,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def keys49 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (4,false), (4,true), (4,true)]
theorem covered49 : Certified keys49 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
