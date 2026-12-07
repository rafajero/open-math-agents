import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys200 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (1,true), (2,false), (2,false), (2,false), (2,false)]
theorem covered200 : Certified keys200 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys201 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (1,true), (1,true), (2,false), (2,false), (2,true)]
theorem covered201 : Certified keys201 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys202 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (1,true), (1,true), (2,false), (2,false), (2,false)]
theorem covered202 : Certified keys202 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys203 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (1,true), (1,true), (1,true), (2,false), (2,false)]
theorem covered203 : Certified keys203 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys204 : Fin 8 → Fin 2 × Bool := ![(0,true), (1,false), (1,true), (1,true), (1,true), (1,true), (1,true), (1,true)]
theorem covered204 : Certified keys204 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys205 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (1,false), (2,false), (2,false), (3,false), (3,false), (3,true)]
theorem covered205 : Certified keys205 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def keys206 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (1,false), (2,false), (2,false), (3,false), (3,false), (3,false)]
theorem covered206 : Certified keys206 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys207 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (2,false), (2,false), (2,true), (2,true), (2,true)]
theorem covered207 : Certified keys207 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def keys208 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (2,false), (2,false), (2,false), (2,true), (2,true)]
theorem covered208 : Certified keys208 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def keys209 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (2,false), (2,false), (2,false), (2,false), (2,true)]
theorem covered209 : Certified keys209 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
