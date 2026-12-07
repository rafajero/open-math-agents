import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys170 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (1,true), (2,false), (2,true), (2,true)]
theorem covered170 : Certified keys170 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys171 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (1,true), (2,false), (2,false), (2,true)]
theorem covered171 : Certified keys171 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys172 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (1,true), (2,false), (2,false), (2,false)]
theorem covered172 : Certified keys172 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys173 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (1,true), (1,true), (2,false), (2,true)]
theorem covered173 : Certified keys173 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys174 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (1,true), (1,true), (2,false), (2,false)]
theorem covered174 : Certified keys174 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys175 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (1,true), (1,true), (1,true), (2,false)]
theorem covered175 : Certified keys175 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys176 : Fin 8 → Fin 2 × Bool := ![(0,true), (1,true), (1,true), (1,true), (1,true), (1,true), (1,true), (1,true)]
theorem covered176 : Certified keys176 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys177 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,false), (2,false), (2,true), (3,false), (3,true), (4,false), (4,true)]
theorem covered177 : Certified keys177 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys178 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (2,false), (2,true), (3,false), (3,true), (3,true), (3,true)]
theorem covered178 : Certified keys178 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys179 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (2,false), (2,true), (3,false), (3,false), (3,true), (3,true)]
theorem covered179 : Certified keys179 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
