import Transport
open Finset Sumner.Repeated
namespace Sumner.SixAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key64 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,false), (2,false), (2,true), (3,false), (3,true)]
theorem covered64 : Certified key64 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key65 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,true), (2,true), (2,false), (3,true), (3,false)]
theorem covered65 : Certified key65 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def key66 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,false), (2,false), (2,true), (2,true), (2,true)]
theorem covered66 : Certified key66 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key67 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,true), (2,true), (2,false), (2,false), (2,false)]
theorem covered67 : Certified key67 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key68 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,true), (2,true)]
theorem covered68 : Certified key68 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key69 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,true), (1,false), (2,true), (2,false), (2,false)]
theorem covered69 : Certified key69 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key70 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,false), (2,true)]
theorem covered70 : Certified key70 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key71 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,true), (1,false), (2,true), (2,true), (2,false)]
theorem covered71 : Certified key71 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key72 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,false), (2,false)]
theorem covered72 : Certified key72 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key73 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,true), (1,false), (2,true), (2,true), (2,true)]
theorem covered73 : Certified key73 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key74 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (1,true), (2,false), (2,false)]
theorem covered74 : Certified key74 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key75 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,true), (1,false), (1,false), (2,true), (2,true)]
theorem covered75 : Certified key75 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key76 : Fin 6 → Fin 2 × Bool := ![(0,true), (1,false), (1,true), (1,true), (1,true), (1,true)]
theorem covered76 : Certified key76 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key77 : Fin 6 → Fin 2 × Bool := ![(0,false), (1,true), (1,false), (1,false), (1,false), (1,false)]
theorem covered77 : Certified key77 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key78 : Fin 6 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,false), (1,true), (1,true)]
theorem covered78 : Certified key78 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key79 : Fin 6 → Fin 2 × Bool := ![(0,false), (1,true), (1,true), (1,true), (1,false), (1,false)]
theorem covered79 : Certified key79 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
end Sumner.SixAudit
