import Transport
open Finset Sumner.Repeated
namespace Sumner.SixAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key96 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,false), (1,true)]
theorem covered96 : Certified key96 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key97 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,false), (0,false), (1,true), (1,true), (1,false)]
theorem covered97 : Certified key97 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def key98 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (0,true), (1,false), (1,true)]
theorem covered98 : Certified key98 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key99 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,false), (0,false), (0,false), (1,true), (1,false)]
theorem covered99 : Certified key99 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def key100 : Fin 6 → Fin 1 × Bool := ![(0,true), (0,true), (0,true), (0,true), (0,true), (0,true)]
theorem covered100 : Certified key100 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key101 : Fin 6 → Fin 1 × Bool := ![(0,false), (0,false), (0,false), (0,false), (0,false), (0,false)]
theorem covered101 : Certified key101 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def key102 : Fin 6 → Fin 3 × Bool := ![(0,false), (0,true), (1,false), (1,true), (2,false), (2,true)]
theorem covered102 : Certified key102 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def key103 : Fin 6 → Fin 3 × Bool := ![(0,true), (0,false), (1,true), (1,false), (2,true), (2,false)]
theorem covered103 : Certified key103 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key104 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,true), (1,false), (1,true), (1,true), (1,true)]
theorem covered104 : Certified key104 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key105 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,false), (1,true), (1,false), (1,false), (1,false)]
theorem covered105 : Certified key105 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key106 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,true), (0,true), (1,false), (1,false), (1,true)]
theorem covered106 : Certified key106 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key107 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,false), (0,false), (1,true), (1,true), (1,false)]
theorem covered107 : Certified key107 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def key108 : Fin 6 → Fin 1 × Bool := ![(0,false), (0,true), (0,true), (0,true), (0,true), (0,true)]
theorem covered108 : Certified key108 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key109 : Fin 6 → Fin 1 × Bool := ![(0,true), (0,false), (0,false), (0,false), (0,false), (0,false)]
theorem covered109 : Certified key109 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def key110 : Fin 6 → Fin 1 × Bool := ![(0,false), (0,false), (0,true), (0,true), (0,true), (0,true)]
theorem covered110 : Certified key110 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key111 : Fin 6 → Fin 1 × Bool := ![(0,true), (0,true), (0,false), (0,false), (0,false), (0,false)]
theorem covered111 : Certified key111 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
end Sumner.SixAudit
