import Transport
open Finset Sumner.Repeated
namespace Sumner.SixAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key48 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (2,true)]
theorem covered48 : Certified key48 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key49 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (1,false), (2,false), (2,false), (2,false)]
theorem covered49 : Certified key49 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key50 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (3,false), (3,true)]
theorem covered50 : Certified key50 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key51 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (1,false), (2,true), (3,true), (3,false)]
theorem covered51 : Certified key51 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key52 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,true), (2,true)]
theorem covered52 : Certified key52 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key53 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (1,false), (2,true), (2,false), (2,false)]
theorem covered53 : Certified key53 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key54 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,false), (2,true)]
theorem covered54 : Certified key54 := by
  refine ⟨(2,false),Or.inr ⟨true,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key55 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (1,false), (2,true), (2,true), (2,false)]
theorem covered55 : Certified key55 := by
  refine ⟨(2,true),Or.inr ⟨false,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key56 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,false), (2,false)]
theorem covered56 : Certified key56 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key57 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (1,false), (2,true), (2,true), (2,true)]
theorem covered57 : Certified key57 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key58 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (2,true)]
theorem covered58 : Certified key58 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key59 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (1,false), (1,false), (2,true), (2,false)]
theorem covered59 : Certified key59 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key60 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (1,true), (2,false)]
theorem covered60 : Certified key60 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key61 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (1,false), (1,false), (1,false), (2,true)]
theorem covered61 : Certified key61 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key62 : Fin 6 → Fin 2 × Bool := ![(0,true), (1,true), (1,true), (1,true), (1,true), (1,true)]
theorem covered62 : Certified key62 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key63 : Fin 6 → Fin 2 × Bool := ![(0,false), (1,false), (1,false), (1,false), (1,false), (1,false)]
theorem covered63 : Certified key63 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
end Sumner.SixAudit
