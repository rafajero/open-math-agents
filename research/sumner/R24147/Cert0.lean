import Transport
open Finset Sumner.Repeated
namespace Sumner.SixAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key0 : Fin 6 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (4,true)]
theorem covered0 : Certified key0 := by
  refine ⟨(4,true),Or.inl ?_⟩
  decide +kernel
def key1 : Fin 6 → Fin 5 × Bool := ![(0,false), (1,false), (2,false), (3,false), (4,false), (4,false)]
theorem covered1 : Certified key1 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def key2 : Fin 6 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (4,true)]
theorem covered2 : Certified key2 := by
  refine ⟨(0,true),Or.inr ⟨true,1,2,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key3 : Fin 6 → Fin 5 × Bool := ![(0,false), (1,false), (2,false), (3,false), (4,true), (4,false)]
theorem covered3 : Certified key3 := by
  refine ⟨(0,false),Or.inr ⟨false,1,2,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key4 : Fin 6 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (4,false)]
theorem covered4 : Certified key4 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def key5 : Fin 6 → Fin 5 × Bool := ![(0,false), (1,false), (2,false), (3,false), (4,true), (4,true)]
theorem covered5 : Certified key5 := by
  refine ⟨(4,true),Or.inl ?_⟩
  decide +kernel
def key6 : Fin 6 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (4,false)]
theorem covered6 : Certified key6 := by
  refine ⟨(3,true),Or.inr ⟨true,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key7 : Fin 6 → Fin 5 × Bool := ![(0,false), (1,false), (2,false), (3,false), (3,false), (4,true)]
theorem covered7 : Certified key7 := by
  refine ⟨(3,false),Or.inr ⟨false,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key8 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (3,true), (3,true), (3,true)]
theorem covered8 : Certified key8 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def key9 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,false), (3,false), (3,false), (3,false)]
theorem covered9 : Certified key9 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def key10 : Fin 6 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (4,true)]
theorem covered10 : Certified key10 := by
  refine ⟨(3,false),Or.inr ⟨true,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key11 : Fin 6 → Fin 5 × Bool := ![(0,false), (1,false), (2,false), (3,true), (4,true), (4,false)]
theorem covered11 : Certified key11 := by
  refine ⟨(3,true),Or.inr ⟨false,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key12 : Fin 6 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (4,false)]
theorem covered12 : Certified key12 := by
  refine ⟨(4,false),Or.inr ⟨true,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key13 : Fin 6 → Fin 5 × Bool := ![(0,false), (1,false), (2,false), (3,true), (4,true), (4,true)]
theorem covered13 : Certified key13 := by
  refine ⟨(4,true),Or.inr ⟨false,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key14 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,true), (3,true)]
theorem covered14 : Certified key14 := by
  refine ⟨(0,true),Or.inr ⟨true,1,2,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key15 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,false), (3,true), (3,false), (3,false)]
theorem covered15 : Certified key15 := by
  refine ⟨(0,false),Or.inr ⟨false,1,2,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
end Sumner.SixAudit
