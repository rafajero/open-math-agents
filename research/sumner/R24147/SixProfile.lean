import SixForced
import Cert0
import Cert1
import Cert2
import Cert3
import Cert4
import Cert5
import Cert6
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
namespace Sumner.SixAudit
open Sumner.Repeated
def Covered {A I : Type} [Fintype A] [DecidableEq I] (key : A → I × Bool) : Prop :=
  Certified key ∨ ∃ pin x y b c, x≠y ∧
    ∀ S, Obstruction key pin S → S.card≤(if b=c then 4 else 3) ∧
                (x,b)∈S.image key ∧ (y,c)∈S.image key
theorem cover_p0r0 : Covered p0r0 := Or.inr ⟨(2,true),0,1,true,true,by decide,forced_p0r0⟩
theorem cover_p0r1 : Covered p0r1 := Or.inr ⟨(2,false),0,1,false,false,by decide,forced_p0r1⟩
theorem cover_p4r0 : Covered p4r0 := Or.inr ⟨(0,true),1,2,false,true,by decide,forced_p4r0⟩
theorem cover_p4r1 : Covered p4r1 := Or.inr ⟨(0,false),1,2,true,false,by decide,forced_p4r1⟩
theorem cover_p5r0 : Covered p5r0 := Or.inr ⟨(1,false),0,2,true,false,by decide,forced_p5r0⟩
theorem cover_p5r1 : Covered p5r1 := Or.inr ⟨(1,true),0,2,false,true,by decide,forced_p5r1⟩
theorem cover_p6r0 : Covered p6r0 := Or.inr ⟨(0,true),1,2,true,true,by decide,forced_p6r0⟩
theorem cover_p6r1 : Covered p6r1 := Or.inr ⟨(0,false),1,2,false,false,by decide,forced_p6r1⟩
theorem cover_p7r0 : Covered p7r0 := Or.inr ⟨(0,true),1,2,true,false,by decide,forced_p7r0⟩
theorem cover_p7r1 : Covered p7r1 := Or.inr ⟨(0,false),1,2,false,true,by decide,forced_p7r1⟩
theorem cover_p8r0 : Covered p8r0 := Or.inr ⟨(2,false),0,1,true,true,by decide,forced_p8r0⟩
theorem cover_p8r1 : Covered p8r1 := Or.inr ⟨(2,true),0,1,false,false,by decide,forced_p8r1⟩
theorem cover_p9r0 : Covered p9r0 := Or.inr ⟨(0,true),1,2,true,false,by decide,forced_p9r0⟩
theorem cover_p9r1 : Covered p9r1 := Or.inr ⟨(0,false),1,2,false,true,by decide,forced_p9r1⟩
theorem cover_p10r0 : Covered p10r0 := Or.inr ⟨(0,false),0,1,true,false,by decide,forced_p10r0⟩
theorem cover_p10r1 : Covered p10r1 := Or.inr ⟨(0,true),0,1,false,true,by decide,forced_p10r1⟩
theorem cover_p11r0 : Covered p11r0 := Or.inr ⟨(0,true),0,1,false,true,by decide,forced_p11r0⟩
theorem cover_p11r1 : Covered p11r1 := Or.inr ⟨(0,false),0,1,true,false,by decide,forced_p11r1⟩

theorem embeds_profile {W V I : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [DecidableEq I] {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (key : Fin 6 → I × Bool) (cert : Covered key) (e : Fin 6 ≃ {w // T.degree w=1})
    (p : I ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key a).1,(key a).2)) :
    Embeds D G := by
  rcases cert with plain | ⟨pin,x,y,b,c,xy,forced⟩
  · apply embeds_six_selected hW T hT hO hV t hc hk hs parent adj
    exact transportCertified e p key _ fit plain
  · apply embeds_six_pair hW T hT hO hV t hc hk hs parent adj
    exact ⟨(p pin.1,pin.2),p x,p y,b,c,p.injective.ne xy,transportForcedPair e p key _ fit pin x y b c _ forced⟩
end Sumner.SixAudit
