import Bridge
open Finset
namespace Sumner.Repeated
variable {A B I J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [DecidableEq I] [DecidableEq J]
/-- Relabel the eight leaves and embed precisely the active parent labels. -/
theorem transportCertified (e : A ≃ B) (p : I ↪ J) (k : A → I × Bool)
    (h : B → J × Bool) (fit : ∀ a, h (e a) = (p (k a).1,(k a).2))
    (hc : Certified k) : Certified h := by
  classical
  let g (x : I × Bool) := (p x.1,x.2)
  have gi : Function.Injective g := by rintro ⟨a,b⟩ ⟨c,d⟩ eq; simpa [g] using eq
  obtain ⟨pin,cert⟩ := hc
  refine ⟨g pin,?_⟩
  let back (S : Finset B) := S.map e.symm.toEmbedding
  have img (S : Finset B) : S.image h = ((back S).image k).image g := by
    ext v
    simp only [mem_image,back,mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨k (e.symm b),⟨e.symm b,⟨b,hb,rfl⟩,rfl⟩,by simpa [g] using (fit (e.symm b)).symm⟩
    · rintro ⟨_,⟨_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩
      exact ⟨b,hb,by simpa [g] using fit (e.symm b)⟩
  have cc (S : Finset B) : Fintype.card A-(back S).card=Fintype.card B-S.card := by simp [back,Fintype.card_congr e]
  have mem (S : Finset B) (v : I × Bool) : g v ∈ S.image h ↔ v∈(back S).image k := by
    rw [img,mem_image]; exact ⟨fun ⟨w,hw,eq⟩ => gi eq ▸ hw,fun hv => ⟨v,hv,rfl⟩⟩
  have pull (S : Finset B) (o : Obstruction h (g pin) S) : Obstruction k pin (back S) := by
    refine ⟨fun a => o.omitted ((mem S _).2 a),fun i a b => o.separate (p i) ((mem S _).2 a) ((mem S _).2 b),by simpa [cc] using o.few,?_⟩
    intro b
    have sub : (groups k (back S) b).image g ⊆ groups h S b := by
      rintro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨(mem S z).2 (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    have bound := card_le_card sub
    rw [card_image_of_injective _ gi] at bound
    rw [cc]; exact bound.trans (o.capacity b)
  rcases cert with plain|⟨b,i,j,z,ij,iz,jz,mark⟩
  · exact Or.inl (fun S o => plain _ (pull S o))
  · refine Or.inr ⟨b,p i,p j,p z,p.injective.ne ij,p.injective.ne iz,p.injective.ne jz,?_⟩
    intro S o
    obtain ⟨d,hi,hj,hz⟩ := mark _ (pull S o)
    exact ⟨(cc S).symm.trans d,(mem S _).2 hi,(mem S _).2 hj,(mem S _).2 hz⟩

instance decidableObs [Fintype I] (k : A → I × Bool) (pin : I × Bool) (S : Finset A) :
    Decidable (Obstruction k pin S) :=
  decidable_of_iff (pin ∉ S.image k ∧ (∀ p, (p,true)∈S.image k → (p,false)∉S.image k) ∧
    Fintype.card A-S.card<4 ∧ ∀ b, (groups k S b).card≤2*(3-(Fintype.card A-S.card))+1)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.omitted,h.separate,h.few,h.capacity⟩⟩
end Sumner.Repeated
