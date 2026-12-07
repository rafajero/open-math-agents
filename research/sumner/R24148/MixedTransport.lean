import MixedSelect
open Finset
namespace Sumner.Repeated
variable {A B I J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [DecidableEq I] [DecidableEq J]
/-- Relabel the eight leaves and embed precisely the active parent labels. -/
theorem transportMixedSix (e : A ≃ B) (p : I ↪ J) (k : A → I × Bool)
    (h : B → J × Bool) (fit : ∀ a, h (e a) = (p (k a).1,(k a).2))
    (pin : I × Bool) (x y : I) (b : Bool) (u : I) (c : Bool)
    (forced : ∀ S, Obstruction k pin S →
      (S.card=4 ∧ (x,b)∈S.image k ∧ (y,b)∈S.image k) ∨ (S.card≤3 ∧ (u,c)∈S.image k)) :
    ∀ S, Obstruction h (p pin.1,pin.2) S →
      (S.card=4 ∧ (p x,b)∈S.image h ∧ (p y,b)∈S.image h) ∨ (S.card≤3 ∧ (p u,c)∈S.image h) := by
  classical
  let g (x : I × Bool) := (p x.1,x.2)
  have gi : Function.Injective g := by rintro ⟨a,b⟩ ⟨c,d⟩ eq; simpa [g] using eq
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
  intro S o
  rcases forced _ (pull S o) with ⟨size,ix,iy⟩|⟨size,iu⟩
  · exact Or.inl ⟨by simpa [back] using size,(mem S _).2 ix,(mem S _).2 iy⟩
  · exact Or.inr ⟨by simpa [back] using size,(mem S _).2 iu⟩
end Sumner.Repeated
