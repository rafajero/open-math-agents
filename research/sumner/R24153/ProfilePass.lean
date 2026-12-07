import FiveBridge
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
namespace Sumner.Round53

theorem profilePass {A B I P : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    (C : Digraph P) [DecidableRel C.Adj] (e : A ≃ B) (p : I ↪ P) (k : A → I × Bool)
    (h : B → P × Bool) (fit : ∀ a, h (e a)=(p (k a).1,(k a).2))
    (pin : I × Bool) (i j : I) (ne : i≠j)
    (test : ∀ S, Obstruction k pin S → S.card≤2 ∧
       (((i,true)∈S.image k ∧ (j,false)∈S.image k) ∨ ((j,true)∈S.image k ∧ (i,false)∈S.image k))) :
    Pass C h := by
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
  let link (x y : P) := (x=p i ∧ y=p j) ∨ (x=p j ∧ y=p i)
  have apart := p.injective.ne ne
  refine ⟨g pin,link,?_,?_,?_,?_⟩
  · intro x h; rcases h with ⟨_,_⟩|⟨_,_⟩ <;> grind
  · intro x y; dsimp [link]; tauto
  · intro x y z a b; rcases a with ⟨_,_⟩|⟨_,_⟩ <;> rcases b with ⟨_,_⟩|⟨_,_⟩ <;> grind
  · intro S w
    obtain ⟨bound,a|a⟩ := test _ (pull S w.1)
    · exact ⟨by simpa [back] using bound,p i,p j,Or.inl ⟨rfl,rfl⟩,(mem S _).2 a.1,(mem S _).2 a.2⟩
    · exact ⟨by simpa [back] using bound,p j,p i,Or.inr ⟨rfl,rfl⟩,(mem S _).2 a.1,(mem S _).2 a.2⟩
end Sumner.Round53
