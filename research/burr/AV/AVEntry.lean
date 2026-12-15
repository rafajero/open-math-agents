import AVExit
namespace BurrP1.Twin.Spine.Prefix
open Finset SimpleGraph Wide Notch Tier Nine
open scoped Classical
variable {V : Type} [Fintype V] {c d m l n q L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {r : Fin c} {u : Fin d → Wide.Base c}
variable {f : V → ℕ} {p : Fin c → V} {w : V} {i : Fin c}
set_option maxHeartbeats 3200000

omit [Fintype V] in
theorem countIn (ori : ∀ x y, A x y → ¬A y x)
    (b : Frame A f r p w) (lex : Optimal A f r p w)
    (dl : Down A f w (p i) L) (lo : L<r.val) (il : i.val≤L)
    (Y : Finset V) (q : ℕ) (pay : ∀ j, p j ∈ Y → q<f (p j)) :
    (inc A Y (p i) ∩ Secure.segment p w (L+2)).card≤
      (prior p f i q).card+1+(if A w (p i) ∧ w∈Y then 1 else 0) := by
  let D := prior p f i q
  let k : Fin c := ⟨i.val+1,by omega⟩
  have kv : k.val=i.val+1 := rfl
  let Z : Finset V := if A w (p i) ∧ w∈Y then {w} else ∅
  have cz : Z.card ≤ if A w (p i) ∧ w∈Y then 1 else 0 := by unfold Z;split <;> simp
  have sub : inc A Y (p i) ∩ Secure.segment p w (L+2) ⊆ insert (p k) (D.image p) ∪ Z := by
    intro v hv
    obtain ⟨hx,hv⟩ := mem_inter.mp hv
    obtain ⟨mem,e⟩ := mem_filter.mp hx
    rcases mem_insert.mp hv with eq|inpath
    · subst v
      exact mem_union_right _ (by simp [Z,e,mem])
    obtain ⟨j,hj,rfl⟩ := mem_image.mp inpath
    have lim := (mem_filter.mp hj).2
    apply mem_union_left
    by_cases same : j=k
    · exact mem_insert.mpr (.inl (congrArg p same))
    have neq : j≠i := by rintro rfl;exact ori _ _ e e
    have prev : j.val+1≠i.val := fun h => ori _ _ e (b.path j i h)
    have next : j.val≤ i.val+1 := by
      by_contra! gt
      exact forbid b lex dl j gt (by omega) lo e
    exact mem_insert_of_mem (mem_image_of_mem p
      (mem_filter.mpr ⟨mem_univ _,by omega,pay j mem⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)) cz))
#print axioms countIn

theorem entries (ori : ∀ x y, A x y → ¬A y x)
    (b : Frame A f r p w) (lex : Optimal A f r p w)
    (dl : Down A f w (p i) L) (lo : L<r.val) (il : i.val≤L) (q : ℕ) :
    let B := Secure.segment p w (L+2)
    let e := if A w (p i) then 1 else 0
    (inc A (pool f q) (p i) ∩ B).card ≤
      (prior p f i q).card+1+(if q<f w then e else 0) ∧
      (inc A univ (p i) ∩ B).card ≤ i.val-1+1+e := by
  have S := countIn ori b lex dl lo il (pool f q) q (by
    intro j h
    have := b.pos j
    rcases (mem_filter.mp h).2 with u|u <;> omega)
  have T := countIn ori b lex dl lo il univ 0 (fun j _ => b.pos j)
  have eq : w∈pool f q ↔ q<f w := by simp [pool,b.wp.ne']
  simp only [eq] at S
  simp only [mem_univ,and_true] at T
  have bd := (priorBound b i 0).1
  dsimp only
  by_cases g : A w (p i) <;> by_cases h : q<f w <;> simp [g,h] at S T ⊢ <;> omega
#print axioms entries
end BurrP1.Twin.Spine.Prefix
