import CNBundle
/- Burr L13.5 CN. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c t b l r m : ℕ}

include ori in
omit [Fintype V] in
theorem sparseContact (H : Finset V) (mpos : 0<m)
    (low : ∀ x∈H, (out A H x).card < m) :
    (fromRel (fun x y : ↥H => A x.val y.val)).Colorable (2*m-1) := by
  let R := fun x y : ↥H => A x.val y.val
  by_contra no
  have chi : ((2*(m-1)+2 : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber := by
    rw [show 2*(m-1)+2=2*m-1+1 by omega,ENat.natCast_add,Nat.cast_one]
    apply le_of_not_gt
    intro less
    rw [ENat.lt_add_one_iff (ENat.natCast_ne_top _)] at less
    exact no (chromaticNumber_le_iff_colorable.mp less)
  obtain ⟨U,more⟩ := Density.denseCore R (fun x y => ori x.val y.val) chi
  have bound (x : ↥H) : (Density.out R U x).card ≤ m-1 := by
    have sub : (Density.out R U x).image Subtype.val ⊆ out A H x.val :=
      image_subset_iff.mpr fun i hi => mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
    have sz := card_le_card sub
    rw [card_image_of_injective _ Subtype.val_injective] at sz
    have := low _ x.property
    omega
  apply more.not_ge
  calc
    _ ≤ ∑ _x ∈ U, (m-1) := sum_le_sum fun x _ => bound x
    _ = _ := by simp [mul_comm]

#print axioms sparseContact

/- Sites may be achieved by arbitrary reroutings, provided the other
   members of H and the old parent stay free. -/
def Mobile (P : Finset V) (site : Branch t l → Fin c)
    (g : Branch t l → V) (z : Fin t) (H : Finset V) :=
  ∀ v∈H, ∃ q : Fin c → V, Path A q ∧ q (site (.inl z))=v ∧
    univ.image q ⊆ insert v P ∧ ∀ i, i≠.inl z → A (g i) (q (site i))

include ori in
theorem contact (F P : Finset V) (site : Branch t l → Fin c)
    (g : Branch t l → V) (z : Fin t) (off : g (.inl z)∉P)
    (bar : Barrier A F P g z b r (Route A site)) :
    ∃ (m : ℕ) (K : Finset V), 0<m ∧ m≤r ∧ g (.inl z)∉K ∧
      Disjoint P K ∧ K.card+m+1 ≤ t+l+b ∧
      ∀ H : Finset V, (∀ u∈H, u∉P ∪ K ∧ A u (g (.inl z)) ∧
        (u∈F ∨ K.card+m+1=t+l+b)) → Mobile A P site g z H →
      (∀ u∈H, (out A H u).card < m) ∧
      (fromRel (fun x y : ↥H => A x.val y.val)).Colorable (2*m-1) := by
  obtain ⟨m,K,pos,le,yk,dis,size,stop⟩ := bar
  refine ⟨m,K,pos,le,yk,dis,size,?_⟩
  intro H good mobile
  suffices low : ∀ u∈H, (out A H u).card < m from ⟨low,sparseContact A ori H pos low⟩
  intro u hu
  obtain ⟨up,uy,uf⟩ := good _ hu
  by_cases ne : (out A H u).Nonempty
  · obtain ⟨v,hv⟩ := ne
    obtain ⟨vH,uv⟩ := mem_filter.mp hv
    obtain ⟨vp,vy,_⟩ := good _ vH
    obtain ⟨q,path,atV,sub,att⟩ := mobile _ vH
    have apart : Disjoint (univ.image q) K := by
      apply Finset.disjoint_left.mpr
      intro i hi ki
      rcases mem_insert.mp (sub hi) with h|h
      · subst i;exact vp (mem_union_right _ ki)
      exact Finset.disjoint_left.mp dis h ki
    have free (x) (xp : x∉P ∪ K) (diff : x≠v) : x∉univ.image q ∪ K := by
      intro bad
      rcases mem_union.mp bad with p|k
      · exact xp (mem_union_left _ ((mem_insert.mp (sub p)).resolve_left diff))
      exact xp (mem_union_right _ k)
    have diff : u≠v := by rintro rfl;exact ori _ _ uv uv
    have low := stop _ _ ⟨q,path,rfl,rfl⟩ apart att u uf (free _ up diff) (by
      change A u (q (site (.inl z)));rwa [atV])
    let y := g (.inl z)
    have yn : y∉out A H u := by
      intro hy
      have a := (good y (mem_filter.mp hy).1).2.1
      exact ori _ _ a a
    have sub' : insert y ((out A H u).erase v) ⊆ out A univ u \ (univ.image q ∪ K) := by
      intro x hx
      rcases mem_insert.mp hx with h|h
      · subst x
        have yv : y ≠ v := by intro e; change A v y at vy;rw [e] at vy;exact ori _ _ vy vy
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,uy⟩,
          free _ (fun c => (mem_union.mp c).elim off yk) yv⟩
      obtain ⟨di,hx⟩ := mem_erase.mp h
      obtain ⟨xh,a⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,free _ (good x xh).1 di⟩
    have tail := lt_of_le_of_lt (card_le_card sub') low
    rw [card_insert_of_notMem (fun h => yn (mem_erase.mp h).2),card_erase_add_one hv] at tail
    exact tail
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact pos
#print axioms contact
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch
