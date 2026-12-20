import Grid0
import Grid1
import Grid2
import Grid3
import Grid4
import CacheLive
import CacheDense

namespace A000166.Quad.R16
open QuadLift R13 R14 R15

def grid := grid0 ++ grid1 ++ grid2 ++ grid3 ++ grid4

theorem validGrid : grid.all impossible = true := by
  simp only [grid,List.all_append,validGrid0,validGrid1,validGrid2,validGrid3,validGrid4]
  rfl

theorem avoidGrid (i j k l : ℕ) (hc : Candidate i j k l) :
    ∀ b ∈ grid, ¬ inside (i%36) (j%36) (k%36) (l%36) b := by
  intro b hm
  rintro ⟨hk,hs⟩
  apply outside i j k l hc b (List.all_eq_true.mp validGrid b hm)
  constructor
  · intro u hu
    have h := hk u hu
    unfold fits at h
    have hu1 : rule u.1 ∈ rules180 := List.getElem_mem _
    rw [tag36 (rule u.1) (ok180 _ hu1).1] at h
    exact h
  · intro z hz
    have h := hs z hz
    rwa [tag36 s37 (by decide),tag36 s41 (by decide)] at h

def axis (a b c d : ℕ) : Prop :=
  (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ d = 0) ∨
  (a = 0 ∧ c = 0 ∧ d = 0) ∨ (b = 0 ∧ c = 0 ∧ d = 0)

def early (i j k l : ℕ) :=
  rules12.all (fun r => r.test (i%12) (j%12) (k%12) (l%12)) &&
  rules36.all (fun r => r.test i j k l)

theorem early_hit (i j k l : ℕ) (hc : Candidate i j k l) :
    early (i%36) (j%36) (k%36) (l%36) = true := by
  simp only [early,Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 36),Bool.and_eq_true,List.all_eq_true]
  exact ⟨fun r hr => (ok12 r hr).2 i j k l hc,fun r hr => (ok36 r hr).2 i j k l hc⟩

def new36 := psCacheLive ++ psCacheDense

theorem noNew (i j k l : ℕ) (hc : Candidate i j k l) :
    (i%36,j%36,k%36,l%36) ∉ new36 := by
  intro hm
  apply excludeBlock hc
  have h : new36.all (atPoint block) = true := by
    rw [← allRowsEq,new36,List.all_append,okCacheLive,okCacheDense]; rfl
  exact point_get block new36 h _ _ _ _ hm

end A000166.Quad.R16
