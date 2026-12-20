import Result17
import Census
namespace A000166.Quad.R18
open R13 R14 R15 R16

def sq961 := 0x48751ed890ea3db121d47b6243a8f6c48751ed890ea3db121d47b6243a8f6c48751ed890ea3db121d47b6243a8f6c48751ed890ea3db121d47b6243a8f6c48751ed890ea3db121d47b6243a8f6c48751ed890ea3db121d47b6243a8f6c48751ed890ea3db121d47b6243a8f6c48751ed890ea3db121d47b7
def row961 := 0x1b9be90d7737d21aee6fa435dcdf486bb9be90d7737d21aee6fa435dcdf486bb9be90d7737d21aee6fa435dcdf486bb9be90d7737d21aee6fa435dcdf486bb9be90d7737d21aee6fa435fcdf486bb9be90d7737d21aee6fa435dcdf486bb9be90d7737d21aee6fa435dcdf486bb9be90d7737d21aee6fa437
def f961 : Filter := ⟨440,193,401,262,465,0x11b7636ec6dd8dbb1b7636ec6df8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem index961 (n a : ℕ) (he : Even n) (hs : numDerangements n = a^2)
    (hn : n%31 = 28) : n%961 = 369 := by
  have h := checkedSquareRow_sound 961 sq961 row961 n a (by decide) (by decide +kernel) he hs
  have e : ∀ x : Fin 961, x.val%31 = 28 → row961.testBit x.val = true → x.val = 369 :=
    by decide +kernel
  exact e ⟨_,Nat.mod_lt n (by decide)⟩ (by change n%961%31 = 28; rwa [Nat.mod_mod_of_dvd n
    (by decide : 31 ∣ 961)]) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sound961 : Sound 465 f961 :=
  checked 465 ⟨961,9,465,440,193,465,0x11b7636ec6dd8dbb1b7636ec6df8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd,sq961,row961⟩ 401 262 (by decide +kernel)

theorem pass961 (i j k l : ℕ) (hc : Candidate i j k l) :
    f961.test i j k l = true := by
  have h := sound961 i j k l hc
  unfold Filter.test at h
  rw [reduceDot 465 _ _ _ _ _ _ _ _ _ (by decide : f961.d ∣ 465)] at h
  exact h

def case961 (i j k l : ℕ) := (440*i+193*j+401*k+262*l)%15 = 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem project961 (i j k l : ℕ) (hc : Candidate i j k l) (hp : case961 i j k l) :
    (440*i+193*j+401*k+262*l)%465 = 361 := by
  let x := 440*i+193*j+401*k+262*l
  have h : ∀ v : Fin 465, v.val%15 = 1 → (0x11b7636ec6dd8dbb1b7636ec6df8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd8dbb1b7636ec6dd:ℕ).testBit v.val = true → v.val = 361 :=
    by decide +kernel
  apply h ⟨x%465,Nat.mod_lt _ (by decide)⟩
  · change x%465%15 = 1
    rw [Nat.mod_mod_of_dvd x (by decide : 15 ∣ 465)]
    exact hp
  · exact pass961 i j k l hc

end A000166.Quad.R18
