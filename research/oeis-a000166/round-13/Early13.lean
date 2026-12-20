import Bits
namespace A000166.Quad.R13
def f12q61 : Filter := ⟨22,19,10,17,6,0x3d⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound12q61 : Sound 12 f12q61 :=
  checked 12 ⟨61,4,30,22,19,6,0x3d,0x1713e6940a59f23b,0x123636843a110017⟩ 10 17 (by decide +kernel)
def f12q73 : Filter := ⟨1,33,23,21,12,0xfdf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound12q73 : Sound 12 f12q73 :=
  checked 12 ⟨73,25,36,1,33,12,0xfdf,0x1eb22c742790b8d135f,0x18f476bbf14bd18885f⟩ 23 21 (by decide +kernel)
def f12q97 : Filter := ⟨1,31,25,41,12,0xff7⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound12q97 : Sound 12 f12q97 :=
  checked 12 ⟨97,25,48,1,31,12,0xff7,0x1eb628b476067981b8b451b5f,0x9ee53a07cf046737e195efbf⟩ 25 41 (by decide +kernel)
def rules12 : List Filter := [f12q61, f12q73, f12q97]
theorem ok12 : valid 12 rules12 := by
  intro r hr
  simp only [rules12, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨by decide,sound12q61⟩
  · exact ⟨by decide,sound12q73⟩
  · exact ⟨by decide,sound12q97⟩
def f36q19 : Filter := ⟨7,6,5,1,9,0xdd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound36q19 : Sound 36 f36q19 :=
  checked 36 ⟨19,4,9,7,6,9,0xdd,0x30af3,0x49a1f⟩ 5 1 (by decide +kernel)
def f36q37 : Filter := ⟨5,14,11,7,18,0x36f7d⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound36q37 : Sound 36 f36q37 :=
  checked 36 ⟨37,4,18,5,14,18,0x36f7d,0x165e211e9b,0x93f451fb7⟩ 11 7 (by decide +kernel)
def f36q73 : Filter := ⟨1,33,23,21,36,0xe9f3dc0c7⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound36q73 : Sound 36 f36q73 :=
  checked 36 ⟨73,25,36,1,33,36,0xe9f3dc0c7,0x1eb22c742790b8d135f,0x18f476bbf14bd18885f⟩ 23 21 (by decide +kernel)
def f36q433 : Filter := ⟨1,149,58,16,36,0xffffffdff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound36q433 : Sound 36 f36q433 :=
  checked 36 ⟨433,25,216,1,149,36,0xffffffdff,0x1eb738bc3f523f842aacd8206ebb459463367696da503404e3e62e79d19f1c80b0296da5b9b318a68b75d8106cd55087f12bf0f473b5f,0x11b553a32cc8d245365137644eff07b0f4325a75f9279cd91b8a0f925a6a5a4b4eff8f5badc7f93f7732a111827b33db5d3c638640f3f⟩ 58 16 (by decide +kernel)
def rules36 : List Filter := [f36q19, f36q37, f36q73, f36q433]
theorem ok36 : valid 36 rules36 := by
  intro r hr
  simp only [rules36, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by decide,sound36q19⟩
  · exact ⟨by decide,sound36q37⟩
  · exact ⟨by decide,sound36q73⟩
  · exact ⟨by decide,sound36q433⟩
def f180q11 : Filter := ⟨4,2,1,4,5,0x1c⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q11 : Sound 180 f180q11 :=
  checked 180 ⟨11,4,5,4,2,5,0x1c,0x23b,0x7ff⟩ 1 4 (by decide +kernel)
def f180q31 : Filter := ⟨5,13,11,7,15,0x46df⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q31 : Sound 180 f180q31 :=
  checked 180 ⟨31,9,15,5,13,15,0x46df,0x121d47b7,0x7e6fa437⟩ 11 7 (by decide +kernel)
def f180q41 : Filter := ⟨2,19,11,13,20,0x77baf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q41 : Sound 180 f180q41 :=
  checked 180 ⟨41,36,20,2,19,20,0x77baf,0x1b382b50737,0x1796995df9f⟩ 11 13 (by decide +kernel)
def f180q61 : Filter := ⟨22,19,10,17,30,0x9851c45⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q61 : Sound 180 f180q61 :=
  checked 180 ⟨61,4,30,22,19,30,0x9851c45,0x1713e6940a59f23b,0x123636843a110017⟩ 10 17 (by decide +kernel)
def f180q181 : Filter := ⟨66,15,74,85,90,0x274b5a7da6236e3653b8489⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q181 : Sound 180 f180q181 :=
  checked 180 ⟨181,4,90,66,15,90,0x274b5a7da6236e3653b8489,0x1717e2151bcfb266b4947840878a4b59937cf62a11fa3b,0x1950d953f7f5b650443a78972499676a84d138c5c253b7⟩ 74 85 (by decide +kernel)
def f180q241 : Filter := ⟨18,1,47,111,60,0x67ddf6fbff5d3bf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q241 : Sound 180 f180q241 :=
  checked 180 ⟨241,49,120,18,1,60,0x67ddf6fbff5d3bf,0x1fba6a35a231798f24257c4cba0e12fd21c174c8fa9093c67a3116b15977f,0x11a200be3554ddaa051f7234b62f82c87c20dfcdd76951a22d553bd75025f⟩ 47 111 (by decide +kernel)
def f180q271 : Filter := ⟨35,7,30,59,45,0x1b7ebfff3afd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q271 : Sound 180 f180q271 :=
  checked 180 ⟨271,36,135,35,7,45,0x1b7ebfff3afd,0x120d15b642339a3861580a1fc6dd5e913d437685449c07afe579e3a633bd92574fb7,0x6c20dd434848fed1f21e3953e4ff89622dc7f04f9d6976e98f105f50e22576d95057⟩ 30 59 (by decide +kernel)
def f180q541 : Filter := ⟨226,258,133,99,90,0x1ff7feffefdeffdffbfdffd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q541 : Sound 180 f180q541 :=
  checked 180 ⟨541,4,270,226,258,90,0x1ff7feffefdeffdffbfdffd,0x175267de4e15711a690ef22343f3a49f19f7ec4c529fce872a8146d19f2db506a0b00341582b6d3e62d8a055385cfe528c8dfbe63e4973f0b113dc259623aa1c9ef992bb,0x134e614b5860b6f5e1f2e6deb251596e1fa2c7a60ea98b141c1379d660880555d26f7333cd3e71b6fa78ffd462f0bbe8e71a11e5f3406243fdef79c476ce9a5fad6c4d57⟩ 133 99 (by decide +kernel)
def f180q601 : Filter := ⟨250,1,270,185,60,0xf6fffffffffffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q601 : Sound 180 f180q601 :=
  checked 180 ⟨601,49,300,250,1,60,0xf6fffffffffffff,0x1fbb6a7ca361fa83352db01aab2255792dcd27cb28500e76277c74309cdcbf0822ce839871afd6386705cd1043f4ece430b8fb91b9c028534f92ced27aa913556036d2b3057e1b14f95b77f,0x17427f9a9e0990d7c905404c7e5b39a003556c7311edd06fab13cc82ad954f6df18f06bde8c3dae7db04fb7d142cae4d42fdbd69ab0372887352ce0774c1ab3d03084c1dac4176e2cc4d31f⟩ 270 185 (by decide +kernel)
def f180q1801 : Filter := ⟨242,92,211,70,180,0xfffffbffffeffffffffffffefffff7fffffffffffffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q1801 : Sound 180 f180q1801 :=
  checked 180 ⟨1801,121,900,242,92,180,0xfffffbffffeffffffffffffefffff7fffffffffffffff,0x1ffafb36af2d3da266bc33982bde7071b0e26e90683a4b11337a9ee4fc10ed4b7c56e024b3a74905f2056f61937d4d582d28bf220eb3a1d3be954d03a2c8827cef9199e3e44425c23c2f65fdc61c559aad70108de6b8a40e0c3dfa9dc3c9ca41779d27563aa9212512b3782a650ecc6b3ff358cdc299507b352292125571ab92e7ba094e4f0ee57ef0c1c094759ec4203ad566a8e18efe9bd0f10e90889f1e6627dcf9044d1702caa5f72e1735c113f452d06acafb261bda813e824b9734901da8fb4adc20fc9de57b322349705825d91c363839ef506730f59916f2d3d5b37d7ff,0x818bd2c175eccfb6f6274c7962ebab5d654e0e43af834f9fe59a2899df3561cdc327910f6e23197a573662c888fcaf965aee5cc8c5524078e6f508494a0d73bdf4f3763f2a6512e66d7156cc261d956b0de7328113a7a97cfc6ff36e556f5a3369a5884740c111e3bc086a2b25c27303598eb0c100c68713be100e4a7df7326598e03bc62d6f51034b76628ee973d83281433b4739f4130f0910261c2df7a12b553064ef07cb3ce7fe345099063dc4dcfa04c46c38d24533095ee3d4297351af1cb6fdb87b0f2ff532006df0931118e7a759755f9dabfb73562046f7662e769fdf⟩ 211 70 (by decide +kernel)
def f180q2161 : Filter := ⟨1018,565,272,1002,180,0xfffffffffefffffffffffffffffffffffffefff7fffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q2161 : Sound 180 f180q2161 :=
  checked 180 ⟨2161,529,1080,1018,565,180,0xfffffffffefffffffffffffffffffffffffefff7fffff,0x1fbf7abcba673ec23e24b5b83ea291317fe064d339db2f046fb6247319187d1ceeafa500f49288292b1ace2972bc04c5a7bb79a16495f97d0b0d0a50ef8c5f87e2e232bf64d95103b89758375300325d236c4b7687a0660ced377ed450c7958f20be3e28bb5e211cf4d30c8fbe58bacd463852880270cc56f2ab46d4cbab51faa062e4616d263efdf192da189d18157e2b574cad8b553da8cc39004528718acd7469f7c4c32cbce211eb7451f1f413c6a78c28adfbb2dcc1981785bb48db12e930032bb06ba477022a6c9bf5311d1f87e8c7dc2942c342fa7ea49a167b77968c80f53a51cd6352504524bc0297d5dce2f862633891b7d883d36e732c981ffa322515f076b491f10df39974f57bf7f,0x6235e05abb8cbc68c26aa3cf118af0752a2d1a89831438e78ab133a5efe888dfd21067b8d7043ea1dfceef448d5ab5cd597f1bfb8762333a68cfe3227c9086a6f053805797fca58f26b693f90c8dd55cbef7f05aafe8582bb17785c407d95835f28594f2472cc32ef1e3e37855c3ea9cff86e78910786bd231c812742eef1032606b9aa87b245acd2d7a044e7be14cb6f664052db49269013c6b8ba800151ad8b2a532ff58deed0da46c56cb5aaeb7a8f97e118aaf8e35f28973c69b832632b2783a34ac750c1b81461cf0c595e57ada545b3b0028cf892aacd5bccff609637959ed6ef2858e24f484c7571dbfa1df61069ae9577030822910d8b9e0169a2f1ea55581748b3fd9f8c3c9b032873f⟩ 272 1002 (by decide +kernel)
def f180q2521 : Filter := ⟨690,1156,332,1,180,0xffffffffffffffffffffefffffffffffffffffbffffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sound180q2521 : Sound 180 f180q2521 :=
  checked 180 ⟨2521,289,1260,690,1156,180,0xffffffffffffffffffffefffffffffffffffffbffffff,0x1ffbeb3ee6793aa3f0e4fe0d3b72213fa842a4c7aaf047cd3f29b93070092fbb3201d1767482d5af6722b841d4fed3c86bec274a6f0c6910a941565863ab3f7d2d31111ac958bcf4bdd24073c8ce37e9e0bd21272f40840bcdc2fab6d82e8740a76ab69164e99664e7fd5695a61c1c43631d841cc8e19e51b13e76392aacfe893798294d1c591b77920dcf077b82ac832a8edd30d410e83ac75382b569bff65ab5072b8d705c20ac32edc55304d5077b83cec127bb6268e2ca5067b245fcd55271b9f23629e61c4ce086e31b08e0e196a5aaff9c99a65c9a25b55b940b85d06db57d0ecf40840bd39212f41e5fb1cc4f38092ef4bcf46a4d622232d2fbf3571869aa0a542258c3d94b90df584f2dfcae0875139bd6ad04b9ba2e013377d24038327653f2cf883d578c950857f2113b72c1fc9c3f1572799df35f7ff,0x1dbdb7ef81a7d899b912d56e1d5c167a7a567efce705ef97f16fec335f3aa63b54a2f0d6e21588cb0c8f87da2b8837af6a0a4715c7a3dd2d7c15bf2016196774a01125413370e7219400b6042e816e663f2a5c291b3e318df48ae95678b8197ea5bc7a194c058b86d116c7f0d4aeff249f00b301e744298f1d831ff1bc2b6325974e9796b04c3c41e706f4dc8bf7dcc6054a7f773d651f053ad24616f360c9c39b8b9fb4cee1a23f184a5c792858d610a1856c366d98aa7d47d6100b22ef49d871b5674f05339d961c7caed22c0c5e512125e8df332d7672d9816d3608eee34dd0e8e7b86a832f4636a01dfbf35bea3cdedb724d9504306f4a1f340ea28e72ed6268fabe16125866ffd87dad4b478b5879ecb1f9acb2eda07ab81a20739eaecaa2e802e6e4ed11162aee784dd570d58d27c008d0118509d78e2f69f⟩ 332 1 (by decide +kernel)
def rules180 : List Filter := [f180q11, f180q31, f180q41, f180q61, f180q181, f180q241, f180q271, f180q541, f180q601, f180q1801, f180q2161, f180q2521]
theorem ok180 : valid 180 rules180 := by
  intro r hr
  simp only [rules180, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide,sound180q11⟩
  · exact ⟨by decide,sound180q31⟩
  · exact ⟨by decide,sound180q41⟩
  · exact ⟨by decide,sound180q61⟩
  · exact ⟨by decide,sound180q181⟩
  · exact ⟨by decide,sound180q241⟩
  · exact ⟨by decide,sound180q271⟩
  · exact ⟨by decide,sound180q541⟩
  · exact ⟨by decide,sound180q601⟩
  · exact ⟨by decide,sound180q1801⟩
  · exact ⟨by decide,sound180q2161⟩
  · exact ⟨by decide,sound180q2521⟩
end A000166.Quad.R13
