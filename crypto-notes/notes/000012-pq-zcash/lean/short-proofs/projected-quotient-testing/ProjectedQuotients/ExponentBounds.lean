import ProjectedQuotients.StaggeredTestDefinitions
import ProjectedQuotients.SumBounds
import PolyMultipliers.IntegerCertificates
/-! Upper bounds in the exponent, in units of 1/65536 bit. `F x` is a table just below `65536 lg x!`. -/
open Finset
namespace ProjQuotientTest.StaggerCheckTables
open PolyMultLevels (force force_eq)
noncomputable section
def E (a : ℝ) : ℝ := (2 : ℝ) ^ (a / 65536)
lemma E_pos (a : ℝ) : 0 < E a := Real.rpow_pos_of_pos two_pos _
lemma E_add (a b : ℝ) : E (a + b) = E a * E b := by rw [E, add_div, Real.rpow_add two_pos]; rfl
lemma E_mono {a b : ℝ} (h : a ≤ b) : E a ≤ E b :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
lemma E_zero : E 0 = 1 := by simp [E]
lemma E_nat (m : ℕ) : E (65536 * m) = 2 ^ m := by
  rw [E, mul_div_cancel_left₀ _ (by norm_num), Real.rpow_natCast]
lemma E_neg (a : ℝ) : E (-a) = 1 / E a := by
  rw [eq_div_iff (E_pos a).ne', ← E_add, neg_add_cancel, E_zero]
lemma E_pow (a : ℝ) (m : ℕ) : E a ^ m = E (a * m) := by
  induction m with
  | zero => simp [E_zero]
  | succ m ih => rw [pow_succ, ih, ← E_add]; congr 1; push_cast; ring
lemma mulE {x y a b : ℝ} (hx : x ≤ E a) (hy : y ≤ E b) (y0 : 0 ≤ y) : x * y ≤ E (a + b) := by
  rw [E_add]; exact mul_le_mul hx hy y0 (E_pos a).le
lemma divE {x y a b : ℝ} (hx : x ≤ E a) (hy : E b ≤ y) : x / y ≤ E (a - b) := by
  rw [sub_eq_add_neg, E_add, E_neg, mul_one_div]
  exact div_le_div₀ (E_pos a).le hx (E_pos b) hy
lemma leE {x a b : ℝ} (hx : x ≤ E a) (h : a ≤ b) : x ≤ E b := hx.trans (E_mono h)
lemma natE {c m : ℕ} (h : c ≤ 2 ^ m) : (c : ℝ) ≤ E (65536 * m) := by rw [E_nat]; exact_mod_cast h
lemma twoE : (2 : ℝ) ≤ E 65536 := by simpa using (E_nat 1).ge
lemma oneE : (1 : ℝ) ≤ E 0 := E_zero.ge
lemma root_le {m a : ℕ} (h : 2 ^ a ≤ m ^ 65536) : E a ≤ m := by
  refine le_of_pow_le_pow_left₀ (n := 65536) (by norm_num) (by positivity) ?_
  rw [E_pow, mul_comm, Nat.cast_ofNat, E_nat]; exact_mod_cast h
lemma le_root {m a : ℕ} (h : m ^ 65536 ≤ 2 ^ a) : m ≤ E a := by
  refine le_of_pow_le_pow_left₀ (n := 65536) (by norm_num) (E_pos _).le ?_
  rw [E_pow, mul_comm, Nat.cast_ofNat, E_nat]; exact_mod_cast h

/-- `65536 · 2^(a/65536)`, rounded up along the chord -/
def up (a : ℕ) : ℕ := force a fun a => (65536 + a % 65536) * 2 ^ (a / 65536)
lemma E_up (a : ℕ) : E (a + 65536 * 16) ≤ up a := by
  have h : (a : ℝ) = (a % 65536 : ℕ) + 65536 * (a / 65536 : ℕ) := by exact_mod_cast (Nat.mod_add_div a _).symm
  have h2 : ((a % 65536 : ℕ) : ℝ) ≤ 65536 := by exact_mod_cast (Nat.mod_lt a (by norm_num)).le
  have h3 := rpow_one_add_le_one_add_mul_self (s := 1) (p := (a % 65536 : ℕ) / 65536) (by norm_num) (by positivity)
    ((div_le_one (by norm_num)).2 h2)
  have h4 := E_nat 16
  rw [up, force_eq, E_add, h, E_add, E_nat, show (16 : ℝ) = (16 : ℕ) by norm_num, E_nat, mul_right_comm]
  push_cast at *
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [E]; norm_num at h3 ⊢; linarith
lemma upE {x a b : ℝ} {p q : ℕ} (hx : x ≤ E a) (h : a ≤ p - q + 65536 * 16 + b) : x ≤ up (p - q) * E b := by
  refine (leE hx (b := (p - q : ℕ) + 65536 * 16 + b) ?_).trans ?_
  · have : (p : ℝ) ≤ (p - q : ℕ) + q := by exact_mod_cast (le_tsub_add : p ≤ p - q + q)
    linarith
  · rw [E_add]; exact mul_le_mul_of_nonneg_right (E_up _) (E_pos b).le
lemma fitE {x b : ℝ} {S : ℕ} (hx : x ≤ S * E b) (h : S ≤ 2 ^ 56) : x ≤ E (65536 * 56 + b) :=
  hx.trans (by simpa using mulE (natE h) (le_refl (E b)) (E_pos b).le)

def sumN (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i acc => Nat.add (f i) acc) n
lemma sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; exact Nat.add_comm _ _
def allN (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i acc => f i && acc) n
lemma allN_spec {n : ℕ} {f : ℕ → Bool} (h : allN n f) : ∀ i < n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (f n && allN n f) = true := h
    rw [Bool.and_eq_true] at this
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    exacts [ih this.2 i c, this.1]
lemma sum1 {n : ℕ} {g : ℕ → ℝ} {c : ℕ → ℕ} {b : ℝ} (h : ∀ i < n, g i ≤ c i * E b) :
    ∑ i ∈ range n, g i ≤ sumN n c * E b := by
  rw [sumN_eq, Nat.cast_sum, sum_mul]; exact sum_le_sum fun i hi => h i (mem_range.1 hi)
/-- a sum over the high types -/
def sumH (r I U V : ℕ) (c : ℕ → ℕ → ℕ) : ℕ :=
  sumN (r + 1) fun i => sumN (r + 1) fun u => bif (i + u).ble r && !(i.ble I && u.ble U && (2 * i + u).blt V) then c i u else 0
lemma sum2 {r I U V : ℕ} {s : Finset (ℕ × ℕ)} (hs : ∀ t ∈ s, t.1 + t.2 ≤ r ∧ ¬ ((t.1 ≤ I ∧ t.2 ≤ U) ∧ 2 * t.1 + t.2 < V))
    {g : ℕ × ℕ → ℝ} {c : ℕ → ℕ → ℕ} {b : ℝ} (h : ∀ t ∈ s, g t ≤ c t.1 t.2 * E b) :
    ∑ t ∈ s, g t ≤ sumH r I U V c * E b := by
  refine (sum_le_sum h).trans ?_
  rw [← sum_mul, ← Nat.cast_sum]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (E_pos b).le
  simp only [sumH, sumN_eq]
  rw [← sum_product']
  refine le_trans (sum_le_sum fun t ht => ?_) (sum_le_sum_of_subset (s := s) fun t ht => ?_)
  · have := hs t ht
    rw [show ((t.1 + t.2).ble r && !(t.1.ble I && t.2.ble U && (2 * t.1 + t.2).blt V)) = true by
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true', ← Bool.not_eq_true]; exact this]
    rfl
  · have := hs t ht
    simp only [mem_product, mem_range]; omega
lemma cardE {α : Type} {s : Finset α} {g : α → ℝ} {a : ℝ} {m : ℕ} (hc : #s ≤ 2 ^ m) (h : ∀ t ∈ s, g t ≤ E a) :
    ∑ t ∈ s, g t ≤ E (65536 * m + a) := by
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]; exact mulE (natE hc) le_rfl (E_pos a).le

def tab (T x : ℕ) : ℕ := force x fun x => (T >>> (32 * x)) % 4294967296
def FT : ℕ := 0x4eb921e94eae18a74ea30f924e9806aa4e8cfdef4e81f5614e76ed004e6be4cc4e60dcc64e55d4ed4e4acd414e3fc5c24e34be704e29b74c4e1eb0554e13a98b4e08a2ef4dfd9c804df2963e4de7902a4ddc8a434dd1848a4dc67efe4dbb79a04db0746f4da56f6c4d9a6a964d8f65ee4d8461734d795d264d6e59074d6355154d5851514d4d4dbb4d424a524d3747174d2c440a4d21412b4d163e7a4d0b3bf64d0039a04cf537784cea357e4cdf33b24cd432144cc930a44cbe2f624cb32e4e4ca82d684c9d2cb04c922c264c872bca4c7c2b9c4c712b9c4c662bcb4c5b2c284c502cb34c452d6c4c3a2e544c2f2f6a4c2430ae4c1932214c0e33c24c0335914bf8378f4bed39bb4be23c164bd73e9f4bcc41574bc1443d4bb647524bab4a954ba04e074b9551a74b8a55764b7f59744b745da04b6961fb4b5e66854b536b3e4b4870254b3d753b4b327a804b277ff44b1c85974b118b684b0691684afb97974af09df54ae5a4824adaab3e4acfb2294ac4b9434ab9c08c4aaec8054aa3cfad4a98d7844a8ddf8a4a82e7bf4a77f0234a6cf8b74a62017a4a570a6c4a4c138d4a411cde4a36265e4a2b300e4a2039ed4a1543fb4a0a4e3949ff58a649f4634349e96e0f49de790b49d3843649c88f9149bd9b1c49b2a6d649a7b2c0499cbeda4991cb234986d79c497be4454970f11e4965fe26495b0b5e495018c64945265e493a3426492f421e4924504649195e9e490e6d2649037bde48f88ac648ed99de48e2a92648d7b89e48ccc84648c1d81f48b6e82848abf86148a108ca48961964488b2a2e48803b2848754c52486a5dad485f6f38485480f4484992e0483ea4fd4833b74a4828c9c8481ddc764812ef554808026447fd15a447f2291547e73cb647dc508847d1648b47c678be47bb8d2247b0a1b747a5b67d479acb74478fe09c4784f5f5477a0b7e476f21384764372347594d3f474e638c47437a0a473890ba472da79b4722bead4717d5f0470ced644702050946f71ce046ec34e846e14d2146d6658b46cb7e2746c096f446b5aff246aac922469fe2834694fc16468a15da467f2fd0467449f746696450465e7eda465399964648b484463dcfa34632eaf446280677461d222c46123e1246075a2a45fc767445f192f045e6af9e45dbcc7e45d0e99045c606d445bb244945b041f145a55fcb459a7dd7458f9c154584ba854579d927456ef7fb456417014559363a454e55a54543754245389511452db5134522d5474517f5ad450d16464502371144f7580f44ec793f44e19aa244d6bc3744cbddff44c0fffa44b6222744ab448744a06719449589de448aacd6447fd0014474f35e446a16ee445f3ab144545ea7444982d0443ea72c4433cbbb4428f07d441e157244133a9a44085ff543fd858343f2ab4443e7d13843dcf75f43d21dba43c7444843bc6b0943b191fd43a6b925439be0804391080e43862fd0437b57c543707fee4365a84a435ad0da434ff99d43452294433a4bbe432f751c43249eae4319c873430ef26c43041c9942f946fa42ee718e42e39c5642d8c75242cdf28242c31de642b8497e42ad754a42a2a14a4297cd7e428cf9e64282268242775352426c80564261ad8e4256dafa424c089b4241367042366479422b92b74220c1294215efcf420b1eaa42004db941f57cfd41eaac7541dfdc2241d50c0341ca3c1941bf6c6341b49ce241a9cd96419efe7e41942f9b418960ed417e92734173c42e4168f61e415e284341535a9d41488d2c413dbff04132f2e941282617411d597a41128d124107c0df40fcf4e140f2291840e75d8440dc922640d1c6fd40c6fc0940bc314b40b166c240a69c6e409bd2504091086740863eb4407b75364070abee4065e2db405b19fe40505156404588e4403ac0a8402ff8a1402530d0401a6935400fa1d04004daa03ffa13a63fef4ce23fe486543fd9bffc3fcef9da3fc433ee3fb96e383faea8b83fa3e36e3f991e5a3f8e597d3f8394d63f78d0653f6e0c2a3f6348263f5884583f4dc0c03f42fd5f3f383a343f2d773f3f22b4813f17f1f93f0d2fa83f026d8e3ef7abaa3eece9fd3ee228863ed767463ecca63d3ec1e56b3eb724cf3eac646a3ea1a43c3e96e4453e8c24853e8164fc3e76a5aa3e6be68f3e6127ab3e5668fe3e4baa883e40ec493e362e423e2b70723e20b2d93e15f5773e0b384d3e007b5a3df5be9e3deb021a3de045cd3dd589b83dcacdda3dc012343db556c53daa9b8e3d9fe08e3d9525c63d8a6b363d7fb0de3d74f6bd3d6a3cd43d5f83233d54c9aa3d4a10693d3f57603d349e8f3d29e5f63d1f2d953d14756c3d09bd7b3cff05c23cf44e413ce996f83cdedfe73cd4290f3cc9726f3cbebc073cb405d83ca94fe13c9e9a233c93e49d3c892f4f3c7e7a3a3c73c55e3c6910ba3c5e5c4f3c53a81c3c48f4223c3e40613c338cd93c28d9893c1e26723c1373943c08c0ef3bfe0e833bf35c503be8aa563bddf8953bd3470d3bc895be3bbde4a83bb333cc3ba883293b9dd2bf3b93228e3b8872973b7dc2d93b7313543b6864093b5db4f73b53061f3b4857803b3da91b3b32faef3b284cfd3b1d9f453b12f1c63b0844813afd97763af2eaa53ae83e0e3add91b13ad2e58d3ac839a33abd8df33ab2e27d3aa837413a9d8c403a92e1793a8836ec3a7d8c993a72e2803a6838a23a5d8efe3a52e5943a483c653a3d93703a32eab53a2842353a1d99ef3a12f1e43a084a1439fda27e39f2fb2339e8540339ddad1d39d3067239c8600239bdb9cd39b313d339a86e14399dc8903993234739887e39397dd966397334ce39689071395dec4f395348683948a4bd393e014d39335e183928bb1f391e1861391375df3908d39838fe318d38f38fbd38e8ee2938de4cd038d3abb338c90ad238be6a2c38b3c9c238a92994389e89a23893e9ec38894a72387eab3438740c3238696d6c385ecee23854309438499282383ef4ac383457133829b9b6381f1c9538147fb13809e30937ff469d37f4aa6e37ea0e7b37df72c537d4d74c37ca3c0f37bfa10f37b5064b37aa6bc4379fd17a3795376d378a9d9d3780040a37756ab4376ad19b376038bf3755a020374b07be37406f993735d7b1372b40063720a89837161168370b7a753700e3bf36f64d4736ebb70c36e1210f36d68b4f36cbf5cd36c1608936b6cb8236ac36b936a1a22e36970de0368c79d03681e5fe3677526a366cbf1436622bfc36579922364d0686364274283637e208362d50263622be8336182d1e360d9bf736030b0f35f87a6535ede9f935e359cc35d8c9dd35ce3a2d35c3aabc35b91b8935ae8c9535a3fde035996f69358ee131358453383579c57e356f38033564aac7355a1dca354f910c3545048d353a784d352fec4c3525608a351ad508351049c53505bec134fb33fd34f0a97834e61f3334db952d34d10b6734c681e034bbf89934b16f9234a6e6ca349c5e423491d5fa34874df2347cc62a34723ea23467b75a345d30523452a98a34482302343d9cba343316b2342890eb341e0b643413861d3409011733fe7c5133f3f7cc33e9738733deef8333d46bbf33c9e83c33bf64fa33b4e1f833aa5f37339fdcb733955a78338ad87a338056bd3375d541336b54063360d30c33565253334bd1db334151a43336d1af332c51fb3321d28833175357330cd467330255b932f7d74c32ed592132e2db3732d85d8f32cde02932c3630532b8e62232ae698132a3ed2232997105328ef52a328479913279fe3a326f832532650853325a8dc33250137532459969323b1fa03230a61932262cd5321bb3d332113b143206c29731fc4a5d31f1d26631e75ab231dce34031d26c1131c7f52531bd7e7c31b3081631a891f3319e1c133193a6763189311c317ebc06317447333169d2a3315f5e573154ea4e314a76883140030631358fc7312b1ccc3120aa15311637a1310bc5713101538530f6e1dd30ec707930e1ff5930d78e7d30cd1de530c2ad9130b83d8130adcdb530a35e2d3098eeea308e7feb308411303079a2ba306f34883064c69b305a58f2304feb8e30457e6f303b11953030a4ff302638ae301bcca2301160db3006f5592ffc8a1c2ff21f242fe7b4712fdd4a032fd2dfdb2fc875f82fbe0c5a2fb3a3022fa939ef2f9ed1222f94689a2f8a00582f7f985b2f7530a42f6ac9332f6062082f55fb232f4b94832f412e292f36c8152f2c62472f21fcc02f17977f2f0d32842f02cdcf2ef869612eee05392ee3a1572ed93dbc2eceda672ec477592eba14922eafb2112ea54fd72e9aede42e908c382e862ad32e7bc9b52e7168de2e67084e2e5ca8052e5248032e47e8482e3d88d42e3329a82e28cac32e1e6c262e140dd02e09afc22dff51fb2df4f47c2dea97452de03a552dd5ddad2dcb814d2dc125352db6c9652dac6ddd2da2129d2d97b7a52d8d5cf52d83028e2d78a86f2d6e4e982d63f50a2d599bc42d4f42c72d44ea122d3a91a62d3039832d25e1a82d1b8a162d1132cd2d06dbcd2cfc85162cf22ea82ce7d8832cdd82a72cd32d152cc8d7cc2cbe82cc2cb42e162ca9d9a92c9f85852c9531ab2c8ade1b2c808ad42c7637d72c6be5242c6192bb2c57409c2c4ceec62c429d3a2c384bf92c2dfb022c23aa552c1959f22c0f09d92c04ba0b2bfa6a872bf01b4e2be5cc5f2bdb7dbb2bd12f612bc6e1522bbc938e2bb246152ba7f8e72b9dac042b935f6c2b89131f2b7ec71d2b747b662b6a2ffa2b5fe4da2b559a052b4b4f7b2b41053d2b36bb4a2b2c71a32b2228482b17df382b0d96742b034dfc2af905d02aeebdf02ae4765c2ada2f142acfe8182ac5a1682abb5b052ab114ee2aa6cf232a9c89a52a9244732a87ff8e2a7dbaf62a7376aa2a6932ab2a5eeef92a54ab942a4a687c2a4025b12a35e3332a2ba1022a215f1e2a171d882a0cdc3f2a029b4329f85a9529ee1a3429e3da2129d99a5c29cf5ae429c51bba29badcde29b09e5029a66010299c221e2991e47a2987a724297d6a1c29732d632968f0f8295eb4dc2954790e294a3d8f2940025e2935c77c292b8ce9292152a4291718ae290cdf072902a5af28f86ca628ee33ed28e3fb8328d9c36828cf8b9c28c5542028bb1cf328b0e61628a6af89289c794b2892435d28880dbf287dd8712873a37328696ec5285f3a6728550659284ad29b28409f2d28366c10282c3943282206c72817d49b280da2c02803713627f93ffc27ef0f1327e4de7b27daae3427d07e3e27c64e9927bc1f4627b1f04427a7c193279d9334279365262789376a277f09ff2774dce6276ab01f276083a927565785274c2bb3274200332737d505272daa2a27237fa12719556a270f2b86270501f426fad8b526f0afc826e6872e26dc5ee726d236f226c80f5026bde80126b3c10526a99a5c269f740726954e05268b2856268102fb2676ddf3266cb93f266294de265870d1264e4d18264429b3263a06a2262fe3e52625c17c261b9f6726117da626075c3925fd3b2125f31a5d25e8f9ee25ded9d325d4ba0d25ca9a9c25c07b8025b65cb925ac3e4725a2202a25980262258de4ef2583c7d12579ab09256f8e9625657279255b56b125513b3f25472023253d055d2532eaec2528d0d1251eb70c25149d9e250a848625006bc424f6535924ec3b4424e2238624d80c1e24cdf50d24c3de5324b9c7f024afb1e324a59c2d249b86cf249171c824875d18247d48bf247334be24692114245f0dc22454fac8244ae8252440d5da2436c3e7242cb24c2422a1092418901e240e7f8c24046f5223fa5f7023f04fe723e640b623dc31de23d2235f23c8153923be076b23b3f9f623a9ecda239fe0182395d3af238bc79f2381bbe92377b08c236da58923639adf2359908f234f869923457cfd233b73bb23316ad323276245231d5a112313523823094ab922ff439522f53ccb22eb365c22e1304822d72a8f22cd253122c3202e22b91b8622af173922a51347229b0fb122910c7622870997227d0713227304eb2269031f225f01af2255009b224affe32240ff872236ff87222cffe42223009d221901b3220f0326220504f521fb072121f109aa21e70c9021dd0fd321d3137321c9177121bf1bcc21b5208521ab259b21a12b0f219730e0218d370f21833d9c21794487216f4bd021655378215b5b7e215163e221476ca5213d75c621337f4621298925211f936321159e00210ba8fc2101b45720f7c01120edcc2b20e3d8a420d9e57d20cff2b520c6004d20bc0e4520b21c9d20a82b55209e3a6d209449e5208a59be208069f720767a91206c8b8b20629ce62058aea2204ec0bf2044d33d203ae61c2030f95c20270cfd201d21002013356420094a2a1fff5f521ff574db1feb8ac61fe1a1131fd7b7c31fcdced51fc3e6491fb9fe201fb016591fa62ef51f9c47f31f9261541f887b181f7e953f1f74afc91f6acab71f60e6081f5701bd1f4d1dd51f433a511f3957311f2f74751f25921d1f1bb0291f11ce991f07ed6d1efe0ca61ef42c431eea4c451ee06cab1ed68d761eccaea61ec2d03b1eb8f2361eaf14961ea5375b1e9b5a861e917e161e87a20c1e7dc6681e73eb2a1e6a10521e6035e01e565bd41e4c822f1e42a8f01e38d0181e2ef7a61e251f9b1e1b47f71e1170ba1e0799e41dfdc3761df3ed6f1dea17d01de042981dd66dc81dcc99601dc2c5601db8f1c81daf1e981da54bd01d9b79711d91a77a1d87d5ec1d7e04c71d74340b1d6a63b81d6093ce1d56c44d1d4cf5351d4326871d3958421d2f8a671d25bcf61d1befef1d1223521d08571f1cfe8b561cf4bff81ceaf5041ce12a7b1cd7605d1ccd96aa1cc3cd621cba04851cb03c131ca6740c1c9cac711c92e5411c891e7d1c7f58251c7592391c6bccb91c6207a51c5842fe1c4e7ec31c44baf51c3af7941c31349f1c2772171c1daffd1c13ee501c0a2d101c006c3e1bf6abd91becebe21be32c591bd96d3e1bcfae911bc5f0521bbc32821bb275201ba8b82d1b9efba91b953f941b8b83ee1b81c8b71b780def1b6e53971b6499ae1b5ae0351b51272c1b476e931b3db66a1b33feb11b2a47681b2090901b16da281b0d24311b036eab1af9b9961af004f21ae650bf1adc9cfe1ad2e9ae1ac936d01abf84641ab5d26a1aac20e21aa26fcc1a98bf291a8f0ef81a855f3a1a7bafef1a7201171a6852b21a5ea4c01a54f7411a4b4a361a419d9f1a37f17b1a2e45cb1a249a8f1a1aefc81a1145751a079b9719fdf22d19f4493819eaa0b819e0f8ad19d7511719cda9f719c4034c19ba5d1719b0b75819a7120f199d6d3c1993c8df198a24f8198081881976de8f196d3c0d19639a021959f86e195057511946b6ab193d167d193376c71929d789192038c319169a75190cfc9f19035f4218f9c25e18f025f218e689ff18dcee8618d3538618c9b8ff18c01ef218b6855f18acec4618a353a71899bb82189023d718868ca7187cf5f118735fb61869c9f6186034b218569fe9184d0b9b184377c91839e473183051991826bf3b181d2d5918139bf4180a0b0c18007aa017f6eab117ed5b4017e3cc4c17da3dd517d0afdc17c7226117bd956417b408e517aa7ce417a0f1621797665e178ddbd9178451d3177ac84c17713f451767b6bd175e2eb51754a72d174b20251741999d17381395172e8e0e17250908171b84831712007f17087cfc16fef9fa16f5777a16ebf57c16e2740016d8f30616cf728e16c5f29916bc732616b2f43616a975c9169ff7df16967a79168cfd9616838137167a055c16708a0516670f33165d94e516541b1c164aa1d8164129191637b0df162e392b1624c1fc161b4b531611d53016085f9315feea7d15f575ed15ec01e415e28e6215d91b6715cfa8f315c6370715bcc5a315b354c715a9e47315a074a715970564158d96a915842877157abace15714daf1567e119155e750d1555098b154b9e93154234251538ca42152f60ea1525f81d151c8fdb151328241509c0f915005a5914f6f44514ed8ebe14e429c314dac55514d1617314c7fe1e14be9b5714b5391d14abd77114a27653149915c3148fb5c11486564d147cf76814739912146a3b4b1460de141457816c144e25541444c9cc143b6ed41432146d1428ba96141f61501416089b140cb078140358e613fa01e613f0ab7813e7559c13de005313d4ab9d13cb577913c203e913b8b0ec13af5e8313a60cad139cbb6c13936abf138a1aa61380cb2213777c33136e2dd91364e015135b92e71352464f1348fa4d133faee11336640c132d19ce1323d027131a871713113e9f1307f6bf12feaf7712f568c712ec22b012e2dd3212d9984d12d0540112c7104f12bdcd3712b48ab912ab48d512a2078c1298c6de128f86cb12864753127d08771273ca37126a8c9312614f8b12581320124ed75212459c21123c618e123327981229ee401220b58712177d6c120e45f012050f1311fbd8d511f2a33711e96e3911e039db11d7061d11cdd30011c4a08411bb6ea911b23d6f11a90cd7119fdce11196ad8e118d7edd118450cf117b23641171f69d1168ca79115f9ef91156741e114d49e711442055113af7681131cf211128a77f111f808311165a2e110d347f11040f7710faeb1610f1c75d10e8a44c10df81e310d6602210cd3f0a10c41e9b10bafed510b1dfb910a8c147109fa37f10968661108d69ee10844e26107b330a107218991068fed4105fe5bc1056cd51104db59310449e82103b881f1032726910295d62102049091017355f100e22651005101a0ffbfe7f0ff2ed940fe9dd5a0fe0cdd10fd7bef90fceb0d30fc5a35e0fbc969c0fb38a8c0faa7f2f0fa174850f986a8f0f8f614d0f8658bf0f7d50e60f7449c20f6b43530f623d9a0f5938970f50344a0f4730b40f3e2dd50f352bad0f2c2a3d0f2329850f1a29850f112a3e0f082bb10eff2ddd0ef630c30eed34630ee438be0edb3dd40ed243a50ec94a320ec0517b0eb759810eae62440ea56bc40e9c76020e9380fe0e8a8cb80e8199310e78a6690e6fb4610e66c3190e5dd2910e54e2ca0e4bf3c40e4305800e3a17fe0e312b3e0e283f410e1f54070e1669900e0d7fdd0e0496ef0dfbaec60df2c7620de9e0c30de0faea0dd815d80dcf318d0dc64e090dbd6b4d0db489590daba82d0da2c7ca0d99e8300d9109600d882b5b0d7f4e200d7671b00d6d960c0d64bb340d5be1280d5307e90d4a2f770d4157d30d3880fd0d2faaf60d26d5be0d1e01560d152dbe0d0c5af60d0388ff0cfab7da0cf1e7870ce918060ce049580cd77b7d0cceae760cc5e2430cbd16e50cb44c5c0cab82a90ca2b9cc0c99f1c50c912a950c88643d0c7f9ebd0c76da160c6e16480c6553530c5c91390c53cff90c4b0f940c42500b0c39915e0c30d38e0c28169b0c1f5a860c169f4f0c0de4f70c052b7e0bfc72e50bf3bb2c0beb04540be24e5d0bd999480bd0e5150bc831c50bbf7f590bb6cdd10bae1d2e0ba56d700b9cbe980b9410a60b8b639b0b82b7770b7a0c3b0b7161e80b68b87e0b600ffe0b5768680b4ec1bd0b461bfe0b3d772b0b34d3440b2c304b0b238e400b1aed230b124cf50b09adb70b010f690af8720c0aefd5a00ae73a270ade9fa00ad6060d0acd6d6e0ac4d5c30abc3f0d0ab3a94d0aab14840aa280b20a99edd80a915bf60a88cb0e0a803b1f0a77ac2b0a6f1e320a6691350a5e05340a557a300a4cf02a0a4467230a3bdf1b0a3358130a2ad20b0a224d050a19c9010a1145ff0a08c4010a00430709f7c31209ef442209e6c63809de495509d5cd7a09cd52a809c4d8df09bc602009b3e86c09ab71c309a2fc26099a8796099214140989a1a00981303c0978bfe8097050a50967e273095f755409570948094e9e500946346d093dcba0093563e9092cfd49092497c2091c33540913cfff090b6dc509030ca708faaca508f24dc008e9eff908e1935108d937c908d0dd6208c8841c08c02bf908b7d4f908af7f1d08a72a67089ed6d70896846e088e332d0885e314087d942508754661086cf9c90864ae5d085c641f08541b0f084bd32f08438c7f083b4701083302b5082abf9d08227db9081a3d0b0811fd930809bf530801824b07f9467d07f10bea07e8d29207e09a7707d8639a07d02dfc07c7f99e07bfc68107b794a607af640e07a734bb079f06ad0796d9e6078eae660786842f077e5b42077633a0076e0d4b0765e843075dc48a0755a221074d810907456143073d42d1073525b3072d09eb0724ef7a071cd6620714bea4070ca8410704933a06fc7f9006f46d4506ec5c5a06e44cd106dc3eab06d431e906cc268c06c41c9606bc140806b40ce406ac072b06a402de069bffff0693fe8f068bfe8f06840002067c02e806740743066c0d140664145d065c1d200654275e064c331806444050063c4f0806345f41062c70fd0624843d061c99030614af50060cc7270604e08805fcfb7605f517f205ed35fe05e5559b05dd76cb05d5999005cdbdec05c5e3e005be0b6e05b6349805ae5f6005a68bc8059eb9d10596e97e058f1ad005874dc9057f826b0577b8b8056ff0b105682a59056065b20558a2bd0550e17d054921f4054164240539a80f0531edb7052a351e05227e46051ac931051315e1050b64590503b49b04fc06a904f45a8504ecb03204e507b204dd610704d5bc3404ce193b04c6781e04bed8e004b73b8304afa00a04a8067704a06ecc0498d90c0491453a0489b35804822369047a95700473096f046b7f690463f761045c71590454ed55044d6b570445eb62043e6d780436f19d042f77d40428002004208a83041917010411a59d040a365a0402c93b03fb5e4303f3f57603ec8ed603e52a6803ddc82e03d6682c03cf0a6503c7aedd03c0559703b8fe9703b1a9e103aa577803a3075f039bb99b03946e2f038d251f0385de6f037e9a230377583f037018c70368dbbf0361a12c035a691103533373034c00560344cfbe033da1b003367630032f4d43032826ee032103350319e21d0312c3ab030ba7e303048ecb02fd786802f664be02ef53d302e845ad02e13a5002da31c202d32c0902cc292a02c5292a02be2c1002b731e102b03aa402a9465e02a25516029b66d202947b98028d936f0286ae5d027fcc690278ed99027211f5026b39830264644b025d92540256c3a6024ff8480249304102426b9a023baa5a0234ec8a022e323202277b5a0220c80a021a184c02136c28020cc3a802061ed501ff7db801f8e05b01f246c801ebb10801e51f2601de912d01d8072701d1811f01caff2101c4813701be076e01b791d101b1206d01aab34e01a44a81019de6130197861101912a89018ad38901848120017e335c0177ea4c0171a600016b668801652bf5015ef6570158c5bf01529a3f014c73ea014652d20140370a013a20a701340fbc012e045f0127fea60121fea6011c047701161031011021ed010a39c4010457d000fe7c2c00f8a6f400f2d84600ed103f00e74eff00e194a700dbe15700d6353300d0906000caf30300c55d4300bfcf4a00ba494200b4cb5800af55bb00a9e89c00a4842e009f28a60099d63d00948d2d008f4db5008a18170084ec97007fcb7f007ab51c0075a9bf0070a9bf006bb5790066cd500061f1ac005d22fe005861be0053ae6e004f099b004a73db0045edd300417836003d13c80038c15f003481e700305667002c400400284004002457db0020892d001cd5dd0019401d0015ca8000127817000f4c97000c4c9700097de90006e829000495c0000295c0000100000000000000000000
def F (x : ℕ) : ℕ := tab FT x
lemma F_ok : (allN 2100 fun x => (F x).ble (F (x + 1)) && (F (x + 1)).ble (F x + 786432) &&
    (2 ^ (F (x + 1) - F x)).ble ((x + 1) ^ 65536) && (x == 2099 || (2 * F (x + 1)).ble (F x + F (x + 2)))) = true := by
  decide +kernel
lemma F_zero : F 0 = 0 := by decide +kernel
lemma F_one : F 1 = 0 ∧ F 2 = 65536 := by decide +kernel
attribute [irreducible] F
lemma F_step {x : ℕ} (h : x < 2100) : F x ≤ F (x + 1) ∧ F (x + 1) ≤ F x + 786432 ∧
    2 ^ (F (x + 1) - F x) ≤ (x + 1) ^ 65536 ∧ (x = 2099 ∨ 2 * F (x + 1) ≤ F x + F (x + 2)) := by
  have := allN_spec F_ok x h
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
lemma F_add (a j : ℕ) (h : a + j ≤ 2100) : F a ≤ F (a + j) ∧ F (a + j) ≤ F a + 786432 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih (by omega)
    obtain ⟨h1, h2, -⟩ := F_step (x := a + j) (by omega)
    rw [← add_assoc]; omega
lemma F_mono {a b : ℕ} (h : a ≤ b) (hb : b ≤ 2100) : (F a : ℝ) ≤ F b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact_mod_cast (F_add a j hb).1
lemma F_conv1 (a j : ℕ) (h : a + j < 2100) : F (a + 1) + F (a + j) ≤ F a + F (a + j + 1) := by
  induction j with
  | zero => simp [add_comm]
  | succ j ih =>
    have := ih (by omega)
    obtain ⟨-, -, -, h2⟩ := F_step (x := a + j) (by omega)
    rw [← add_assoc, show a + j + 1 + 1 = a + j + 2 from rfl]; omega
lemma F_conv (a j y : ℕ) (h : a + j + y ≤ 2100) : F (a + y) + F (a + j) ≤ F a + F (a + j + y) := by
  induction y with
  | zero => simp
  | succ y ih =>
    have := ih (by omega)
    have h2 := F_conv1 (a + y) j (by omega)
    rw [add_right_comm a y j] at h2
    rw [← add_assoc, ← add_assoc]; omega
lemma F_up {A : ℕ} (hA : A ≤ 2100) (a j : ℕ) (h : a + j ≤ A) : F (a + j) ≤ F a + (F A - F (A - 1)) * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih (by omega)
    have h2 := F_conv1 (a + j) (A - 1 - (a + j)) (by omega)
    rw [show a + j + (A - 1 - (a + j)) = A - 1 by omega, show A - 1 + 1 = A by omega] at h2
    rw [← add_assoc, mul_add]; omega
lemma F_lo (a j : ℕ) (h : 1 + a + j ≤ 2100) : F (1 + a) + 65536 * j ≤ F (1 + a + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih (by omega)
    have h2 := F_conv1 1 (a + j) (by omega)
    rw [← add_assoc, F_one.1, show F (1 + 1) = _ from F_one.2] at h2
    rw [← add_assoc]; omega
lemma desc (a j : ℕ) (h : a + j ≤ 2100) : E (F (a + j) - F a) ≤ (a + j).descFactorial j := by
  induction j with
  | zero => simp [E_zero]
  | succ j ih =>
    obtain ⟨h1, -, h2, -⟩ := F_step (x := a + j) (by omega)
    have h3 := root_le h2
    clear h2
    rw [Nat.cast_sub h1] at h3
    rw [← add_assoc, Nat.succ_descFactorial_succ, Nat.cast_mul,
      show (F (a + j + 1) - F a : ℝ) = (F (a + j + 1) - F (a + j)) + (F (a + j) - F a) by ring, E_add]
    exact mul_le_mul h3 (ih (by omega)) (E_pos _).le (by positivity)
lemma desc' {x j : ℕ} (h : j ≤ x) (hx : x ≤ 2100) : E (F x - F (x - j)) ≤ x.descFactorial j := by
  have := desc (x - j) j (by omega)
  rwa [Nat.sub_add_cancel h] at this

variable {n : ℕ} {N : ℝ} (hN : n ≤ E N)
include hN
lemma descn (j : ℕ) : (n.descFactorial j : ℝ) ≤ E (N * j) := by
  rw [← E_pow]
  exact le_trans (by exact_mod_cast Nat.descFactorial_le_pow n j) (pow_le_pow_left₀ (by positivity) hN j)
lemma ratio {x j : ℕ} (h : j ≤ x) (hx : x ≤ 2100) :
    (n.choose j : ℝ) / x.choose j ≤ E (N * j - F x + F (x - j)) := by
  have c : (n.choose j : ℝ) / x.choose j = n.descFactorial j / x.descFactorial j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [mul_div_mul_left _ _ (by positivity)]
  rw [c]; exact leE (divE (descn hN j) (desc' h hx)) (by linarith)
lemma chooseE {j : ℕ} (hx : j ≤ 2100) : (n.choose j : ℝ) ≤ E (N * j - F j) := by
  simpa [F_zero] using ratio hN le_rfl hx
lemma bbE {d A ν : ℕ} (h : d + ν ≤ A) (hA : A ≤ 2100) :
    bb n d A ν ≤ E (N * (d + ν : ℕ) + F d + F (A - ν - d) - F (d + ν) - F (A - ν)) := by
  have c : bb n d A ν = n.descFactorial (d + ν) / (d + ν).descFactorial ν / (A - ν).descFactorial d := by
    have := Nat.factorial_mul_descFactorial (Nat.le_add_left ν d)
    rw [Nat.add_sub_cancel] at this
    have p : (0 : ℝ) < (d + ν).descFactorial ν := by exact_mod_cast Nat.descFactorial_pos.2 (Nat.le_add_left ν d)
    have p' : (0 : ℝ) < (A - ν).choose d := by exact_mod_cast Nat.choose_pos (by omega)
    rw [bb, Nat.descFactorial_eq_factorial_mul_choose n, Nat.descFactorial_eq_factorial_mul_choose (A - ν), ← this]
    push_cast
    field_simp
  rw [c]; exact leE (divE (divE (descn hN _) (desc d ν (by omega))) (desc' (by omega) (by omega))) (by linarith)
omit hN in
lemma QE (L m : ℕ) : ((2 ^ L : ℕ) : ℝ) ^ m = E (65536 * L * m) := by
  rw [← E_pow, E_nat]; simp
lemma wsE (L s : ℕ) {i u : ℕ} (hu : u ≤ 2100) :
    ws (2 ^ L) n s (i, u) ≤ E (N * u - F u - 65536 * L * (s * (i + u))) :=
  leE (divE (chooseE hN hu) (QE L _).ge) (by push_cast; rfl)
omit hN in
lemma geoE {L : ℕ} (hL : 1 ≤ L) (m : ℕ) :
    (((2 ^ L : ℕ) : ℝ) ^ m - 1) / ((2 ^ L : ℕ) - 1) ≤ E (65536 + 65536 * L * (m - 1 : ℕ)) := by
  have hQ : (2 : ℝ) ≤ (2 ^ L : ℕ) := by exact_mod_cast Nat.le_self_pow (by omega) 2
  rcases m with _ | m
  · simpa using (E_pos _).le
  refine le_trans ?_ (mulE twoE (QE L m).le (by positivity))
  generalize ((2 ^ L : ℕ) : ℝ) = Q at *
  have : 0 < Q ^ m := by positivity
  rw [div_le_iff₀ (by linarith), pow_succ]; nlinarith
end
end ProjQuotientTest.StaggerCheckTables
