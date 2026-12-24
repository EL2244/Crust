import TowerProofs.ChildTopValues
import TowerProofs.ChildCommitShapes
import TowerProofs.UniformCellCoins
import TowerProofs.Blake3Cipher
import CircuitAlgebra.RowAlgebra
/-! The child's commitment at the built field, points, coins and shapes. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
namespace TowerProofs.HiddenFolds
open IP TowerField Rows BlakeCipher BlakeCompression
theorem iK_sur : Function.Surjective iK := fun x => AdjoinRoot.induction_on _ x fun p => p.induction_on (fun a => by obtain rfl | rfl := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a; exacts [⟨0#64, by simp [iK_zero]⟩, ⟨1#64, by simp [iK_one]⟩])
  (fun _ _ ⟨a, u⟩ ⟨b, v⟩ => ⟨a ^^^ b, by rw [iK_xor, u, v, map_add]⟩) fun _ _ ⟨a, u⟩ => ⟨kmul a 2, by rw [iK_mul, u, pow_succ, ← mul_assoc, map_mul _ _ X]; exact congrArg _ (io_two _)⟩
theorem iF_sur : Function.Surjective iF := fun x => AdjoinRoot.induction_on _ x fun p => p.induction_on (fun a => have ⟨b, e⟩ := iK_sur a; ⟨_, e ▸ RowChecker.iF_kT b⟩)
  (fun _ _ ⟨a, u⟩ ⟨b, v⟩ => ⟨fadd a b, by rw [iF_add, u, v, map_add]⟩) fun _ _ ⟨a, u⟩ => ⟨fmul a ⟨0#64, 1#64, 0#64⟩, by rw [iF_mul, u, pow_succ, ← mul_assoc, map_mul _ _ X]; simp [iF, iK_zero, iK_one, yF]⟩
noncomputable def e3 : (Fin 3 → K) ≃ FF := .ofBijective (fun w => iF ⟨w 0, w 1, w 2⟩) ⟨fun a b e => by injection iF_inj e with x y z; funext i; fin_cases i <;> assumption, fun x => have ⟨t, e⟩ := iF_sur x; ⟨![t.1, t.2, t.3], e⟩⟩
@[irreducible] noncomputable instance : Fintype FF := .ofEquiv _ e3
theorem card_FF : Fintype.card FF = 2 ^ 192 := by rw [← Fintype.card_congr e3, Fintype.card_fun, card_K, ← pow_mul]; rfl
/-- a word as an element of E -/
noncomputable def ek (a : K) : FF := oF (iK a)
theorem ek_xor (a b) : ek (a ^^^ b) = ek a + ek b := by rw [ek, iK_xor, map_add]; rfl
theorem ek_mul (a b) : ek (kmul a b) = ek a * ek b := by rw [ek, iK_mul, map_mul]; rfl
theorem ek_sq (n a) : ek (ksq n a) = ek a ^ 2 ^ n := by rw [ek, ek, ← map_pow]; exact congrArg _ (io_ksq _ k2 (root_adj fK dvd_rfl) n a)
theorem ek_inj : Function.Injective ek := oF.injective.comp iK_inj
theorem ek_0 : ek 0#64 = 0 := by rw [ek, iK_zero, map_zero]
theorem ek_64 (a) : (ek a ^ 2 ^ 32) ^ 2 ^ 32 = ek a := by rw [← pow_mul, ← pow_add, ek, ← map_pow, K_frob]
def cbK (i : ℕ) : K := [0x1, 0x19c9369f278adc02, 0xa181e7d66f5ff794, 0x5db84357ce785d08, 0xb973d466f5c9d0ca, 0x521ac889831a075e, 0x33ce8beddc8a656, 0xb5846c4e07b91010, 0x4087b8cbb37a32ec, 0xd0d3888c0ae17c, 0xafd5ac70237f2222,
  0xe3f5af99cc3aaaf8, 0x5a1db3b16a0b58b8, 0x9947c54fe7ee248, 0xe8eaf0e0068f544, 0xa2a113500b4b4f5a, 0xe96f9805d6ce0bb0, 0x53496f8b5c9edd4c, 0xad325cb6f4ac2a9e, 0x4a8dcf8bd7ede826, 0xa3e9c552b6434210, 0x5fa92ad9c9bc7ed0,
  0xa389f910cd7734de, 0xe916f3dfca4609d8, 0xf89578714bd28f96, 0x564dda59237a3352, 0xad33bc6cc75aed38, 0x57a3104fcd0e5f34, 0xb0f502e4cd60039a, 0xeb42e79f91f49f8c, 0x54e5bf3774b3f850, 0xb66864e6ec14b4d2, 0xed57ce778f0d6244].getD i 0
def btK (z : ℕ) : K := (List.range 5).foldl (fun s b => if z.testBit b then kmul s (cbK (2 ^ b)) else s) 1
noncomputable def ptE : ℕ → FF := om fun i => ek (cbK i)
noncomputable def TF (z : ℕ) : FF := ek (btK z)
theorem ek_1 : ek 1#64 = 1 := by rw [ek, iK_one, map_one]
theorem cb_σ {i} (h : i < 32) : σ (ek (cbK (i + 1))) = ek (cbK i) := by rw [σ, ← ek_mul, ← ek_xor, (by decide +kernel : ∀ i < 32, kmul (cbK (i + 1)) (cbK (i + 1)) ^^^ cbK (i + 1) = cbK i) i h]
theorem cantor : Cantor fun i => ek (cbK i) := ⟨ek_1, fun i h => cb_σ (by omega)⟩
theorem σ_pow : ∀ n (y : FF), σ^[2 ^ n] y = y ^ 2 ^ 2 ^ n + y
  | 0, y => by simp [σ, _root_.sq]
  | n + 1, y => by rw [pow_succ 2 n, mul_two, Function.iterate_add_apply, σ_pow n, σ_pow n, add_pow_char_pow, ← pow_mul, ← pow_add]; linear_combination y ^ 2 ^ 2 ^ n * f2
/-- cb i lies in GF(2^(2^n)) for i < 2^n -/
theorem cb_pow {n i} (h : i ≤ 2 ^ n) (l : i ≤ 32) : ek (cbK i) ^ 2 ^ 2 ^ n = ek (cbK i) + if i = 2 ^ n then 1 else 0 := by
  have a : ∀ i ≤ 32, σ^[i] (ek (cbK i)) = 1 := fun i => by induction i with | zero => exact fun _ => ek_1 | succ i ih => intro l; rw [Function.iterate_succ_apply, cb_σ l, ih (by omega)]
  have := σ_pow n (ek (cbK i)); rw [← Nat.sub_add_cancel h, Function.iterate_add_apply, a i l, Nat.sub_add_cancel h] at this
  rw [← sub_eq_iff_eq_add', CharTwo.sub_eq_add, ← this]; split; simp [*]
  rw [show 2 ^ n - i = 2 ^ n - i - 1 + 1 by omega, Function.iterate_succ_apply, σ, one_mul, CharTwo.add_self_eq_zero, Function.iterate_fixed (by simp [σ])]
noncomputable def φ : FF →+* FF := iterateFrobenius FF 2 32
theorem φ_cb {i} (h : i < 32) : φ (ek (cbK i)) = ek (cbK i) := (cb_pow (n := 5) h.le h.le).trans (by rw [if_neg (by omega), add_zero])
theorem φ_pt (x) : φ (ptE x) = ptE x := by rw [ptE, om, map_sum]; exact sum_congr rfl fun i m => by split; exacts [φ_cb (mem_range.1 m), map_zero _]
theorem TF_eq (z) : TF z = ∏ b ∈ range 5, if z.testBit b then ek (cbK (2 ^ b)) else 1 := by
  unfold TF btK; induction 5 with | zero => exact ek_1 | succ n ih => rw [List.range_succ, List.foldl_append, prod_range_succ, ← ih, List.foldl_cons, List.foldl_nil]; split; exacts [ek_mul .., (mul_one _).symm]
theorem φ_TF (z) : φ (TF z) = TF z := by rw [TF_eq, map_prod]; exact prod_congr rfl fun b m => by split; exacts [φ_cb (Nat.pow_lt_pow_right one_lt_two (mem_range.1 m)), map_one _]
def duK (z : ℕ) : K := [0xc90f328600000001, 0x465229fe40000000, 0x5ccbef6440000000, 0xdf9c61e440000000, 0x127d099000000000, 0x9baa904640000000, 0x54a14ada00000000, 0xd45ef26c40000000, 0xc49abc6240000000, 0xd38eac640000000, 0x48e53d2200000000,
  0x509856c240000000, 0x989299b000000000, 0xd31f266400000000, 0xc467c1c40000000, 0x54fa0e8800000000, 0xd758efde40000000, 0x1e629c4840000000, 0x55682e8a00000000, 0x52c8e9b400000000, 0x52f5b9a800000000, 0x86bac00600000000,
  0x4654145a00000000, 0x5df9cb9040000000, 0xd9f6fe9240000000, 0x893ba4bc40000000, 0x1e1d998a40000000, 0xc4a1c7d040000000, 0x878ec7e000000000, 0xdb1658c200000000, 0xd6f6a93800000000, 0x45f8dcba00000000].getD z 0
/-- parities of masked bits -/
def par (m a : K) : Bool := (List.range 64).foldr (fun i s => (m.getLsbD i && a.getLsbD i) ^^ s) false
theorem TF_ind : Indep TF := by
  have a : ∀ x y, e3.symm (x + y) 0 = e3.symm x 0 ^^^ e3.symm y 0 := fun x y => by
    obtain ⟨x, rfl⟩ := e3.surjective x; obtain ⟨y, rfl⟩ := e3.surjective y
    rw [show e3 x + e3 y = e3 fun i => x i ^^^ y i from (iF_add ..).symm]; simp only [Equiv.symm_apply_apply]
  have p : ∀ m a b, par m (a ^^^ b) = (par m a ^^ par m b) := fun m a b => by
    unfold par; induction List.range 64 with | nil => rfl | cons i l ih => rw [List.foldr_cons, ih, List.foldr_cons, List.foldr_cons, BitVec.getLsbD_xor, Bool.and_xor_distrib_left]; simp only [Bool.xor_assoc, Bool.xor_left_comm]
  refine indep_of_dual (fun i => AddMonoidHom.mk' (fun x => if par (duK i) (e3.symm x 0) then 1 else 0) fun x y => ?_) fun i c => ?_
  · rw [a, p]; cases par _ _ <;> cases par _ _ <;> simp [CharTwo.add_self_eq_zero]
  · rw [AddMonoidHom.mk'_apply, show TF c = e3 ![btK c, 0#64, 0#64] from (RowChecker.iF_kT _).symm, Equiv.symm_apply_apply]
    simp [(by decide +kernel : ∀ c i : Fin 32, par (duK i) (btK c) = decide (c = i)) c i]
/-- the fixed field of phi is the span of TF -/
theorem cd_ex : ∃ cd : FF → ℕ → FF, (∀ a z, Bit (cd a z)) ∧ ∀ a, φ a = a → a = ∑ z ∈ range 32, TF z * cd a z := by
  have n : (X ^ 2 ^ 32 - X : FF[X]) ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by omega) (by omega)
  have r : ∀ a, φ a = a → a ∈ (X ^ 2 ^ 32 - X : FF[X]).roots.toFinset := fun a h => Multiset.mem_toFinset.2 ((mem_roots n).2 (by rw [IsRoot, eval_sub, eval_pow, eval_X]; exact sub_eq_zero.2 h))
  have e := eq_of_subset_of_card_le (s := univ.image fun T : Finset (Fin 32) => ∑ i ∈ T, TF i) (image_subset_iff.2 fun T _ => r _ ((map_sum ..).trans (sum_congr rfl fun i _ => φ_TF i)))
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [card_image_of_injective _ TF_ind, card_univ, Fintype.card_finset, Fintype.card_fin, FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (by omega) (by omega)])))
  choose! T hT using fun a h => mem_image.1 (e ▸ r a h)
  exact ⟨fun a z => if ∃ i ∈ T a, i.1 = z then 1 else 0, fun a z => by unfold Bit; dsimp only; split <;> simp, fun a h => (hT a h).2.symm.trans (by simp [sum_range, Fin.val_inj])⟩
noncomputable def cd : FF → ℕ → FF := cd_ex.choose
/-! coins: word 8 j + i = word i of output j; 4, 5, 6 = the coin, 7 = the ground word, 8.. = squeezed words -/
abbrev Cl := Fin 257 → Out
def e8 : Out ≃ (Fin 8 → K) := ⟨fun y i => (y.lo.l ++ y.hi.l).getD i 0, fun f => ⟨⟨f 0, f 1, f 2, f 3⟩, ⟨f 4, f 5, f 6, f 7⟩⟩, fun _ => rfl, fun f => funext fun i => by fin_cases i <;> rfl⟩
def wd (c : Cl) (i : ℕ) : K := e8 (c (.ofNat _ (i / 8))) (.ofNat _ i)
def rd {C} (g : ℕ) (π : (ℕ → K) → C) (c : Cl) : Option C := if wd c 7 &&& .ofNat 64 (2 ^ g - 1) = 0#64 then some (π (wd c)) else none
theorem pr_comp {A B V : Type} [Fintype (A → V)] [Fintype (B → V)] [AddGroup V] {g : A → B} (i : Function.Injective g) (p : (A → V) → Prop) : pr (fun c : B → V => p (c ∘ g)) = pr p :=
  unif_add (· ∘ g) (fun _ _ => rfl) i.surjective_comp_right p
noncomputable def eb : K ≃ (Fin 64 → Bool) := .ofBijective (fun x i => x.getLsbD i) ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => BitVec.eq_of_getLsbD_eq fun i h => congrFun e ⟨i, h⟩, by rw [card_K]; simp⟩)
theorem pr_bits {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {f : ι → κ × Fin 64} (i : Function.Injective f) (p : (ι → Bool) → Prop) : pr (fun w : κ → K => p fun x => (w (f x).1).getLsbD (f x).2) = pr p :=
  (pr_equiv ((Equiv.piCongrRight fun _ => eb).trans (Equiv.curry _ _ _).symm) fun b => p (b ∘ f)).trans (pr_comp i p)
variable [Fintype Cl] {ε : ℝ}
theorem draw {C ι : Type} [Fintype C] [Fintype ι] [DecidableEq ι] {g δ} {π : (ℕ → K) → C} (f : ι → ℕ) (e : (ι → K) ≃ C) (h : ∀ w, π w = e fun i => w (f i)) (i : Function.Injective f) (l : ∀ i, f i < 2056 ∧ f i ≠ 7)
    (g1 : g ≤ 64) (d : δ ≤ 2 ^ g * ε) : Draw ε δ (rd g π) := fun p hp => by
  have t : (pr fun x : K => x &&& .ofNat 64 (2 ^ g - 1) = 0#64) ≤ 1 / 2 ^ g := by
    have := pr_bits (f := fun i : Fin g => ((), i.castLE g1)) (fun a b e => Fin.castLE_injective g1 (congrArg Prod.snd e)) (· = fun _ => false)
    rw [← pr_equiv (Equiv.funUnique Unit K)]
    refine (pr_mono fun w z => funext fun i => ?_).trans (this.le.trans (by unfold pr; simp [filter_eq']))
    have := congrArg (·.getLsbD i) z
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, i.2, i.2.trans_le g1, decide_true, Bool.and_true, Nat.zero_testBit, Bool.and_false] at this; exact this
  have u := (pr_equiv ((Equiv.piCongrRight fun _ : Fin 257 => e8).trans (Equiv.curry _ _ _).symm) _).trans (pr_comp (g := fun x : Option ι => (Fin.ofNat 257 (x.elim 7 f / 8), Fin.ofNat 8 (x.elim 7 f))) (fun a b z => by
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at z
    rcases a with _ | a <;> rcases b with _ | b <;> simp only [Option.elim] at z; exacts [rfl, by have := l b; omega, by have := l a; omega, congrArg _ (i (by have := l a; have := l b; omega))])
    fun w => w none &&& .ofNat 64 (2 ^ g - 1) = 0#64 ∧ p (e fun i => w (some i)))
  have v := (pr_equiv ((Equiv.piOptionEquivProd (β := fun _ => K)).trans ((Equiv.refl K).prodCongr e)) _).trans (pr_and (fun x : K => x &&& .ofNat 64 (2 ^ g - 1) = 0#64) p)
  refine (pr_mono fun y ⟨c, a, b⟩ => ?_).trans ((u.trans v).le.trans ((mul_le_mul t (hp.trans d) (pr_nonneg _) (by positivity)).trans (le_of_eq (by field_simp))))
  unfold rd at a; split_ifs at a with z; cases a; rw [h] at b; exact ⟨z, b⟩
noncomputable def chE : Cl → Option FF := rd 0 fun w => iF ⟨w 4, w 5, w 6⟩
theorem ch_le {δ} (h : δ ≤ ε) : Draw ε δ chE := draw (fun i : Fin 3 => 4 + i) e3 (fun _ => rfl) (fun _ _ h => by dsimp only at h; omega) (fun _ => by omega) (by omega) (by simpa)
theorem ch_ok {a : ℝ} {β : ℕ} (h : a * 2 ^ β ≤ 2 ^ 192) : Draw (1 / 2 ^ β) (a / Fintype.card FF) chE := ch_le (by rw [card_FF, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast h)
/-- a coin after g ground bits -/
noncomputable def chG (g : ℕ) : Cl → Option FF := rd g fun w => iF ⟨w 4, w 5, w 6⟩
theorem chG_ok {a : ℝ} {β g : ℕ} (b : g ≤ 64) (h : a * 2 ^ β ≤ 2 ^ g * 2 ^ 192) : Draw (1 / 2 ^ β) (a / Fintype.card FF) (chG g) := draw (fun i : Fin 3 => 4 + i) e3 (fun _ => rfl) (fun _ _ h => by dsimp only at h; omega) (fun _ => by omega) b
  (by rw [card_FF, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast h)
abbrev W := Fin 64 → K
def ps (s : Sh) (w : W) (j : Fin s.t) : Fin (s.t * 2 ^ s.d) := finProdFinEquiv (j, ⟨(w (.ofNat _ (j / (64 / s.d)))).toNat / 2 ^ (j % (64 / s.d) * s.d) % 2 ^ s.d, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
noncomputable def qc (g : ℕ) : Cl → Option (W × FF) := rd g fun w => (fun i => w (8 + i), iF ⟨w 4, w 5, w 6⟩)
noncomputable def lv (s : Sh) (dec : List K → ℕ → FF) (rp : ℕ → ℕ) : Lv FF Cl (List K) W := ⟨s.t * 2 ^ s.d, s.m, s.k, s.R, s.nr, s.t, s.a, s.L, s.B, dec, rp, qc s.g, ps s, chG s.wf, chG s.wr⟩
noncomputable def wdE (c : List K) (i : ℕ) : FF := ek (c.getD i 0)
/-- level 0: word i = row 2 i + (cbK 32) row (2 i + 1) -/
noncomputable def dec0 (n : ℕ) (c : List K) (ρ : ℕ) : FF := let u := trunc n (wdE c) (ρ / 2); if ρ % 2 = 0 then u + ek (cbK 32) * (u + φ u) else u + φ u
noncomputable def dec3 (n : ℕ) (c : List K) (ρ : ℕ) : FF := ∑ i ∈ range 3, yF ^ i * trunc (3 * n) (wdE c) (3 * ρ + i)
variable (β : ℕ) in
def Sh.q (s : Sh) (e : ℕ) : Prop := let n := s.t * 2 ^ s.d; (0 < s.d ∧ s.d ≤ 32 ∧ 0 < s.t ∧ s.t ≤ 128 ∧ n ≤ 2 ^ 32 ∧ s.g ≤ 64 ∧ s.k ≤ 2 ^ s.m ∧ s.k ≤ s.a ∧ 1 < s.a) ∧ ((s.a - 1) ^ s.t * 2 ^ 192 + e * n ^ s.t) * 2 ^ β ≤ 2 ^ s.g * (n ^ s.t * 2 ^ 192)
variable (β : ℕ) in
def Sh.j (s : Sh) : Prop := let n : ℤ := (s.t * 2 ^ s.d : ℕ); β ≤ 191 ∧ (s.wf ≤ 64 ∧ (s.B + s.L * 2) * 2 ^ β ≤ 2 ^ s.wf * 2 ^ 192) ∧ n * (s.a - (s.k - 1 : ℕ)) < (s.L + 1) * (s.a ^ 2 - n * (s.k - 1 : ℕ))
def Sh.nx (s u : Sh) : Prop := s.m = u.m + u.R ∧ u.k = 2 ^ u.m ∧ s.k = u.k * u.nr ∧ 0 < s.a
/-- every round of the opening below the ring step errs at most 2^-β -/
def cert (β : ℕ) : List Sh → Sh → Prop
  | [], s => s.j β ∧ s.q β (1 * (s.t + 1)) ∧ 0 < s.a
  | u :: r, s => s.j β ∧ s.q β (u.L * (s.t + 1)) ∧ s.nx u ∧ u.L * (u.L * 2 ^ s.m) * 2 ^ β ≤ 2 ^ 192 ∧ cert β r u
/-- the ring step and the rounds before it -/
def Sh.ring (β : ℕ) (s : Sh) : Prop := s.wr ≤ 64 ∧ s.L * 2 ^ 31 * 2 ^ β ≤ 2 ^ s.wr * 2 ^ 192 ∧ s.L * (2 ^ (s.m + s.R - 2) * 3) * 2 ^ β ≤ 2 ^ 192
omit [Fintype Cl] in
theorem ps_pr {s : Sh} (b : 0 < s.d ∧ s.d ≤ 32 ∧ 0 < s.t ∧ s.t ≤ 128 ∧ 1 < s.a) (I : Finset _) (hI : #I < s.a) : (pr fun w => ∀ j, ps s w j ∈ I) ≤ ((s.a - 1 : ℕ) / (s.t * 2 ^ s.d : ℕ)) ^ s.t := by
  have := q_strata b.2.2.2.2 (fun _ : Unit => s.t) (fun _ => 2 ^ s.d) (fun _ => rfl) (Nat.mul_pos b.2.2.1 (by positivity)) (fun _ => finProdFinEquiv) (fun _ => finProdFinEquiv.injective) I hI
  let E : (Fin s.t × Fin s.d → Bool) → Unit → Fin s.t → Fin (2 ^ s.d) := fun x _ j => ⟨Nat.ofBits fun i => x (j, i), Nat.ofBits_lt_two_pow _⟩
  have bi : Function.Bijective E := ⟨fun x y z => funext fun ⟨j, i⟩ => by simpa [E] using congrArg (fun v => (v () j).1.testBit i) z,
    fun v => ⟨fun x => (v () x.1).1.testBit x.2, funext fun _ => funext fun j => Fin.ext ((Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (v () j).2))⟩⟩
  have p : 0 < 64 / s.d := Nat.div_pos (by omega) b.1
  have lt : ∀ j i, i < s.d → i + j % (64 / s.d) * s.d < 64 := fun j i u => by have := Nat.mul_le_mul_right s.d (Nat.succ_le_of_lt (Nat.mod_lt j p)); have := Nat.div_mul_le_self 64 s.d; rw [Nat.succ_mul] at *; omega
  rw [Fintype.sum_unique, ← pr_equiv (Equiv.ofBijective E bi), ← pr_bits (f := fun x => (Fin.ofNat 64 (x.1 / (64 / s.d)), ⟨_, lt x.1 x.2 x.2.2⟩))] at this
  · refine (pr_mono fun w z _ j => ?_).trans this
    refine Eq.subst (motive := fun x => finProdFinEquiv (j, x) ∈ I) (Fin.ext ?_) (z j)
    simp only [Equiv.ofBijective_apply, E, ← BitVec.testBit_toNat, ← Nat.testBit_div_two_pow, Nat.ofBits_testBit]
  · rintro ⟨j, i⟩ ⟨j', i'⟩ z
    have hd : ∀ j : Fin s.t, j.1 / (64 / s.d) % 64 = j.1 / (64 / s.d) := fun j => Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by have := (Nat.le_div_iff_mul_le (x := 2) (y := 64) b.1).2 (by omega); have := j.2; omega))
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat, hd] at z ⊢
    have u := congrArg (· % s.d) z.2; simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Fin.is_lt _)] at u
    exact ⟨by rw [← Nat.div_add_mod j (64 / s.d), z.1, Nat.eq_of_mul_eq_mul_right b.1 (show j % (64 / s.d) * s.d = j' % (64 / s.d) * s.d by omega), Nat.div_add_mod], u⟩
theorem qc_ok {g δ} (b : g ≤ 64) (d : δ ≤ 2 ^ g * ε) : Draw ε δ (qc g) :=
  draw (Sum.elim (fun i : Fin 64 => 8 + i.1) fun i : Fin 3 => 4 + i) ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl W).prodCongr e3)) (fun _ => Prod.ext rfl rfl)
    (by rintro (i | i) (j | j) <;> simp [Fin.ext_iff] <;> omega) (by rintro (i | i) <;> simp <;> omega) b d
theorem q_ok {s : Sh} {β e} (h : s.q β e) (dec rp) : (lv s dec rp).Q0 ptE (1 / 2 ^ β) e := by
  obtain ⟨b, x⟩ := h; have y : 0 < s.t * 2 ^ s.d := Nat.mul_pos b.2.2.1 (by positivity)
  have i : Function.Injective fun x : Fin (s.t * 2 ^ s.d) => ptE x := fun x y e => Fin.ext (om_inj cantor 32 le_rfl _ (by omega) _ (by omega) e)
  refine ⟨i, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.1, _, by positivity, ps_pr (s := s) (by omega), qc_ok (g := s.g) (by omega) ?_⟩
  rw [card_FF, div_pow, div_add_div _ _ (by positivity) (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (e : ℝ)]; exact_mod_cast x
variable (rp : Sh → ℕ → ℕ) {β : ℕ}
theorem chain_ok : ∀ l s dec, cert β l s → (∀ u ∈ s :: l, MCA ptE (u.t * 2 ^ u.d) u.k u.a u.B) → Chain ptE chE (1 / 2 ^ β) (l.map fun u => lv u (dec3 u.nr) (rp u)) (lv s dec (rp s)) := fun l s dec c m => by
  have o : s.j β → (lv s dec (rp s)).OK ptE (chG s.wf) (1 / 2 ^ β) := fun j => ⟨j.2.2, m s (.head _), chG_ok j.2.1.1 (by simp only [lv]; exact_mod_cast j.2.1.2)⟩
  obtain _ | ⟨u, l⟩ := l; exact ⟨o c.1, q_ok c.2.1 _ _, c.2.2⟩
  exact ⟨o c.1, q_ok c.2.1 _ _, c.2.2.1, fun _ ρ (h : u.nr ≤ ρ) => show dec3 _ _ _ = 0 from sum_eq_zero fun i _ => by rw [trunc, if_neg (by omega), mul_zero], ch_ok (by
    simp only [lv]; exact_mod_cast c.2.2.2.1), chain_ok l u _ c.2.2.2.2 fun v x => m v (.tail _ x)⟩
theorem dec0_fix (n c ρ) : φ (dec0 n c ρ) = dec0 n c ρ := by
  have a : φ (φ (trunc n (wdE c) (ρ / 2))) = trunc n (wdE c) (ρ / 2) := by unfold trunc; split; exacts [ek_64 _, by simp]
  have b : φ (ek (cbK 32)) = ek (cbK 32) + 1 := cb_pow (n := 5) le_rfl le_rfl
  unfold dec0; dsimp only; split <;> simp only [map_add, map_mul, a, b]; exacts [by linear_combination φ (trunc n (wdE c) (ρ / 2)) * f2, add_comm _ _]
/-- THE CHILD'S COMMITMENT, at 2^-β a coin -/
theorem pcs_safe {Msg : Type} (dE : Msg → ℕ → FF) {l s n T i ez wt v} (c : cert β l s) (rg : s.ring β) (m : ∀ u ∈ s :: l, MCA ptE (u.t * 2 ^ u.d) u.k u.a u.B) (hT : T.length = i + 1) :
    let L := lv s (dec0 n) (rp s); (∀ f, L.Cand ptE s.R (L.orc T i) f → v ≠ ∑ z ∈ range 32, ez z * ip (s.m + s.R) wt fun i => cd (f i) z) →
    (top ptE dE chE (l.map fun u => lv u (dec3 u.nr) (rp u)) L i TF ez wt v).Safe (1 / 2 ^ β) (fun _ _ => False) T :=
  have j : s.j β := by cases l <;> exact c.1
  top_safe dE (by positivity) (ch_ok (by rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two (by have := j.1; omega))) (chain_ok rp l s _ c m) hT (chG_ok rg.1 (by simp only [lv]; exact_mod_cast rg.2.1)) φ (fun _ => φ_pt _) (dec0_fix n) TF_ind cd_ex.choose_spec.1 cd_ex.choose_spec.2
/-- the shape used -/
theorem hcChild : cert 160 [s1, s2] s0 ∧ s0.ring 160 := by simp only [cert, Sh.q, Sh.j, Sh.nx, Sh.ring]; decide +kernel
#print axioms pcs_safe
#print axioms hcChild
end TowerProofs.HiddenFolds
