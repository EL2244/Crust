import Theorems.Fips205.Addresses

/-! FIPS 205, 4.2: each address is used with one input. A result depends on `PRF`, `T`, `H` and `F` only through their
values at one input for each address, since it stays the same when all their other values are changed. -/
namespace Standards.Fips205
variable [P : ParameterSet]

/-- An input for each address that is used. A compressed address tells these addresses apart if the set has them. -/
structure Inputs where
  input : Address → Option Bytes
  c_inj (A B : Address) : Compressible → (input A).isSome → (input B).isSome → A.c = B.c → A = B

/-- Functions that have the values of those of the set at the given inputs. -/
structure Agreeing (PK_seed : 𝔹 n) (q : Inputs) where
  PRF' (PK_seed SK_seed : 𝔹 n) (ADRS : Address) : 𝔹 n
  T' (ℓ : ℕ) (PK_seed : 𝔹 n) (ADRS : Address) (M_ℓ : 𝔹 (ℓ * n)) (pre : ℓ ≤ 2 ^ 32) : 𝔹 n
  H' (PK_seed : 𝔹 n) (ADRS : Address) (M₂ : 𝔹 (n + n)) : 𝔹 n
  F' (PK_seed : 𝔹 n) (ADRS : Address) (M₁ : 𝔹 n) : 𝔹 n
  PRF_eq {A X} : q.input A = some X.toList → PRF' PK_seed X A = PRF PK_seed X A
  T_eq {ℓ A X pre} : q.input A = some X.toList → T' ℓ PK_seed A X pre = T ℓ PK_seed A X pre
  H_eq {A X} : q.input A = some X.toList → H' PK_seed A X = H PK_seed A X
  F_eq {A X} : q.input A = some X.toList → F' PK_seed A X = F PK_seed A X

/-- The parameter set with these functions in place of its own. -/
@[reducible] def Agreeing.set {PK_seed q} (o : Agreeing PK_seed q) : ParameterSet :=
  {P with PRF := o.PRF', T := o.T', H := o.H', F := o.F'}

/-- The same keys, as keys of that set. -/
abbrev Agreeing.public {PK_seed q} (o : Agreeing PK_seed q) (PK : PublicKey) := @PublicKey.mk o.set PK.seed PK.root
abbrev Agreeing.private {PK_seed q} (o : Agreeing PK_seed q) (SK : PrivateKey) :=
  @PrivateKey.mk o.set SK.seed SK.prf (o.public SK.PK)

/-- Two inputs at one address cannot both be covered, so the theorems below would fail if an address had two. -/
theorem not_two_inputs {PK X Y : 𝔹 n} (A : Address) (ne : X ≠ Y) :
    ¬∃ q, ∀ o : Agreeing PK q, o.F' PK A X = F PK A X ∧ o.F' PK A Y = F PK A Y := by
  rintro ⟨q, e⟩
  have := e ⟨PRF, @T _, H, fun p A X => if q.input A = some X.toList then F p A X else (F p A X).map (~~~·),
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun e => if_yes e ..⟩
  have flip (Z : 𝔹 n) : Z.map (~~~·) ≠ Z := fun e => by
    have : 0 < n := by have := P.range.1; grind
    have := congrArg (·[0][0]) e
    simp at this
  simp only [ite_eq_left_iff, flip, imp_false, not_not] at this
  exact ne (Vector.toList_inj.1 (Option.some.inj (this.1.symm.trans this.2)))

/-- The inputs given by a function of the six values in an address. -/
private def inputs (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bytes) : Inputs where
  input A := if toInt A[0 ∶ 4] < d ∧ toInt A[4 ∶ 16] < 2 ^ (h - h') ∧ toInt A[16 ∶ 20] < 7 then
    some (f (toInt A[0 ∶ 4]) (toInt A[4 ∶ 16]) (toInt A[16 ∶ 20]) (toInt A[20 ∶ 24]) (toInt A[24 ∶ 28])
      (toInt A[28 ∶ 32])) else none
  c_inj A B fit hA hB e := by
    have : 2 ^ (h - h') ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) fit.2
    have := fit.1
    simp only [Option.isSome_ite] at hA hB
    rw [address_toInt A, address_toInt B] at e ⊢
    exact Fips205.c_inj e (by omega) (by omega) (by omega)

private theorem inputs_at (f) {l t Y x y z : ℕ} (hl : l < d) (ht : t < 2 ^ (h - h')) (hY : Y < 7) (hx : x < 2 ^ 32)
    (hy : y < 2 ^ 32) (hz : z < 2 ^ 32) : (inputs f).input (address l t Y x y z) = some (f l t Y x y z) := by
  have := indices_fit
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := address_inj (address_toInt (address l t Y x y z))
  have eq {a n} {X : 𝔹 n} (e : a ≡ toInt X [MOD 256 ^ n]) (h : a < 256 ^ n) : toInt X = a :=
    (Nat.ModEq.eq_of_lt_of_lt e h (toInt_lt X)).symm
  simp only [inputs, eq e₁ (by omega), eq e₂ (by omega), eq e₃ (by omega), eq e₄ (by omega), eq e₅ (by omega),
    eq e₆ (by omega), hl, ht, hY, and_self, ↓reduceIte]

section
variable {PK : 𝔹 n} {q : Inputs} (o : Agreeing PK q) {l t Y x : ℕ}

private theorem steps_same {c i X s}
    (e : ∀ j < s, q.input (address l t Y x c (i + j)) = some (steps PK l t Y x c i X j).toList) :
    @steps o.set PK l t Y x c i X s = steps PK l t Y x c i X s := by
  induction s with
  | zero => rfl
  | succ s ih => exact (congrArg (o.F' PK _) (ih fun j _ => e j (by omega))).trans (o.F_eq (e s (by omega)))

/-- The input of `H` at height `j + 1` of a path. -/
private def pair (PK : 𝔹 n) (l t Y x : ℕ) {k : ℕ} (auth : Vector (𝔹 n) k) (i : ℕ) (leaf : 𝔹 n) (j : ℕ) : Bytes :=
  if hj : j < k then
    let node := climb PK l t Y x auth i leaf j (by omega)
    (if i / 2 ^ j % 2 = 0 then node ++ auth[j] else auth[j] ++ node).toList
  else []

private theorem climb_same {k i leaf} {auth : Vector (𝔹 n) k} (e : ∀ j < k,
      q.input (address l t Y x (j + 1) (i / 2 ^ (j + 1))) = some (pair PK l t Y x auth i leaf j)) (j hj) :
    @climb o.set PK l t Y x k auth i leaf j hj = climb PK l t Y x auth i leaf j hj := by
  induction j with
  | zero => rfl
  | succ j ih => rw [@climb.eq_2 o.set, climb, ih]; exact o.H_eq ((e j hj).trans (by rw [pair, dif_yes (show j < k from hj)]))
end

private theorem leaf_lt (md) (i : Fin k) : leaf md i < k * t := by
  have := Nat.mul_le_mul_right (2 ^ a) i.isLt; have := (base_2b md a k)[i].isLt
  rw [Nat.succ_mul] at *; unfold leaf t; omega

/-! ## Key generation and signing -/

section
variable (SK PK : 𝔹 n)

/-- The input at each address under one key. -/
private def honest (l t Y x y z : ℕ) : Bytes :=
  match Y, y with
  | 0, _ => steps PK l t 0 x y 0 (secret SK PK l t x y) z
  | 1, _ => (Vector.ofFn fun c : Fin len => steps PK l t 0 x c 0 (secret SK PK l t x c) (w - 1)).flatten
  | 2, _ => (xmssNode SK PK l t (2 * z) (y - 1) ++ xmssNode SK PK l t (2 * z + 1) (y - 1)).toList
  | 3, 0 => PRF PK SK (address l t FORS_PRF x 0 z)
  | 3, y + 1 => (forsNode SK PK l t 3 x (2 * z) y ++ forsNode SK PK l t 3 x (2 * z + 1) y).toList
  | 4, _ => (Vector.ofFn fun i : Fin k => forsNode SK PK l t 3 x i a).flatten
  | _, _ => SK

variable {SK PK} (o : Agreeing PK (inputs (honest SK PK))) {l t x : ℕ} (hl : l < d) (ht : t < 2 ^ (h - h'))
include hl ht

private theorem chain_same (hx : x < 2 ^ 32) (c : Fin len) {s} (hs : s < w) :
    @steps o.set PK l t 0 x c 0 (@secret o.set SK PK l t x c) s = steps PK l t 0 x c 0 (secret SK PK l t x c) s := by
  have := indices_fit
  rw [show @secret o.set SK PK l t x c = secret SK PK l t x c from
    o.PRF_eq (inputs_at _ hl ht (by decide) hx (by omega) (by omega))]
  exact steps_same o fun j _ => by rw [inputs_at _ hl ht (by omega) hx (by omega) (by omega), Nat.zero_add]; rfl

private theorem xmssNode_same {i z} (pre : z ≤ h' ∧ i < 2 ^ (h' - z)) :
    @xmssNode o.set SK PK l t i z = xmssNode SK PK l t i z := by
  have hi {i z} (hi : i < 2 ^ (h' - z)) : i < 2 ^ 32 :=
    hi.trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans two_pow_h'_le)
  induction z generalizing i with
  | zero =>
    have := Nat.two_pow_pos lg_w
    rw [@xmssNode.eq_1 o.set, xmssNode, @wots_pkGen_eq o.set, wots_pkGen_eq, @compress.eq_1 o.set, compress]
    simp only [WOTS_HASH, chain_same o hl ht (hi pre.2) _ (show w - 1 < w by unfold w; omega)]
    exact o.T_eq (inputs_at _ hl ht (by decide) (hi pre.2) (by omega) (by omega))
  | succ z ih =>
    have := child_lt (k := 1) (by simpa using pre) z.succ_ne_zero
    have := heights_fit.1
    rw [@xmssNode.eq_2 o.set, xmssNode, ih (by simp at *; omega), ih (by simp at *; omega)]
    exact o.H_eq (inputs_at _ hl ht (by decide) (by omega) (by omega) (hi pre.2))

private theorem xmss_sign_same (M idx) :
    @xmss_sign o.set M SK idx PK (address l t 0 0 0 0) = xmss_sign M SK idx PK (address l t 0 0 0 0) := by
  rw [@xmss_sign_eq o.set, xmss_sign_eq, @wots_sign_eq o.set, wots_sign_eq]
  congr 4 <;> funext j
  · exact chain_same o hl ht (idx.isLt.trans_le two_pow_h'_le) j (Fin.isLt _)
  · exact xmssNode_same o hl ht ⟨by omega, sibling_lt idx j⟩

private theorem forsNode_same (hx : x < 2 ^ 32) {i z} (pre : z ≤ a ∧ i < k * 2 ^ (a - z)) :
    @forsNode o.set SK PK l t 3 x i z = forsNode SK PK l t 3 x i z := by
  have fit := P.range.2.2.2.2.2.2.2
  have hi {i z} (hi : i < k * 2 ^ (a - z)) : i < 2 ^ 32 :=
    hi.trans_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))).trans fit)
  induction z generalizing i with
  | zero =>
    exact (congrArg (o.F' PK _) (o.PRF_eq (inputs_at _ hl ht (by decide) hx (by omega) (hi pre.2)))).trans
      (o.F_eq (inputs_at _ hl ht (by decide) hx (by omega) (hi pre.2)))
  | succ z ih =>
    have := child_lt pre z.succ_ne_zero
    have := heights_fit.2 (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt pre.2))
    rw [@forsNode.eq_2 o.set, forsNode, ih (by simp at *; omega), ih (by simp at *; omega)]
    exact o.H_eq (inputs_at _ hl ht (by decide) hx (by omega) (hi pre.2))

private theorem fors_sign_same (hx : x < 2 ^ 32) (md) :
    @fors_sign o.set md SK PK (address l t 3 x 0 0) = fors_sign md SK PK (address l t 3 x 0 0) := by
  rw [@fors_sign_eq o.set, fors_sign_eq]
  refine congrArg (Vector.cast _ <| Vector.flatten <| .ofFn ·) (funext fun i => congrArg₂ _ (o.PRF_eq (inputs_at _ hl ht
    (by decide) hx (by omega) ((leaf_lt md i).trans_le indices_fit.2.2.2.2.2)))
    (congrArg (Vector.flatten <| .ofFn ·) (funext fun j => forsNode_same o hl ht hx ⟨by omega, ?_⟩)))
  have := sibling_lt (base_2b md a k)[i] j; have := Nat.mul_le_mul_right (2 ^ (a - j)) i.isLt
  have := even_mul (i := i) j.isLt
  change leaf md i / _ ^^^ 1 < _
  rw [leaf, leaf_div _ (by omega), xor_one, Nat.succ_mul] at *
  split at * <;> split <;> omega

private theorem fors_pk_same (hx : x < 2 ^ 32) (md) :
    @fors_pkFromSig o.set (@fors_sign o.set md SK PK (address l t 3 x 0 0)) md PK (address l t 3 x 0 0) =
      fors_pkFromSig (fors_sign md SK PK (address l t 3 x 0 0)) md PK (address l t 3 x 0 0) := by
  rw [@fors_pkFromSig_fors_sign o.set, fors_pkFromSig_fors_sign]
  simp only [fun i : Fin k => forsNode_same o hl ht hx (i := i) ⟨le_rfl, by simp⟩]
  exact o.T_eq (inputs_at _ hl ht (by decide) hx (by omega) (by omega))

omit hl ht in
private theorem ht_sign_same (M t x) : @ht_sign o.set M SK PK t x = ht_sign M SK PK t x := by
  have lt (j) : treeAt t j < 2 ^ (h - h') := (Nat.shiftRight_le ..).trans_lt t.isLt
  rw [@ht_sign_eq o.set, ht_sign_eq]
  refine congrArg (Vector.cast _ <| Vector.flatten <| .ofFn ·) (funext fun j => ?_)
  rw [show @signedAt o.set _ _ M t j = signedAt SK PK M t j by
    obtain ⟨_ | j, hj⟩ := j
    exacts [rfl, xmssNode_same o (by omega) (lt j) ⟨le_rfl, Nat.two_pow_pos _⟩]]
  exact xmss_sign_same o j.isLt (lt j) ..
end

/-- Under one key, each address has one input in key generation and in all signatures. -/
theorem one_input_sign (SK : PrivateKey) : ∃ q, ∀ o : Agreeing SK.PK.seed q,
    (@slh_keygen_internal o.set SK.seed SK.prf SK.PK.seed).2 =
      o.public (slh_keygen_internal SK.seed SK.prf SK.PK.seed).2 ∧
    ∀ M addrnd pre, @slh_sign_internal o.set M (o.private SK) addrnd pre = slh_sign_internal M SK addrnd pre := by
  have := sizes
  refine ⟨inputs (honest SK.seed SK.PK.seed), fun o => ⟨?_, fun M r pre => ?_⟩⟩
  · exact (@root_keygen o.set ..).trans (congrArg (@PublicKey.mk o.set _) ((xmssNode_same o (by omega)
      (Nat.two_pow_pos _) ⟨le_rfl, Nat.two_pow_pos _⟩).trans (congrArg PublicKey.root (root_keygen ..)).symm))
  have hx (x : Fin (2 ^ h')) := x.isLt.trans_le two_pow_h'_le
  rw [@slh_sign_internal_eq o.set, slh_sign_internal_eq, show @split o.set = split from rfl]
  dsimp only [FORS_TREE]
  rw [fors_pk_same o (by omega) (Fin.isLt _) (hx _), fors_sign_same o (by omega) (Fin.isLt _) (hx _), ht_sign_same]
  rfl

/-! ## Verification -/

section
variable (PK : 𝔹 n)

/-- The ends of the chains, and the inputs in Algorithm 11. -/
private def ends (l t x : ℕ) (sig : WOTSSignature) (M : 𝔹 n) (c : Fin len) (s : ℕ) : 𝔹 n :=
  steps PK l t 0 x c (wots_msg M)[c] (strings sig)[c] s

private def layer (l t : ℕ) (idx : Fin (2 ^ h')) (SIG : XMSSSignature) (M : 𝔹 n) (Y y z : ℕ) : Bytes :=
  match Y with
  | 0 => if hy : y < len then ends PK l t idx SIG.getWOTSSig M ⟨y, hy⟩ (z - (wots_msg M)[y]) else []
  | 1 => (Vector.ofFn fun c => ends PK l t idx SIG.getWOTSSig M c (w - 1 - (wots_msg M)[c])).flatten
  | _ => pair PK l t 2 0 (strings SIG.getXMSSAUTH) idx
    (wots_pkFromSig SIG.getWOTSSig M PK (address l t 0 idx 0 0)) (y - 1)

/-- The inputs in Algorithm 17. -/
private def forest (t x : ℕ) (SIG : FORSSignature) (md : 𝔹 (ceilDiv (k * a) 8)) (Y y z : ℕ) : Bytes :=
  let start (i : Fin k) := F PK (address 0 t 3 x 0 (leaf md i)) (SIG.getSK i)
  if Y = 4 then
    (Vector.ofFn fun i => climb PK 0 t 3 x (strings (SIG.getAUTH i)) (leaf md i) (start i) a le_rfl).flatten
  else if hi : z / 2 ^ (a - y) < k then
    let i := ⟨_, hi⟩
    if y = 0 then SIG.getSK i else pair PK 0 t 3 x (strings (SIG.getAUTH i)) (leaf md i) (start i) (y - 1)
  else []

variable {PK} {q : Inputs} (o : Agreeing PK q)

private theorem xmss_pkFromSig_same {l t idx SIG M} (e : ∀ Y < 3, ∀ x < 2 ^ 32, ∀ y < 2 ^ 32, ∀ z < 2 ^ 32,
      q.input (address l t Y x y z) = some (layer PK l t idx SIG M Y y z)) :
    @xmss_pkFromSig o.set idx SIG M PK (address l t 0 0 0 0) = xmss_pkFromSig idx SIG M PK (address l t 0 0 0 0) := by
  have := indices_fit; have := heights_fit.1; have := idx.isLt
  have wots : @wots_pkFromSig o.set SIG.getWOTSSig M PK (address l t 0 idx 0 0) =
      wots_pkFromSig SIG.getWOTSSig M PK (address l t 0 idx 0 0) := by
    rw [@wots_pkFromSig_eq o.set, wots_pkFromSig_eq, @compress.eq_1 o.set, compress]
    refine .trans (congrArg (o.T' _ _ _ · _) (congrArg (Vector.flatten <| .ofFn ·) (funext fun c =>
      steps_same o fun j hj => ?_))) (o.T_eq (e 1 (by omega) idx (by omega) 0 (by omega) 0 (by omega)))
    have := c.isLt
    rw [e 0 (by omega) idx (by omega) c (by omega) _ (by omega), layer, dif_yes c.isLt]
    exact congrArg (some <| Vector.toList <| ends PK l t idx _ M c ·) (Nat.add_sub_cancel_left ..)
  rw [@xmss_pkFromSig_eq o.set, xmss_pkFromSig_eq]
  refine (congrArg (@climb o.set _ _ _ _ _ _ _ _ · _ _) wots).trans (climb_same o (fun j _ => ?_) ..)
  have := Nat.div_le_self idx (2 ^ (j + 1))
  exact e 2 (by omega) 0 (by omega) _ (by omega) _ (by omega)

private theorem fors_pkFromSig_same {t x SIG md} (e : ∀ Y, Y = 3 ∨ Y = 4 → ∀ y < 2 ^ 32, ∀ z < 2 ^ 32,
      q.input (address 0 t Y x y z) = some (forest PK t x SIG md Y y z)) :
    @fors_pkFromSig o.set SIG md PK (address 0 t 3 x 0 0) = fors_pkFromSig SIG md PK (address 0 t 3 x 0 0) := by
  rw [@fors_pkFromSig_eq o.set, fors_pkFromSig_eq]
  refine .trans (congrArg (o.T' _ _ _ · _) (congrArg (Vector.flatten <| .ofFn ·) (funext fun i => ?_)))
    (o.T_eq (e 4 (by omega) 0 (by omega) 0 (by omega)))
  have lt : leaf md i < 2 ^ 32 := (leaf_lt md i).trans_le indices_fit.2.2.2.2.2
  have := heights_fit.2 i.pos
  have tree (y) (hy : y ≤ a) : leaf md i / 2 ^ y / 2 ^ (a - y) = i := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hy, leaf, leaf_div _ le_rfl,
      Nat.div_eq_of_lt (Fin.isLt _)]; simp
  refine .trans (congrArg (@climb o.set PK 0 t 3 x a _ (leaf md i) · a le_rfl) (o.F_eq ?_))
    (climb_same o (fun j _ => ?_) ..)
  · exact (e 3 (by omega) 0 (by omega) _ lt).trans
      (by simp [forest, show leaf md i / 2 ^ a = i by simpa using tree 0]; rfl)
  · exact (e 3 (by omega) _ (by omega) _ ((Nat.div_le_self ..).trans_lt lt)).trans
      (by simp [forest, tree (j + 1) (by omega)]; rfl)
end

/-- In the verification of any string, each address has one input. -/
theorem one_input_verify (M SIG : Bytes) (PK : PublicKey) (pre) : ∃ q, ∀ o : Agreeing PK.seed q,
    @slh_verify_internal o.set M SIG (o.public PK) pre = slh_verify_internal M SIG PK pre := by
  by_cases e : SIG.length = (1 + k * (1 + a) + h + d * len) * n
  swap
  · exact ⟨inputs fun _ _ _ _ _ _ => [], fun o => by simp [slh_verify_internal, e]⟩
  obtain ⟨SIG, rfl⟩ : ∃ X : Signature, SIG = X.toList := ⟨⟨⟨SIG⟩, e⟩, rfl⟩
  generalize hs : split (H_msg SIG.getR PK.seed PK.root M pre) = s
  obtain ⟨md, t, x⟩ := s
  let M₀ := fors_pkFromSig SIG.getSIG_FORS md PK.seed (address 0 t 3 x 0 0)
  let signed : (l : ℕ) → l < d → 𝔹 n
    | 0, _ => M₀
    | l + 1, _ => candidate PK.seed M₀ SIG.getSIG_HT t x l (by omega)
  refine ⟨inputs fun l _ Y _ y z => if 3 ≤ Y then forest PK.seed t x SIG.getSIG_FORS md Y y z else if hl : l < d then
    layer PK.seed l (treeAt t l) (leafAt t x l) (SIG.getSIG_HT.getXMSSSignature l) (signed l hl) Y y z else [],
    fun o => ?_⟩
  have pos := sizes.2.2.2.1
  have all (l hl) : @candidate o.set PK.seed M₀ SIG.getSIG_HT t x l hl = candidate PK.seed M₀ SIG.getSIG_HT t x l hl := by
    have lt (j) : treeAt t j < 2 ^ (h - h') := (Nat.shiftRight_le ..).trans_lt t.isLt
    have step (l hl) := xmss_pkFromSig_same o (l := l) (t := treeAt t l) (idx := leafAt t x l)
      (SIG := SIG.getSIG_HT.getXMSSSignature l hl) (M := signed l hl) fun Y hY _ hx _ hy _ hz => by
        rw [inputs_at _ hl (lt l) (by omega) hx hy hz, if_no (by omega), dif_yes hl]
    induction l with
    | zero => exact step 0 hl
    | succ l ih => rw [@candidate.eq_2 o.set, ih]; exact step (l + 1) hl
  rw [@slh_verify_internal_eq o.set, slh_verify_internal_eq, hs,
    show @split o.set (@H_msg o.set (@Signature.getR o.set SIG) _ _ M pre) = _ from hs]
  change @ht_verify o.set (@fors_pkFromSig o.set SIG.getSIG_FORS md PK.seed (address 0 t 3 x 0 0)) SIG.getSIG_HT
    PK.seed t x PK.root = _
  rw [fors_pkFromSig_same o fun Y hY _ hy _ hz => by
    rw [inputs_at _ pos t.isLt (by omega) (x.isLt.trans_le two_pow_h'_le) hy hz, if_yes (by omega)],
    @ht_verify_eq o.set, ht_verify_eq, all]
  rfl

end Standards.Fips205
