import Standards.Rfc8391.Lemmas

/-! RFC 8391, 2.5: addresses can be passed by reference as well as by value. Algorithms 2 and 4 to 17 and buildAuth
are repeated with `ADRS` as the state of `StateT Address Option`, so that a caller sees its callee's changes, and give
the same results. NULL, -1 and the failure of a random bit generator are `failure`, which ends the caller too. -/
namespace Standards.Rfc8391.ByReference
open Address (Agree)

abbrev Shared := StateT Address Option

section
variable [P : WOTS]

def chain (X : 𝔹 n) (i : Nat) : (s : Nat) → (SEED : 𝔹 n) → Shared (𝔹 n)
  | 0, _ => return X
  | s + 1, SEED =>
    if h : i + (s + 1) > w - 1 then failure else do
    let tmp ← chain X i s SEED
    modify (·.setHashAddress (word (i + s) (by have := lg_w w; omega)))
    modify (·.setKeyAndMask 0)
    let KEY := PRF SEED (← get).bytes
    modify (·.setKeyAndMask 1)
    let BM := PRF SEED (← get).bytes
    return F KEY (tmp ^^^ BM)

def WOTS_genPK (sk : WOTS.Array) (SEED : 𝔹 n) : Shared WOTS.Array := do
  have := len_range
  let mut pk : WOTS.Array := 0
  for i in List.finRange len do
    modify (·.setChainAddress (word i))
    pk := pk.set i (← chain sk[i] 0 (w - 1) SEED)
  return pk

def WOTS_sign (sk : WOTS.Array) (M SEED : 𝔹 n) : Shared WOTS.Array := do
  have := len_range
  let mut sig : WOTS.Array := 0
  let msg := baseWithChecksum M
  for i in List.finRange len do
    modify (·.setChainAddress (word i))
    sig := sig.set i (← chain sk[i] 0 msg[i] SEED)
  return sig

def WOTS_pkFromSig (M : 𝔹 n) (sig : WOTS.Array) (SEED : 𝔹 n) : Shared WOTS.Array := do
  have := len_range
  let mut tmp_pk : WOTS.Array := 0
  let msg := baseWithChecksum M
  for i in List.finRange len do
    modify (·.setChainAddress (word i))
    tmp_pk := tmp_pk.set i (← chain sig[i] msg[i] (w - 1 - msg[i]) SEED)
  return tmp_pk

end

section
variable [P : Functions] {h : Nat} [Height h]

def RAND_HASH (LEFT RIGHT SEED : 𝔹 n) : Shared (𝔹 n) := do
  modify (·.setKeyAndMask 0)
  let KEY := PRF SEED (← get).bytes
  modify (·.setKeyAndMask 1)
  let BM_0 := PRF SEED (← get).bytes
  modify (·.setKeyAndMask 2)
  let BM_1 := PRF SEED (← get).bytes
  return H KEY (((LEFT ^^^ BM_0) ++ (RIGHT ^^^ BM_1)).cast (by omega))

def ltree.while (pk : WOTS.Array) (len' : Nat) (SEED : 𝔹 n) (hl : len' ≤ len) : Shared WOTS.Array :=
  if h : len' > 1 then do
    have := len_range
    let mut pk := pk
    for i in List.finRange (len' / 2) do
      modify (·.setTreeIndex (word i))
      pk := pk.set i (← RAND_HASH pk[2 * i.val] pk[2 * i.val + 1] SEED)
    if len' % 2 = 1 then
      pk := pk.set (len' / 2) pk[len' - 1]
    modify fun ADRS => ADRS.setTreeHeight (ADRS.getTreeHeight + 1)
    ltree.while pk (ceilDiv len' 2) SEED (by unfold ceilDiv; omega)
  else return pk
termination_by len'
decreasing_by all_goals unfold ceilDiv; omega

def ltree (pk : WOTS.Array) (SEED : 𝔹 n) : Shared (𝔹 n) := do
  let len' := len
  modify (·.setTreeHeight 0)
  return (← ltree.while pk len' SEED (Nat.le_refl _))[0]'len_range.1

def treeHash.while (SEED : 𝔹 n) : (Stack : List StackNode) → (node : StackNode) → Shared (List StackNode)
  | top :: Stack, node =>
    if top.height = node.height then do
      modify fun ADRS => ADRS.setTreeIndex ((ADRS.getTreeIndex - 1) / 2)
      let node := ⟨← RAND_HASH top.value node.value SEED, node.height + 1⟩
      modify fun ADRS => ADRS.setTreeHeight (ADRS.getTreeHeight + 1)
      treeHash.while SEED Stack node
    else return node :: top :: Stack
  | [], node => return [node]

def treeHash (SK : PrivateKey h) (s t : Nat) (hs : s + 2 ^ t ≤ 2 ^ h := by bound) : Shared (𝔹 n) := do
  have := two_pow_height h
  if s % (1 <<< t) ≠ 0 then failure
  let mut Stack := []
  for i in List.finRange (2 ^ t) do
    let SEED := SK.SEED
    modify (·.setType 0)
    modify (·.setOTSAddress (word (s + i)))
    let pk ← WOTS_genPK (SK.wots_sk ⟨s + i, by omega⟩) SEED
    modify (·.setType 1)
    modify (·.setLTreeAddress (word (s + i)))
    let node ← ltree pk SEED
    modify (·.setType 2)
    modify (·.setTreeHeight 0)
    modify (·.setTreeIndex (word (i + s)))
    Stack ← treeHash.while SEED Stack ⟨node, 0⟩
  Stack.head?.map (·.value)

def buildAuth (SK : PrivateKey h) (i : Fin (2 ^ h)) : Shared (Vector (𝔹 n) h) := do
  let mut auth : Vector (𝔹 n) h := 0
  for j in List.finRange h do
    let k := i.val / 2 ^ j.val ^^^ 1
    auth := auth.set j (← treeHash SK (k * 2 ^ j.val) j (sibling_le i.isLt j.isLt))
  return auth

def treeSig (M' : 𝔹 n) (SK : PrivateKey h) (idx_sig : Fin (2 ^ h)) : Shared (ReducedSignature h) := do
  have := two_pow_height h
  let auth ← buildAuth SK idx_sig
  modify (·.setType 0)
  modify (·.setOTSAddress (word idx_sig))
  let sig_ots ← WOTS_sign (SK.wots_sk idx_sig) M' SK.SEED
  return (sig_ots ++ auth).flatten

def XMSS_rootFromSig (idx_sig : BitVec 32) (sig_ots : WOTS.Array) (auth : Vector (𝔹 n) h) (M' SEED : 𝔹 n) :
    Shared (𝔹 n) := do
  have := Height.le (h := h)
  modify (·.setType 0)
  modify (·.setOTSAddress idx_sig)
  let pk_ots ← WOTS_pkFromSig M' sig_ots SEED
  modify (·.setType 1)
  modify (·.setLTreeAddress idx_sig)
  let mut node ← ltree pk_ots SEED
  modify (·.setType 2)
  modify (·.setTreeIndex idx_sig)
  for k in List.finRange h do
    modify (·.setTreeHeight (word k))
    if idx_sig.toNat / 2 ^ k.val % 2 = 0 then
      modify fun ADRS => ADRS.setTreeIndex (ADRS.getTreeIndex / 2)
      node ← RAND_HASH node auth[k] SEED
    else
      modify fun ADRS => ADRS.setTreeIndex ((ADRS.getTreeIndex - 1) / 2)
      node ← RAND_HASH auth[k] node SEED
  return node

end

section
variable [P : XMSS]

def XMSS_keyGen.delayed (wots_sk : Fin (2 ^ P.h) → WOTS.Array) (SK_PRF SEED : 𝔹 n) :
    Option (PrivateKey P.h × PublicKey) := StateT.run' (s := Address.zero) do
  let idx := 0
  let SK := {idx, wots_sk, SK_PRF, SEED, root := toByte 0 n}
  let root ← treeHash SK 0 P.h
  return ({SK with root}, bytesBE (n := 4) P.OID ++ root ++ SEED)

def XMSS_keyGen (random : Fin (2 ^ P.h) → Fin len → RBG n) (SK_PRF SEED : RBG n) :
    Option (PrivateKey P.h × PublicKey) := do
  let wots_sk ← Vector.ofFnM fun i => WOTS_genSK (random i)
  XMSS_keyGen.delayed (wots_sk[·]) (← SK_PRF) (← SEED)

def XMSS_sign (M : Bytes) (SK : PrivateKey P.h) (hM : fits M.length := by bound) (hi : SK.idx < 2 ^ P.h := by bound) :
    Option (PrivateKey P.h × XMSS.Signature) := StateT.run' (s := Address.zero) do
  have := two_pow_height P.h
  have := two_pow_n
  let idx_sig := SK.idx
  let SK := {SK with idx := idx_sig + 1}
  let r := PRF SK.SK_PRF (toByte idx_sig 32)
  let M' := H_msg ((r ++ SK.root ++ toByte idx_sig n).cast (by omega)) M
  return (SK, toByte idx_sig 4 ++ r ++ (← treeSig M' SK ⟨idx_sig, hi⟩))

def XMSS_verify (Sig : XMSS.Signature) (M : Bytes) (PK : PublicKey) (hM : fits M.length := by bound) :
    Option Bool := StateT.run' (s := Address.zero) do
  have := two_pow_n
  let idx_sig := toInt (part Sig 0 4)
  let r := part Sig 4 n
  let Sig' := part Sig (4 + n) ((len + P.h) * n)
  let M' := H_msg ((r ++ getRoot PK ++ toByte idx_sig.toNat n).cast (by omega)) M
  let node ← XMSS_rootFromSig idx_sig (getSig_ots Sig') (getAuth Sig') M' (getSEED PK)
  return node = getRoot PK

end

section
variable [P : XMSSMT]
open XMSSMT (h d d_range trees_le length_reduced)

def XMSSMT_keyGen.root (SK_MT : XMSSMT.PrivateKey) : Shared (XMSSMT.PrivateKey × PublicKey) := do
  have := d_range
  let SK := {SK_MT with wots_sk := SK_MT.xmss_sk 0 ⟨d - 1, by omega⟩}
  let root ← treeHash SK 0 (h / d)
  return ({SK_MT with root}, bytesBE (n := 4) P.OID ++ root ++ SK_MT.SEED)

def XMSSMT_keyGen (SK_PRF SEED : RBG n) (random : Fin d → BitVec 64 → Fin (2 ^ (h / d)) → Fin len → RBG n) :
    Option (XMSSMT.PrivateKey × PublicKey) := StateT.run' (s := Address.zero) do
  have := d_range
  let mut SK_MT : XMSSMT.PrivateKey :=
    {idx := 0, SK_PRF := ← SK_PRF, SEED := ← SEED, xmss_sk _ _ _ := 0, root := toByte 0 n}
  for layer in List.finRange d do
    modify (·.setLayerAddress (word layer))
    for tree in List.finRange (1 <<< ((d - 1 - layer) * (h / d))) do
      let tree := .ofNatLT tree (Nat.lt_of_lt_of_le tree.isLt (trees_le _))
      modify (·.setTreeAddress tree)
      let wots_sk ← (Vector.ofFnM fun i => WOTS_genSK (random layer tree i) : Option _)
      SK_MT := SK_MT.setXMSS_SK wots_sk tree layer
  XMSSMT_keyGen.root SK_MT

def XMSSMT_keyGen.delayed (SK_PRF SEED : 𝔹 n) (xmss_sk : BitVec 64 → Fin d → Fin (2 ^ (h / d)) → WOTS.Array) :
    Option (XMSSMT.PrivateKey × PublicKey) := StateT.run' (s := Address.zero) do
  have := d_range
  modify (·.setLayerAddress (word (d - 1)))
  modify (·.setTreeAddress 0)
  XMSSMT_keyGen.root {idx := 0, SK_PRF, SEED, xmss_sk, root := toByte 0 n}

def XMSSMT_sign (M : Bytes) (SK_MT : XMSSMT.PrivateKey) (hM : fits M.length := by bound)
    (hi : SK_MT.idx < 2 ^ h := by bound) : Option (XMSSMT.PrivateKey × XMSSMT.Signature) :=
  StateT.run' (s := Address.zero) do
  have := d_range
  have := two_pow_n
  have : 2 ^ h ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) P.layers.2.1
  have : 2 ^ h ≤ 2 ^ (8 * ceilDiv h 8) := Nat.pow_le_pow_right (by omega) (by unfold ceilDiv; omega)
  let SEED := SK_MT.SEED
  let SK_PRF := SK_MT.SK_PRF
  let idx_sig := SK_MT.idx
  let SK_MT := {SK_MT with idx := idx_sig + 1}
  let r := PRF SK_PRF (toByte idx_sig 32)
  let M' := H_msg ((r ++ SK_MT.root ++ toByte idx_sig n).cast (by omega)) M
  let mut idx_tree := mostSignificant (h - h / d) h (.ofNatLT idx_sig (by omega))
  let mut idx_leaf := leastSignificant (h / d) (.ofNatLT idx_sig (by omega))
  let mut SK : PrivateKey (h / d) := ⟨idx_leaf, SK_MT.xmss_sk idx_tree ⟨0, by omega⟩, SK_PRF, toByte 0 n, SEED⟩
  modify (·.setLayerAddress 0)
  modify (·.setTreeAddress idx_tree)
  let mut Sig := Vector.replicate d (← treeSig M' SK idx_leaf)
  for ⟨j, _⟩ in between 1 (d - 1) do
    let root ← treeHash SK 0 (h / d)
    idx_leaf := leastSignificant (h / d) idx_tree
    idx_tree := mostSignificant (h - (j + 1) * (h / d)) (h - j * (h / d)) idx_tree
    SK := ⟨idx_leaf, SK_MT.xmss_sk idx_tree ⟨j, by omega⟩, SK_PRF, toByte 0 n, SEED⟩
    modify (·.setLayerAddress (word j))
    modify (·.setTreeAddress idx_tree)
    Sig := Sig.set j (← treeSig root SK idx_leaf)
  return (SK_MT, toByte idx_sig (ceilDiv h 8) ++ r ++ Sig.flatten.cast length_reduced)

def XMSSMT_verify (Sig_MT : XMSSMT.Signature) (M : Bytes) (PK_MT : PublicKey) (hM : fits M.length := by bound) :
    Option Bool := StateT.run' (s := Address.zero) do
  have := d_range
  have := two_pow_n
  have := two_pow_height (h / d)
  let idx_sig := getIdx Sig_MT
  let SEED := getSEED PK_MT
  let M' := H_msg ((getR Sig_MT ++ getRoot PK_MT ++ toByte idx_sig.toNat n).cast (by omega)) M
  let mut idx_leaf := leastSignificant (h / d) idx_sig
  let mut idx_tree := mostSignificant (h - h / d) h idx_sig
  let mut Sig' := getXMSSSignature Sig_MT 0
  modify (·.setLayerAddress 0)
  modify (·.setTreeAddress idx_tree)
  let mut node ← XMSS_rootFromSig (word idx_leaf) (getSig_ots Sig') (getAuth Sig') M' SEED
  for ⟨j, _⟩ in between 1 (d - 1) do
    idx_leaf := leastSignificant (h / d) idx_tree
    idx_tree := mostSignificant (h - (j + 1) * (h / d)) (h - j * (h / d)) idx_tree
    Sig' := getXMSSSignature Sig_MT j
    modify (·.setLayerAddress (word j))
    modify (·.setTreeAddress idx_tree)
    node ← XMSS_rootFromSig (word idx_leaf) (getSig_ots Sig') (getAuth Sig') node SEED
  return node = getRoot PK_MT

end

/-! ## The results are the same -/

section
variable {α β γ δ : Type} {A B C : Address} {I J : Address → Prop} {j k : Nat}

/-- Called with address `A`, `x` returns `v` and leaves an address with the property `I`. -/
private def Gives (x : Shared α) (A : Address) (v : α) (I : Address → Prop) : Prop :=
  ∃ B, x.run A = some (v, B) ∧ I B

private theorem gives_pure {a v : α} : Gives (pure a) A v I ↔ a = v ∧ I A :=
  ⟨by rintro ⟨_, ⟨⟩, h⟩; exact ⟨rfl, h⟩, by rintro ⟨rfl, h⟩; exact ⟨_, rfl, h⟩⟩
private theorem gives_get {f : Address → Shared α} {v} : Gives (get >>= f) A v I ↔ Gives (f A) A v I := .rfl
private theorem gives_modify {g} {f : Unit → Shared α} {v} :
    Gives (modify g >>= f) A v I ↔ Gives (f ()) (g A) v I := .rfl

private theorem Gives.bind {x : Shared α} {f : α → Shared β} {v w} (call : Gives x A v I)
    (rest : ∀ B, I B → Gives (f v) B w J) : Gives (x >>= f) A w J := by
  obtain ⟨B, e, h⟩ := call
  simpa only [Gives, StateT.run_bind, e, Option.bind_eq_bind, Option.bind_some] using rest B h

private theorem Gives.mono {x : Shared α} {v} (call : Gives x A v I) (h : ∀ B, I B → J B) : Gives x A v J :=
  call.imp fun B => .imp_right (h B)

/-- A loop keeps step with the loop `g` of the definition, whose state `c` holds the variables `p c`. -/
private theorem Gives.loop {l : List α} {f : α → β → Shared (ForInStep β)} {g : γ → α → γ} {c r : γ}
    (e : l.foldl g c = r) (p : γ → β) (R : γ → Address → Prop) (start : R c A)
    (step : ∀ a c B, R c B → Gives (f a (p c)) B (.yield (p (g c a))) (R (g c a))) :
    Gives (forIn l (p c) f) A (p r) (R r) := by
  induction l generalizing c A with
  | nil => subst e; exact ⟨_, rfl, start⟩
  | cons a l ih => rw [List.forIn_cons]; exact (step a c A start).bind fun B h => ih e h

/-- A loop that sets each entry of an array once. -/
private theorem Gives.fill {f : Fin k → Vector α k → Shared (ForInStep (Vector α k))} {g : Fin k → α} {v}
    (start : I A) (step : ∀ i v B, I B → Gives (f i v) B (.yield (v.set i (g i))) I) :
    Gives (forIn (List.finRange k) v f) A (.ofFn g) I := by
  refine Gives.loop (g := fun v i => v.set i (g i)) ?_ (·) (fun _ => I) start step
  have := foldl_finRange (fun i (v : Vector α k) => ∀ j hj, j < i → v[j] = g ⟨j, hj⟩) (fun v i => v.set i (g i))
    (s := v) (by omega) (by grind)
  exact Vector.ext fun j hj => by simp [this j hj hj]

private theorem Gives.run' {x : Shared α} {v} (h : Gives x A v fun _ => True) : x.run' A = some v := by
  obtain ⟨B, e, -⟩ := h; simp [StateT.run'_eq, e]

/-- A loop that can fail, with the address among its variables. -/
private theorem run_forIn (l : List α) (b : β) (f : α → β → Shared (ForInStep β)) :
    (forIn l b f).run A = forIn l (b, A) fun a c => (f a c.1).run c.2 >>= fun
      | (.yield b, B) => pure (.yield (b, B))
      | (.done b, B) => pure (.done (b, B)) := by
  induction l generalizing b A with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, StateT.run_bind, bind_assoc]
    congr 1; funext (s, B); cases s <;> simp [ih]

private theorem refl : Agree k A A := fun _ _ _ => rfl
end

attribute [-simp] bind_pure_comp

/-- Goes on to the next loop or call. -/
local macro "advance" : tactic => `(tactic| simp only [ite_pure_yield, List.forIn_pure_yield_eq_foldl, ↓reduceDIte,
  ↓reduceIte, pure_bind, Id.run_pure, gives_pure, gives_get, gives_modify, true_and])

/-- Passes a call by its lemma. -/
local macro "call " f:term : tactic => `(tactic| (apply Gives.bind ($f ?_); intro _ _; try advance))

/-- Passes a loop by the invariant `R`. The goals are one pass and what follows the loop. -/
local macro "loop " p:term:max R:term : tactic =>
  `(tactic| (
    generalize e : List.foldl _ _ _ = r; intros
    refine (Gives.loop e $p $R (by clear e; address) ?_).bind ?_ <;> clear e))

section
variable [P : WOTS] {sk : WOTS.Array} {M SEED : 𝔹 n} {A B : Address}

private theorem chain_gives {X i s} (h : i + s ≤ w - 1) (e : Agree 6 A B) :
    Gives (chain X i s SEED) B ((Rfc8391.chain X i s SEED A).get (chain_isSome h)) (Agree 6 A) := by
  induction s with
  | zero => exact gives_pure.2 ⟨rfl, e⟩
  | succ s ih =>
    rw [chain, dif_no (by omega)]
    refine (ih (by omega)).bind fun C _ => ?_; advance
    have same (x) : (C.setHashAddress x).setKeyAndMask 0 = (A.setHashAddress x).setKeyAndMask 0 :=
      Address.ext (by address)
    refine ⟨(Option.get_of_eq_some _ ?_).symm, by address⟩
    simp only [Rfc8391.chain, dif_no (show ¬ i + (s + 1) > w - 1 by omega), same,
      chain_eq (show i + s ≤ w - 1 by omega)]
    rfl

private theorem WOTS_genPK_gives (e : Agree 5 A B) :
    Gives (WOTS_genPK sk SEED) B (Rfc8391.WOTS_genPK sk SEED A) (Agree 5 A) := by
  refine (Gives.fill e fun i v C _ => ?_).bind fun _ => gives_pure.2 ∘ .intro rfl
  advance; call chain_gives (by omega); refine ⟨rfl, ?_⟩; all_goals address

private theorem WOTS_sign_gives (e : Agree 5 A B) :
    Gives (WOTS_sign sk M SEED) B (Rfc8391.WOTS_sign sk M SEED A) (Agree 5 A) := by
  refine (Gives.fill e fun i v C _ => ?_).bind fun _ => gives_pure.2 ∘ .intro rfl
  advance; call chain_gives (by omega); refine ⟨rfl, ?_⟩; all_goals address

private theorem WOTS_pkFromSig_gives (e : Agree 5 A B) :
    Gives (WOTS_pkFromSig M sk SEED) B (Rfc8391.WOTS_pkFromSig M sk A SEED) (Agree 5 A) := by
  refine (Gives.fill e fun i v C _ => ?_).bind fun _ => gives_pure.2 ∘ .intro rfl
  advance; call chain_gives (by omega); refine ⟨rfl, ?_⟩; all_goals address

end

section
variable [P : Functions] {h : Nat} [Height h] {SK : PrivateKey h} {M' SEED : 𝔹 n} {A B : Address}

private theorem RAND_HASH_gives {L R} (e : Agree 7 A B) :
    Gives (RAND_HASH L R SEED) B (Rfc8391.RAND_HASH L R SEED A) (Agree 7 A) :=
  ⟨_, by rw [RAND_HASH_congr e]; rfl, by address⟩

private theorem ltree_while_gives {pk len' hl} (e : Agree 6 A B) :
    Gives (ltree.while pk len' SEED hl) B (Rfc8391.ltree.while pk len' SEED A hl) (Agree 5 A) := by
  induction len' using Nat.strongRecOn generalizing pk A B with | _ len' ih => ?_
  rw [ltree.while, Rfc8391.ltree.while]
  split
  case isFalse => advance; address
  advance
  loop (·.1) fun c C => Agree 6 A c.2 ∧ Agree 6 A C
  · rintro _ ⟨_, _⟩ _ _; advance; call RAND_HASH_gives; refine ⟨rfl, ?_⟩; all_goals address
  · intro _ _
    split <;> advance <;> exact (ih _ (by unfold ceilDiv; omega) (by address)).mono (by address)

private theorem ltree_gives {pk} (e : Agree 5 A B) :
    Gives (ltree pk SEED) B (Rfc8391.ltree pk SEED A) (Agree 5 A) := by
  unfold ltree Rfc8391.ltree; advance
  call ltree_while_gives; refine ⟨rfl, ?_⟩; all_goals address

private theorem treeHash_while_gives {Stack node} (e : Agree 7 A B) :
    Gives (treeHash.while SEED Stack node) B (Rfc8391.treeHash.while SEED Stack node A) (Agree 5 A) := by
  induction Stack generalizing node A B with
  | nil => exact gives_pure.2 ⟨rfl, by address⟩
  | cons top Stack ih =>
    rw [treeHash.while, Rfc8391.treeHash.while]
    split <;> advance
    · call RAND_HASH_gives; refine (ih ?_).mono ?_; all_goals address
    · address

private theorem treeHash_gives {s t hs} (ht : s % 2 ^ t = 0) (e : Agree 3 A B) :
    Gives (treeHash SK s t hs) B ((Rfc8391.treeHash SK s t A hs).get (treeHash_isSome ht)) (Agree 3 A) := by
  have := Option.some_get (treeHash_isSome (SK := SK) (ADRS := A) (hs := hs) ht)
  generalize Option.get .. = v at *
  revert this
  simp only [treeHash, Rfc8391.treeHash, Nat.one_shiftLeft, ht, ne_eq, not_true]; advance
  loop (·.2) fun c C => Agree 3 A c.1 ∧ Agree 3 A C
  · rintro _ ⟨_, _⟩ _ _; advance
    call WOTS_genPK_gives; call ltree_gives; call treeHash_while_gives; refine ⟨rfl, ?_⟩; all_goals address
  · exact fun C _ => ⟨C, by simp [← ‹some v = _›], by address⟩

private theorem buildAuth_gives {i} (e : Agree 3 A B) :
    Gives (buildAuth SK i) B (Rfc8391.buildAuth SK i A) (Agree 3 A) := by
  refine (Gives.fill e fun i v C _ => ?_).bind fun _ => gives_pure.2 ∘ .intro rfl
  call treeHash_gives (Nat.mul_mod_left ..); refine ⟨rfl, ?_⟩; all_goals address

private theorem treeSig_gives {i} (e : Agree 3 A B) :
    Gives (treeSig M' SK i) B (Rfc8391.treeSig M' SK i A) (Agree 3 A) := by
  unfold treeSig Rfc8391.treeSig
  call buildAuth_gives; call WOTS_sign_gives; refine ⟨rfl, ?_⟩; all_goals address

private theorem rootFromSig_gives {i sig} {auth : Vector _ h} (e : Agree 3 A B) :
    Gives (XMSS_rootFromSig i sig auth M' SEED) B (Rfc8391.XMSS_rootFromSig i sig auth M' SEED A) (Agree 3 A) := by
  unfold XMSS_rootFromSig Rfc8391.XMSS_rootFromSig; advance
  call WOTS_pkFromSig_gives; call ltree_gives
  loop (·.2) fun c C => Agree 7 c.1 C ∧ Agree 3 A C
  · rintro _ ⟨_, _⟩ _ _; advance
    split <;> advance <;> call RAND_HASH_gives <;> first | refine ⟨rfl, ?_⟩ | skip
    all_goals address
  · exact fun _ h => gives_pure.2 ⟨rfl, h.2⟩
  all_goals address

end

section
variable [P : WOTS] (sk : WOTS.Array) (M SEED : 𝔹 n) (A : Address)

/-- 3.1.4: Algorithm 4 gives the same key, and leaves the first five words of the address as they were. -/
theorem WOTS_genPK_run : ∃ B, (WOTS_genPK sk SEED).run A = some (Rfc8391.WOTS_genPK sk SEED A, B) ∧ Agree 5 A B :=
  WOTS_genPK_gives refl

/-- 3.1.5: the same for Algorithm 5. -/
theorem WOTS_sign_run : ∃ B, (WOTS_sign sk M SEED).run A = some (Rfc8391.WOTS_sign sk M SEED A, B) ∧ Agree 5 A B :=
  WOTS_sign_gives refl

/-- 3.1.6: the same for Algorithm 6. -/
theorem WOTS_pkFromSig_run (sig : WOTS.Array) :
    ∃ B, (WOTS_pkFromSig M sig SEED).run A = some (Rfc8391.WOTS_pkFromSig M sig A SEED, B) ∧ Agree 5 A B :=
  WOTS_pkFromSig_gives refl

end

section
variable [P : XMSS]

/-- 4.1.7: key generation without its draws gives the same keys when addresses are passed by reference. -/
theorem XMSS_keyGen.delayed_eq (wots_sk SK_PRF SEED) :
    XMSS_keyGen.delayed wots_sk SK_PRF SEED = some (Rfc8391.XMSS_keyGen.delayed wots_sk SK_PRF SEED) := by
  apply Gives.run'; call treeHash_gives (Nat.zero_mod _); exact ⟨rfl, trivial⟩; exact refl

/-- 4.1.7: so does key generation with its draws. -/
theorem XMSS_keyGen_eq (random SK_PRF SEED) :
    XMSS_keyGen random SK_PRF SEED = Rfc8391.XMSS_keyGen random SK_PRF SEED := by
  simp only [XMSS_keyGen, XMSS_keyGen.delayed_eq]; rfl

/-- 4.1.9: signing gives the same key and signature when addresses are passed by reference. -/
theorem XMSS_sign_eq (M SK hM hi) : XMSS_sign M SK hM hi = some (Rfc8391.XMSS_sign M SK hM hi) := by
  apply Gives.run'; call treeSig_gives; exact ⟨rfl, trivial⟩; exact refl

/-- 4.1.10: verification gives the same answer when addresses are passed by reference. -/
theorem XMSS_verify_eq (Sig M PK hM) : XMSS_verify Sig M PK hM = some (Rfc8391.XMSS_verify Sig M PK hM) := by
  apply Gives.run'; call rootFromSig_gives; exact ⟨rfl, trivial⟩; exact refl

end

section
variable [P : XMSSMT]

private theorem root_gives {SK_MT A B} (e : Agree 3 A B) :
    Gives (XMSSMT_keyGen.root SK_MT) B (Rfc8391.XMSSMT_keyGen.root SK_MT A) (Agree 3 A) :=
  (treeHash_gives (Nat.zero_mod _) e).bind fun _ => gives_pure.2 ∘ .intro rfl

/-- 4.2.2: key generation without its draws gives the same keys when addresses are passed by reference. -/
theorem XMSSMT_keyGen.delayed_eq (SK_PRF SEED xmss_sk) :
    XMSSMT_keyGen.delayed SK_PRF SEED xmss_sk = some (Rfc8391.XMSSMT_keyGen.delayed SK_PRF SEED xmss_sk) :=
  ((root_gives refl).mono fun _ _ => trivial).run'

/-- 4.2.2: so does key generation with its draws. -/
theorem XMSSMT_keyGen_eq (SK_PRF SEED random) :
    XMSSMT_keyGen SK_PRF SEED random = Rfc8391.XMSSMT_keyGen SK_PRF SEED random := by
  have root (SK_MT A) : (·.1) <$> (XMSSMT_keyGen.root SK_MT).run A = pure (Rfc8391.XMSSMT_keyGen.root SK_MT A) :=
    ((root_gives refl).mono fun _ _ => trivial).run'
  simp only [XMSSMT_keyGen, Rfc8391.XMSSMT_keyGen, StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_modify,
    StateT.run_monadLift, monadLift_self, run_forIn, root, map_bind, bind_assoc, pure_bind]

/-- 4.2.4: signing gives the same key and signature when addresses are passed by reference. -/
theorem XMSSMT_sign_eq (M SK_MT hM hi) :
    XMSSMT_sign M SK_MT hM hi = some (Rfc8391.XMSSMT_sign M SK_MT hM hi) := by
  unfold Rfc8391.XMSSMT_sign; apply Gives.run'; advance
  call treeSig_gives
  loop (·.2) fun c C => Agree 3 c.1 C
  · rintro ⟨_, _⟩ ⟨_, _, _, _, _⟩ _ _; advance
    call treeHash_gives (Nat.zero_mod _); call treeSig_gives; refine ⟨rfl, ?_⟩; all_goals address
  · exact fun _ _ => gives_pure.2 ⟨rfl, trivial⟩
  · exact refl

/-- 4.2.5: verification gives the same answer when addresses are passed by reference. -/
theorem XMSSMT_verify_eq (Sig_MT M PK_MT hM) :
    XMSSMT_verify Sig_MT M PK_MT hM = some (Rfc8391.XMSSMT_verify Sig_MT M PK_MT hM) := by
  unfold Rfc8391.XMSSMT_verify; apply Gives.run'; advance
  call rootFromSig_gives
  loop (·.2) fun c C => Agree 3 c.1 C
  · rintro ⟨_, _⟩ ⟨_, _, _, _, _⟩ _ _; advance
    call rootFromSig_gives; refine ⟨rfl, ?_⟩; all_goals address
  · exact fun _ _ => gives_pure.2 ⟨rfl, trivial⟩
  · exact refl

end

/-- A call does change the caller's address: `RAND_HASH` leaves its last word at 2. -/
example [Functions] (L R SEED : 𝔹 n) : ((RAND_HASH L R SEED).run .zero).map (·.2.word[7]) = some 2 := rfl

/-- A call can fail: a chain does not go beyond index `w - 1`. -/
example [WOTS] (X SEED : 𝔹 n) (A : Address) : (chain X w 1 SEED).run A = none := by
  rw [chain, dif_yes (by omega)]; rfl

/-- A change to the fifth word is a change that 3.1.4 to 3.1.6 exclude. -/
example : ¬ Agree 5 .zero (Address.zero.setOTSAddress 1) := fun e => absurd (e 4 (by omega) (by omega)) (by decide)

/-- The hypotheses hold for the empty message and a key whose index is 0. -/
example : SHA2_256.fits ([] : Bytes).length := by simp [fits]
example [P : XMSS] : ∃ SK : PrivateKey P.h, SK.idx < 2 ^ P.h := ⟨⟨0, fun _ => 0, 0, 0, 0⟩, Nat.two_pow_pos _⟩
example [P : XMSSMT] : ∃ SK : XMSSMT.PrivateKey, SK.idx < 2 ^ P.h := ⟨⟨0, fun _ _ _ => 0, 0, 0, 0⟩, Nat.two_pow_pos _⟩

end Standards.Rfc8391.ByReference
