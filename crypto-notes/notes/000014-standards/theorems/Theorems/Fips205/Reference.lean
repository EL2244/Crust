import Standards.Fips205.Lemmas

/-! FIPS 205, 4.2: addresses can be passed by reference as well as by value. Algorithms 5 to 20 are repeated with
`ADRS` as the state of `StateM Address`, so that a caller sees its callee's changes, and give the same results. -/
namespace Standards.Fips205.ByReference
variable [P : ParameterSet]

def chain (X : 𝔹 n) (i s : Nat) (PK_seed : 𝔹 n) (_ : i + s < w := by bound) : StateM Address (𝔹 n) := do
  let mut tmp := X
  for j in fromTo i (i + s - 1) do
    modify (·.setHashAddress j.toNat)
    tmp := F PK_seed (← get) tmp
  return tmp

def wots_pkGen (SK_seed PK_seed : 𝔹 n) : StateM Address (𝔹 n) := do
  have := sizes; have := Nat.two_pow_pos lg_w
  let mut tmp : Vector (𝔹 n) len := 0
  let mut skADRS ← get
  skADRS := skADRS.setTypeAndClear WOTS_PRF
  skADRS := skADRS.setKeyPairAddress (← get).getKeyPairAddress
  for i in List.finRange len do
    skADRS := skADRS.setChainAddress i
    let sk := PRF PK_seed SK_seed skADRS
    modify (·.setChainAddress i)
    tmp := tmp.set i (← chain sk 0 (w - 1) PK_seed)
  let mut wotspkADRS ← get
  wotspkADRS := wotspkADRS.setTypeAndClear WOTS_PK
  wotspkADRS := wotspkADRS.setKeyPairAddress (← get).getKeyPairAddress
  return T len PK_seed wotspkADRS tmp.flatten

def wots_sign (M SK_seed PK_seed : 𝔹 n) : StateM Address WOTSSignature := do
  let mut sig : Vector (𝔹 n) len := 0
  let msg := wots_msg M
  let mut skADRS ← get
  skADRS := skADRS.setTypeAndClear WOTS_PRF
  skADRS := skADRS.setKeyPairAddress (← get).getKeyPairAddress
  for i in List.finRange len do
    skADRS := skADRS.setChainAddress i
    let sk := PRF PK_seed SK_seed skADRS
    modify (·.setChainAddress i)
    sig := sig.set i (← chain sk 0 msg[i] PK_seed)
  return sig.flatten

def wots_pkFromSig (sig : WOTSSignature) (M PK_seed : 𝔹 n) : StateM Address (𝔹 n) := do
  have := sizes
  let mut tmp : Vector (𝔹 n) len := 0
  let sig := strings sig
  let msg := wots_msg M
  for i in List.finRange len do
    modify (·.setChainAddress i)
    tmp := tmp.set i (← chain sig[i] msg[i] (w - 1 - msg[i]) PK_seed)
  let mut wotspkADRS ← get
  wotspkADRS := wotspkADRS.setTypeAndClear WOTS_PK
  wotspkADRS := wotspkADRS.setKeyPairAddress (← get).getKeyPairAddress
  return T len PK_seed wotspkADRS tmp.flatten

def xmss_node (SK_seed : 𝔹 n) (i z : Nat) (PK_seed : 𝔹 n) (pre : z ≤ h' ∧ i < 2 ^ (h' - z) := by bound) :
    StateM Address (𝔹 n) := do
  if hz : z = 0 then
    modify (·.setTypeAndClear WOTS_HASH)
    modify (·.setKeyPairAddress i)
    wots_pkGen SK_seed PK_seed
  else
    have := child_lt (k := 1) (by simpa using pre) hz
    let lnode ← xmss_node SK_seed (2 * i) (z - 1) PK_seed (by omega)
    let rnode ← xmss_node SK_seed (2 * i + 1) (z - 1) PK_seed (by omega)
    modify (·.setTypeAndClear TREE)
    modify (·.setTreeHeight z)
    modify (·.setTreeIndex i)
    return H PK_seed (← get) (lnode ++ rnode)
termination_by z

def xmss_sign (M SK_seed : 𝔹 n) (idx : Fin (2 ^ h')) (PK_seed : 𝔹 n) : StateM Address XMSSSignature := do
  let mut AUTH : Vector (𝔹 n) h' := 0
  for j in List.finRange h' do
    let k := idx.val / 2 ^ j.val ^^^ 1
    AUTH := AUTH.set j (← xmss_node SK_seed k j PK_seed ⟨by omega, sibling_lt idx j⟩)
  modify (·.setTypeAndClear WOTS_HASH)
  modify (·.setKeyPairAddress idx)
  let sig ← wots_sign M SK_seed PK_seed
  return (sig ++ AUTH.flatten).cast (by bound)

def xmss_pkFromSig (idx : Fin (2 ^ h')) (SIG_XMSS : XMSSSignature) (M PK_seed : 𝔹 n) : StateM Address (𝔹 n) := do
  modify (·.setTypeAndClear WOTS_HASH)
  modify (·.setKeyPairAddress idx)
  let sig := SIG_XMSS.getWOTSSig
  let AUTH := strings SIG_XMSS.getXMSSAUTH
  let mut node₀ ← wots_pkFromSig sig M PK_seed
  modify (·.setTypeAndClear TREE)
  modify (·.setTreeIndex idx)
  for k in List.finRange h' do
    let mut node₁ := 0
    modify (·.setTreeHeight (k + 1))
    if idx.val / 2 ^ k.val % 2 = 0 then
      modify fun ADRS => ADRS.setTreeIndex (ADRS.getTreeIndex / 2)
      node₁ := H PK_seed (← get) (node₀ ++ AUTH[k])
    else
      modify fun ADRS => ADRS.setTreeIndex ((ADRS.getTreeIndex - 1) / 2)
      node₁ := H PK_seed (← get) (AUTH[k] ++ node₀)
    node₀ := node₁
  return node₀

def ht_sign (M SK_seed PK_seed : 𝔹 n) (idx_tree : Fin (2 ^ (h - h'))) (idx_leaf : Fin (2 ^ h')) :
    HTSignature := Id.run <| StateT.run' (s := (toByte 0 32 : Address)) do
  have := sizes
  let mut idx_tree := idx_tree.val
  let mut idx_leaf := idx_leaf
  let mut SIG_HT : Vector XMSSSignature d := 0
  modify (·.setTreeAddress idx_tree)
  let mut SIG_tmp ← xmss_sign M SK_seed idx_leaf PK_seed
  SIG_HT := SIG_HT.set 0 SIG_tmp
  let mut root ← xmss_pkFromSig idx_leaf SIG_tmp M PK_seed
  for ⟨j, _⟩ in between 1 (d - 1) do
    idx_leaf := idx_tree mod 2 ^ h'
    idx_tree := idx_tree >>> h'
    modify (·.setLayerAddress j)
    modify (·.setTreeAddress idx_tree)
    SIG_tmp ← xmss_sign root SK_seed idx_leaf PK_seed
    SIG_HT := SIG_HT.set j SIG_tmp
    if j < d - 1 then
      root ← xmss_pkFromSig idx_leaf SIG_tmp root PK_seed
  return SIG_HT.flatten.cast (by bound)

def ht_verify (M : 𝔹 n) (SIG_HT : HTSignature) (PK_seed : 𝔹 n) (idx_tree : Fin (2 ^ (h - h')))
    (idx_leaf : Fin (2 ^ h')) (PK_root : 𝔹 n) : Bool := Id.run <| StateT.run' (s := (toByte 0 32 : Address)) do
  have := sizes
  let mut idx_tree := idx_tree.val
  let mut idx_leaf := idx_leaf
  modify (·.setTreeAddress idx_tree)
  let mut SIG_tmp := SIG_HT.getXMSSSignature 0
  let mut node ← xmss_pkFromSig idx_leaf SIG_tmp M PK_seed
  for ⟨j, _⟩ in between 1 (d - 1) do
    idx_leaf := idx_tree mod 2 ^ h'
    idx_tree := idx_tree >>> h'
    modify (·.setLayerAddress j)
    modify (·.setTreeAddress idx_tree)
    SIG_tmp := SIG_HT.getXMSSSignature j
    node ← xmss_pkFromSig idx_leaf SIG_tmp node PK_seed
  if node = PK_root then return true else return false

def fors_skGen (SK_seed PK_seed : 𝔹 n) (idx : Nat) : StateM Address (𝔹 n) := do
  let mut skADRS ← get
  skADRS := skADRS.setTypeAndClear FORS_PRF
  skADRS := skADRS.setKeyPairAddress (← get).getKeyPairAddress
  skADRS := skADRS.setTreeIndex idx
  return PRF PK_seed SK_seed skADRS

def fors_node (SK_seed : 𝔹 n) (i z : Nat) (PK_seed : 𝔹 n) (pre : z ≤ a ∧ i < k * 2 ^ (a - z) := by bound) :
    StateM Address (𝔹 n) := do
  if hz : z = 0 then
    let sk ← fors_skGen SK_seed PK_seed i
    modify (·.setTreeHeight 0)
    modify (·.setTreeIndex i)
    return F PK_seed (← get) sk
  else
    have := child_lt pre hz
    let lnode ← fors_node SK_seed (2 * i) (z - 1) PK_seed (by omega)
    let rnode ← fors_node SK_seed (2 * i + 1) (z - 1) PK_seed (by omega)
    modify (·.setTreeHeight z)
    modify (·.setTreeIndex i)
    return H PK_seed (← get) (lnode ++ rnode)
termination_by z

def fors_sign (md : 𝔹 (ceilDiv (k * a) 8)) (SK_seed PK_seed : 𝔹 n) : StateM Address FORSSignature := do
  let mut SIG_FORS : Vector (𝔹 (n + a * n)) k := 0
  let indices := base_2b md a k
  for i in List.finRange k do
    let mut AUTH : Vector (𝔹 n) a := 0
    let sk ← fors_skGen SK_seed PK_seed (i * 2 ^ a + indices[i])
    for j in List.finRange a do
      let s := indices[i].val / 2 ^ j.val ^^^ 1
      have := sibling_lt indices[i] j; have := Nat.mul_le_mul_right (2 ^ (a - j)) i.isLt
      AUTH := AUTH.set j (← fors_node SK_seed (i * 2 ^ (a - j) + s) j PK_seed)
    SIG_FORS := SIG_FORS.set i (sk ++ AUTH.flatten)
  return SIG_FORS.flatten.cast (by bound)

def fors_pkFromSig (SIG_FORS : FORSSignature) (md : 𝔹 (ceilDiv (k * a) 8)) (PK_seed : 𝔹 n) :
    StateM Address (𝔹 n) := do
  have := sizes
  let mut root : Vector (𝔹 n) k := 0
  let indices := base_2b md a k
  for i in List.finRange k do
    let sk := SIG_FORS.getSK i
    modify (·.setTreeHeight 0)
    modify (·.setTreeIndex (i * 2 ^ a + indices[i]))
    let mut node₀ := F PK_seed (← get) sk
    let auth := strings (SIG_FORS.getAUTH i)
    for j in List.finRange a do
      let mut node₁ := 0
      modify (·.setTreeHeight (j + 1))
      if indices[i].val / 2 ^ j.val % 2 = 0 then
        modify fun ADRS => ADRS.setTreeIndex (ADRS.getTreeIndex / 2)
        node₁ := H PK_seed (← get) (node₀ ++ auth[j])
      else
        modify fun ADRS => ADRS.setTreeIndex ((ADRS.getTreeIndex - 1) / 2)
        node₁ := H PK_seed (← get) (auth[j] ++ node₀)
      node₀ := node₁
    root := root.set i node₀
  let mut forspkADRS ← get
  forspkADRS := forspkADRS.setTypeAndClear FORS_ROOTS
  forspkADRS := forspkADRS.setKeyPairAddress (← get).getKeyPairAddress
  return T k PK_seed forspkADRS root.flatten

def slh_keygen_internal (SK_seed SK_prf PK_seed : 𝔹 n) : PrivateKey × PublicKey :=
  Id.run <| StateT.run' (s := (toByte 0 32 : Address)) do
  modify (·.setLayerAddress (d - 1))
  let PK_root ← xmss_node SK_seed 0 h' PK_seed
  return (⟨SK_seed, SK_prf, PK_seed, PK_root⟩, ⟨PK_seed, PK_root⟩)

def slh_sign_internal (M : Bytes) (SK : PrivateKey) (addrnd : Option (𝔹 n))
    (pre : fits M.length := by bound) : Signature := Id.run <| StateT.run' (s := (toByte 0 32 : Address)) do
  let PK := SK.PK
  let opt_rand := match addrnd with
    | some addrnd => addrnd
    | none => PK.seed
  let R := PRF_msg SK.prf opt_rand M
  let digest := H_msg R PK.seed PK.root M
  let (md, idx_tree, idx_leaf) := split digest
  modify (·.setTreeAddress idx_tree)
  modify (·.setTypeAndClear FORS_TREE)
  modify (·.setKeyPairAddress idx_leaf)
  let SIG_FORS ← fors_sign md SK.seed PK.seed
  let PK_FORS ← fors_pkFromSig SIG_FORS md PK.seed
  let SIG_HT := ht_sign PK_FORS SK.seed PK.seed idx_tree idx_leaf
  return (R ++ SIG_FORS ++ SIG_HT).cast (by bound)

def slh_verify_internal (M SIG : Bytes) (PK : PublicKey) (pre : fits M.length := by bound) : Bool :=
  Id.run <| StateT.run' (s := (toByte 0 32 : Address)) do
  if e : SIG.length ≠ (1 + k * (1 + a) + h + d * len) * n then return false else
  let SIG : Signature := first _ SIG
  let R := SIG.getR
  let SIG_FORS := SIG.getSIG_FORS
  let SIG_HT := SIG.getSIG_HT
  let digest := H_msg R PK.seed PK.root M
  let (md, idx_tree, idx_leaf) := split digest
  modify (·.setTreeAddress idx_tree)
  modify (·.setTypeAndClear FORS_TREE)
  modify (·.setKeyPairAddress idx_leaf)
  let PK_FORS ← fors_pkFromSig SIG_FORS md PK.seed
  return ht_verify PK_FORS SIG_HT PK.seed idx_tree idx_leaf PK.root

/-! ## The results are the same -/

section
omit P
variable {α β γ : Type} {A : Address} {I J : Address → Prop} (l t Y x y z : Nat)

/-- Called with address `A`, `x` returns `v` and leaves an address with the property `I`. -/
private def Gives (x : StateM Address α) (A : Address) (v : α) (I : Address → Prop) : Prop :=
  (x.run A).1 = v ∧ I (x.run A).2

@[simp] private theorem gives_pure {a v : α} : Gives (pure a) A v I ↔ a = v ∧ I A := .rfl
@[simp] private theorem gives_get {f : Address → StateM Address α} {v} :
    Gives (get >>= f) A v I ↔ Gives (f A) A v I := .rfl
@[simp] private theorem gives_modify {g} {f : Unit → StateM Address α} {v} :
    Gives (modify g >>= f) A v I ↔ Gives (f ()) (g A) v I := .rfl

private theorem Gives.bind {x : StateM Address α} {f : α → StateM Address β} {v w} (call : Gives x A v I)
    (rest : ∀ B, I B → Gives (f v) B w J) : Gives (x >>= f) A w J := by
  obtain ⟨rfl, h⟩ := call; exact rest _ h

/-- A loop keeps step with the loop `g` of the definition, whose state `c` holds the variables `p c`. -/
private theorem Gives.loop {l : List α} {f : α → β → StateM Address (ForInStep β)} {g : γ → α → γ} {c r : γ}
    (e : l.foldl g c = r) (p : γ → β) (R : γ → Address → Prop) (start : R c A)
    (step : ∀ a c B, R c B → Gives (f a (p c)) B (.yield (p (g c a))) (R (g c a))) :
    Gives (forIn l (p c) f) A (p r) (R r) := by
  induction l generalizing c A with
  | nil => subst e; exact ⟨rfl, start⟩
  | cons a l ih => rw [List.forIn_cons]; exact (step a c A start).bind fun B h => ih e h

private theorem Gives.run' {x : StateM Address α} {v} (h : Gives x A v fun _ => True) : Id.run (x.run' A) = v := h.1

/-- The addresses that begin with the given layer and tree, then type and key pair, then chain. -/
private def Tree (A : Address) : Prop := ∃ Y x y z, A = address l t Y x y z
private def Pair (A : Address) : Prop := ∃ y z, A = address l t Y x y z
private def Chain (A : Address) : Prop := ∃ z, A = address l t Y x y z

@[simp] private theorem tree_address : Tree l t (address l t Y x y z) := ⟨_, _, _, _, rfl⟩
@[simp] private theorem pair_address : Pair l t Y x (address l t Y x y z) := ⟨_, _, rfl⟩
@[simp] private theorem chain_address : Chain l t Y x y (address l t Y x y z) := ⟨_, rfl⟩
end

attribute [-simp] bind_pure_comp

/-- Goes on to the next loop or call. -/
local macro "advance" : tactic => `(tactic| simp only [ite_pure_yield, List.forIn_pure_yield_eq_foldl, ↓reduceDIte,
  pure_bind, Id.run_pure, gives_get, gives_modify, address_zero, setLayerAddress_address, setTreeAddress_address,
  setTypeAndClear_address, setKeyPairAddress_address, setChainAddress_address])

set_option hygiene false in
/-- Passes a call by its lemma. -/
local macro "call " f:ident : tactic => `(tactic| (refine ($f ..).bind ?_; first
  | rintro _ rfl | rintro _ ⟨_, rfl⟩ | rintro _ ⟨_, _, rfl⟩ | rintro _ ⟨_, _, _, _, rfl⟩))

/-- Passes a loop by the invariant `R`. The goals are one pass and what follows the loop. -/
local macro "loop " p:term:max R:term : tactic =>
  `(tactic| (generalize e : List.foldl _ _ _ = r; refine (Gives.loop e $p $R (by simp) ?_).bind ?_))

variable (SK PK M : 𝔹 n) (l t Y x y z : Nat)

private theorem chain_gives (X i s pre) : Gives (chain X i s PK pre) (address l t Y x y z)
    (Fips205.chain X i s PK (address l t Y x y z) pre) (Chain l t Y x y) := by
  unfold chain Fips205.chain; advance
  loop (·.2) fun c B => c.1 = B ∧ Chain l t Y x y B
  · rintro _ ⟨_, _⟩ _ ⟨rfl, _, rfl⟩; simp
  · exact fun _ h => ⟨rfl, h.2⟩

private theorem wots_pkGen_gives : Gives (wots_pkGen SK PK) (address l t Y x y z)
    (Fips205.wots_pkGen SK PK (address l t Y x y z)) (Pair l t Y x) := by
  unfold wots_pkGen Fips205.wots_pkGen; advance
  loop (·.2) fun c B => Pair l t Y x c.1 ∧ Pair l t Y x B
  · rintro _ ⟨_, _, _⟩ _ ⟨⟨_, _, rfl⟩, _, _, rfl⟩; advance; call chain_gives; simp [chain_eq]
  · rintro _ ⟨⟨_, _, h⟩, _, _, rfl⟩; simp [h]

private theorem wots_sign_gives : Gives (wots_sign M SK PK) (address l t Y x y z)
    (Fips205.wots_sign M SK PK (address l t Y x y z)) (Pair l t Y x) := by
  unfold wots_sign Fips205.wots_sign; advance
  loop (·.2) fun c B => Pair l t Y x c.1 ∧ Pair l t Y x B
  · rintro _ ⟨_, _, _⟩ _ ⟨⟨_, _, rfl⟩, _, _, rfl⟩; advance; call chain_gives; simp [chain_eq]
  · exact fun _ h => ⟨rfl, h.2⟩

private theorem wots_pkFromSig_gives (sig) : Gives (wots_pkFromSig sig M PK) (address l t Y x y z)
    (Fips205.wots_pkFromSig sig M PK (address l t Y x y z)) (Pair l t Y x) := by
  unfold wots_pkFromSig Fips205.wots_pkFromSig; advance
  loop (·.2) fun c B => Pair l t Y x c.1 ∧ Pair l t Y x B
  · rintro _ ⟨_, _⟩ _ ⟨⟨_, _, rfl⟩, _, _, rfl⟩; advance; call chain_gives; simp [chain_eq]
  · rintro _ ⟨⟨_, _, h⟩, _, _, rfl⟩; simp [h]

private theorem xmss_node_gives (i j pre) : Gives (xmss_node SK i j PK pre) (address l t Y x y z)
    (Fips205.xmss_node SK i j PK (address l t Y x y z) pre) (Tree l t) := by
  induction j generalizing i Y x y z with
  | zero =>
    rw [xmss_node, xmss_node_eq]; advance
    exact ⟨(wots_pkGen_gives ..).1, _, _, (wots_pkGen_gives ..).2⟩
  | succ j ih => rw [xmss_node, dif_no (by omega)]; call ih; call ih; simp [xmss_node_eq, xmssNode]

private theorem xmss_sign_gives (idx) : Gives (xmss_sign M SK idx PK) (address l t Y x y z)
    (Fips205.xmss_sign M SK idx PK (address l t Y x y z)) (Tree l t) := by
  unfold xmss_sign Fips205.xmss_sign; advance
  loop (·) fun _ => Tree l t
  · rintro _ _ _ ⟨_, _, _, _, rfl⟩; call xmss_node_gives; simp [xmss_node_eq]
  · rintro _ ⟨_, _, _, _, rfl⟩; advance; call wots_sign_gives; simp

private theorem xmss_pkFromSig_gives (idx SIG) : Gives (xmss_pkFromSig idx SIG M PK) (address l t Y x y z)
    (Fips205.xmss_pkFromSig idx SIG M PK (address l t Y x y z)) (Tree l t) := by
  unfold xmss_pkFromSig Fips205.xmss_pkFromSig; advance; call wots_pkFromSig_gives; advance
  loop (·.2) fun c B => c.1 = B ∧ Tree l t B
  · rintro _ ⟨_, _⟩ _ ⟨rfl, _, _, _, _, rfl⟩; advance; split <;> simp
  · exact fun _ h => ⟨rfl, h.2⟩

private theorem ht_sign_same (idx_tree idx_leaf) :
    ht_sign M SK PK idx_tree idx_leaf = Fips205.ht_sign M SK PK idx_tree idx_leaf := by
  unfold Fips205.ht_sign; apply Gives.run'; advance
  call xmss_sign_gives; call xmss_pkFromSig_gives; simp only [xmss_pkFromSig_eq]
  loop (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.2)) fun _ _ => True
  · rintro ⟨_, _⟩ ⟨_, _, _, A, _, _⟩ B -
    obtain ⟨_, _, _, _, _, _, rfl⟩ := exists_address A
    obtain ⟨_, _, _, _, _, _, rfl⟩ := exists_address B
    advance; call xmss_sign_gives; split
    · call xmss_pkFromSig_gives; simp [xmss_sign_eq, xmss_pkFromSig_eq]
    · simp [xmss_sign_eq]
  · simp

private theorem ht_verify_same (SIG idx_tree idx_leaf root) :
    ht_verify M SIG PK idx_tree idx_leaf root = Fips205.ht_verify M SIG PK idx_tree idx_leaf root := by
  unfold Fips205.ht_verify; apply Gives.run'; advance
  call xmss_pkFromSig_gives
  loop (fun c => (c.1, c.2.1, c.2.2.2)) fun _ _ => True
  · rintro ⟨_, _⟩ ⟨_, _, A, _, _⟩ B -
    obtain ⟨_, _, _, _, _, _, rfl⟩ := exists_address A
    obtain ⟨_, _, _, _, _, _, rfl⟩ := exists_address B
    advance; call xmss_pkFromSig_gives; simp [xmss_pkFromSig_eq]
  · intros; split <;> simp

private theorem fors_skGen_gives (A i) : Gives (fors_skGen SK PK i) A (Fips205.fors_skGen SK PK A i) (· = A) :=
  ⟨rfl, rfl⟩

private theorem fors_node_gives (i j pre) : Gives (fors_node SK i j PK pre) (address l t Y x y z)
    (Fips205.fors_node SK i j PK (address l t Y x y z) pre) (Pair l t Y x) := by
  induction j generalizing i y z with
  | zero => rw [fors_node, Fips205.fors_node]; call fors_skGen_gives; simp
  | succ j ih => rw [fors_node, dif_no (by omega)]; call ih; call ih; simp [fors_node_eq, forsNode]

private theorem fors_sign_gives (md) : Gives (fors_sign md SK PK) (address l t Y x y z)
    (Fips205.fors_sign md SK PK (address l t Y x y z)) (Pair l t Y x) := by
  unfold fors_sign Fips205.fors_sign; advance
  loop (·) fun _ => Pair l t Y x
  · rintro _ _ _ ⟨_, _, rfl⟩; call fors_skGen_gives
    loop (·) fun _ => Pair l t Y x
    · rintro _ _ _ ⟨_, _, rfl⟩; call fors_node_gives; simp [fors_node_eq]
    · simp [fors_skGen_eq]
  · exact fun _ h => ⟨rfl, h⟩

private theorem fors_pkFromSig_gives (SIG md) : Gives (fors_pkFromSig SIG md PK) (address l t Y x y z)
    (Fips205.fors_pkFromSig SIG md PK (address l t Y x y z)) (Pair l t Y x) := by
  unfold fors_pkFromSig Fips205.fors_pkFromSig; advance
  loop (·.2) fun c B => c.1 = B ∧ Pair l t Y x B
  · rintro _ ⟨_, _⟩ _ ⟨rfl, _, _, rfl⟩; advance
    loop (·.2) fun c B => c.1 = B ∧ Pair l t Y x B
    · rintro _ ⟨_, _⟩ _ ⟨rfl, _, _, rfl⟩; advance; split <;> simp
    · exact fun _ h => ⟨rfl, h⟩
  · rintro _ ⟨rfl, h⟩; simp [h]

/-- 4.2: key generation gives the same keys when addresses are passed by reference. -/
theorem keygen_eq (SK_seed SK_prf PK_seed : 𝔹 n) :
    slh_keygen_internal SK_seed SK_prf PK_seed = Fips205.slh_keygen_internal SK_seed SK_prf PK_seed := by
  unfold Fips205.slh_keygen_internal; apply Gives.run'; advance
  call xmss_node_gives; simp

/-- 4.2: signing gives the same signature when addresses are passed by reference. -/
theorem sign_eq (M : Bytes) (SK : PrivateKey) (addrnd : Option (𝔹 n)) (pre : fits M.length) :
    slh_sign_internal M SK addrnd pre = Fips205.slh_sign_internal M SK addrnd pre := by
  unfold Fips205.slh_sign_internal; apply Gives.run'; advance
  call fors_sign_gives; call fors_pkFromSig_gives
  cases addrnd <;> simp [fors_pkFromSig_eq, ht_sign_same]

/-- 4.2: verification gives the same answer when addresses are passed by reference. -/
theorem verify_eq (M SIG : Bytes) (PK : PublicKey) (pre : fits M.length) :
    slh_verify_internal M SIG PK pre = Fips205.slh_verify_internal M SIG PK pre := by
  unfold Fips205.slh_verify_internal; apply Gives.run'; advance
  split
  · simp
  · advance; call fors_pkFromSig_gives; simp [ht_verify_same]

/-- A call does change the caller's address: a step of a chain from index 0 sets the hash address to 0. -/
example : ((chain M 0 1 PK (Nat.one_lt_two_pow (NeZero.ne _))).run (address 0 0 0 0 0 1)).2 ≠ address 0 0 0 0 0 1 := by
  intro (e : (address 0 0 0 0 0 1).setHashAddress 0 = _)
  simpa using congrArg Address.getTreeIndex e

end Standards.Fips205.ByReference
