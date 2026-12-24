import WalletProgram.RunningConfigEnds
/-! Primitives for the wallet program: BLAKE3 on bytes, branch 1, empty host tables, and stand-ins for the two KEMs with their lengths, which decrypt (kem_ok, dkem_ok) and hide nothing.
    With them the premises of std_run hold on both specified rows. -/
namespace WalletNet.Standard
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.ByteBridge LedgerRules.HushGames List
def word (b : ByteArray) (i : Nat) : W := ⟨at64 b i, at64 b (i + 8), at64 b (i + 16), at64 b (i + 24)⟩
/-- chunk number t, bytes lo to hi; root: the flag 8 on its last block -/
def chunkB (b : ByteArray) (t lo hi root : Nat) : W := let n := max 1 ((hi - lo + 63) / 64)
  (range n).foldl (fun cv i => let p := lo + 64 * i; let c := cut b p (min hi (p + 64))
    cmp (.ofNat t) (lf c.size ((i == 0).toNat + if i + 1 == n then 2 + root else 0)) cv (word c 0) (word c 32)) IV
/-- the subtree of height at most h on n chunks from number t -/
def nodeB (b : ByteArray) : Nat → Nat → Nat → Nat → W
  | 0, t, _, root => chunkB b t (1024 * t) (min b.size (1024 * t + 1024)) root
  | h + 1, t, n, root => if n ≤ 2 ^ h then nodeB b h t n root else cmp 0 (lf 64 (4 + root)) IV (nodeB b h t (2 ^ h) 0) (nodeB b h (t + 2 ^ h) (n - 2 ^ h) 0)
def blake3 (b : ByteArray) : W := let n := (b.size + 1023) / 1024; nodeB b (n.log2 + 1) 0 n 8
#guard hx (blake3 "abc".toUTF8) == "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85" &&
  [0, 1, 2, 32, 33, 64, 70, 97].all fun n => let l := (range n).map W4.ofNat; blake3 (ofWords l) == ByteBridge.hash l
def spread (n t : Nat) (x : W) : List W := (range n).map fun i => ByteBridge.hash [.ofNat t, x, .ofNat i]
def encS (e : List W) (m : W) : List W := let h := ByteBridge.hash e; (m.xor h :: spread 48 2 (ByteBridge.hash [h, m])) ++ [ByteBridge.hash [.ofNat 3, h, m]]
/-- 0 key generation, 1 encapsulation, 2 key test, 3 decapsulation, with implicit rejection. Anyone with the public key decrypts. -/
def kem (op : UInt8) (a b : List W) : List W := if op = 0 then spread 49 1 (ByteBridge.hash a) else if op = 1 then encS a (b.headD .z) else
  if op = 2 then (if a.length = 49 then [.ofNat 1] else []) else
  let e := spread 49 1 (ByteBridge.hash a); let r := encS e ((b.headD .z).xor (ByteBridge.hash e))
  if r.take 49 == b then [r.getD 49 .z, .ofNat 1] else [ByteBridge.hash (a ++ b), .z]
/-- The diversified KEM of memo version 3: 0 address, 1 encapsulation, 2 decapsulation, 3 key. The index and the seed travel in the clear. -/
def dkem (op : UInt8) (a b : List W) : List W := if op = 0 then spread 48 4 (ByteBridge.hash a) else
  if op = 1 then b.headD .z :: b.getD 1 .z :: spread 48 5 (ByteBridge.hash (a ++ b)) else if op = 2 then [a.getD 2 .z, b.headD .z] else [ByteBridge.hash a]
@[reducible] def prims : Prims where
  b3 := blake3
  b3w := ByteBridge.hash
  kems op a b := ofWords (kem op (toWords a) (toWords b))
  dk op a b := ofWords (dkem op (toWords a) (toWords b))
  br _ := 1
  getRaw _ := none
  sprOf _ := none
theorem size_of (l : List W) : (ofWords l).size = 32 * l.length := by
  suffices ∀ b : ByteArray, (l.foldl (fun b w => put w b) b).size = b.size + 32 * l.length from (this _).trans (by simp)
  induction l with
  | nil => simp
  | cons w l i => intro b; rw [foldl_cons, i]; show (putW w b).size + _ = _; simp [putW, put64]; omega
theorem len_of (l : List W) : (toWords (ofWords l)).length = l.length := by simp [toWords, size_of]; omega
theorem spread_len (n t x) : (spread n t x).length = n := by simp [spread]
open PlanLaws
theorem bl_of (l : List W) : bl (ofWords l) = l.flatMap w4 := by
  suffices ∀ b, bl (l.foldl (fun b w => put w b) b) = bl b ++ l.flatMap w4 from this _
  induction l with
  | nil => simp
  | cons w l i => intro b; rw [foldl_cons, i, show put w b = putW w b from rfl, bl_w, flatMap_cons, append_assoc]
theorem words_of (l : List W) : toWords (ofWords l) = l := ext_getElem (len_of l) fun i _ h => by
  have len (x : List W) : (x.flatMap w4).length = 32 * x.length := by
    induction x with
    | nil => rfl
    | cons w x i => rw [flatMap_cons, length_append, i, length_cons, show (w4 w).length = 32 from rfl]; omega
  have r := rd_w l[i] ((l.take i).flatMap w4) ((l.drop (i + 1)).flatMap w4 ++ replicate 32 0)
  have e : ofWords l ++ ⟨Array.replicate 32 0⟩ = ⟨((l.take i).flatMap w4 ++ (w4 l[i] ++ ((l.drop (i + 1)).flatMap w4 ++ replicate 32 0))).toArray⟩ := by
    refine ByteArray.ext (Array.toList_inj.1 ?_)
    rw [ByteArray.data_append, Array.toList_append, show (ofWords l).data.toList = _ from bl_of l, Array.toList_replicate, ← append_assoc (w4 _), ← flatMap_cons,
      ← append_assoc, ← flatMap_append, ← drop_eq_getElem_cons h, take_append_drop]
  rw [len, length_take, Nat.min_eq_left (Nat.le_of_lt h), ← e, getW] at r
  simp only [toWords, getElem_map, getElem_range]
  split at r
  · exact (Prod.mk.inj (Option.some.inj r)).1
  · cases r
/-- keys have their lengths and pass the key test -/
theorem ek_of [Prims] (h0 : ∀ a b, (kemMs 0 a b).length = 49) (h2 : ∀ a b, a.length = 49 → (kemMs 2 a b).length = 1) (h3 : ∀ a b, (dkM 0 a b).length = 48) (S) :
    ∀ V ∈ [2, 3, 4, 5].map vsN, OnceLinks.EkLen S V := by
  have k : ∀ s : W × W, (kemMs 0 [s.1, s.2] []).length = 49 ∧ (!(kemMs 2 (kemMs 0 [s.1, s.2] []) []).isEmpty) = true := fun s =>
    ⟨h0 .., by have := h2 _ [] (h0 [s.1, s.2] []); revert this; cases kemMs 2 _ [] <;> simp⟩
  simp only [map_cons, map_nil, forall_mem_cons]
  exact ⟨⟨Nat.succ_pos _, k⟩, ⟨Nat.succ_pos _, fun _ _ => congrArg (· + 1) (h3 ..)⟩, ⟨Nat.succ_pos _, k⟩, ⟨Nat.succ_pos _, k⟩, nofun⟩
theorem kem0 (a b) : (kem 0 a b).length = 49 := by rw [kem, if_pos rfl, spread_len]
theorem kem2 {a} (b) (h : a.length = 49) : (kem 2 a b).length = 1 := by rw [kem, if_neg (by decide), if_neg (by decide), if_pos rfl, if_pos h]; rfl
/-- Over any `f`, so that no kernel unfolds the hash. -/
theorem kem_of (f : UInt8 → List W → List W → List W) (g t) (s : W × W) (m)
    (k : f 3 [s.1, s.2] ((f 1 (f 0 [s.1, s.2] []) [m]).take 49) = [(f 1 (f 0 [s.1, s.2] []) [m]).getD 49 .z, .ofNat 1]) :
    let X := psB g t (kemWs f); let c := X.enc (X.ek s) m; X.dec s c.1 = c.2 ∧ X.re s c.1 = true :=
  ⟨congrArg (·.headD .z) k, (congrArg (fun l : List W => l.getD 1 .z != .z) k).trans (by decide : (W4.ofNat 1 != .z) = true)⟩
attribute [local instance] prims
theorem kems_eq (op a b) : kemMs op a b = toWords (ofWords (kem op (toWords (ofWords a)) (toWords (ofWords b)))) := congrArg toWords (show Prims.kems op (ofWords a) (ofWords b) = _ from rfl)
theorem dk_eq (op a b) : dkM op a b = dkem op a b := by
  rw [show dkM op a b = toWords (ofWords (dkem op (toWords (ofWords a)) (toWords (ofWords b)))) from congrArg toWords (show Prims.dk op (ofWords a) (ofWords b) = _ from rfl)]
  simp only [words_of]
theorem dk0 (a b) : (dkM 0 a b).length = 48 := by rw [dk_eq, dkem, if_pos rfl, spread_len]
/-- the first stand-in returns the key, and its test of re-encryption passes -/
theorem kem_ok (g t s m) : let X := psN g t; let c := X.enc (X.ek s) m; X.dec s c.1 = c.2 ∧ X.re s c.1 = true := by
  have x (h : W) : (m.xor h).xor h = m := by simp [W4.xor, UInt64.xor_assoc]
  have t49 (e) : ((encS e m).take 49).headD .z = m.xor (ByteBridge.hash e) := rfl
  have k : kemMs 3 [s.1, s.2] ((kemMs 1 (kemMs 0 [s.1, s.2] []) [m]).take 49) = [(kemMs 1 (kemMs 0 [s.1, s.2] []) [m]).getD 49 .z, .ofNat 1] := by
    simp only [kems_eq, words_of]
    rw [show ∀ a, kem 1 a [m] = encS a m from fun _ => rfl, show ∀ a, kem 0 a [] = spread 49 1 (ByteBridge.hash a) from fun _ => rfl, kem,
      if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [t49, x, beq_self_eq_true, if_true]
  exact kem_of kemMs g t s m k
/-- the second returns the index and the seed, and its ciphertexts have their length -/
theorem dkem_ok (s a e m) {j} (h : j < 2 ^ 128) : let X := pdB 3 49 49 2 (dkW 0); X.raw s a (X.wrap j e m a) = (j, m) ∧ (X.wrap j e m a).2.length = 49 := by
  have n : (W4.ofNat j).toNat = j := W4.toNat_ofNat (by omega)
  simp [pdB, dkW, PD.wrap, dk_eq, dkem, Nat.mod_eq_of_lt h, n, spread_len]
theorem ek_ok (S) : ∀ V ∈ [2, 3, 4, 5].map vsN, OnceLinks.EkLen S V :=
  ek_of (fun a b => by rw [kems_eq, len_of, kem0]) (fun a b h => by rw [kems_eq, len_of, kem2 _ (by rw [len_of, h])]) dk0 S
def common : List String := ["C=4", "lgE=12", "L=0", "lag=511", "dI=25", "dH=32", "D=8", "win=2", "own=0", "two=0", "ts=1", "hd=13", "m=8", "K=16384",
  "lanes=2", "lane=bytes", "pay=st", "fin=100", "lg=8,10,56", "feem=10000", "dq=4"]
def rowB := common ++ ["prof=R", "r=16", "strs=32", "ccap=4095"]
def rowA := common ++ ["sp=1", "r=2", "tmax=16", "strs=2", "ccap=1024"]
theorem okB : startOk rowB rowB 0 = true ∧ stdOk rowB rowB 0 = true := by decide +kernel
theorem okA : startOk rowA rowA 0 = true ∧ stdA rowA rowA 0 = true := by decide +kernel
/-- std_run applies on the row of the scanning wallet and on that of the bounded-depth variant -/
theorem run_B (b A st) : type_of% (std_run (b := b) okB.1 (ek_ok _) (.inl okB.2) (fun _ => rfl) A st) := std_run okB.1 (ek_ok _) (.inl okB.2) (fun _ => rfl) A st
theorem run_A (b A st) : type_of% (std_run (b := b) okA.1 (ek_ok _) (.inr okA.2) (fun _ => rfl) A st) := std_run okA.1 (ek_ok _) (.inr okA.2) (fun _ => rfl) A st
end WalletNet.Standard
#print axioms WalletNet.Standard.run_B
#print axioms WalletNet.Standard.run_A
