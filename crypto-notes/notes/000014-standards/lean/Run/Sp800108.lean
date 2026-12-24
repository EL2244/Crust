import Run.Fips180
import Run.Modes
import Standards.Sp80056c

/-! The PRF is in the name of the operation. A counter is given by `r`, which is 0 for none and negative for the
least significant bit first. An order is given by the numbers of its fields, or by 0 for the printed one. -/
namespace Run.Sp800108
open Standards Standards.Sp800108 Standards.Sp80056c Run.Modes

def hashes : List (String × ApprovedHash) := [
  ("SHA-1", SHA_1), ("SHA-224", SHA_224), ("SHA-256", SHA_256), ("SHA-512/224", SHA_512_224),
  ("SHA-512/256", SHA_512_256), ("SHA-384", SHA_384), ("SHA-512", SHA_512),
  ("SHA3-224", SHA3_224), ("SHA3-256", SHA3_256), ("SHA3-384", SHA3_384), ("SHA3-512", SHA3_512)]

def variants : List (String × Variant) := [("KMAC128", .KMAC128), ("KMAC256", .KMAC256)]

structure Keyed where
  F : Family
  key : Bits → Option F.S

def cmac {n : Nat} (AES : Fips197.Block → Vector Byte n → Fips197.Block) (max : Nat) : Keyed :=
  ⟨CMAC (w := 8 * n) (b := 128) (fun K => onBits (n := 16) (AES · (bytesOfBitsMsb K))) max, vector? _⟩

/-- A function small enough for the limits on lengths to be reached: a string as a number, reduced. -/
def small (n : Nat) (X : Bits) : Vector Bool n := bitsMsb (.ofNat n (natOfBitsMsb (1 :: X) % 1000003))

def families : List (String × Keyed) :=
  hashes.map (fun (s, H) => ("HMAC-" ++ s, ⟨HMAC_hash H, fun K => if h : _ then some ⟨K, h⟩ else none⟩)) ++ [
  ("CMAC-AES128", cmac Fips197.AES_128 (2 ^ 64)), ("CMAC-AES192", cmac Fips197.AES_192 (2 ^ 64)),
  ("CMAC-AES256", cmac Fips197.AES_256 (2 ^ 64)), ("CMAC-AES128-max200", cmac Fips197.AES_128 200),
  ("HMAC-small", ⟨HMAC (B := 7) (L := 1) bitsLsb (fun M _ => small _ M) (by decide),
    fun K => if h : _ then some ⟨K, h⟩ else none⟩),
  ("small", ⟨⟨Bits, 3, 40, fun K x _ => small 3 (K ++ x), by decide⟩, some⟩)]

/-- The inner `none` says that the text does not allow the value. -/
def counter (r : Int) : Option (Option Counter) :=
  if r = 0 then some none
  else if h : _ then some (some (if r < 0 then ⟨r.natAbs, h, bitsLsb, fun _ _ e => bitsMsb_inj (congrArg Vector.reverse e)⟩ else {r := r.natAbs, range := h})) else none

def order : Value → Option Order
  | .int 0 => some printed
  | .bytes x => do
    let fields ← x.mapM fun i => [Field.value, .counter, .Label, .separator, .Context, .L₂][i.toNat]?
    if h : _ then some ⟨fields, h⟩ else none
  | _ => none

def result {L : Nat} (r : Option (Vector Bool L)) : Value := r.elim .fail fun x => Fips180.output x

def guard {P : Prop} [Decidable P] {α : Type} (f : P → Option α) : Option α := if h : P then f h else none

/-- `name-PRF r order KIN Label Context L₂ L IV`. -/
def mode (name : String) (f : (F : Family) → Order → Option Counter → F.S → Fixed → Bits → (L : Nat) →
    Option (Vector Bool L)) : List Op :=
  families.map fun (s, P) => (name ++ "-" ++ s, fun
    | [.int r, o, KIN, Label, Context, L₂, .int (.ofNat L), IV] => do
      let (KIN, D, IV) := (← bits KIN, Fixed.mk (← bits Label) (← bits Context) (← bits L₂), ← bits IV)
      some [result do f P.F (← order o) (← counter r) (← P.key KIN) D IV L]
    | _ => none)

instance (w s) : Decidable (RecommendedKeyLength w s) := by unfold RecommendedKeyLength; infer_instance
instance (L x) : Decidable (PermittedSegments L x) := by unfold PermittedSegments; infer_instance
instance (o x) : Decidable (PermittedExecutions o x) := by unfold PermittedExecutions; infer_instance
instance (a b : Bits) : Decidable (a <:+: b) :=
  decidable_of_iff (∃ i, i < b.length + 1 ∧ a <+: b.drop i) ⟨fun ⟨i, _, h⟩ => h.isInfix.trans (List.drop_suffix i b).isInfix,
    fun ⟨s, t, e⟩ => ⟨s.length, by simp [← e]; omega, by simp [← e]⟩⟩
instance (x C) : Decidable (RecommendedContext x C) := by unfold RecommendedContext; infer_instance
instance (x y) : Decidable (PermittedHierarchy x y) := by unfold PermittedHierarchy; infer_instance
instance (o x) : Decidable (RecommendedOrder o x) := by unfold RecommendedOrder; infer_instance

def segments : List Value → Option (List (Nat × Nat))
  | .int (.ofNat a) :: .int (.ofNat b) :: rest => ((a, b) :: ·) <$> segments rest
  | [] => some []
  | _ => none

def executions : List Value → Option (List Fixed)
  | Label :: Context :: L₂ :: rest => do some (⟨← bits Label, ← bits Context, ← bits L₂⟩ :: (← executions rest))
  | [] => some []
  | _ => none

def ops : List Op :=
  ("key-length", fun | [.int (.ofNat w), .int (.ofNat s)] => some [.bits [RecommendedKeyLength w s]] | _ => none) ::
  ("segments", fun | .int (.ofNat L) :: x => do some [.bits [PermittedSegments L (← segments x)]] | _ => none) ::
  ("executions", fun | o :: x => do some [.bits [PermittedExecutions (← order o) (← executions x)]] | _ => none) ::
  ("context", fun | C :: x => do some [.bits [RecommendedContext (← x.mapM bits) (← bits C)]] | _ => none) ::
  ("context-order", fun | o :: x => do some [.bits [RecommendedOrder (← order o) (← x.mapM bits)]] | _ => none) ::
  ("hierarchy", fun
    | .int (.ofNat n) :: x => do let x ← x.mapM bits; some [.bits [PermittedHierarchy (x.take n) (x.drop n)]]
    | _ => none) ::
  ("labels", fun _ => some [.bits KMAC.Label_KDF, .bits KMAC.Label_KDF4X]) ::
  ("KMAC-strengths", fun _ => some (variants.map fun (_, v) => .int v.maxStrength)) ::
  ("counter", fun
    | [.int (.ofNat r), .int (.ofNat i)] => some [if h : _ then .bits (Counter.binary {r := r, range := h} i) else .fail]
    | _ => none) ::
  mode "counter" (fun F o c KIN D _ L => do let c ← c; guard (CounterMode.KDF F o c KIN D L ·)) ++
  mode "counter-guarded" (fun F _ c KIN D _ L => do let c ← c; guard (CounterMode.guarded F c KIN D L ·)) ++
  mode "feedback" (fun F o c KIN D IV L => guard (FeedbackMode.KDF F o c KIN D IV L ·)) ++
  mode "feedback-guarded" (fun F o c KIN D _ L => do let c ← c; guard (FeedbackMode.guarded F o c KIN D L ·)) ++
  mode "pipeline" (fun F o c KIN D _ L => guard (DoublePipelineMode.KDF F o c KIN D L ·)) ++
  -- KMAC takes and gives the least significant bit of each byte first.
  variants.map fun (s, v) => ("KDF-" ++ s, fun
    | KIN :: Context :: .int (.ofNat L) :: Label => do
      let (KIN, Context) := (regroup (← bits KIN), regroup (← bits Context))
      let r := match ← Label.mapM bits with
        | [Label] => guard (KMAC.KDF v KIN Context L (regroup Label) ·)
        | _ => guard fun h => KMAC.KDF v KIN Context L (h := h)
      some [r.elim .fail fun x => Fips180.output (regroup x)]
    | _ => none)

end Run.Sp800108
