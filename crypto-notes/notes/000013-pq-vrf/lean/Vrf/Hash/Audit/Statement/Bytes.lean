import Vrf.Hash.Audit.Statement.Scheme
/-! # Keys, heads and points of the audit as bytes

The labels 1 to 6 are those of the chain tree. The fields of a narrow point and of a key come in the order of ref.py. -/
noncomputable section
namespace Vrf.Hash.Audit
open Common
variable {k : Kind} {s : ℕ}
def keyStr (pk : k.Key (Str s)) : Str (k.own + (s + 16)) := Fin.append pk.1 (Fin.append pk.2.1 pk.2.2)
def headBytes (v : k.Heads) : Bytes := (List.ofFn v).flatMap .ofFn
/-- What the owner sends to the registrar. -/
def sent (m : Str k.own × k.Heads) : Bytes := .ofFn m.1 ++ headBytes m.2
def rekey {A B S M : Type} (f : A → B) : Point A S M → Point B S M
  | .salt x => .salt x | .secret x c => .secret x c | .step x => .step x | .leaf t c x => .leaf t c x
  | .parent l r => .parent l r | .output pk c j x m => .output (f pk) c j x m
def Pt.bytes : Pt k (Str s) Bytes → Bytes
  | .wide p => (rekey keyStr p).bytes
  | .narrow t a x => be 4 7 ++ .ofFn t ++ be 4 a ++ .ofFn x
  | .heads v => be 4 8 ++ headBytes v
/-- Different points of one scheme are different strings, and none begins another while messages are below 2^64 bytes. -/
def Separated : Prop := ∀ k s (x y : Pt k (Str s) Bytes), (x.bytes = y.bytes → x = y) ∧
  ((∀ z ∈ [x, y], ∀ pk c j v m, z = .wide (.output pk c j v m) → m.length < 2 ^ 64) → x.bytes <+: y.bytes → x = y)
/-- The bytes determine a key and the owner's message. Keys have 48 and 32 bytes, or 64 and 48 with the hashed salt. The
registrar reads 32 MiB and 16 bytes, or 32 KiB. -/
def Encoded : Prop := (∀ k s, Function.Injective (keyStr (k := k) (s := s)) ∧ Function.Injective (sent (k := k))) ∧
  ∀ r ∈ [(Kind.table 20 (by decide), 48, 2 ^ 25 + 16), (.chains ⟨10, 1024, by decide, by decide⟩ (by decide), 32, 2 ^ 15)],
    (∀ pk : r.1.Key Half, (List.ofFn (keyStr pk)).length = r.2.1) ∧ (∀ pk : r.1.Key Node, (List.ofFn (keyStr pk)).length = r.2.1 + 16) ∧
    ∀ m : Str r.1.own × r.1.Heads, (sent m).length = r.2.2
end Vrf.Hash.Audit
