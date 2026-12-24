/-! Term algebra: every hash is a free constructor (injective, domains disjoint, never 0). -/
namespace ShieldedLedgerModel
inductive Dom
  | pl | plf | pn (l : Nat) | pol | ow | pk | cm | leaf | nf | msg | lk | empty
  | nt (l : Nat)            -- note-tree node, level in the tweak
  | txid | sh | stmt
  | qleaf | qp (part l : Nat) -- queued-trie leaf; queued-trie node parts 0,1,2 and top = 3, level in the tweak
  | kd | upd | cl
  deriving DecidableEq, Repr

inductive Tm
  | z                      -- the all-zero string
  | n (k : Nat)            -- a word
  | a (k : Nat)            -- an atom (free bytes)
  | p (x y : Tm)           -- concatenation of fixed-width fields
  | H (d : Dom) (x : Tm)   -- a domain hash
  deriving DecidableEq, Repr

instance : Inhabited Tm := ⟨.z⟩
infixr:67 " ∥ " => Tm.p

def enc : List Tm → Tm
  | [] => .z
  | x :: l => x ∥ enc l

theorem enc_inj : ∀ {l l' : List Tm}, enc l = enc l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [enc] at h
  | _ :: _, [], h => by simp [enc] at h
  | x :: l, y :: l', h => by
    simp only [enc, Tm.p.injEq] at h
    rw [h.1, enc_inj h.2]
end ShieldedLedgerModel
