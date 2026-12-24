import Vrf.Lattice.Spec.Bytes
/-! # SPEC.md section 1: the parameters -/
namespace Vrf.Lattice

/-- Layer 1 or 2: q_i = 2^logq, B = 2^logB, ℓ digits, the mask factor λ_i and the hint step δ_i. -/
structure Masked where
  (logq logB ℓ lam step : ℕ)
def Masked.q (M : Masked) : ℕ := 2 ^ M.logq
def Masked.B (M : Masked) : ℕ := 2 ^ M.logB
/-- Λ_i. -/
def Masked.Λ (M : Masked) : ℕ := 1 + M.lam ^ 2

structure Params where
  (cat T n0 n1 n2 n6 weight : ℕ) (L1 L2 : Masked)
  /-- The prime, the scale Δ = 2^logΔ, and the radix of layer 6. Layers 3 to 5 have radix 4. -/
  (q logΔ r6 : ℕ)
  /-- Binding rows, bytes of a binding cell, Q = 2^logQ, scalars, bits of each, G = 2^logG. -/
  (bind cell logQ m β logG : ℕ)
  /-- σ², κ, Z, μ = 1 + 2^-logμ, bytes of the body and of the longest claim. -/
  (var κ Z logμ body longest : ℕ)
  /-- Bytes that Gauss and a step of the walk read. -/
  coin : ℕ
  /-- Bytes of a stream that the model reads. SPEC.md allows this stop. -/
  stream : ℕ
namespace Params
variable (P : Params)
def Δ : ℕ := 2 ^ P.logΔ
def p : ℕ := (P.q - 1) / P.Δ
def Q : ℕ := 2 ^ P.logQ
def G : ℕ := 2 ^ P.logG
abbrev Stream := Lattice.Stream P.stream
end Params
def J : ℕ := 45045

def cat1 : Params :=
  { cat := 1, T := 128, n0 := 3, n1 := 4, n2 := 9, n6 := 36, weight := 512, L1 := ⟨15, 2, 6, 5, 24⟩, L2 := ⟨20, 4, 4, 10, 48⟩,
    q := 2 ^ 48 - 5 * 2 ^ 27 + 1, logΔ := 25, r6 := 2, bind := 8, cell := 3, logQ := 200, m := 4, β := 34, logG := 13,
    var := 1450, κ := 230, Z := 190, logμ := 7, body := 852, longest := 99, coin := 16, stream := 2 ^ 21 }
def cat3 : Params :=
  { cat := 3, T := 192, n0 := 4, n1 := 6, n2 := 14, n6 := 48, weight := 512, L1 := ⟨14, 2, 6, 4, 24⟩, L2 := ⟨22, 4, 4, 14, 84⟩,
    q := 2 ^ 52 - 15 * 2 ^ 29 + 1, logΔ := 27, r6 := 4, bind := 10, cell := 4, logQ := 256, m := 8, β := 25, logG := 15,
    var := 2188, κ := 370, Z := 234, logμ := 8, body := 1256, longest := 254, coin := 16, stream := 2 ^ 24 }
def cat5 : Params :=
  { cat := 5, T := 256, n0 := 6, n1 := 8, n2 := 17, n6 := 63, weight := 576, L1 := ⟨16, 2, 7, 7, 36⟩, L2 := ⟨23, 5, 4, 19, 100⟩,
    q := 2 ^ 52 - 15 * 2 ^ 29 + 1, logΔ := 27, r6 := 4, bind := 13, cell := 4, logQ := 328, m := 8, β := 33, logG := 15,
    var := 1830, κ := 322, Z := 214, logμ := 8, body := 1672, longest := 326, coin := 16, stream := 2 ^ 24 }
/-- The set of proofs.md, section 9. -/
def tight : Params := { cat1 with n6 := 44, logQ := 224, longest := 111, coin := 20 }
instance Masked.neZero (M : Masked) : NeZero M.q := ⟨(Nat.two_pow_pos _).ne'⟩
instance Params.neZero (P : Params) : NeZero P.Q := ⟨(Nat.two_pow_pos _).ne'⟩
instance cat1.neZero : NeZero cat1.q := ⟨by decide⟩
instance cat3.neZero : NeZero cat3.q := ⟨by decide⟩
instance cat5.neZero : NeZero cat5.q := ⟨by decide⟩
instance tight.neZero : NeZero tight.q := ⟨by decide⟩

/-! ## Section 2: the inputs of the hash -/
/-- "FanOutVRF" ‖ LE_1(category) ‖ LE_1(tag) ‖ data. -/
def xofIn (P : Params) (tag : Fin 256) (data : Common.Bytes) : Common.Bytes :=
  [70, 97, 110, 79, 117, 116, 86, 82, 70, Fin.ofNat 256 P.cat, tag] ++ data
/-- An input is a string whose length fits eight bytes. -/
abbrev Input := {x : Common.Bytes // x.length < 2 ^ 64}
/-- The input of H(tag, data) for pk and x. -/
def hashIn (P : Params) (pk : Common.Bytes) (x : Input) (tag : Fin 256) (data : Common.Bytes) : Common.Bytes :=
  xofIn P 3 (pk ++ toLE 8 x.1.length ++ x.1 ++ tag :: data)
end Vrf.Lattice
