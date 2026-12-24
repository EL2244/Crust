import Hiding.Code.MaskedProver
import Acceptance.AcceptanceProofs.ProverStrings
/-! What the hop from prover to simulator takes and gives. -/
open Finset Polynomial ClaimLayer
namespace ByteValidator.Mk
open SealProver Tables
variable {T : Tables} (k : T.Ok)
/-- LOAD TEST: slots differ; no term reads entries 1600-1619; entry 1620 is read on the word's cells only. -/
structure Blind : Prop where
  inj : ∀ a < T.g.size, ∀ b < T.g.size, T.g[a]! = T.g[b]! → a = b
  low : ∀ x ι, ∀ t ∈ T.tm x ι, ∀ u v c, (∀ n, n < 1600 ∨ 1620 ≤ n → u n = v n) → t.2 u c = t.2 v c
  top : ∀ x ι, ∀ t ∈ T.tm x ι, (t.1.1 < 16 ∧ ∃ j < T.nO, T.g[j]! = 32 * t.1.2.2 + t.1.2.1) ∨ ∀ u v c, (∀ n, n ≠ 1620 → u n = v n) → t.2 u c = t.2 v c
/-- PLAIN COINS: the test, its meaning, its law. -/
structure Plain (T : Tables) (co : Str) : Prop where
  len : co.length = T.n6
  th : T.cTh co ∉ Sub 64
  off : (∀ a < 64, (T.cn co).r0 ≠ wt a) ∧ (∀ a < 32, (T.cn co).r1 ≠ wt a) ∧ ∀ a < T.m3, (T.cn co).r2 ≠ wt a
  root : ∀ p < 2 ^ 16, (T.cn co).Mx (Xt (wt p) 1 10) ≠ 0
  cop : let M := Xr F 640 + nvP 640 ((T.cn co).M[·]!); ∀ q : B16[X], (∀ l : Fin 8, q ∣ piX tau (C (kaB l) *
    (M + M * grad (fun j : Fin 640 => Xr B16 (384 + j)) ((T.cn co).S[·.1]!) /ₘ X ^ 1024))) → IsUnit q
/-- The exact step: a bijection of tapes turns six messages and the columns at up to 80 places (a proof opens 40) into the simulator's. -/
def Z1 : Prop := ∀ {T : Tables} (k : T.Ok) x po (w : Bits) co (pl : List ℕ), Blind (T := T) → T.NPW = 113 → po < 2 ^ 14464 → Plain T (co.take T.n6) →
  (∀ j c i, cell T j = false → w j c i = false) → (Tables.inner x po k).Wit (SealProver.wR T w) → pl.length ≤ 80 → (pl.map (· / 4)).Nodup → (∀ p ∈ pl, p < 2 ^ 16) →
  ∃ e : Tp × Tp ≃ Tp × Tp, ∀ τ, let a := shown T x (real T w τ); let b := shown T x (sim T x po (co.take T.n6) (e τ))
    (∀ i < 6, a.2 co (i + 1) = b.2 co (i + 1)) ∧ ∀ p ∈ pl, a.1 p = b.1 p
end ByteValidator.Mk
