import PrivacyLifting.ComposedSearchStatements
/-! Statements for entries that may fail, Keep and the three swaps. An entry e (law ν) holds its triple t e and all coins. -/
open Finset Classical
namespace SearchSampler noncomputable section variable {X Y V W S : Type}
def MissP {k l : ℕ} (a : Fin k → V) (b : Fin l → V) (ok : Fin l → Prop) : Prop := ∀ i j, ok j → a i ≠ b j  -- no try matches a passing entry
def coin (p : X → ℝ) (q : Y → ℝ) : X ⊕ Y → ℝ := Sum.elim (p · / 2) (q · / 2)                               -- p or q by a fair coin
/-- Uploads (w,a) of any joint law μ; tries of law Q; entries of any law ν; all independent. -/
def PassAny : Prop := ∀ (W V E A Ω : Type) [Fintype W] [Fintype V] [Fintype E] [Fintype Ω] (h : W × W × W → V) (ν : E → ℝ) (t : E → W × W × W) (pass : A → E → Prop) (Q : W × W → ℝ) (μ : Ω → ℝ)
  (N N' n ρ : ℕ) (w : Ω → Fin ρ → W) (a : Ω → Fin ρ → A) (εR ε' : ℝ), IsLaw ν → IsLaw Q → IsLaw μ → 2 * √N' + 1 ≤ n → let δ : ℝ := 1 / Fintype.card V; let π := fun a v => pr ν (fun e => pass a e ∧ h (t e) = v)
  pr μ (fun ω => ∃ r, 1 / 8 < pr Q (fun u => π (a ω r) (h (w ω r, u)) < δ / 2)) ≤ εR → (∀ r, pr (both μ (iid Q n)) (fun z => Rep fun i => h (w z.1 r, z.2 i)) ≤ ε') →
  pr (both μ (both (iid (iid Q N') ρ) (iid ν N))) (fun z => ∃ r, MissP (fun i => h (w z.1 r, z.2.1 r i)) (fun j => h (t (z.2.2 j))) (fun j => pass (a z.1 r) (z.2.2 j))) ≤ εR + ρ * (Real.exp (-N' / 32) + 5 * ε' + Real.exp (-δ * N * N' / 4))
/-- At one fixed anchor: entries' triples follow T³; the bound is 4τ + 5ε' + exp(-τδNN'/2) + 4p, with δ = 1/|V| and p the chance an entry fails. -/
def PassFixed : Prop := ∀ (W V E : Type) [Fintype W] [Fintype V] [Fintype E] (h : W × W × W → V) (T : W → ℝ) (ν : E → ℝ) (t : E → W × W × W) (pass : E → Prop) (N N' n : ℕ) (τ : ℝ),
  IsLaw T → IsLaw ν → 0 ≤ τ → 2 * √N' + 1 ≤ n → let U := both T T; (∀ x, pr ν (fun e => t e = x) = both T U x) → let ε' := pr (both T (iid U n)) (fun z => Rep fun i => h (z.1, z.2 i))
  pr (both T (both (iid U N') (iid ν N))) (fun z => MissP (fun i => h (z.1, z.2.1 i)) (fun j => h (t (z.2.2 j))) (fun j => pass (z.2.2 j))) ≤ 4 * τ + 5 * ε' + Real.exp (-τ * (1 / Fintype.card V) * N * N' / 2) + 4 * pr ν (fun e => ¬ pass e)
/-- The stop: J or more matches (upload, try, entry), each costing at most one entry's proof; k ≥ NN'/J. -/
def Stop : Prop := ∀ (W V E Ω : Type) [Fintype W] [Fintype E] [Fintype Ω] (h : W × W × W → V) (ν : E → ℝ) (t : E → W × W × W) (Q : W × W → ℝ) (μ : Ω → ℝ) (N N' J k n ρ : ℕ) (w : Ω → Fin ρ → W) (ε : ℝ),
  IsLaw ν → IsLaw Q → IsLaw μ → 0 < J → N * N' ≤ k * J → 2 * √k + 1 ≤ n → (∀ r, pr (both μ (iid (coin Q ν) n)) (fun z => Rep fun i => h ((z.2 i).elim (fun u => (w z.1 r, u)) t)) ≤ ε) →
  pr (both μ (both (iid (iid Q N') ρ) (iid ν N))) (fun z => J ≤ (univ.filter fun x : Fin ρ × Fin N' × Fin N => h (w z.1 x.1, z.2.1 x.1 x.2.1) = h (t (z.2.2 x.2.2))).card) ≤ 5 * ρ * ε
inductive Path (H : Hs W) (w : W) : ℕ → W → Prop | chunk (c : List W) : c.length = 16 → w ∈ c → Path H w 0 (H.ch c) | left {d r} (s) : Path H w d r → Path H w (d + 1) (H.nd r s) | right {d r} (s) : Path H w d r → Path H w (d + 1) (H.nd s r)
/-- no joins -/ def Keep [Zero W] (H : Hs W) (l w y : W) : Prop := w ≠ 0 ∧ (∃ d r, d ≤ 9 ∧ Path H w d r ∧ l = H.ls d r) ∧ y = L H [w]
def KeepMet : Prop := ∀ (W : Type) [Zero W] (H : Hs W) (x y z w u v : W), w ≠ 0 → hch H [x, y, z] = hch H [w, u, v] ∨ L H [x, y, z] = L H [w, u, v] → Keep H (L H [x, y, z]) w (L H [w]) ∧ Gather H (L H [x, y, z]) (L H []) (L H [w])
/-- Chance, from a start of law μ over R releases, that a flag rises before any halt, or that play ends unhalted in out. -/
def play [Fintype S] [Fintype Y] (R : ℕ) (μ : S → ℝ) (next : S → Y → S) (halt flag out : S → Prop) (K : S → Y → ℝ) : ℝ := ∑ s, μ s * run (fun s y => if halt s ∨ flag s then s else next s y) ⊥ (fun s => ¬ halt s ∧ (flag s ∨ out s)) K R s
/-- From the middle run on: K real, KS with S at uploads (up) only, fail = S fails; primes = the game after the later hops, which are the premise ξ. -/
def Lift3 : Prop := ∀ (S X Y : Type) [Fintype S] [Fintype Y] (μ μ' : S → ℝ) (next next' : S → Y → S) (halt flag out fail up halt' flag' out' : S → Prop) (hdr hdr' : S → X) (D : X → Y → ℝ) (K KS K' : S → Y → ℝ) (δ ξ : ℝ) (R : ℕ),
  0 ≤ δ → IsLaw μ → IsLaw μ' → (∀ x, IsLaw (D x)) → (∀ s, IsLaw (K s) ∧ IsLaw (KS s) ∧ IsLaw (K' s)) → let C := fun p q : Y → ℝ => (∀ y, q y = 0 → p y = 0) ∧ ∑ y, p y * Real.log (p y / q y) ≤ δ; let G := play R μ next; let G' := play R μ' next'
  (∀ s, ¬ (halt s ∨ fail s ∨ flag s) → if up s then C (K s) (D (hdr s)) ∧ C (KS s) (D (hdr s)) else KS s = K s) → (∀ s, ¬ halt' s → C (K' s) (D (hdr' s))) → G (halt ⊔ fail) flag out KS ≤ G' halt' flag' out' K' + ξ →
  G halt flag out K ≤ G' ⊥ ⊥ out' (fun s => D (hdr' s)) + (G halt fail ⊥ K + 3 * √(R * δ / 2) + ξ + G' halt' flag' ⊥ K')     -- p(β) + P_S + 3η + Zε + (φ + ζ1)
end end SearchSampler
