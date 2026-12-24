import Mathlib
/-! Statements, as propositions. -/
open Finset Classical
namespace SearchSampler noncomputable section variable {X Y W S : Type}
def IsLaw [Fintype X] (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
def pr [Fintype X] (p : X → ℝ) (E : X → Prop) : ℝ := ∑ x, if E x then p x else 0
def both (p : X → ℝ) (q : Y → ℝ) : X × Y → ℝ := fun z => p z.1 * q z.2         -- independent pair
def iid (p : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ := fun b => ∏ j, p (b j)         -- n independent draws
def Miss {k l : ℕ} (a : Fin k → X) (b : Fin l → X) : Prop := ∀ i j, a i ≠ b j
def Rep {n : ℕ} (b : Fin n → X) : Prop := ∃ i j, i ≠ j ∧ b i = b j
/-- MeetingLemma: the a_i have any joint law μ; the b_j are draws from π. Light: λ = τ serves for draws from π. -/
def MeetingLemma : Prop := ∀ (V Ω : Type) [Fintype V] [Fintype Ω] (π : V → ℝ) (μ : Ω → ℝ) (k l : ℕ) (a : Ω → Fin k → V)
  (τ lam γ : ℝ), IsLaw π → IsLaw μ → 0 < τ * k → τ * k ≤ 2 * Fintype.card V → 0 ≤ γ →
  (∀ i, pr μ (fun ω => π (a ω i) < τ / Fintype.card V) ≤ lam) → (∀ i j, i ≠ j → pr μ (fun ω => a ω i = a ω j) ≤ γ) →
  pr (both μ (iid π l)) (fun z => Miss (a z.1) z.2) ≤ 4 * lam + 2 * k * γ + (1 - τ * k / (2 * Fintype.card V)) ^ l
def Light : Prop := ∀ (V : Type) [Fintype V] (π : V → ℝ) (τ : ℝ), 0 ≤ τ → pr π (fun v => π v < τ / Fintype.card V) ≤ τ
/-- γ against the chance that n ≥ 2√k+1 draws repeat a value of g. -/
def Repeat : Prop := ∀ (X V : Type) [Fintype X] (ν : X → ℝ) (g : X → V) (k n : ℕ), IsLaw ν → 2 * √k + 1 ≤ n →
  min 1 (2 * k * pr (both ν ν) (fun z => g z.1 = g z.2)) ≤ 5 * pr (iid ν n) (fun b => Rep fun i => g (b i))
/-- Search, any h: words of any joint law μ, tries of any law Q, table from T³, all independent. -/
def SearchAny : Prop := ∀ (W V Ω : Type) [Fintype W] [Fintype V] [Fintype Ω] (h : W × W × W → V) (T : W → ℝ) (Q : W × W → ℝ)
  (μ : Ω → ℝ) (N N' n ρ : ℕ) (w : Ω → Fin ρ → W) (εR ε' : ℝ), IsLaw T → IsLaw Q → IsLaw μ → 2 * √N' + 1 ≤ n →
  let ν := both T (both T T); let δ : ℝ := 1 / Fintype.card V; let π := fun v => pr ν (fun t => h t = v)
  pr μ (fun ω => ∃ r, 1 / 8 < pr Q (fun u => π (h (w ω r, u)) < δ / 2)) ≤ εR →          -- spread but for εR
  (∀ r, pr (both μ (iid Q n)) (fun z => Rep fun i => h (w z.1 r, z.2 i)) ≤ ε') →
  pr (both μ (both (iid (iid Q N') ρ) (iid ν N))) (fun z => ∃ r, Miss (fun i => h (w z.1 r, z.2.1 r i)) (fun j => h (z.2.2 j)))
    ≤ εR + ρ * (Real.exp (-N' / 32) + 5 * ε' + Real.exp (-δ * N * N' / 4))
/-- Search, any h; w, tries, table follow T. Two forms, the first with γ' = equal tries + a collision found. -/
def SearchSame : Prop := ∀ (W V : Type) [Fintype W] [Fintype V] (h : W × W × W → V) (T : W → ℝ) (N N' : ℕ) (τ : ℝ), IsLaw T → 0 ≤ τ →
  let U := both T T; let two := both T (both U U); let e := Real.exp (-τ * (1 / Fintype.card V) * N * N' / 2)
  let tie := pr two (fun z => z.2.1 = z.2.2); let col := pr two (fun z => z.2.1 ≠ z.2.2 ∧ h (z.1, z.2.1) = h (z.1, z.2.2))
  let miss := pr (both (both T (iid U N')) (iid (both T U) N)) (fun z => Miss (fun i => h (z.1.1, z.1.2 i)) (fun j => h (z.2 j)))
  pr two (fun z => h (z.1, z.2.1) = h (z.1, z.2.2)) = tie + col ∧ miss ≤ 4 * τ + 2 * N' * (tie + col) + e ∧
  ∀ n : ℕ, 2 * √N' + 1 ≤ n → miss ≤ 4 * τ + 5 * pr (both T (iid U n)) (fun z => Rep fun i => h (z.1, z.2 i)) + e
structure Hs (W : Type) where (ch : List W → W) (nd : W → W → W) (ls : ℕ → W → W)   -- arbitrary functions
inductive Tree [Zero W] (H : Hs W) : ℕ → W → Multiset W → Prop    -- depth, root, nonzero words of one opening
  | chunk (c : List W) : c.length = 16 → Tree H 0 (H.ch c) (Multiset.filter (· ≠ 0) c)
  | node {d r m r' m'} : Tree H d r m → Tree H d r' m' → Tree H (d + 1) (H.nd r r') (m + m')
def Opens [Zero W] (H : Hs W) (n : W) (m : Multiset W) : Prop := ∃ d r, d ≤ 9 ∧ Tree H d r m ∧ n = H.ls d r
def hch [Zero W] (H : Hs W) (c : List W) : W := H.ch (c ++ List.replicate (16 - c.length) 0)   -- chunk hash: the list padded with 0 to 16 words
def L [Zero W] (H : Hs W) (c : List W) : W := H.ls 0 (hch H c)                                 -- one-chunk list
def Gather [Zero W] (H : Hs W) (l r y : W) : Prop := ∃ ml mr my d md, Opens H l ml ∧ Opens H r mr ∧ Opens H y my ∧ Opens H d md ∧ my + md = ml + mr
inductive Stamp [Zero W] (H : Hs W) (P : W → Prop) : W → Prop     -- one anchor; P x: Close can give x
  | close {x} : P x → Stamp H P (L H [x])   | one {l y} : Stamp H P l → Gather H l (L H []) y → Stamp H P y
  | two {l r y} : Stamp H P l → Stamp H P r → Gather H l r y → Stamp H P y
/-- The triple is derived with no meeting; a meeting meets Gather on it. -/
def Reopen : Prop := ∀ (W : Type) [Zero W] (H : Hs W) (P : W → Prop) (x y z : W), P x → P y → P z →
  Stamp H P (L H [x, y, z]) ∧ ∀ w u v, hch H [x, y, z] = hch H [w, u, v] → Gather H (L H [x, y, z]) (L H []) (L H [w])
def Wanted : Prop := ∀ (W : Type) [Zero W] (H : Hs W) (P : W → Prop) (n : W) (m : Multiset W), (∃ x, P x) → Opens H n m →
  (∀ w ∈ m, ∃ x y z u v, P x ∧ P y ∧ P z ∧ hch H [x, y, z] = hch H [w, u, v]) → Stamp H P n
/-- Swap step. At state s a release is drawn from K s (real) or K' s (sampler); bad, bad' = invalid input, paid in own run or both in the real run. -/
def run [Fintype Y] (next : S → Y → S) (stop out : S → Prop) (K : S → Y → ℝ) : ℕ → S → ℝ  -- chance: stop met, or out
  | 0, s => if out s then 1 else 0   | n + 1, s => if stop s then 1 else ∑ y, K s y * run next stop out K n (next s y)
def Lift : Prop := ∀ (S X Y : Type) [Fintype Y] (next : S → Y → S) (out bad bad' : S → Prop) (hdr : S → X) (D : X → Y → ℝ)
  (K K' : S → Y → ℝ) (δ : ℝ) (R : ℕ) (s : S), 0 ≤ δ → (∀ x, IsLaw (D x)) → (∀ s, IsLaw (K s) ∧ IsLaw (K' s)) →
  let Near := fun C : (Y → ℝ) → (Y → ℝ) → Prop => ∀ s, (¬ bad s → C (K s) (D (hdr s))) ∧ (¬ bad' s → C (K' s) (D (hdr s)))
  let gap := |run next ⊥ out K R s - run next ⊥ out K' R s| - min (run next bad ⊥ K R s + run next bad' ⊥ K' R s) (run next (bad ⊔ bad') ⊥ K R s)
  (Near (fun p q => (∑ y, |p y - q y|) / 2 ≤ δ) → gap ≤ 2 * R * δ) ∧
  (Near (fun p q => (∀ y, q y = 0 → p y = 0) ∧ ∑ y, p y * Real.log (p y / q y) ≤ δ) → gap ≤ 2 * √(R * δ / 2))
end end SearchSampler
