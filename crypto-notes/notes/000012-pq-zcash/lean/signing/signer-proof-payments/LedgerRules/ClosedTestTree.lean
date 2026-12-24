import LedgerRules.RegistryTestsLemmas
import LedgerRules.RegistryCache
/-! The mechanical check of the registry, and the hypothesis on extracted tables. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.PaymentCircuits
variable [S : CompiledCircuits.PaymentCircuits.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows LedgerRules.BackendDecider CompiledCircuits.FrameRows List Leaf
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
/-- block matrices, the 15 files, advice -/
structure Fs where
  k : ByteArray
  b : ℕ → ByteArray
  d : AdP
  e : AdC
variable (c : CompiledCircuits.Cfg) (z : Fs)
/-- THE TEST; c and the registry key are its parameters -/
def recOk (key : W4) : Bool := (c.next c && (c.d ≤ 6 ∧ c.P.C ≤ c.m ∧ BlakeRowVerifier.eb64.checkB 332 (tagCv c.nt c.chid 201) (tagCv c.nt c.chid 202) = true)) && keyOk z.k z.b key && (par (oneOk c z.b z.d (cacOk c z.b z.d.f z.e)) ids.toArray).all id
variable (l : List (ℕ × Asg))
/-- What extraction is assumed to give for a digest y: a finite list of assignments that meet the rows of their ids, EVERY child slot shown by a later one, a seal showing y; G holds the real calls of pay and hs on the child's slice, D0 those of rl and re on the rows' slice -/
def Tree (G : Lg) (D0 : Finset TowerProofs.SqueezeOracle.Ent) (y : Dg) : Prop := (∀ x ∈ l, (x.1 ∈ ids ∧ Rows z.b z.d.xb x.1 x.2) ∧ (x.1 = 1 ∨ x.1 = 5 → Logs G x.2) ∧ (x.1 = 11 ∨ x.1 = 12 → LogsR D0 x.1 x.2)) ∧ Links (l.map (ob c z.b z.d.f true)) ∧ ∃ w, (65, w) ∈ l ∧ y = d4 w 169
variable {c z} {key : W4} (t : recOk c z key = true)
include t
theorem parts : (c.next c = true ∧ c.d ≤ 6 ∧ c.P.C ≤ c.m ∧ BlakeRowVerifier.eb64.checkB 332 (tagCv c.nt c.chid 201) (tagCv c.nt c.chid 202) = true) ∧ keyOk z.k z.b key = true ∧ ∀ i ∈ ids, oneOk c z.b z.d (cacOk c z.b z.d.f z.e) i = true := by
  simpa only [recOk, par, Bool.and_eq_true, decide_eq_true_eq, Task.spawn, List.map_toArray, List.all_toArray, List.all_map, all_eq_true, Function.comp, id, and_assoc] using t
end CompiledCircuits.PaymentCircuits
