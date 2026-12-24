import FeeChannel.DayDials
/-! Theorem 3 with no step counter in the statement: sessions, passes and a day are relations, each with at most one end. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe PS LightReaderBox
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (au vr : W) (G : Nat) (dg : Lst → W) (bt : Ft W → Bool) (Λ c : Nat)
/-- one Sync ends in a'; f: where the stored headers leave the server's -/
def Day (f : Nat) (s : SrvH W) (a a' : WalH W) : Prop := let bk := X.backH o P Hs au vr G
  Passes (fun a => X.SyncH o P Hs au vr G dg (capD P bt Λ) (lazyD P bt Λ c) (upD P bt Λ c s.tip (bk s.tip a)) (c * P.E) s (bk s.tip a)) (bk f a) a'
/-- The set Φ of Theorem 3: the credits, what marked bundles and mints give, and what R3 gives in a bundle that spends a held note of Φ which is no channel note. -/
inductive Phi (k : Nat) (bs : List (Rwf W)) (ms : Ms W) : Ft W → Prop
  | got {y x} : y ∈ X.got o P Hs au vr bs → x ∈ X.rcvF o au vr (X.hed o y.1) y.2 → Phi k bs ms x
  | base {x} : x ∈ baseH o P X au vr k bs ms → Phi k bs ms x
  | own {t n b x} : Phi k bs ms (.hld t n) → bt (.hld t n) = false → b ∈ bs → (X.sysH o P Hs au vr).hit (.hld t n) (vw o P X k b) = true →
      x ∈ (X.ownM o P au vr (vw o P X k b)).getD [] → Phi k bs ms x
variable {o P Hs X au vr G dg bt Λ c} {k tip tr : Nat} {bs : List (Rwf W)} {ms : Ms W} {a : WalH W}
local notation "YH" => FeePay.sysH o P Hs X au vr
local notation "V" => vw o P X k
theorem Passes.of {f : WalH W → Option (WalH W)} {r} (h : ∀ a b, f a = some b → r a b) {n a b} (e : passes f n a = some b) : Passes r a b := by
  induction n generalizing a with
  | zero => cases e
  | succ n ih =>
    obtain ⟨y, p, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e; exact .last (h _ _ p) ‹_›
    · exact .more (h _ _ p) ‹_› (ih e)
theorem Passes.det {r : WalH W → WalH W → Prop} (h : ∀ a b c, r a b → r a c → b = c) {a b c} (p : Passes r a b) (q : Passes r a c) : b = c := by
  induction p with
  | last u t => cases q with
    | last v => exact h _ _ _ u v
    | more v n => cases h _ _ _ u v; exact (n t).elim
  | more u n _ ih => cases q with
    | last v t => cases h _ _ _ u v; exact (n t).elim
    | more v _ q => cases h _ _ _ u v; exact ih q
theorem Day.of {n f s a'} (e : X.day o P Hs au vr G dg bt Λ c n f s a = some a') : X.Day o P Hs au vr G dg bt Λ c f s a a' := Passes.of (fun _ _ => SyncH.of) e
theorem Day.det {f s b b'} (p : X.Day o P Hs au vr G dg bt Λ c f s a b) (q : X.Day o P Hs au vr G dg bt Λ c f s a b') : b = b' := by
  unfold Day at p q; exact Passes.det (fun _ _ _ u v => u.det v) p q
variable (on : ∀ c, P.off c = false) (nd : (bs.map (·.2.A o)).Nodup) (G0 : 0 < G) (al : ∀ t, t / G * G / P.E = t / P.E) (T : Td o P Hs X au vr tip bs ms)
include on nd G0 al T
/-- One session on the true tables ends, and its end is exact, or a list once served collides with the true one. -/
theorem session_ends {cap lazy up h} (g : StoredH o P Hs X au vr k G dg cap bs ms tr a) (lz : ∀ x f, lazy x f = true → min h (cap x) ≤ f * P.E)
    (u : ∀ x t, (x.rx = true → t < (tip / G + 1) * G) → (x.rx = false → t < min h (cap x)) → t / P.E < up x) :
    let a0 := X.backH o P Hs au vr G tr a; let Run := X.SyncH o P Hs au vr G dg cap lazy up h (X.indexH o P G dg k tip bs ms) a0
    (∃ a', Run a') ∧ ∀ a', Run a' → Exact o P Hs X au vr k cap bs ms lazy up h a0 a' ∨
      ∃ w l, a.seen[w]? = some l ∧ l ≠ X.lists o P G bs w ∧ dg l = dg (X.lists o P G bs w) :=
  let ⟨a', e, p⟩ := exactH on nd G0 al T g lz u; ⟨⟨a', .of e⟩, fun _ r => (SyncH.of e).det r ▸ p⟩
/-- A DAY. After any servers and blocks, one Sync on the true tables ends, and its end holds what day_exact lists. -/
theorem day_ends (g : StoredH o P Hs X au vr k G dg (capD P bt Λ) bs ms tr a) (l : c * P.E ≤ tip) (l' : min a.h (P.x tip * P.E) ≤ c * P.E)
    (nc : ∀ w l, a.seen[w]? = some l → dg l = dg (X.lists o P G bs w) → l = X.lists o P G bs w) :
    let R := RcH o P Hs X au vr k bs ms; let Run := X.Day o P Hs au vr G dg bt Λ c tr (X.indexH o P G dg k tip bs ms) a
    (∃ a', Run a') ∧ ∀ a', Run a' → (∀ x ∈ a'.S, R x) ∧
      (∀ m ∈ a'.dead, ∃ b ∈ bs, b.1 = m.1 ∧ (YH).hit m.2 (V b) = true) ∧ (∀ y ∈ X.got o P Hs au vr bs, X.rcvF o au vr (X.hed o y.1) y.2 ⊆ a'.S) ∧ baseH o P X au vr k bs ms ⊆ a'.S ∧
      (∀ x ∈ a'.S, bt x = false → ∀ b ∈ bs, (YH).hit x (V b) = true → (b.1, x) ∈ a'.dead ∧ (YH).next x (V b) ⊆ a'.S) ∧
      ((∀ x, R x → bt x = true → ∀ b ∈ bs, (YH).hit x (V b) = true → (filed P b).head? = some (X.wordF o P Hs x (b.1 / P.E)) ∧
        (.own (X.hed o b) ∈ baseH o P X au vr k bs ms ∨ ∃ t y, R (.hld t y) ∧ bt (.hld t y) = false ∧ (YH).hit (.hld t y) (V b) = true)) →
        ∀ x, R x → x ∈ a'.S ∧ ∀ b ∈ bs, (YH).hit x (V b) = true → (b.1, x) ∈ a'.dead) :=
  let ⟨a', e, p⟩ := day_exact on nd G0 al T g l l' nc; ⟨⟨a', .of e⟩, fun _ r => (Day.of e).det r ▸ p⟩
/-- The end of a day holds all of Φ. -/
theorem day_phi (g : StoredH o P Hs X au vr k G dg (capD P bt Λ) bs ms tr a) (l : c * P.E ≤ tip) (l' : min a.h (P.x tip * P.E) ≤ c * P.E)
    (nc : ∀ w l, a.seen[w]? = some l → dg l = dg (X.lists o P G bs w) → l = X.lists o P G bs w) {a'}
    (r : X.Day o P Hs au vr G dg bt Λ c tr (X.indexH o P G dg k tip bs ms) a a') {x} (p : X.Phi o P Hs au vr bt k bs ms x) : x ∈ a'.S := by
  obtain ⟨_, _, h1, h2, h3, _⟩ := (day_ends on nd G0 al T g l l' nc).2 a' r
  induction p with
  | got m u => exact h1 _ m u
  | base m => exact h2 m
  | own _ n m v u ih => exact (h3 _ ih n _ m v).2 u
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.session_ends
#print axioms LedgerRules.ChainCircuits.FeePay.day_ends
#print axioms LedgerRules.ChainCircuits.FeePay.day_phi
