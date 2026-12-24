import Vrf.Math.Worst
import Vrf.Math.SteadyLaws
/-! # Tools for the game after step 6: a chance for each message, first calls of random oracles, and zero counts -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Vrf.Math Function
open scoped ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Each marked call breaks the invariant with a chance c at most, and no other call breaks it. -/
theorem worst_calls {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop} {o : Q → Bool} {c : ℝ≥0∞}
    (step : ∀ x s, Inv s → worst (h x s) (fun r => ind (¬ Inv r.2)) ≤ (o x).toNat * c) {p : Prog Q R α} {N : ℕ}
    (hp : Law.Calls o p N) {s : σ} (hs : Inv s) : worst (p.serve h s) (fun r => ind (¬ Inv r.2)) ≤ N * c := by
  induction p generalizing N s with
  | ret a => exact (ind_neg (not_not.2 hs)).trans_le zero_le
  | draw p k ih => exact mean_le _ fun b hb => ih b (hp b hb) hs
  | ask x k ih =>
    refine (worst_bind _ _ _).trans_le ((worst_mono (g' := fun r => ind (¬ Inv r.2) + (N - (o x).toNat : ℕ) * c) fun r _ => ?_).trans
      ((worst_add ..).trans ((add_le_add (step x s hs) (worst_le fun _ _ => le_rfl)).trans_eq ?_)))
    · by_cases e : Inv r.2
      · exact (ih r.1 (hp.2 r.1) e).trans le_add_self
      · rw [ind_pos e]; exact (worst_le fun _ _ => ind_le_one _).trans le_self_add
    · rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]
theorem mean_law_bind (E : Env Q R) (p : Prog Q R α) (f : α → Prog Q R β) (φ : β → ℝ≥0∞) :
    mean (E.law (p >>= f)) φ ≤ mean (E.law p) fun a => worst (f a) φ := by
  simp only [Env.mean_law, mean_lawWith_seq]
  exact mean_mono _ fun s _ => mean_mono _ fun r _ => mean_le_worst _ _ _ _
theorem can_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (hh : ∀ x s r, I s → Can (h x s) r → I r.2)
    {p : Prog Q R α} {s : σ} (hs : I s) {r} (c : Can (p.serve h s) r) : I r.2 := by
  induction p generalizing s with
  | ret a => obtain rfl : (a, s) = r := c; exact hs
  | draw p k ih => obtain ⟨b, c⟩ := c; exact ih b hs c
  | ask x k ih => obtain ⟨u, c, c'⟩ := can_bind.1 c; exact ih u.1 (hh x s u hs c) c'
theorem can_of_fixed {g : (x : Q) → R x} {p : Prog Q R α} {a : α} (h : a ∈ (fixed g p).support) : Can p a := by
  induction p with
  | ret a => exact Eq.symm (by simpa [fixed] using h)
  | draw p k ih => obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ⟨b, ih b h⟩
  | ask x k ih => exact ⟨_, ih _ h⟩

/-- First calls at distinct points are independent draws. -/
theorem lazy_each {Y : Type} (ν : PMF Y) {n : ℕ} {pt : Fin n → Q} (inj : Injective pt) (k : (Fin n → Y) → Prog Q (fun _ => Y) α)
    (T : Q → Option Y) (new : ∀ i, T (pt i) = none) (L : (Fin n → Y) → PMF α)
    (h : ∀ v T', (∀ z, (∀ i, pt i ≠ z) → T' z = T z) → lazy (fun _ => ν) (k v) T' = L v) :
    lazy (fun _ => ν) (each n (fun i => call (pt i)) >>= k) T = (each n fun _ => ν).bind L := by
  induction n generalizing T with
  | zero => exact (h _ T fun _ _ => rfl).trans (PMF.pure_bind _ L).symm
  | succ n ih =>
    simp only [each_succ, bind_assoc, pure_bind]
    show lazy _ (.ask (pt 0) _) T = _
    rw [lazy, new 0]
    refine Eq.trans (congrArg ν.bind (funext fun a => ih (inj.comp (Fin.succ_injective n)) (fun v => k (Fin.cons a v)) _
      (fun i => (update_of_ne (inj.ne (Fin.succ_ne_zero i)) ..).trans (new _)) (fun v => L (Fin.cons a v)) fun v T' e =>
        h _ T' fun z hz => by rw [e z fun i => hz _, update_of_ne (hz 0).symm])) ?_
    show _ = (ν.bind fun a => (each n fun _ => ν).bind fun v => PMF.pure (Fin.cons a v : Fin (n + 1) → Y)).bind L
    simp only [PMF.bind_bind, PMF.pure_bind]

theorem spends_zero {o : Q → Bool} {p : Prog Q R α} {P : α → ℕ → Prop} (h : p.Calls o 0) (hP : ∀ a, Can p a → P a 0) :
    Law.Spends o p 0 P := by
  induction p with
  | ret a => exact hP a rfl
  | draw p k ih => exact fun b _ => ih b (h b) fun a c => hP a ⟨b, c⟩
  | ask x k ih => exact ⟨h.1, fun r => by rw [Nat.zero_sub]; exact ih r (by simpa using h.2 r) fun a c => hP a ⟨r, c⟩⟩
theorem own_zero {o : Q → Bool} {m : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, ¬ o x → (h x s).Calls m 0)
    (p : Prog Q R α) (s : σ) : Law.Own o m h p s 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b s
  | ask x k ih =>
    show if _ then _ else _
    split_ifs with e
    exacts [fun r => ih r s, spends_zero (hh x s e) fun r _ => ih r.1 r.2]
end Vrf.Lattice.Altered
