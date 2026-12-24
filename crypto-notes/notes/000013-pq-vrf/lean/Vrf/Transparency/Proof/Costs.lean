import Vrf.Transparency.Proof.Twin
/-! # Calls with weights -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk
variable {Q Q' α β σ M : Type} {R : Q → Type} {R' : Q' → Type}

/-- On each path the calls weigh at most `n`. -/
def Costs (w : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Costs w (k b) n
  | .ask x k, n => w x ≤ n ∧ ∀ r, Costs w (k r) (n - w x)
namespace Costs
variable {w w₂ : Q → ℕ} {w' : Q' → ℕ} {p : Prog Q R α} {n m : ℕ}
theorem iff {o : Q → Bool} : Costs (fun x => (o x).toNat) p n ↔ Law.Calls o p n := by
  induction p generalizing n with
  | ret a => rfl
  | draw l k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem mono (h : Costs w p n) (hw : ∀ x, w₂ x ≤ w x) (l : n ≤ m) : Costs w₂ p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw l' k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨(hw x).trans (h.1.trans l), fun r => ih r (h.2 r) (by have := hw x; omega)⟩
theorem le (h : Costs w p n) (l : n ≤ m) : Costs w p m := h.mono (fun _ => le_rfl) l
theorem zero (p : Prog Q R α) (h : ∀ x, w x = 0) (n : ℕ) : Costs w p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l' k ih => exact fun b _ => ih b _
  | ask x k ih => exact ⟨by simp [h], fun r => ih r _⟩
theorem add (h : Costs w p n) (h' : Costs w₂ p m) : Costs (fun x => w x + w₂ x) p (n + m) := by
  induction p generalizing n m with
  | ret a => trivial
  | draw l' k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact ⟨add_le_add h.1 h'.1, fun r => (ih r (h.2 r) (h'.2 r)).le (by have := h.1; have := h'.1; simp only; omega)⟩
theorem mul (c : ℕ) (h : Costs w p n) : Costs (fun x => c * w x) p (c * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw l' k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨Nat.mul_le_mul_left c h.1, fun r => (ih r (h.2 r)).le (Nat.mul_sub c ..).le⟩
theorem bind_leaves {A : α → Prop} {f : α → Prog Q R β} (h : Costs w p n) (a : Leaves A p) (h' : ∀ a, A a → Costs w (f a) m) :
    Costs w (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret x => exact (h' x a).le (Nat.le_add_left ..)
  | draw l' k ih => exact fun b hb => ih b (h b hb) (a b)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r) (a r)).le (by have := h.1; omega)⟩
theorem bind {f : α → Prog Q R β} (h : Costs w p n) (h' : ∀ a, Costs w (f a) m) : Costs w (p >>= f) (n + m) :=
  h.bind_leaves (Hop.leaves_true p) fun a _ => h' a
theorem map (f : α → β) (h : Costs w p n) : Costs w (f <$> p) n := h.bind (m := 0) fun _ => trivial
theorem pure (a : α) : Costs w (pure a : Prog Q R α) n := trivial
theorem call {x : Q} (h : w x ≤ n) : Costs w (call x : Prog Q R _) n := ⟨h, fun _ => trivial⟩
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hp : Costs w p n) (hh : ∀ x s, Costs w' (h x s) (w x)) (s : σ) :
    Costs w' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw l' k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact ((hh x s).bind fun r => ih r.1 (hp.2 _) r.2).le (by have := hp.1; omega)
theorem via {h : (x : Q) → Prog Q' R' (R x)} (hp : Costs w p n) (hh : ∀ x, Costs w' (h x) (w x)) : Costs w' (p.via h) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l' k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact ((hh x).bind fun r => ih r (hp.2 _)).le (by have := hp.1; omega)
/-- At most `n` calls, each of weight `c`. -/
theorem of_calls (c : ℕ) (h : Law.Calls (fun _ => true) p n) : Costs (fun _ => c) p (c * n) := by simpa using (iff.2 h).mul c
/-- A host whose steps are also paid from a store `μ` that the order of calls runs down. -/
theorem serve_keeps {O : Order R M} {Post : α → M → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : M → σ → Prop} {μ : M → ℕ}
    (step : ∀ x m s, O.ok x m → Inv m s → Leaves (fun r => Inv (O.next x m r.1) r.2) (h x s) ∧
      ∃ c d, Costs w' (h x s) c ∧ (∀ r, μ (O.next x m r) ≤ d) ∧ c + d ≤ w x + μ m)
    (hp : Costs w p n) {m : M} (ho : O.Keeps Post p m) {s : σ} (i : Inv m s) : Costs w' (p.serve h s) (n + μ m) := by
  induction p generalizing n m s with
  | ret a => trivial
  | draw l' k ih => exact fun b hb => ih b (hp b hb) (ho b) i
  | ask x k ih =>
    obtain ⟨l, c, d, hc, hd, e⟩ := step x m s ho.1 i
    exact (hc.bind_leaves l fun r a => (ih r.1 (hp.2 _) (ho.2 _) a).le (Nat.add_le_add_left (hd _) _)).le (by have := hp.1; omega)
end Costs
end Vrf.Transparency
