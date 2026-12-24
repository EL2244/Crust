import Vrf.Core.Witness.Unique
/-! # The table: seeds of inputs that are not open stay hidden -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins
open scoped ENNReal
variable {N : ℕ} {K C Y α : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]

abbrev Log (N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] := (user N K C Y).Log
abbrev Seen (l : Log N K C Y) (x : Fin N) : Prop := (user N K C Y).Opened (System.acts l) (0, x)
variable (c : Fin N → C) (T : Fin 1 × Fin N → Y) (g : (z : Point N K C) → Answer N K C Y z)
/-- The oracles, tied to seeds and outputs at all inputs if `b` holds, and else at those in `O`. -/
def orc (b : Bool) (O : Fin N → Prop) (s : Fin N → K) (z : Point N K C) : Answer N K C Y z :=
  (tied N K C Y (c, s) z).elim (g z) fun u => if b ∨ O u.1 then u.2 (T (0, u.1)) else g z
def said (s : Fin N → K) : (a : (user N K C Y).Act) → (user N K C Y).Ans a | .prove _ x _ => (some (s x), ()) | .corrupt _ => some s
def world (b : Bool) (s : Fin N → K) : (x : Point N K C ⊕ (user N K C Y).Ask) → Log N K C Y →
    Two (Answer N K C Y) (user N K C Y).Reply x × Log N K C Y
  | .inl z, l => (orc c T g b (Seen l) s z, l)
  | .inr (.output e), l => (some (T e), ⟨.output e, some (T e)⟩ :: l)
  | .inr (.act a), l => (said s a, ⟨.act a, said s a⟩ :: l)
  | .inr (.peek p), _ => p.elim
def val (b : Bool) (s : Fin N → K) (p : Prog _ (Two (Answer N K C Y) (user N K C Y).Reply) α) (l : Log N K C Y)
    (F : α × Log N K C Y → ℝ≥0∞) : ℝ≥0∞ := mean (lawWith (fun x l => .pure (world c T g b s x l)) p l) F
theorem val_ask (b s x k l) (F : α × Log N K C Y → ℝ≥0∞) :
    val c T g b s (.ask x k) l F = val c T g b s (k (world c T g b s x l).1) (world c T g b s x l).2 F :=
  (mean_bind ..).trans (mean_pure ..)
def spot : Point N K C → Fin N × K | .inl z => z | .inr z => (z.1.2, z.2)
theorem orc_at (b : Bool) (O : Fin N → Prop) (s₀ s : Fin N → K) (z : Point N K C) (h : ¬ (b ∧ ¬ O (spot z).1 ∧ s (spot z).1 = (spot z).2)) :
    orc c T g b O (merge O s₀ s) z = orc c T g false O s₀ z := by
  rcases z with ⟨x, k⟩ | ⟨⟨c', x⟩, k⟩ <;> simp only [orc, tied, merge, spot] at h ⊢ <;> by_cases o : O x <;> simp only [o, if_true, if_false]
  · split_ifs <;> simp [o]
  · split_ifs <;> simp_all
  · split_ifs <;> simp [o]
  · split_ifs <;> simp_all
theorem acts_said (s a) (l : Log N K C Y) : System.acts (⟨.act a, said s a⟩ :: l) = (a, true) :: System.acts l := by cases a <;> rfl
theorem said_merge (s₁ s s' a) (l : Log N K C Y) : said (merge (Seen (⟨.act a, said s' a⟩ :: l)) s₁ s) a = said s₁ a := by
  rcases a with ⟨i, x, a⟩ | i <;> obtain rfl : i = 0 := Subsingleton.elim _ _
  · exact congrArg (fun k => (some k, ())) (if_pos ⟨_, List.suffix_rfl, .inr ⟨x, a, .head _, .inl rfl⟩⟩)
  · exact congrArg some (funext fun x => if_pos ⟨_, List.suffix_rfl, .inl ⟨_, List.suffix_rfl, trivial⟩⟩)
theorem guess_le (x : Fin N) (k : K) : mean (unif (Fin N → K)) (fun s => ind (s x = k)) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  rw [redraw x, mean_comm]
  refine mean_le _ fun s _ => (mean_ind_mono _ fun a _ i => ?_).trans ((mean_ind_eq _ k).trans (unif_apply _)).le
  simpa [update_apply] using i
theorem hop (b : Bool) {F F' : (Fin N → K) → α × Log N K C Y → ℝ≥0∞} {ε : ℝ≥0∞} (h1 : ∀ s r, F s r ≤ 1) (h1' : ∀ s r, F' s r ≤ 1)
    (base : ∀ r s₀, mean (unif _) (fun s => F (merge (Seen r.2) s₀ s) r) ≤ mean (unif _) (fun s => F' (merge (Seen r.2) s₀ s) r) + ε)
    {p : Prog _ (Two (Answer N K C Y) (user N K C Y).Reply) α} {q : ℕ} (hp : Law.Calls Sum.isLeft p q) (l s₀) :
    mean (unif _) (fun s => val c T g b (merge (Seen l) s₀ s) p l (F (merge (Seen l) s₀ s))) ≤
      mean (unif _) (fun s => val c T g (!b) (merge (Seen l) s₀ s) p l (F' (merge (Seen l) s₀ s))) + ε + q * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  induction p generalizing q l s₀ with
  | ret a => simp only [val, lawWith, mean_pure]; exact (base (a, l) s₀).trans le_self_add
  | draw d k ih =>
    simp only [val, lawWith, mean_bind]
    rw [mean_comm, mean_comm (unif _) d, ← mean_add_const, ← mean_add_const]
    exact mean_mono _ fun a ha => ih a (hp a ha) l s₀
  | ask x k ih =>
    simp only [val_ask]
    rcases x with z | e | a | p
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp.1
      have := ih (orc c T g false (Seen l) s₀ z) (hp.2 _) l s₀
      have bad := guess_le (spot z).1 (spot z).2
      have near (b) (F : (Fin N → K) → α × Log N K C Y → ℝ≥0∞) (h1 : ∀ s r, F s r ≤ 1) (s) :
          let v r := val c T g b (merge (Seen l) s₀ s) (k r) l (F (merge (Seen l) s₀ s))
          let r := orc c T g b (Seen l) (merge (Seen l) s₀ s) z; let r₀ := orc c T g false (Seen l) s₀ z
          let e := ind b * ind (s (spot z).1 = (spot z).2); v r ≤ v r₀ + e ∧ v r₀ ≤ v r + e := by
        intro v r r₀ e
        by_cases h : b ∧ ¬ Seen l (spot z).1 ∧ s (spot z).1 = (spot z).2
        · have : e = 1 := by simp [e, h.1, h.2.2]
          exact ⟨(mean_le_one _ (h1 _)).trans (this ▸ le_add_self), (mean_le_one _ (h1 _)).trans (this ▸ le_add_self)⟩
        · rw [show r = r₀ from orc_at c T g b _ s₀ s z h]; exact ⟨le_self_add, le_self_add⟩
      refine (mean_mono _ fun s _ => (near b F h1 s).1).trans ?_
      rw [mean_add, mean_mul]
      refine (add_le_add (this.trans (add_le_add_left (add_le_add_left (mean_mono _ fun s _ => (near (!b) F' h1' s).2) _) _))
        (mul_le_mul_right bad _)).trans ?_
      rw [mean_add, mean_mul]
      refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_right (mul_le_mul_right bad _) _) _) _) _).trans (le_of_eq ?_)
      cases b <;> simp [world, add_mul] <;> ring
    · exact ih _ (hp.2 _) (⟨.output e, some (T e)⟩ :: l) s₀
    · let O' := Seen (⟨.act a, said s₀ a⟩ :: l)
      have o (s) : Seen (⟨.act a, said s a⟩ :: l) = O' := funext fun x =>
        congrArg (System.Opened · _) ((acts_said s a l).trans (acts_said s₀ a l).symm)
      have m (t s) : merge (Seen l) s₀ (merge O' t s) = merge O' (merge (Seen l) s₀ t) s := funext fun x => by
        have : Seen l x → O' x := fun ⟨l', h, u⟩ => ⟨l', by rw [acts_said]; exact h.trans (List.suffix_cons _ _), u⟩
        simp only [merge]; split_ifs <;> simp_all
      rw [mix O', mix O' fun s => val c T g (!b) _ _ _ _, ← mean_add_const, ← mean_add_const]
      refine mean_mono _ fun t _ => ?_
      have := ih (said (merge (Seen l) s₀ t) a) (hp.2 _) (⟨.act a, said (merge (Seen l) s₀ t) a⟩ :: l) (merge (Seen l) s₀ t)
      simp only [m, world, O', said_merge]
      rwa [o] at this
    · exact p.elim
end Vrf.Core.Table
