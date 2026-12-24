import Vrf.Symmetric.AesSum.Proof.Close
import Vrf.Symmetric.AesMode.Proof.Cost
import Vrf.Qrom.Hide
import Vrf.Qrom.Until
import Vrf.Qrom.Proof.Normal.Base
import Quantum.Witness.GroverMat
/-! # The premises hold together: an ideal cipher on 128 bits, with classical and quantum attackers -/
noncomputable section
namespace Vrf.Symmetric.AesSum.Witness
open Classical Common Vrf.Core Function Setting
open scoped ENNReal

abbrev Bits (n : ℕ) := Fin (n + 1) → ZMod 2
/-- An ideal cipher, called in both directions. The seed is the block c. -/
@[reducible] def idealOn (K X In : Type) [Fintype K] [Nonempty K] [Fintype X] [AddCommGroup X] (xor : ∀ x : X, x + x = 0)
    (one : X) (step : one ≠ 0) : Setting where
  Q := K × Bool × X
  R _ := X
  Ω := K → Equiv.Perm X
  K := K
  X := X
  Seed := X
  In := In
  xor := xor
  τ := unif _
  tab E x := Core.both (E x.1) x.2
  enc k x := call (k, true, x)
  base s := pure s
  one := one
  step := step
  plain := ⟨fun _ _ _ => trivial, fun _ => trivial⟩
/-- Keys and blocks of n + 1 bits. -/
abbrev idealAes (n : ℕ) (In : Type) : Setting :=
  idealOn (Bits n) (Bits n) In (fun x => funext fun i => CharTwo.add_self_eq_zero (x i)) 1 one_ne_zero
instance : Nonempty Setting := ⟨idealAes 0 Unit⟩
instance (C : Setting) [Nonempty C.In] : Nonempty (C.Sys.Player C.Word) := ⟨fun _ => pure ([], Classical.arbitrary _, [])⟩
instance (C : Setting) : Nonempty (C.values.Player Prop) := ⟨fun _ => pure True⟩

/-- With u calls of the ideal cipher, the advantage against it as a permutation is at most u over the number of keys. The
calls may also be quantum: q queries in d layers, each of j calls. Calls of the permutation and of the hash are free. -/
def IdealPrp : Prop := ∀ (K X In : Type) [Fintype K] [Nonempty K] [Fintype X] [AddCommGroup X] xor one step,
  let C := idealOn K X In xor one step; ∀ D : C.Below Prop,
  (∀ u, Law.Calls (onBelow Sum.isLeft) D u → |prp C.world C.aes D| ≤ u / Fintype.card K) ∧
  ∀ j q d u, Qrom.Counted Qrom.all (onBelow Sum.isLeft) j q d u D →
    |prp C.world C.aes D| ≤ u / Fintype.card K + 2 * √(j * q * d / Fintype.card K) ∧
    |prp C.world C.aes D| ≤ √(work (j * q) d u / Fintype.card K)
/-- Theorem 4 for an ideal cipher: u calls of the cipher and m listed keys. -/
def IdealListing : Prop := ∀ In (A : (idealAes 127 In).Sys.Player (idealAes 127 In).Word) h n g g' (q u m : ℕ),
  (idealAes 127 In).Budget A h n g g' → (∀ pk, Law.Calls (idealAes 127 In).ciphers (A pk) u) →
  (∀ pk, Leaves (·.1.length ≤ m) (A pk)) → n ≤ 2 ^ 64 → h + n + 1 ≤ q → g + g' ≤ q → q ≤ 2 ^ 126 →
  (idealAes 127 In).Sys.chance (idealAes 127 In).world (idealAes 127 In).lists A ≤ (u + 3 * m + 1 + 10 * q) / 2 ^ 128
/-- One query of the hash in superposition over four inputs, and then one request. -/
def peer : Quantum.Attacker (idealAes 127 (Fin 4)).PK _ (Two (idealAes 127 (Fin 4)).Ans (idealAes 127 (Fin 4)).values.Reply) Prop :=
  ⟨Quantum.Wit.one 4, Quantum.Wit.first 4, fun pk =>
    .layer {0} (fun x => .ask (.inl (.inr (pk, x))) fun e => .ret (e.1 0)) (.ask (.inr (.output 0)) fun v => .ret (v = some 0))⟩
/-- It meets the premises of the quantum bound at 128 bits, where the bound stays below 1 up to the largest work. -/
def QuantumMet : Prop := (idealAes 127 (Fin 4)).Meets peer.shadow 1 1 0 1 ∧ Fintype.card (idealAes 127 (Fin 4)).X = 2 ^ 128 ∧
  work 1 1 (0 + 1 + 1) ≤ 2 ^ 128 / 16 ∧ (3 * (2 ^ 128 / 16) / 2 ^ 128 + 1 / 2 ^ 54 : ℝ) < 1 / 5
/-- Each classical program with h hashes and n requests meets them with no quantum query. -/
def ClassicalMet : Prop := ∀ (C : Setting) (A : C.values.Player Prop) h n, (∀ pk, Law.Calls C.hashes (A pk) h) →
  (∀ pk, Law.Calls C.requests (A pk) n) → C.Meets A 0 0 h n

theorem fixed_served {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {G : (x : Q') → R' x} {g : (x : Q) → R x}
    {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ} (h : ∀ x, fixed G (H x s) = .pure (g x, s)) (p : Prog Q R α) :
    fixed G (p.serve H s) = (fixed g p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw d k ih => exact (congrArg d.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (Hop.fixed_bind G (H x s) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem idealPrp : IdealPrp := by
  intro K X In _ _ _ _ xor one step C D
  have K0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  let host : (x : C.Call ⊕ C.X) → Equiv.Perm X → Prog C.Call C.Ans (C.Boxed x × Equiv.Perm X)
    | .inl y, π => (·, π) <$> call y
    | .inr x, π => pure (π x, π)
  let host' : (x : C.Call ⊕ C.X) → K × Equiv.Perm X → Prog C.Call C.Ans (C.Boxed x × K × Equiv.Perm X)
    | .inl (.inl c), u => (·, u) <$> if c.1 = u.1 then pure (Core.both u.2 c.2) else call (R := C.Ans) (.inl c)
    | .inl (.inr z), u => (·, u) <$> call (R := C.Ans) (.inr z)
    | .inr x, u => pure (u.2 x, u)
  let hit (u : K × Equiv.Perm X) (x : C.Call ⊕ C.X) : Prog C.Call C.Ans Prop := pure (∃ c, x = .inl (.inl (u.1, c)))
  let G : Qrom.Games C.Boxed C.Ans := ⟨K × Equiv.Perm X, do pure (← sample (unif K), ← sample (unif (Equiv.Perm X))),
    fun b x u => if b then host' x u else (fun r => (r.1, u.1, r.2)) <$> host x u.2, hit⟩
  have tab : Quantum.Tabled C.world Qrom.all := Qrom.Normal.tabled_beside (Qrom.hides.2.2 _ _ _ _ fun x s _ => ⟨_, rfl⟩) _
  have hid : G.Hidden C.world Qrom.all (onBelow Sum.isLeft) (1 / Fintype.card K) :=
    Qrom.hidden.1 _ _ _ _ _ _ _ (unif K) (sample (unif _)) host host' hit _ _ _ (by positivity) tab fun g π x _ o => by
      rcases x with (c | z) | x
      swap; · exact nomatch o
      swap; · exact nomatch o
      refine (mean_mono (g' := fun k => ind (k = c.1)) _ fun k _ => ?_).trans (le_of_eq ?_)
      · rw [← mean_ind_true]
        exact (mean_pure _ _).le.trans (ind_mono fun ⟨_, e⟩ => by cases e; rfl)
      · rw [mean_ind_eq, unif_apply, one_div, ENNReal.ofReal_inv_of_pos K0, ENNReal.ofReal_natCast]
  have ok : G.Ok Qrom.all (onBelow Sum.isLeft) := by
    refine ⟨?_, fun _ _ => trivial, ?_⟩
    · rintro (_ | _) ((c | z) | x) u -
      exacts [⟨call (R := C.Ans) (.inl c), fun _ => trivial, rfl⟩, ⟨call (R := C.Ans) (.inr z), fun _ => trivial, rfl⟩,
        ⟨pure (u.2 x), trivial, rfl⟩, ⟨_, by split; exacts [trivial, fun _ => trivial], rfl⟩,
        ⟨call (R := C.Ans) (.inr z), fun _ => trivial, rfl⟩, ⟨pure (u.2 x), trivial, rfl⟩]
    · rintro g ((c | z) | x) u h
      · have : c.1 ≠ u.1 := fun e => h.elim (fun h => h.2 rfl) fun h => by
          have : (∃ c', Sum.inl (β := C.X) (Sum.inl (β := C.PK × C.In) c) = .inl (.inl (u.1, c'))) ∈ (PMF.pure False).support :=
            h ▸ (PMF.mem_support_pure_iff _ _).2 rfl
          exact ((PMF.mem_support_pure_iff _ _).1 this).mp ⟨c.2, by rw [← e]⟩
        simp only [G, host', if_true, if_neg this]; rfl
      all_goals rfl
  have ev : G.event C.world Qrom.all D = 0 := by
    refine (Qrom.tabled_eq tab (p' := pure False) fun g => ?_).trans
      (by rw [Env.Pr, Env.law_pure]; simp)
    simp only [G, Hop.fixed_bind, fixed_sample, mean_bind, Hop.fixed_pure, mean_pure]
    refine mean_congr _ (g' := fun _ => ind False) (fun k _ => ?_) |>.trans (mean_const _ _)
    refine mean_congr _ (g' := fun _ => ind False) (fun π _ => ?_) |>.trans (mean_const _ _)
    rw [fixed_served (g := both g π) (by rintro (y | x) <;> exact congrArg PMF.pure (by simp [both])), mean_map]
    exact mean_const _ (ind False)
  have ideal : G.chance C.world false D (fun a _ => pure a) = C.world.Pr (ideal D) := Qrom.tabled_eq tab fun g => by
    simp only [G, fixed_ideal, Hop.fixed_bind, fixed_sample, mean_bind, Hop.fixed_pure, mean_pure]
    refine Eq.trans (mean_congr _ fun k _ => ?_) (mean_const (unif K) _)
    refine mean_congr _ fun π _ => ?_
    rw [fixed_served (g := both g π) (by rintro (y | x) <;> rfl), mean_map]
  have real : G.chance C.world true D (fun a _ => pure a) = C.world.Pr (real D) := by
    have e (g) : mean C.τ (fun E => mean (fixed (both (C.tab E) g) (do
        let r ← D.serve (G.host true) (← G.start); pure r.1)) ind) =
        mean C.τ fun E => mean (fixed (both (C.tab E) g) (real D)) ind := by
      simp only [G, fixed_real, Hop.fixed_bind, fixed_sample, mean_bind, Hop.fixed_pure, mean_pure]
      rw [mean_comm, mean_comm C.τ]
      refine mean_congr _ fun k _ => (mean_comm _ _ _).trans (Eq.trans ?_ (mean_update k _).symm)
      refine mean_congr _ fun π _ => mean_congr _ fun E _ => ?_
      rw [fixed_served (g := both (both (C.tab (update E k π)) g) π) ?_, mean_map]
      · exact congrArg (fun f : X → X => mean (fixed (both _ f : (x : C.Call ⊕ C.X) → C.Boxed x) D) ind)
          (show ⇑π = update E k π k by rw [update_self])
      · rintro ((c | z) | x)
        · by_cases h : c.1 = k
          · simp only [host', if_true, h, both]
            exact congrArg (fun f => PMF.pure (Core.both f c.2, k, π)) (by rw [h, update_self])
          · simp only [host', if_true, h, if_false, both]
            exact congrArg (fun f => PMF.pure (Core.both f c.2, k, π)) (update_of_ne h ..).symm
        all_goals rfl
    refine congrArg ENNReal.toReal (le_antisymm ?_ ?_) <;> rw [← mean_ind_true, ← mean_ind_true] <;>
      exact (AesMode.transfer_mean _ _ _ _ _ _ _ 0 fun g => by rw [e, add_zero]).trans (add_zero _).le
  have main j q d u (h : Qrom.Counted Qrom.all (onBelow Sum.isLeft) j q d u D) :=
    Qrom.hides.1 _ _ _ _ _ G C.world D (fun a _ => pure a) _ _ j q d u _ (by positivity) tab ok hid h
  simp only [ev, ideal, real, ← prp_eq, add_zero, mul_one_div, Quantum.Textbook.Close] at main
  refine ⟨fun u h => ?_, fun j q d u h => ⟨(main j q d u h).1.1.trans_eq (add_comm ..), (main j q d u h).2⟩⟩
  simpa using (main 0 0 0 u ((Qrom.counting.2.1 _ _ _ D _ _).1 u h)).1.1
theorem idealListing : IdealListing := by
  intro In A h n g g' q u m B hu hm hn hq hg hq'
  have a := listing128 _ A h n g g' q B (by simp) (by simp) hn hq hg hq'
  have b := (idealPrp (Bits 127) (Bits 127) In _ _ _ _).1 _ (listerCalls (idealAes 127 In) A h n u m 1 B.hash B.ask hu hm (fun _ _ => ⟨le_rfl, fun _ => trivial⟩)
    fun _ => trivial).2.2
  rw [show (Fintype.card (Bits 127) : ℝ) = 2 ^ 128 by simp; norm_num] at b
  push_cast at b
  linarith [le_abs_self (prp (idealAes 127 In).world (idealAes 127 In).aes ((idealAes 127 In).lister.run A ()))]
theorem quantumMet : QuantumMet := by
  have caps : peer.Caps Sum.isLeft 1 1 1 0 := ⟨Quantum.Wit.mass_first (by norm_num), fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl, le_rfl, fun _ => trivial⟩⟩
  refine ⟨(tellerLifts _ peer 1 1 0 1 0 caps (fun pk => ?_) fun _ => trivial).1, by simp, ?_, by norm_num⟩
  · refine Quantum.calls_shadow_skel (caps.2 pk) (fun f hf => ?_) ⟨le_rfl, fun _ => trivial⟩ _
    rcases f with _ | _ | ⟨(x | x) | x, k⟩
    exacts [trivial, hf.elim, ⟨le_rfl, fun r => by have := hf.2.2 r; cases e : k r <;> simp_all [Law.Plain, Law.Calls]⟩,
      ⟨le_rfl, fun r => by have := hf.2.2 r; cases e : k r <;> simp_all [Law.Plain, Law.Calls]⟩, nomatch hf.1]
  have : √(0 + 1 + 1 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)
  rw [work, one_mul, Real.sqrt_one]
  exact (pow_le_pow_left₀ (by positivity) (show _ ≤ (4 : ℝ) by linarith) 2).trans (by norm_num)
theorem classicalMet : ClassicalMet := fun C A h n hh hn => ⟨fun pk =>
  ((Qrom.counting.2.1 _ _ _ (A pk) _ _).2 _ _ _ _ ((Qrom.counting.2.1 _ _ _ (A pk) _ _).1 h (hh pk))).1 _ _ _ _
    zero_le_one le_rfl le_rfl le_rfl, hn⟩
end Vrf.Symmetric.AesSum.Witness
