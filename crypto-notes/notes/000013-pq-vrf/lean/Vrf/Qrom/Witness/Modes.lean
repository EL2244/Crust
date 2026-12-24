import Vrf.Qrom.Proof.Modes.Numbers
import Vrf.Qrom.Proof.Counted.Closed
/-! # Witnesses for the keyed modes. ModesNeeds.lean holds further controls. -/
noncomputable section
set_option exponentiation.threshold 512
namespace Vrf.Qrom.Modes.Witness
open Classical Common Quantum Vrf.Core Function
open scoped ENNReal

abbrev Bits (n : ℕ) := Fin n → ZMod 2
/-- Bit strings meet the premises of `Ascon` and `Aes`, also in one family. -/
def Sized : Prop := Fintype.card (Bits 128) = 2 ^ 128 ∧ Fintype.card (Bits 192) = 2 ^ 192 ∧ Fintype.card (Bits 320) = 2 ^ 320 ∧
  let M : Unit ⊕ Bits 192 → Type := Sum.elim (fun _ => Bits 320) fun _ => Bits 128
  ∃ (_ : ∀ k, Fintype (M k)) (_ : ∀ k, AddCommGroup (M k)), (∃ inn : Bits 128 →+ M (.inl ()), Injective inn) ∧
    ∃ e : Bits 192 ↪ Unit ⊕ Bits 192, Nonempty (∀ a, Bits 128 ≃+ M (e a))
/-- The value is under `2^-11` at work `2^100` and void at `2^124`. With a 128-bit `a` and `2^64` requests, `μ = 12` gives
under 1/6 at work `2^116`, where `μ = 2` is void from `2^86`. -/
def Values : Prop := page (2 ^ 100) < 1 / 2 ^ 11 ∧ 1 ≤ page (2 ^ 124) ∧
  √(8 * 12 * 2 ^ 116 / 2 ^ 128) + 2 ^ 128 * (2 ^ 116 / 2 ^ 128) ^ 13 + (2 ^ 116 / 2 ^ 128) ^ 2 + 3 * 2 ^ 64 * 12 / 2 ^ 128 +
    2 ^ 116 / 2 ^ 128 * ((2 ^ 64) ^ 2 / 2 ^ 128) + (2 ^ 64) ^ 3 / 2 ^ 256 < 1 / 6 ∧
  (1 : ℝ) ≤ 2 ^ 128 * (2 ^ 86 / 2 ^ 128) ^ 3
/-- `P(k) + k` on 16 blocks, with a hash that has one value. -/
def flat : Mode (fun _ : Unit => ZMod 16) (ZMod 16) Unit := ⟨fun _ => (), fun _ => id, fun _ => id, fun _ => injective_id, fun _ => injective_id⟩
abbrev none₀ : Empty → Type := fun _ => Unit
/-- One batch of two requests for one user, and the test that the answers agree. -/
def twice (x y : Fin 2) : Attacker Unit (Ask (fun _ : Unit => ZMod 16) Unit Empty (Fin 2) Empty) (Ask.Reply Unit none₀ none₀) Prop :=
  ⟨bare, fun _ => 1, fun _ => .ask (.eval 2 ![((), x), ((), y)]) fun r => .ret (∃ v, r = some v ∧ v 0 = v 1)⟩
/-- At two points the answers agree in the real game, and with chance 1/16 in the ideal one. A repeated point, or a batch
past `Q`, is refused in both games. -/
def Runs : Prop := let c Q b x y := chance flat (fun _ _ => ()) (fun _ => .pure ()) Q (fun _ => 0) b ((twice x y).shadow ()) (·.1)
  (∀ x y, (twice x y).Caps Ask.oracle 1 0 0 0 ∧ Law.Calls (!·.oracle) ((twice x y).shadow ()) 1) ∧ flat.Apart 0 ∧ flat.Close 1 ∧
  c 2 true 0 1 = 1 ∧ c 2 false 0 1 = 1 / 16 ∧ ∀ b, c 2 b 0 0 = 0 ∧ c 1 b 0 1 = 0
/-- The bound fails without the finder of twins. -/
def Twins : Prop := ¬ EachMode fun F Q μ N γ _ => F.Each Q (2 * μ / N) fun q d h b _ gap finds beside =>
  gap ≤ √(8 * μ * work q (max d b) h / N) + 3 * Q * μ / N + Q ^ 2 * γ + finds _ (F.Crowd (μ + 1)) + beside
/-- Two users may both ask at a home that they share, one user may not ask twice, and three users with one home are a triple. -/
def Homes : Prop := Allowed (fun _ : Fin 2 => ()) (0, ()) (1, ()) ∧ ¬ Allowed (fun _ : Fin 2 => ()) (0, ()) (0, ()) ∧
  ¬ Triple (fun _ : Fin 2 => ()) ∧ (pairs fun _ : Fin 2 => ()).card = 2 ∧ Triple fun _ : Fin 3 => ()
def Claim : Prop := Sized ∧ Values ∧ Runs ∧ Twins ∧ Homes

theorem sized : Sized := by
  refine ⟨by simp, by simp, by simp, fun | .inl _ => inferInstanceAs (Fintype (Bits 320)) | .inr _ => inferInstanceAs (Fintype (Bits 128)),
    fun | .inl _ => inferInstanceAs (AddCommGroup (Bits 320)) | .inr _ => inferInstanceAs (AddCommGroup (Bits 128)),
    ⟨(AddMonoidHom.mk' (fun (k : Bits 128) (i : Fin 320) => if h : i.1 < 128 then k ⟨i, h⟩ else 0) fun a b => ?_ : Bits 128 →+ Bits 320),
      fun a b e => funext fun i => ?_⟩, ⟨.inr, Sum.inr_injective⟩, ⟨fun _ => .refl (Bits 128)⟩⟩
  · funext i; by_cases h : i.1 < 128 <;> simp [h]
  · exact (dif_pos i.2).symm.trans ((congrFun e ⟨i.1, by omega⟩).trans (dif_pos i.2))
theorem values : Values := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [page, show (16 : ℝ) * 2 ^ 100 / 2 ^ 128 = (1 / 2 ^ 12) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]; norm_num
  · rw [page, show (16 : ℝ) * 2 ^ 124 / 2 ^ 128 = 1 by norm_num, Real.sqrt_one]; norm_num
  · have : √(8 * 12 * 2 ^ 116 / 2 ^ 128) < 2 / 13 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have b : (2 : ℝ) ^ 128 * (2 ^ 116 / 2 ^ 128) ^ 13 + (2 ^ 116 / 2 ^ 128) ^ 2 + 3 * 2 ^ 64 * 12 / 2 ^ 128 +
      2 ^ 116 / 2 ^ 128 * ((2 ^ 64) ^ 2 / 2 ^ 128) + (2 ^ 64) ^ 3 / 2 ^ 256 < 1 / 78 := by norm_num
    linarith
theorem goes : ¬ Refused (Hv := Unit) 2 (fun _ => 0) ![((), (0 : Fin 2)), ((), 1)] [] := by simp [Refused, Allowed]
theorem runs : Runs := by
  have tell (Q b x y) : chance flat (fun _ _ => ()) (fun _ => .pure ()) Q (fun _ => 0) b ((twice x y).shadow ()) (·.1) =
      (Common.mean (unif _) fun s => Common.mean (unif _) fun P => Common.mean (lawWith (ro (laws fun _ => .pure ()))
        ((front flat Q (fun _ => 0) (.eval 2 ![((), x), ((), y)]) []).serve (Keyed.host (RG := Side (Fin 2) Unit none₀) (fun _ (_ : Empty) => ()) b P s) [])
        fun _ => none) fun r => ind (∃ v, r.1.1.1 = some v ∧ v 0 = v 1)).toReal := by
    unfold chance Keyed.chance Core.mass Keyed.game
    rw [← mean_ind, mean_world]
    have e : ((twice x y).shadow ()).serve (front flat Q (fun _ => 0)) [] = (fun r => (∃ v, r.1 = some v ∧ v 0 = v 1, r.2)) <$>
      front flat Q (fun _ => 0) (.eval 2 ![((), x), ((), y)]) [] := rfl
    simp only [e, mean_lawWith_sample_seq, bind_pure_comp, mean_lawWith_map, Common.serve_map]
    congr!
  have no (Q b x y) (h : Refused (Hv := Unit) Q (fun _ => 0) ![((), x), ((), y)] []) :
      chance flat (fun _ _ => ()) (fun _ => .pure ()) Q (fun _ => 0) b ((twice x y).shadow ()) (·.1) = 0 := by
    simp only [tell, front_no flat Q (fun _ => 0) h]
    refine (congrArg _ ((Common.mean_congr _ (g' := fun _ => 0) fun s _ => (Common.mean_congr _ fun P _ => ?_).trans
      (Common.mean_const _ 0)).trans (Common.mean_const _ 0))).trans rfl
    exact (mean_pure _ _).trans (ind_neg nofun)
  have yes (b) (c : ℝ≥0∞) (h : ∀ P s (v : Fin 2 → Unit) t, Common.mean (lawWith (ro (laws (Z := Fin 2) (Hv := Unit) fun _ : Empty => .pure ()))
      (Keyed.host (RG := Side (Fin 2) Unit none₀) (fun _ (_ : Empty) => ()) b P s
        (.keyed 2 fun i => flat.req () (v i)) []) t) (fun r => ind (r.1.1 0 = r.1.1 1)) = c) :
      chance flat (fun _ _ => ()) (fun _ => .pure ()) 2 (fun _ => 0) b ((twice 0 1).shadow ()) (·.1) = c.toReal := by
    simp only [tell, front_yes flat 2 (fun _ => 0) goes, serve_seq, lifted_host, bind_map_left, mean_lawWith_seq]
    refine congrArg _ ((Common.mean_congr _ fun s _ => (Common.mean_congr _ fun P _ => (Common.mean_congr _ fun v _ => ?_).trans
      (Common.mean_const _ c)).trans (Common.mean_const _ c)).trans (Common.mean_const _ c))
    refine .trans ?_ (h P s v.1 v.2)
    refine (mean_lawWith_seq _ _ _ _ _).trans (congrArg _ (funext fun r => (mean_pure _ _).trans (ind_congr ?_)))
    exact ⟨fun ⟨_, e, u⟩ => by cases e; exact sigma_eq (M := fun _ : Unit => ZMod 16) (k := ()) u, fun u => ⟨_, rfl, congrArg (Sigma.mk ()) u⟩⟩
  refine ⟨fun _ _ => ⟨⟨mass_bare, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl, fun _ => trivial⟩, .inl fun _ => surjective_id, fun _ => mass_le_one _ _,
    (yes true 1 fun _ _ _ _ => (mean_pure _ _).trans (ind_pos rfl)).trans rfl,
    (yes false 16⁻¹ fun _ _ _ _ => ?_).trans (by simp), fun b => ⟨no _ _ _ _ (by simp [Refused, Allowed]), no _ _ _ _ (by simp [Refused, Allowed])⟩⟩
  refine (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_sample _ _ _ _).trans ?_)
  refine (mean_unif_congr (piFinTwoEquiv fun _ => ZMod 16) fun y => ind (y.1 = y.2)).trans ?_
  rw [mean_unif_prod, mean_comm]
  simp [mean_ind_eq]
theorem twins : Twins := fun h => by
  obtain ⟨c, a, a', e1, e2, -⟩ := runs
  have := h _ _ _ _ flat 2 2 0 1 le_rfl le_rfl a a' Unit Empty (Fin 2) Empty Prop none₀ none₀ (fun _ => 0) (fun _ _ => ())
    (fun _ => .pure ()) _ (twice 0 1) 0 0 0 1 (·.1) (fun ⟨_, u, _⟩ => absurd (Fintype.card_le_of_injective _ u) (by simp))
    nofun (c 0 1).1 (.refl _) (c 0 1).2
  have z {t} (ok : (Fin t → Fin 2) → Prop) (hok : ∀ x, ¬ ok x) (X p) :
      found (Hv := Unit) (RG := none₀) (fun _ => .pure ()) ok X p = 0 := by
    rw [found, Env.Pr, ← mean_ind_true, mean_world, mean_lawWith_seq]
    refine (congrArg _ ((Common.mean_congr _ fun x _ => ?_).trans (Common.mean_const _ 0))).trans rfl
    refine (mean_lawWith_seq _ _ _ _ _).trans ((Common.mean_congr _ fun v _ => ?_).trans (Common.mean_const _ 0))
    exact (mean_pure _ _).trans (ind_neg fun u => hok _ u.1)
  have z1 := z (t := 2 + 1) Injective fun _ u => absurd (Fintype.card_le_of_injective _ u) (by simp)
  have z2 := z (Beside fun _ : Unit => 0) fun _ ⟨_, p, hp, _⟩ => by simp [pairs] at hp
  simp only [e1, e2, z1, z2] at this
  norm_num [work] at this
theorem homes : Homes := ⟨by simp [Allowed], by simp [Allowed],
  fun ⟨_, u, _⟩ => absurd (Fintype.card_le_of_injective _ u) (by simp),
  by rw [show pairs (fun _ : Fin 2 => ()) = {(0, 1), (1, 0)} by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [pairs]]; rfl,
  id, injective_id, fun _ => rfl⟩
theorem claim : Claim := ⟨sized, values, runs, twins, homes⟩
end Vrf.Qrom.Modes.Witness
