import Vrf.Qrom.Witness.KeyedTools
import Quantum.Witness.HideCase
import Quantum.Witness.Collide
/-! # The small games -/
noncomputable section
namespace Vrf.Qrom.Keyed.Witness
open Classical Common
open Quantum hiding mean mean_mul mean_const mean_map mean_bind
open scoped ENNReal
variable {m : ℕ}

abbrev bare : Regs := { X := Unit, V := Unit, W := Unit, K := 0 }
theorem mass_bare : mass (S := bare) (fun _ => 1) = 1 := by simp [mass]
theorem inv_real : (((m : ℝ≥0∞) + 1)⁻¹).toReal = 1 / (m + 1) := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_add (by simp) (by simp)]; simp
theorem loads1 {z lam : Z m → Z m} (s y) (i) (hz : i = 1 → z.Injective) (hl : i = 2 → lam.Injective) :
    ¬ part (unif (Z m)) 1 (1 / (m + 1)) s (Log.push [] ![req z lam] y) i := by
  fin_cases i
  · simp [part]
  · rintro ⟨a, h⟩
    exact absurd h (not_lt.2 (by simpa [loadIn] using load (hz rfl) a))
  · rintro ⟨a, h⟩
    exact absurd h (not_lt.2 (by
      simpa [loadOut, -PMF.map_apply] using load (f := fun s => y 0 - lam s) (sub_right_injective.comp (hl rfl)) a))
  · simp [part]
theorem loads2 {z : Z m → Z m} (hz : z.Injective) (Q s y) (i) (h0 : i = 0 → 2 ≤ Q) (h3 : i = 3 → s ≠ z s) :
    ¬ part (unif (Z m)) Q (2 / (m + 1)) s (Log.push [] ![req id id, req z id] y) i := by
  have two : (2 / (m + 1) : ℝ) = 1 / (m + 1) + 1 / (m + 1) := by ring
  fin_cases i
  · exact not_lt.2 (h0 rfl)
  · rintro ⟨a, h⟩
    refine absurd h (not_lt.2 ?_)
    rw [two]
    simpa [loadIn] using add_le_add (load Function.injective_id a) (load hz a)
  · rintro ⟨a, h⟩
    refine absurd h (not_lt.2 ?_)
    rw [two]
    simpa [loadOut, -PMF.map_apply] using add_le_add (load (f := fun s => y 0 - s) sub_right_injective a)
      (load (f := fun s => y 1 - s) sub_right_injective a)
  · simpa [part] using h3 rfl

/-- Two calls, and the test that the answers agree. -/
theorem pair {z : Z m → Z m} (hz : z.Injective) (Q) {real skip} (e : (real = 1 ∧ z = id) ∨ (real = 0 ∧ ∀ s, s ≠ z s))
    (h0 : 0 ∉ skip → 2 ≤ Q) (h3 : 3 ∉ skip → ∀ s, s ≠ z s) : Case 0 0 0 1 Q (2 / (m + 1)) 0 real (1 / (m + 1)) skip := by
  refine toy mass_bare ![req id id, req z id] (fun y => .ret fun _ => y 0 = y 1) (fun _ y _ => y 0 = y 1) (fun _ _ _ _ _ => rfl)
    (by positivity) (fun _ => trivial) (fun _ => trivial) (fun p => ?_) (fun p _ _ => ?_)
    fun s y i hi => loads2 hz Q s y i (fun c => h0 (c ▸ hi)) fun c => h3 (c ▸ hi) s
  · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, e⟩
    · simp
    · have (s) (P : Fam (Blocks m)) : ind (P () s + s = P () (z s) + s) = 0 := ind_neg fun c => e s (by simpa using c)
      exact (congrArg ENNReal.toReal (mean_congr _ (g' := fun _ => 0) fun s _ =>
        (mean_congr _ fun P _ => this s P).trans (mean_const _ _))).trans (by simp)
  · simp only [hit2, mean_const, inv_real]
theorem known : Case 0 0 1 1 1 (1 / (m + 1)) 0 1 (1 / (m + 1)) {1} := by
  refine toy mass_bare ![req (fun _ => 0) id] (fun y => .ask (.fwd () 0) fun r => .ret fun s => True ∧ y 0 = r + s)
    (fun P y s => True ∧ y 0 = P () 0 + s) (fun _ _ _ _ _ => PMF.pure_bind _ _) (by positivity) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun p => by simp) (fun p _ _ => ?_)
    fun s y i hi => loads1 s y i (fun c => absurd c hi) fun _ => Function.injective_id
  simp only [hit1, ind_true, one_mul, mean_const, inv_real]
theorem bareCall : Case 0 0 1 1 1 (1 / (m + 1)) 0 1 (1 / (m + 1)) {2} := by
  refine toy mass_bare ![req id fun _ => 0] (fun y => .ask (.inv () (y 0)) fun r => .ret fun s => r = s)
    (fun P y s => (P ()).symm (y 0) = s) (fun _ _ _ _ _ => PMF.pure_bind _ _) (by positivity) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun p => by simp) (fun p _ _ => ?_)
    fun s y i hi => loads1 s y i (fun _ => Function.injective_id) fun c => absurd c hi
  have (P : Fam (Blocks m)) (y : Fin 1 → Z m) (s) : ((P ()).symm (y 0) = s) = (True ∧ y 0 = P () s) := by
    simp [Equiv.symm_apply_eq]
  simp only [this, hit1, ind_true, one_mul, mean_const, inv_real]

/-- The secrets among 0, 1 and 2 that fit the answer y and the values v. -/
def fits (y : Z m) (v : Z m → Z m) (s : Z m) : Prop := (s = 0 ∨ s = 1 ∨ s = 2) ∧ y = v s + s
theorem cast_ne {a b : ℕ} (ha : a < m + 1) (hb : b < m + 1) (h : a ≠ b) : (a : Z m) ≠ b := fun e =>
  h (by rw [← ZMod.val_cast_of_lt ha, ← ZMod.val_cast_of_lt hb, e])
theorem three (hm : 2 ≤ m) : mean (unif (Z m)) (fun s => ind (s = 0 ∨ s = 1 ∨ s = 2)) = 3 * ((m : ℝ≥0∞) + 1)⁻¹ := by
  have n01 : (0 : Z m) ≠ 1 := by exact_mod_cast cast_ne (m := m) (a := 0) (b := 1) (by omega) (by omega) (by omega)
  have n02 : (0 : Z m) ≠ 2 := by exact_mod_cast cast_ne (m := m) (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have n12 : (1 : Z m) ≠ 2 := by exact_mod_cast cast_ne (m := m) (a := 1) (b := 2) (by omega) (by omega) (by omega)
  have (s : Z m) : ind (s = 0 ∨ s = 1 ∨ s = 2) = ind (s = 0) + ind (s = 1) + ind (s = 2) := by
    by_cases a : s = 0
    · subst a; simp [ind, n01, n02]
    by_cases b : s = 1
    · subst b; simp [ind, n12, n01.symm]
    simp [ind, a, b]
  simp only [this, Common.mean_add, point]; ring
theorem reads (hm : 2 ≤ m) {S : Regs} {ψ : S.Basis → ℂ} (hψ : mass ψ = 1) (k : Z m → Tree S (C m) (Rp m) (Z m → Prop))
    (law : ∀ real P s y u, lawWith (host₀ (noTest m) real P s) ((k y).shadow ψ) u = .pure (fits y (P ()), u)) {q d h}
    (caps : ∀ y, (k y).Caps Call.counted (Law.Plain (Call.oracle fun _ => false) · 1) q d h)
    (calls : ∀ y, Law.Calls Call.batch (k y).skel 0) : Case q d h 1 1 (1 / (m + 1)) 0 (3 / (m + 1)) (3 / (m + 1) ^ 2) ∅ := by
  have r3 : (3 : ℝ≥0∞).toReal = 3 := rfl
  refine toy hψ ![req id id] (fun y => k (y 0)) (fun P y => fits (y 0) (P ())) (fun _ _ _ _ _ => law ..) (by positivity)
    (fun _ => caps _) (fun _ => calls _) (fun p => ?_) (fun p _ _ => ?_)
    fun s y i _ => loads1 s y i (fun _ => Function.injective_id) fun _ => Function.injective_id
  · have (s) (P : Fam (Blocks m)) : fits (P () s + s) (P ()) s = (s = 0 ∨ s = 1 ∨ s = 2) := by simp [fits]
    refine (congrArg ENNReal.toReal ((mean_congr _ fun s _ =>
      (mean_congr _ fun P _ => congrArg ind (this s P)).trans (mean_const _ _)).trans (three hm))).trans ?_
    rw [ENNReal.toReal_mul, inv_real, r3]; ring
  · simp only [fits, hit1, mean_const, mean_mul_const, three hm, ENNReal.toReal_mul, inv_real, r3]; field_simp
def table (a b c : Z m) (s : Z m) : Z m := if s = 0 then a else if s = 1 then b else c
theorem fits_table (y : Z m) (v : Z m → Z m) : fits y (table (v 0) (v 1) (v 2)) = fits y v := by
  funext s
  refine propext (and_congr_right fun h => ?_)
  unfold table
  split_ifs with a b
  · rw [a]
  · rw [b]
  · rw [(h.resolve_left a).resolve_left b]
theorem classical3 (hm : 2 ≤ m) : Case 0 0 3 1 1 (1 / (m + 1)) 0 (3 / (m + 1)) (3 / (m + 1) ^ 2) ∅ :=
  reads hm mass_bare (fun y => .ask (.fwd () 0) fun a => .ask (.fwd () 1) fun b => .ask (.fwd () 2) fun c => .ret (fits y (table a b c)))
    (fun _ P _ y u => (PMF.pure_bind _ _).trans ((PMF.pure_bind _ _).trans ((PMF.pure_bind _ _).trans
      (congrArg (fun o => PMF.pure (o, u)) (fits_table y (P ()))))))
    (fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩)
    fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem layer3 (hm : 2 ≤ m) : Case 3 1 0 1 1 (1 / (m + 1)) 0 (3 / (m + 1)) (3 / (m + 1) ^ 2) ∅ := by
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty ((Fin 3 → Z m) ≃ Fin (n + 1)) :=
    ⟨_, ⟨Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩⟩
  obtain ⟨ψ, sh, hψ⟩ : ∃ ψ : (CollideWit.regs 3 m 3).Basis → ℂ,
      (∀ g, born (CollideWit.op e) (shift Finset.univ g ψ) = .pure (e g)) ∧ mass ψ = 1 :=
    ⟨_, fun g => (congrArg (born _) (CollideWit.shift_start id g)).trans (CollideWit.born_single _ _), CollideWit.mass_single (d := _) _⟩
  refine reads hm (S := CollideWit.regs 3 m 3) hψ
    (fun y => .layer Finset.univ (fun x => .ask (.fwd () (![0, 1, 2] x)) .ret) (.act n (CollideWit.op e) fun i =>
      .ret (fits y (table (e.symm i 0) (e.symm i 1) (e.symm i 2))))) (fun b P s y u => ?_)
    (fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 3).le, le_rfl, CollideWit.kraus (d := _) e, fun _ => trivial⟩)
    fun _ _ _ => trivial
  refine (lawWith_layer (S := CollideWit.regs 3 m 3) (v := fun x => P () (![0, 1, 2] x)) (fun x => ?_) _).trans ?_
  · exact PMF.pure_bind _ _
  rw [shadow_act, sh]
  refine (PMF.pure_bind _ _).trans (congrArg (fun o => PMF.pure (o, u)) ?_)
  rw [Equiv.symm_apply_apply]
  exact fits_table y (P ())

/-! ## Tests -/
abbrev spot (o : Option (Fin 8)) (x : Fin 8) : Bool := decide (o = some x)
abbrev NoKey : Empty → Type := fun _ => Unit
theorem tested (A : Attacker Unit (Call NoKey (Fin 8) (Fin 8) Empty) (Call.Reply (fun _ => Bool) none₀) Bool) {q d h}
    (c : A.Meets Call.counted (Law.Plain (Call.oracle fun _ => false) · 1) q d h) (b : Law.Calls Call.batch (A.tree ()).skel 0)
    (w : Bool → Fin 8 → PMF Bool) (law : ∀ real P s, lawWith (host₀ spot real P s) (A.shadow ()) ([], ()) = (w real s).map (·, [], ()))
    {real ideal} (e1 : (∑ s, (w true s true).toReal) / 8 = real) (e2 : (∑ s, (w false s true).toReal) / 8 = ideal) :
    Case q d h 0 0 0 (1 / 8) real ideal ∅ := by
  have val (r : Bool) : chance (unif (Fin 8)) spot Env.closed r (A.shadow ()) (fun r => r.1 = true) =
      (∑ s, (w r s true).toReal) / 8 := by
    rw [chance_closed]
    simp only [law, mean_map, mean_ind_eq, mean_const]
    rw [Common.mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]; simp
  refine ⟨Empty, Fin 8, Fin 8, Empty, Bool, NoKey, fun _ => Bool, none₀, inferInstance, inferInstance, inferInstance, unif _, spot,
    Env.closed, fun _ => false, A, fun r => r.1 = true, Lifting.tabled_fixed _ _, le_rfl, fun x => ?_, c, b, nofun,
    (val _).trans e1, (val _).trans e2, ?_⟩
  · rw [Core.mass, show {s | spot (some s) x ≠ spot none x} = {x} by ext; simp, PMF.toOuterMeasure_apply_singleton, unif_apply]
    simp
  · rw [chance_closed]
    have (s : Fin 8) : ind (∃ i ∉ (∅ : Set (Fin 4)), part (M := NoKey) (unif (Fin 8)) 0 0 s [] i) = 0 :=
      ind_neg (by simp [part, Fin.exists_fin_succ, loadIn, loadOut])
    simp only [law, mean_map, this, mean_const, ENNReal.toReal_zero]
theorem looked : Case 0 0 1 0 0 0 (1 / 8) (1 / 8) 0 ∅ :=
  tested ⟨bare, fun _ => 1, fun _ => .ask (.test 0) .ret⟩ ⟨mass_bare, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ ⟨le_rfl, fun _ => trivial⟩
    (fun r s => .pure (spot (if r then some s else none) 0)) (fun _ _ _ => by rw [PMF.pure_map]; exact PMF.pure_bind _ _)
    (by simp [Fin.sum_univ_succ]) (by simp)
theorem probed : Case 1 1 0 0 0 0 (1 / 8) (7 / 16) 0 ∅ := by
  let f : Fin 8 → Prog (Call NoKey (Fin 8) (Fin 8) Empty) (Call.Reply (fun _ => Bool) none₀) (ZMod 2) :=
    fun x => .ask (.test x) fun r => .ret (if r then 1 else 0)
  let w (r : Bool) (s : Fin 8) := fixed (Hiding.Wit.spot 8 r s) ((Hiding.Wit.probe Hiding.Wit.single (· = 1)).shadow ())
  have value (r s) := Hiding.Wit.probe_value (Hiding.Wit.spot 8 r s) r s (· = 1) fun x => Hiding.Wit.law_single _ x
  refine tested (Hiding.Wit.probe f (· = 1)) (Hiding.Wit.probe_meets fun x => ⟨rfl, one_pos, fun _ => trivial⟩) (fun _ _ => trivial)
    w (fun r P s => ?_) ?_ ?_
  · refine (lawWith_layer (S := Hiding.Wit.regs 8) (v := fun x => if Hiding.Wit.spot 8 r s x then 1 else 0)
      (fun x => ?_) _).trans ?_
    · refine (PMF.pure_bind _ _).trans ?_
      cases r <;> simp [lawWith, Hiding.Wit.spot, eq_comm]
    · refine Eq.trans ?_ (congrArg (PMF.map _) (Hiding.Wit.fixed_layer (S := Hiding.Wit.regs 8) _
        (fun x => Hiding.Wit.law_single _ x) _)).symm
      exact (PMF.map_comp (fun i : Fin 2 => decide (i = 1)) _ (·, [], ())).symm
  · simp only [w, value]; norm_num
  · simp only [w, value]; norm_num

theorem small {x y : ℝ} (hy : 0 < y) (h : x < y ^ 2) : √x < y := (Real.sqrt_lt' hy).2 h
theorem apart (hm : 2 ≤ m) {Q skip} (h0 : 0 ∉ skip → 2 ≤ Q) : Case 0 0 0 1 Q (2 / (m + 1)) 0 0 (1 / (m + 1)) skip := by
  have n (s : Z m) : s ≠ s + 1 := fun e => cast_ne (m := m) (a := 0) (b := 1) (by omega) (by omega) (by omega) (by simpa [eq_comm] using e)
  exact pair (add_left_injective 1) Q (.inr ⟨rfl, n⟩) h0 fun _ => n
theorem size : ((1023 : ℕ) : ℝ) + 1 = 1024 := by norm_num
theorem witnesses : Claim := by
  have c3 := classical3 (m := 1023) (by norm_num); have l3 := layer3 (m := 1023) (by norm_num)
  have o (Q skip h) := apart (m := 1023) (Q := Q) (skip := skip) (by norm_num) h
  have k1 := known (m := 1023); have k2 := bareCall (m := 1023)
  have k3 := pair (m := 1023) Function.injective_id 2 (skip := {3}) (.inl ⟨rfl, rfl⟩) (fun _ => le_rfl) (by simp)
  simp only [size] at c3 l3 o k1 k2 k3
  have o2 := o 2 ∅ fun _ => le_rfl
  refine ⟨Iff.rfl, parts, ⟨looked, by norm_num [split], probed, ?_⟩, ⟨c3, by norm_num [split], l3, ?_⟩, o2,
    ⟨probed.refutes (by norm_num), l3.refutes (by norm_num), looked.refutes (by norm_num), c3.refutes (by norm_num),
      o2.refutes (by norm_num)⟩,
    ⟨⟨o 0 _ (by simp), by norm_num [split]⟩, ⟨k1, k2, by norm_num [split]⟩, k3, by norm_num [split]⟩, ?_⟩
  · have := small (x := 1 / 8) (y := 1 / 2) (by norm_num) (by norm_num)
    norm_num [split] at this ⊢; linarith
  · have a := small (x := max (2 * (1 / 1024)) 0 * (3 : ℕ) * (1 : ℕ)) (y := 1 / 8) (by norm_num) (by norm_num)
    have b := small (x := 8 * (1 / 1024) * (3 : ℕ) * (1 : ℕ)) (y := 1 / 4) (by norm_num) (by norm_num)
    unfold split; simp only [Nat.cast_zero, mul_zero, Nat.cast_one] at a b ⊢; linarith
  · exact fun K Sec T G α M U RG _ => ⟨⟨[]⟩, ⟨.keyed 0 nofun⟩, fun ⟨k⟩ => ⟨⟨k, 0, 0, 1⟩⟩,
      fun ⟨x⟩ a => ⟨⟨bare, fun _ => 1, fun _ => .ret x⟩, ⟨mass_bare, fun _ => trivial⟩, trivial⟩, fun ω a => Lifting.tabled_random ω a⟩
end Vrf.Qrom.Keyed.Witness
