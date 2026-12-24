import VrfRefine.Rotatable.Proof.Privacy.Quiet
import Vrf.Math.Apart
import Common.Tools.StatDistBind
/-! # The table of points, read from the oracles of Theorem 2 -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Common
open Vrf.Math (F320)
open Rust (bytes unbytes)
open scoped ENNReal
variable {cap : ℕ} {α : Type}

abbrev KP := (Bool × Word 127) × F320
abbrev WQ := (((Bool × Word 127) ⊕ KP) ⊕ Octets) ⊕ Pt
abbrev WR (cap : ℕ) : WQ → Type := Hashes KeyCalls Octets F320 (Ans cap)
def place (v : Fin (2 ^ cap)) (a : F320) : Fin (2 ^ cap) := .ofNat _ (v / 2 ^ 320 * 2 ^ 320 + num320 a)
theorem num320_lt' (a : F320) : num320 a < 2 ^ 320 := (num320_lt2 a).trans_eq (by rw [show 256 = 2 ^ 8 from rfl, ← pow_mul])
section
variable (hc : 320 ≤ cap) (v : Fin (2 ^ cap)) (a : F320)
include hc
theorem place_val : (place v a).val = v / 2 ^ 320 * 2 ^ 320 + num320 a := by
  refine Nat.mod_eq_of_lt ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  have b : v.val / 2 ^ 320 < 2 ^ d := (Nat.div_lt_iff_lt_mul (by positivity)).2 (v.2.trans_eq (by rw [pow_add, mul_comm]))
  have := num320_lt' a
  have := Nat.mul_le_mul_right (2 ^ 320) (Nat.succ_le_of_lt b)
  rw [Nat.succ_mul, mul_comm (2 ^ d), ← pow_add] at this; omega
theorem place_low : (place v a).val % 2 ^ 320 = num320 a := by
  rw [place_val hc, Nat.mul_add_mod_of_lt (num320_lt' a)]
theorem place_back : place (place v a) (el v) = v := Fin.ext <| by
  rw [place_val hc, place_val hc, num320_el, add_comm _ (num320 a), Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (num320_lt' a),
    zero_add, Nat.div_add_mod']
omit v a in
theorem unif_place : (unif (Fin (2 ^ cap))).bind (fun v => (unif F320).map (place v)) = unif _ := by
  have i : Function.Involutive fun x : Fin (2 ^ cap) × F320 => (place x.1 x.2, el x.1) := fun x =>
    Prod.ext (place_back hc ..) (by dsimp only; rw [← el_mod, place_low hc, el_num320])
  have := congrArg (PMF.map Prod.fst) (unif_map_equiv i.toPerm)
  rw [unif_prod, PMF.map_comp, PMF.map_bind, PMF.map_bind] at this
  simp only [PMF.map_comp] at this
  exact this.trans ((congrArg _ (funext fun a => PMF.map_const _ _)).trans (PMF.bind_pure _))
end
theorem excess_units : excess (unif F320) ((unif (F320ˣ × F320)).map fun a => (a.1 : F320)) ≤ .ofReal (1 / 2 ^ 320) := by
  have e : (unif (F320ˣ × F320)).map (fun a => (a.1 : F320)) = (unif F320ˣ).map (↑) := by
    rw [unif_prod, PMF.map_bind]; simp only [PMF.map_comp]
    exact (congrArg _ (funext fun a => PMF.map_const _ _)).trans (PMF.bind_pure_comp ..)
  rw [e, excess, tsum_eq_single 0 fun x n => tsub_eq_zero_of_le ?_]
  · refine tsub_le_self.trans_eq ?_
    rw [PMF.uniformOfFintype_apply, F320.card, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), Nat.cast_pow, Nat.cast_ofNat, ENNReal.ofReal_ofNat]
  · rw [PMF.map_apply]
    refine le_trans ?_ (ENNReal.le_tsum (Units.mk0 x n))
    rw [if_pos (by rfl), PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, ENNReal.inv_le_inv, Nat.cast_le]
    exact Fintype.card_le_of_injective _ Units.val_injective

theorem seedOf_inj {s s'} (a : s < 2 ^ 128) (b : s' < 2 ^ 128) (e : seedOf s = seedOf s') : s = s' := by
  have c := congrArg Prod.fst e
  have d := congrArg (·.2.val) e
  have := Nat.bodd_add_div2 s; have := Nat.bodd_add_div2 s'
  simp only [seedOf, word, Fin.val_ofNat, Nat.div2_val] at *
  rw [c] at *; omega
theorem el_inj {x y} (a : x < 2 ^ 320) (b : y < 2 ^ 320) (e : el x = el y) : x = y := by
  rw [← Nat.mod_eq_of_lt a, ← num320_el, e, num320_el, Nat.mod_eq_of_lt b]
/-- The oracles of Theorem 2, and a second cell for β. -/
abbrev R0 (cap : ℕ) : WQ ⊕ KP → Type := Two (WR cap) fun _ => F320
def lawW (cap : ℕ) : (c : WQ) → PMF (WR cap c) := Vrf.Core.Proof.twoLaws (Vrf.Core.Proof.twoLaws Alternating.keyLaw fun _ => unif F320) (law cap)
def law0 (cap : ℕ) : (c : WQ ⊕ KP) → PMF (R0 cap c) := Vrf.Core.Proof.twoLaws (lawW cap) fun _ => unif F320
theorem world_eq (p : Ideal cap α) : (Alternating.world (law cap)).law p = (Env.random (lawW cap)).law p := by
  rw [Alternating.world, world, Vrf.Nizk.rom_law, Vrf.Core.Proof.law_random_two, ← Vrf.Nizk.rom_law, Vrf.Nizk.rom_random]
  congr 2; funext c; cases c <;> rfl
def join : (c : WQ) → Prog _ (R0 cap) (WR cap c)
  | .inl (.inl (.inr p)) => do
    let a : F320ˣ × F320 ← call (R := R0 cap) (.inl (.inl (.inl (.inr p)))); (a.1, ·) <$> call (R := R0 cap) (.inr p)
  | c => call (R := R0 cap) (.inl c)
theorem law_join (p : Ideal cap α) : (Env.random (law0 cap)).law (p.via join) = (Env.random (lawW cap)).law p := by
  refine Vrf.Apart.law_eq (C := fun c z => z = .inl c ∨ ∃ p, c = .inl (.inl (.inr p)) ∧ z = .inr p) ?_ ?_ ?_ ?_ p
  · rintro (((_ | _) | _) | _) <;> first | exact fun _ _ => trivial | exact fun _ => trivial
  · rintro (((_ | _) | _) | _) <;> first | exact ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩ | exact ⟨by simp, fun _ => trivial⟩
  · rintro x x' z (rfl | ⟨p, rfl, rfl⟩) (l | ⟨p', rfl, l⟩) <;> cases l <;> rfl
  · rintro (((_ | p) | _) | _)
    rotate_left
    · refine (congrArg (unif (F320ˣ × F320)).bind (funext fun a => lazy_ask_none (z := Sum.inr p) _ (Vrf.Core.Proof.up_ne Sum.inr_ne_inl))).trans ?_
      show (unif (F320ˣ × F320)).bind (fun a => (unif F320).map (a.1, ·)) = unif _
      conv_rhs => rw [unif_prod]
      rw [unif_prod, PMF.bind_bind]
      simp only [PMF.bind_map]
      exact congrArg _ (funext fun a => PMF.bind_const _ ((unif F320).map (a, ·)))
    all_goals exact PMF.bind_pure _
/-- The cell that holds the first bits of a point, and how they are read. -/
def home (cap : ℕ) : Pt → Option (Σ c, R0 cap c → F320)
  | .seed s => if s < 2 ^ 128 then some ⟨.inl (.inl (.inl (.inl (seedOf s)))), id⟩ else none
  | .alpha p => if p.1 < 2 ^ 128 ∧ p.2 < 2 ^ 320 then some ⟨.inl (.inl (.inl (.inr (seedOf p.1, el p.2)))), fun a : F320ˣ × F320 => a.1⟩ else none
  | .beta p => if p.1 < 2 ^ 128 ∧ p.2 < 2 ^ 320 then some ⟨.inr (seedOf p.1, el p.2), id⟩ else none
  | .input x => if h : ∃ o : Octets, bytes o.val = x then some ⟨.inl (.inl (.inr h.choose)), id⟩ else none
  | _ => none
def split (z : Pt) : Prog _ (R0 cap) (Ans cap z) := do
  let v : Fin (2 ^ cap) ← call (R := R0 cap) (.inl (.inr z))
  (home cap z).elim (pure v) fun c => (fun a => place v (c.2 a)) <$> call c.1
def isAlpha : Pt → Bool | .alpha _ => true | _ => false
theorem home_cases {z c} (e : home cap z = some c) : (∀ y, c.1 ≠ .inl (.inr y)) ∧ (∀ z' c', home cap z' = some c' → c.1 = c'.1 → z = z') ∧
    (law0 cap c.1).map c.2 = if isAlpha z then (unif (F320ˣ × F320)).map fun a => (a.1 : F320) else unif F320 := by
  have pair {p p' : ℕ × ℕ} (a : p.1 < 2 ^ 128 ∧ p.2 < 2 ^ 320) (b : p'.1 < 2 ^ 128 ∧ p'.2 < 2 ^ 320) (e : (seedOf p.1, el p.2) = (seedOf p'.1, el p'.2)) :
    p = p' := Prod.ext (seedOf_inj a.1 b.1 (congrArg Prod.fst e)) (el_inj a.2 b.2 (congrArg Prod.snd e))
  cases z <;> simp only [home, reduceCtorEq, Option.ite_none_right_eq_some, Option.dite_none_right_eq_some, Option.some.injEq] at e <;>
    obtain ⟨a, rfl⟩ := e <;> refine ⟨nofun, fun z' c' e' m => ?_, by first | exact PMF.map_id _ | rfl⟩ <;> cases z' <;>
    simp only [home, reduceCtorEq, Option.ite_none_right_eq_some, Option.dite_none_right_eq_some, Option.some.injEq] at e' <;>
    obtain ⟨b, rfl⟩ := e' <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at m
  exacts [congrArg _ (pair a b m), congrArg _ (pair a b m), congrArg _ (a.choose_spec.symm.trans (m ▸ b.choose_spec)), congrArg _ (seedOf_inj a b m)]
def law' (cap : ℕ) (z : Pt) : PMF (Ans cap z) := lazy (law0 cap) (split z) fun _ => none
theorem noDraw_split (z) : NoDraw (split (cap := cap) z) := fun v => by
  show NoDraw ((home cap z).elim _ _)
  cases home cap z <;> first | trivial | exact fun _ => trivial
theorem law_split (p : Run cap α) : (Env.random (law0 cap)).law (p.via split) = (Env.random (law' cap)).law p := by
  refine Vrf.Apart.law_eq (C := fun z c => c = .inl (.inr z) ∨ ∃ y ∈ home cap z, c = y.1) noDraw_split (fun z => ⟨by simp, fun v => ?_⟩) ?_
    (fun _ => rfl) p
  · show Vrf.Math.Avoids _ ((home cap z).elim _ _)
    cases home cap z <;> first | trivial | exact ⟨by simp, fun _ => trivial⟩
  · rintro x x' z (rfl | ⟨c, e, rfl⟩) (l | ⟨c', e', l⟩)
    exacts [by cases l; rfl, ((home_cases e').1 _ l.symm).elim, ((home_cases e).1 _ l).elim, (home_cases e).2.1 _ _ e' l]
theorem law'_near (hc : 320 ≤ cap) (z) : excess (law' cap z) (law cap z) ≤ (isAlpha z).toNat * .ofReal (1 / 2 ^ 320) := by
  unfold law' split
  cases e : home cap z with
  | none => exact (congrArg (excess · _) (PMF.bind_pure _)).trans_le ((excess_self _).trans_le zero_le)
  | some c =>
    have k := home_cases e
    have one (v : Fin (2 ^ cap)) (T) (n : T c.1 = none) : lazy (law0 cap) ((fun a => place v (c.2 a)) <$> call c.1) T =
        ((law0 cap c.1).map c.2).map (place v) := (lazy_ask_none (z := c.1) _ n).trans (by rw [PMF.map_comp]; rfl)
    refine (congrArg₂ excess (congrArg (unif (Fin (2 ^ cap))).bind (funext fun v => one v _ (Vrf.Core.Proof.up_ne (k.1 z))))
      (unif_place hc).symm).trans_le ?_
    refine (excess_bind_le_add _ _ fun v _ => (excess_map ..).trans ?_).trans_eq (by rw [excess_self, zero_add])
    rw [k.2.2]; cases isAlpha z
    · simp
    · simpa [excess_comm] using excess_units
theorem noDraw_low {z p} (e : low (cap := cap) z = some p) : NoDraw p := by
  cases z <;> simp only [low, reduceCtorEq] at e <;> split at e <;> cases e <;> exact fun _ => trivial
theorem noDraw_patch (z) : NoDraw (patch (cap := cap) z) := fun v => by
  show NoDraw ((low z).elim _ _)
  cases e : low z
  exacts [trivial, noDraw_map _ (noDraw_low e)]
theorem fixed_thru {Q Z : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) {h : (x : Q) → Prog Z V (R x)} (n : ∀ x, NoDraw (h x))
    (p : Prog Q R α) : fixed g (p.via h) = fixed (fun x => val g (h x)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact (fixed_bind_val g (n x) _).trans (ih _)
/-- The table that the oracles w of Theorem 2 give. -/
def tableOf (w : (c : WQ) → WR cap c) : Table cap := fun z => val w (patch z)
theorem val_split (w z) : val w (split (cap := cap) z) = tableOf (fun c => val w (join c)) z := by
  rw [tableOf, split, patch, val_bind, val_bind]
  cases z <;> simp only [home, low] <;> first | (split <;> rfl) | rfl
/-- **From the points to the oracles of Theorem 2.** -/
theorem to_world (hc : 320 ≤ cap) {p : Run cap Prop} {p' : Ideal cap Prop} (e : ∀ w, fixed (tableOf w) p = fixed w p') {n}
    (c : Law.Calls isAlpha p n) : |(Env.random (law cap)).Pr p - (Alternating.world (law cap)).Pr p'| ≤ n / 2 ^ 320 := by
  have nj : ∀ c, NoDraw (join (cap := cap) c) := by
    rintro (((_ | _) | _) | _) <;> first | exact fun _ _ => trivial | exact fun _ => trivial
  have : (Alternating.world (law cap)).Pr p' = (Env.random (law' cap)).Pr p := by
    rw [Env.Pr, world_eq, ← law_join, Env.Pr, ← law_split]
    refine Vrf.Core.Proof.pr_eq (Vrf.Core.Proof.whole_tabled (Vrf.Core.Proof.whole_random _) _) fun w => ?_
    rw [fixed_thru w nj, fixed_thru w noDraw_split, ← e, funext (val_split w)]
  rw [this, div_eq_mul_one_div]
  exact pr_near _ _ (by positivity) (law'_near hc) c
theorem tableOf_off (w) {z} (h : isKey z = false) : tableOf (cap := cap) w z = w (.inr z) := by
  cases z <;> first | rfl | cases h
theorem tableOf_low (hc : 320 ≤ cap) (w) {z p} (e : low z = some p) : el (val (tableOf (cap := cap) w) (H 320 z)) = val w p := by
  rw [H, val_map, val_call, tableOf, patch, val_bind, e, Option.elim_some, val_map]
  exact (congrArg el (place_low hc ..)).trans (el_num320 _)
end VrfRefine.Rotatable.Play
