import VrfRefine.Rotatable.Statement.Hiding
import VrfRefine.Rotatable.Proof.Games.Complete
import VrfRefine.Rotatable.Proof.Games.Figure
import Vrf.Transparency.Proof.Bytes.Crate
import Vrf.Transparency.Proof.BytesKeys
/-! # Coins, counters and the barred value of a seed's hash -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
open Vrf.Core (anyOf)
variable {cap : ℕ} {g : Table cap}

theorem prove_congr {T R J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R J W z} (F : Form cap L) {c c'}
    (h : ∀ i < 14 + pads z, c i = c' i) (s w) : F.prove c s w = F.prove c' s w := by
  let P (a b : Word 128) (f : (shape T z).Mask → Word 128) : Run cap (Option Bytes) :=
    Option.map (fun π => F.encode (coins := 0) { π with }) <$> ({ F.ops 0 with
      nonce := pure a
      coins := fun _ σ _ => (·, fun m => bits (121 + ·.val) (f m)) <$> Form.children σ 1 b } : Ops L.rel Pt (Ans cap)).prove
        (s, L.say s (Sum.elim 0 w)) (Sum.elim 0 w)
  show P (c 0) (c 1) (fun m => c (2 + maskNo m)) = P (c' 0) (c' 1) fun m => c' (2 + maskNo m)
  rw [h 0 (by omega), h 1 (by omega), funext fun m => h (2 + maskNo m) (by have := fills_mask.lt m; rw [Bytes.masks] at this; omega)]
theorem coins_take (b : Bytes) {n i : ℕ} (h : i < n) : coins (b.take (16 * n)) i = coins b i := by
  rw [coins, coins, ← b.drop_zero, number_part, List.drop_zero, field_field _ _ _ _ _ (by omega), mul_zero, zero_add]
theorem unif_coins (n : ℕ) : (unif (Fin (16 * n) → Fin 256)).map (fun b (i : Fin n) => coins (.ofFn b) i) = unif _ := by
  refine unif_map_equiv (.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => ?_, ?_⟩))
  · refine List.ofFn_injective (number_inj (by simp) (eq_of_bit fun j => ?_))
    by_cases l : j < 128 * n
    · have := congrArg (fun w : Word 128 => bit w.val (j % 128)) (congrFun e ⟨j / 128, by omega⟩)
      simpa only [coins, word, Fin.val_ofNat, bit_mod, bit_field, if_pos (Nat.mod_lt j (show 0 < 128 by omega)), Nat.div_add_mod] using this
    · rw [bit_of_lt (number_lt _) (by simp; omega), bit_of_lt (number_lt _) (by simp; omega)]
  · simp only [Fintype.card_fun, Fintype.card_fin]
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul]; congr 1; ring

theorem frac_passes (hc : 137 ≤ cap) : frac (fun v : Fin (2 ^ cap) =>
    field v 128 9 = 0 ∧ (bits spotNo v : G.Chal) ≠ 0 ∧ (copath (bits spotNo v)).length ≤ 106) = passes := by
  rw [frac_last hc fun c => c ≠ 0 ∧ (copath c).length ≤ 106, passes, frac_eq_card, card_chal, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.cast_pow, Nat.cast_ofNat]
theorem stuck_le (hc : 137 ≤ cap) : ((lookup (cap := cap) false 0 true).faker (2 ^ 32)).stuck ≤ 1 / 2 ^ 384 := by
  have f : (1 - passes) ^ 2 ^ 32 ≤ 1 / 2 ^ 384 := by
    have := figure
    rw [Figure, ← le_div_iff₀' (by positivity), div_div, ← pow_add] at this
    exact this
  have all (n : ℕ) : frac (fun p : Fin n → Fin (2 ^ cap) => ∀ i, ¬ (field (p i) 128 9 = 0 ∧ (bits spotNo (p i) : G.Chal) ≠ 0 ∧
      (copath (bits spotNo (p i))).length ≤ 106)) = (1 - passes) ^ n := by
    rw [← frac_passes hc, ← frac_not]
    exact (frac_inst ..).trans ((frac_pi (α := fun _ : Fin n => Fin (2 ^ cap)) fun _ v =>
      ¬ (field v 128 9 = 0 ∧ (bits spotNo v : G.Chal) ≠ 0 ∧ (copath (bits spotNo v)).length ≤ 106)).trans (Fin.prod_const ..))
  refine le_trans ?_ ((all _).trans_le f)
  refine (chance_frac (α := Fin (2 ^ 32) → Fin (2 ^ cap)) _).trans_le (frac_mono fun p e i ⟨a, b, c⟩ => ?_)
  have none (c p) (e : ((lookup (cap := cap) false 0 true).faker c).found p = none) (i) (h : i < c) :
      (Form.pass i ((p (.ofNat _ i)).val % 2 ^ 137)).filter (Form.seeds ·.2 ≤ 106) = none :=
    List.findSome?_eq_none_iff.1 e i (List.mem_range.2 h)
  have := none (2 ^ 32) p e i i.2
  have m : (bits spotNo ((p i).val % 2 ^ 137) : G.Chal) = bits spotNo (p i) := bits_mod (fun k => (spotNo_lt k).trans (by omega)) _
  rw [show Fin.ofNat _ i.val = i from Fin.ext (Nat.mod_eq_of_lt i.2), Form.pass, field_mod (by omega), m, if_pos ⟨a, b⟩,
    Option.filter_some, if_pos (decide_eq_true (show Form.seeds _ ≤ 106 from (count_copath _).trans_le c))] at this
  cases this

/-- The hash of the seed s makes the string of the zero key zero. -/
def barred (s : ℕ) : Run cap Prop := (fun u => Vrf.Ascon.fwd 0 6 (F320.lanes (el u)) = 0) <$> H 320 (.seed s)
theorem noDraw_barred (s) : NoDraw (barred (cap := cap) s) := noDraw_map _ (noDraw_H _ _)
theorem pr_barred (hc : 320 ≤ cap) (s) : (Env.random (law cap)).Pr (barred s) ≤ 1 / 2 ^ 320 := by
  have : (Env.random (law cap)).Pr (barred s) = frac fun v : Fin (2 ^ cap) => Vrf.Ascon.fwd 0 6 (F320.lanes (el (v % 2 ^ 320))) = 0 := by
    rw [← chance_frac, Env.Pr, Env.law_random, ← mean_ind_true, Vrf.Rounds.chance, ← mean_ind]
    exact congrArg _ (mean_map ..)
  refine this.trans_le (le_trans (frac_mono fun v e => ?_) (frac_field (a := 0) (n := 320) hc (num320 (F320.lanes.symm (Vrf.Ascon.back 0 6 0)))))
  rw [← (Vrf.Ascon.eq_back_iff ..).2 e, LinearEquiv.symm_apply_apply, num320_el, Nat.mod_mod, field_zero]
theorem pr_anyOf {α : Type} (l : List α) {f : α → Run cap Prop} (nf : ∀ a, NoDraw (f a)) {c : ℝ} (h : ∀ a, (Env.random (law cap)).Pr (f a) ≤ c) :
    (Env.random (law cap)).Pr (anyOf l f) ≤ l.length * c := by
  refine (Vrf.Core.Proof.pr_le_sum (Vrf.Core.Proof.whole_tabled (Vrf.Core.Proof.whole_random _) _) _ (fun i : Fin l.length => f l[i]) fun g => ?_).trans
    ((Finset.sum_le_card_nsmul _ _ c fun _ _ => h _).trans_eq (by simp))
  rw [fixed_eq_val g (noDraw_anyOf nf l)]
  by_cases k : val g (anyOf l f)
  · obtain ⟨a, m, k⟩ := (val_anyOf ..).1 k
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    refine (PMF.coe_le_one ..).trans (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ ⟨i, hi⟩)))
    rw [fixed_eq_val g (nf _), show val g (f l[(⟨i, hi⟩ : Fin _)]) = True from eq_true k, PMF.pure_apply_self]
  · rw [eq_false k]; simp [PMF.pure_apply]
theorem live {long : Bool} {p : Pub} {s} (e : p.h = el (val g (H 320 (.seed s)))) (n : ¬ val g (barred s)) (k : Key long) :
    (keys long).fill p k ≠ 0 := fun z => by
  have kb := keyBits_eq long
  have k0 : k = 0 := funext fun j => by
    have : j.val < keyBits long := j.2
    by_cases c : j.val < 128
    · have := congrFun z ⟨j, by omega⟩
      simp only [Bytes.keys] at this
      rwa [if_pos c, read_lt _ j.2] at this
    · have := congrFun z ⟨j + 64, by omega⟩
      simp only [Bytes.keys] at this
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, read_lt _ j.2] at this
      exact this
  refine n ((val_map ..).mpr (funext₂ fun a b => ?_))
  have := congrFun z ⟨keyBits long + 64 + bitNo (a, b), by have := (bitNo (a, b)).2; omega⟩
  simp only [Bytes.keys] at this
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, flat_no, middle, k0, e] at this
  rwa [show Nets.keyIn (0 : Key long) = 0 by ext i j; cases long <;> fin_cases i <;> simp [Nets.keyIn, Nets.word], add_zero] at this
end VrfRefine.Rotatable.Play
