import NextBlock.Code.CloserProvers
import Acceptance.AcceptanceProofs.BackInterface
import Validator.ValidatorProofs.Ev
import Validator.ValidatorProofs.BaseLinearMaps
/-! A prover fits the verifier: Comp, with the words given. -/
open Finset Module
set_option linter.deprecated false
namespace ByteValidator
open SealLevels
def Tb.tr (t : Tb) : Tr := ⟨t.l, t.N, t.nb, t.col⟩
def Tb.Ok (t : Tb) : Prop := t.tr.Ok ∧ ∀ q < t.N, (t.run (q / 2 ^ t.m))[q % 2 ^ t.m]! = t.col q
variable {α β α' β' : Type}
inductive Fits (good : α → β → List Tb → ℕ → ℕ → Prop) : XP α → PP β → List Tb → ℕ → ℕ → Prop
  | pure {a b Us σ d} : good a b Us σ d → Fits good (.pure a) (.pure b) Us σ d
  | send {n c k s k' Us σ d} : n ≤ d → List.length s + c = 16 * n → Fits good (k (wl n (s ++ zero c)).toArray) (k' ()) Us (max σ 1) (d - n) → Fits good (.send n c k) (.send s k') Us σ d
  | round {b n f0 f1 k k' Us σ d} : 16 ≤ d → b ≤ 24 ∧ n < 1022 ∧ f1 ≤ n → (∀ c : V, c.size = n → offSub c f0 f1 → Fits good (k c) (k' c) Us 0 (d - 16)) →
      Fits good (.round b n f0 f1 k) (.round k') Us σ d
  | root {lN k} {t : Tb} {k' Us σ d} : 32 ≤ d → σ ≤ 1 → t.Ok → Fits good (k ()) (k' ()) (Us ++ [t]) 2 (d - 32) → Fits good (.root t.l lN k) (.root t k') Us σ d
  | cols {j qs k p} {t : Tb} {Us σ d} : 116 * List.length qs ≤ d → Us[j]? = some t → (∀ q ∈ qs, q < t.N) → Fits good (k (qs.map t.tr.at)) p Us σ (d - 116 * qs.length) →
      Fits good (.cols j t.l t.nb t.N qs k) p Us σ d
theorem Fits.bind {good} {f : α → XP α'} {g : β → PP β'} {e p Us σ d} (h : Fits (fun a b => Fits good (f a) (g b)) e p Us σ d) : Fits good (e.bind f) (p.bind g) Us σ d := by
  induction h with
  | pure h => exact h
  | send a b _ ih => exact .send a b ih
  | round a b _ ih => exact .round a b ih
  | root a b c _ ih => exact .root a b c ih
  | cols a b c _ ih => exact .cols a b c ih
/-- Parts with words and rounds only, at cost n (a word 1, a round 16). -/
inductive Ft (good : α → β → Prop) : XP α → PP β → ℕ → Prop
  | pure {a b n} : good a b → Ft good (.pure a) (.pure b) n
  | send' {m k} {w : V} {k' n d} : w.size = m → m + n ≤ d → Ft good (k w) (k' ()) n → Ft good (.send m 0 k) (.say w k') d
  | round' {b m f0 f1 k k' n d} : b ≤ 24 ∧ m < 1022 ∧ f1 ≤ m → 16 + n ≤ d → (∀ c : V, c.size = m → offSub c f0 f1 → Ft good (k c) (k' c) n) → Ft good (.round b m f0 f1 k) (.round k') d
namespace Ft
variable {good good' : α → β → Prop} {e : XP α} {p : PP β} {n m : ℕ}
theorem send {k} {w : V} {k'} (x : w.size = m) (h : Ft good (k w) (k' ()) n) : Ft good (.send m 0 k) (.say w k') (m + n) := .send' x le_rfl h
theorem round {b f0 f1 k k'} (l : b ≤ 24 ∧ m < 1022 ∧ f1 ≤ m) (h : ∀ c : V, c.size = m → offSub c f0 f1 → Ft good (k c) (k' c) n) :
    Ft good (.round b m f0 f1 k) (.round k') (16 + n) := .round' l le_rfl h
theorem le (h : Ft good e p n) (l : n ≤ m) : Ft good e p m := by
  cases h with
  | pure h => exact .pure h
  | send' a b c => exact .send' a (b.trans l) c
  | round' a b c => exact .round' a (b.trans l) c
theorem test {c : Bool} {k} (x : c) (h : Ft good (k ()) p n) : Ft good (XP.test c k) p n := by rwa [XP.test, if_pos x]
theorem bind {f : α → XP α'} {g : β → PP β'} {R} (h : Ft good e p n) (t : ∀ a b, good a b → Ft R (f a) (g b) m) : Ft R (e.bind f) (p.bind g) (n + m) := by
  induction h with
  | pure h => exact (t _ _ h).le (Nat.le_add_left _ _)
  | send' a b _ ih => exact .send' a (by omega) ih
  | round' a b _ ih => exact .round' a (by omega) ih
/-- The verifier alone computes on. -/
theorem fin {f : α → α'} {R} (h : Ft good e p n) (t : ∀ a b, good a b → R (f a) b) : Ft R (e.bind fun a => .pure (f a)) p n := by
  induction h with
  | pure h => exact .pure (t _ _ h)
  | send' a b _ ih => exact .send' a b ih
  | round' a b _ ih => exact .round' a b ih
theorem mono (h : Ft good e p n) (t : ∀ a b, good a b → good' a b) : Ft good' e p n := by
  induction h with
  | pure h => exact .pure (t _ _ h)
  | send' a b _ ih => exact .send' a b ih
  | round' a b _ ih => exact .round' a b ih
theorem wl_say (w : V) : (wl w.size (w.toList.flatMap F.bytes ++ zero 0)).toArray = w := by rw [← Array.length_toList, XP.wl_bytes]
theorem along [Inhabited β'] {f : α → XP α'} {g : α → β → PP β'} {R} (h : Ft good e p n) (t : ∀ a b, good a b → Ft R (f a) (g a b) m) :
    Ft R (e.bind f) (PP.along g e p) (n + m) := by
  induction h with
  | pure h => exact (t _ _ h).le (Nat.le_add_left _ _)
  | send' a b _ ih => subst a; exact .send' rfl ((Nat.add_assoc ..).ge.trans (Nat.add_le_add_right b m)) (by rw [wl_say]; exact ih)
  | round' a b _ ih => exact .round' a (by omega) ih
theorem fits {K Us} (h : Ft good e p n) : ∀ σ d, σ ≤ 1 → n ≤ d → (∀ a b σ' d', good a b → σ' ≤ 1 → d ≤ d' + n → K a b Us σ' d') → Fits K e p Us σ d := by
  induction h with
  | pure h => exact fun σ d u _ k => .pure (k _ _ _ _ h u (Nat.le_add_right _ _))
  | send' a b _ ih =>
    subst a
    exact fun σ d u v k => .send (by omega) (by simp [List.length_flatMap, Nat.mul_comm]) (by
      rw [wl_say]; exact ih _ _ (by omega) (by omega) fun a b σ' d' x y z => k a b σ' d' x y (by omega))
  | round' a b _ ih => exact fun σ d u v k => .round (by omega) a fun c x y => ih c x y _ _ (by omega) (by omega) fun a b σ' d' x y z => k a b σ' d' x y (by omega)
end Ft
open PP
/-- Entry j of a, folded on its n lowest bits. -/
def fo (y : ℕ → F) (n : ℕ) (a : ℕ → F) (j : ℕ) : F := ∑ u ∈ range (2 ^ n), eqN y n u * a (2 ^ n * j + u)
theorem fold_get (x : F) (a : V) (i) (h : 2 * i + 1 < a.size) : (fold x a)[i]! = a[2 * i]! + x * (a[2 * i]! + a[2 * i + 1]!) := tab_get _ (by omega)
theorem fo_succ {x : F} {y : ℕ → F} {n} {a : V} {j} (e : y 0 = x) (h : 2 * (2 ^ n * (j + 1)) ≤ a.size) :
    fo (fun i => y (1 + i)) n ((fold x a)[·]!) j = fo y (1 + n) (a[·]!) j := by
  rw [fo, fo, pow_add, pow_one, sum_mul_range]
  refine sum_congr rfl fun u m => ?_
  have := mem_range.1 m
  rw [Nat.mul_succ] at h
  rw [fold_get _ _ _ (by omega), sum_range_succ, sum_range_one, eqN_add, eqN_add, pow_one, mod_of two_pos, div_of two_pos, mod_of one_lt_two, div_of one_lt_two,
    show 2 * 2 ^ n * j + (2 * u + 0) = 2 * (2 ^ n * j + u) by ring, show 2 * 2 ^ n * j + (2 * u + 1) = 2 * (2 ^ n * j + u) + 1 by ring]
  simp only [eqN, tenN, prod_range_one, e, Nat.zero_testBit, Nat.testBit_one_zero, if_true, Bool.false_eq_true, if_false, CharTwo.sub_eq_add]
  ring
theorem ip_step {a b : V} {h} (x : F) (sa : a.size = 2 * h) (sb : b.size = 2 * h) : let m := ipMsg a b
    m[0]! + x * (∑ i ∈ range (2 * h), a[i]! * b[i]! + m[1]! + x * m[1]!) = ∑ i ∈ range h, (fold x a)[i]! * (fold x b)[i]! := by
  show ByteValidator.sum _ _ + x * (_ + ByteValidator.sum _ _ + x * ByteValidator.sum _ _) = _
  simp only [sum_eq, sa, Nat.mul_div_cancel_left h two_pos, sum_mul_range 2, sum_range_succ, sum_range_zero, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i m => ?_
  have := mem_range.1 m
  rw [fold_get _ _ _ (by omega), fold_get _ _ _ (by omega), add_zero]
  linear_combination (x * (a[2 * i + 1]! * b[2 * i + 1]!)) * CharTwo.two_eq_zero (R := F)
theorem ft_ips {io oi : F → F} (i : ∀ x, io (oi x) = x) (h : ℕ) : ∀ n k (a b : V) v, a.size = 2 ^ n * h → b.size = 2 ^ n * h → v = ∑ i ∈ range (2 ^ n * h), a[i]! * b[i]! →
    Ft (fun o w => o.1.length = n ∧ (w.1.size = h ∧ w.2.size = h) ∧ o.2 = ∑ i ∈ range h, w.1[i]! * w.2[i]! ∧
      ∀ j < h, w.1[j]! = fo (o.1.toArray[·]!) n (a[·]!) j ∧ w.2[j]! = fo (o.1.toArray[·]!) n (b[·]!) j) (XP.rounds (fun _ => XP.sumr io) n k v) (ips io oi n a b) (18 * n)
  | 0, _, _, _, _, sa, sb, e => .pure (by simpa [fo, eqN, tenN, sa, sb] using e)
  | n + 1, k, a, b, v, sa, sb, e => by
    rw [pow_succ', mul_assoc] at sa sb e
    refine Ft.le (n := 2 + (16 + 18 * n)) (.send (by simp [ipMsg]) (.round (by decide) fun co _ _ => ?_)) (by omega)
    refine (ft_ips i h n (k + 1) _ _ _ (by simp [PP.fold, sa]) (by simp [PP.fold, sb]) ?_).fin fun o w ⟨h1, h2, h3, h4⟩ => ⟨congrArg (· + 1) h1, h2, h3, fun j l => ?_⟩
    · rw [e, ← ip_step _ sa sb]; simp [ipMsg, i]
    · have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 ^ n) (Nat.succ_le_of_lt l))
      rw [Nat.add_comm n, ← fo_succ (x := io co[0]!) rfl (sa ▸ this), ← fo_succ (x := io co[0]!) rfl (sb ▸ this)]
      simpa [Nat.add_comm 1] using h4 j l
theorem tf_tfi (x : F) : tf (PP.tfi x) = x := by
  rw [PP.tfi, TFI, appLin_eq]
  have := inv_chk (l := invLin TFN) (m := TFN) rfl (by decide +kernel)
  exact (linL_apply _ _).symm.trans ((congrArg _ (linL_apply _ _).symm).trans ((linE _ _ this).symm_apply_apply x))
/-- FrontC, with the prover p. -/
def FrontF (sites : ℕ) (front : ℕ → XP Front) (p : ℕ → PP Unit) (In : ℕ → St) : Prop := ∀ l, 8 ≤ l → l ≤ 21 → sites ≤ 2 ^ l → Ft (fun a _ =>
  ∃ o : ((Fin l → F) × Dual F (KN ⊕ KN → F)) × F, a.Is o ∧ o.2 = o.1.2 (_root_.Seal.mle (fun c => _root_.Seal.up F (ioB (In (Nat.ofBits c)))) o.1.1)) (front l) (p l) 30000
/-- The claim a is the form W on tables of 2^R rows, word I of row r at 2^R I + r; it is true of T. -/
def TC (R lm k : ℕ) (T : V) (a : Claim) (W : V) : Prop := W.size = 2 ^ R * k ∧ a.v = ∑ x ∈ range (2 ^ R * k), W[x]! * T[x]! ∧
  ∀ eY y h, a.ev eY y h = ∑ x ∈ range (2 ^ R * k), W[x]! * cellT lm eY y h (x % 2 ^ R) (x / 2 ^ R)
end ByteValidator
