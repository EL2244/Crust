import Validator.ValidatorProofs.Cube
import Validator.ValidatorProofs.FrontWires
import Seal.WirePlan
/-! The front: rounds as reductions of claims on tables over ℕ. -/
open Finset Module PolyMultLevels
open scoped Classical NNReal
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.SealFront
open XP SealLevels _root_.Seal
section
variable {α β O : Type} {e : XP α} {g : α → Prop} {g' : β → Prop}
def Ok (e : XP α) (g : α → Prop) : Prop := ∀ Us, e.Safe (fun a _ => g a) Us
theorem Ok.bind {f : α → XP β} (h : Ok e g) (t : ∀ a, g a → Ok (f a) g') : Ok (e.bind f) g' :=
  fun Us => (safe_bind _ _ _).2 ((h Us).mono fun a U x => t a x U)
theorem Ok.pure {a} (h : g a) : Ok (.pure a) g := fun _ => h
theorem Ok.test {c : Bool} {k} (h : c → Ok (k ()) g) : Ok (test c k) g := by
  unfold XP.test; split; exacts [h ‹_›, fun _ => trivial]
theorem Ok.of {π : Proto O} {R good} (s : Sim e π R) (h : π.RBR good) (t : ∀ a o, R a o → good o → g a) : Ok e g :=
  fun Us => (s Us good h).mono fun a _ ⟨o, r, y⟩ => t a o r.2 y
/-- No root, no column; all ends meet Q. -/
def Flat (Q : α → Prop) : XP α → Prop
  | .pure a => Q a
  | .fail => True
  | .send _ _ k => ∀ w, Flat Q (k w)
  | .round _ _ _ _ k => ∀ w, Flat Q (k w)
  | _ => False
theorem Flat.bind {f : α → XP β} (h : Flat g e) (t : ∀ a, g a → Flat g' (f a)) : Flat g' (e.bind f) := by
  induction e with
  | pure => exact t _ h
  | send _ _ _ i => exact fun w => i w (h w)
  | round _ _ _ _ _ i => exact fun w => i w (h w)
  | _ => exact h
theorem Flat.test {c : Bool} {k} (h : Flat g (k ())) : Flat g (test c k) := by unfold XP.test; split; exacts [h, trivial]
noncomputable def toP (f : α → O) (z : O) : XP α → Proto O
  | .pure a => .done (f a)
  | .send n _ k => .send {w : V // w.size = n} fun w => toP f z (k w)
  | .round b n f0 f1 k => .coin (2 ^ b / 2 ^ 133) (Fin n → F) fun c => if offSub (.ofFn c) f0 f1 then toP f z (k (.ofFn c)) else .done z
  | _ => .done z
theorem Flat.sim (f : α → O) (z) (h : Flat g e) : Sim e (toP f z e) fun a o => g a ∧ o = f a := by
  induction e with
  | pure => exact .pure ⟨h, rfl⟩
  | fail => exact .fail
  | send _ _ _ i => exact .send fun w s => .msg ⟨w, s⟩ (i w (h w))
  | round _ _ _ _ _ i => exact fun Us => .round id le_rfl (fun _ => Pr_mono fun _ x => x.2) fun c x => by rw [id, if_pos x]; exact i _ (h _) Us
  | _ => exact h.elim
theorem rbr_of {f : α → O} {z good Us} (hz : good z) (h : e.Safe (fun a _ => good (f a)) Us) : (toP f z e).RBR good := by
  induction e with
  | pure => exact h
  | send _ _ _ i => exact fun w => i _ (h w w.2)
  | round _ _ _ _ _ i =>
    refine ⟨_, h.trans_eq (by norm_num), fun c n => ?_⟩
    dsimp only; split
    exacts [i _ (by_contra fun x => n ⟨‹_›, x⟩), hz]
  | _ => exact hz
end
theorem ne_add {v a t : F} (h : v ≠ a + t) : v + a ≠ t := fun e => h (by rw [← e, add_left_comm, aa, add_zero])
noncomputable def ml (r : List F) : (ℕ → F) →ₗ[F] F := ∑ i ∈ range (2 ^ r.length), eqN (r[·]!) r.length i • LinearMap.proj i
theorem ml_apply (r t) : ml r t = ∑ i ∈ range (2 ^ r.length), eqN (r[·]!) r.length i * t i := by simp [ml]
theorem eqL_get {r : List F} {i} (h : i < 2 ^ r.length) : (eqL r)[i]! = eqN (r[·]!) r.length i := by
  rw [eqL, eqt_N _ h]; simp
theorem ml_nil (t) : ml [] t = t 0 := by simp [ml_apply, eqN, tenN]
theorem ml_cons (y r t) : ml (y :: r) t = ml r fun i => (1 - y) * t (2 * i) + y * t (2 * i + 1) := by
  rw [ml_apply, ml_apply, List.length_cons, pow_succ', sum_mul_range, add_comm _ 1]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ, sum_range_one, eqN_add, eqN_add, pow_one, mod_of two_pos, mod_of one_lt_two, div_of two_pos, div_of one_lt_two]
  simp only [add_comm 1, List.getElem!_cons_succ]
  simp [eqN, tenN]; ring
theorem ml_const (r) (C : F) : ml r (fun _ => C) = C := by simp [ml_apply, ← sum_mul, eqN, sum_ten]
theorem ml_live {r : List F} {N} (h : N ≤ 2 ^ r.length) (t : ℕ → F) : ml r (fun i => if i < N then t i else 0) = ∑ i ∈ range N, (eqL r)[i]! * t i := by
  rw [ml_apply, ← sum_subset (range_mono h) fun i _ x => by rw [if_neg (by simpa using x), mul_zero]]
  exact sum_congr rfl fun i x => by rw [if_pos (mem_range.1 x), eqL_get ((mem_range.1 x).trans_le h)]
theorem ml_mle {n} {r : List F} {ξ : Fin n → F} (l : r.length = n) (h : ∀ i : Fin n, r[i.1]! = ξ i) (t : ℕ → F) :
    mle (fun c => t (Nat.ofBits c)) ξ = ml r t := by
  rw [ml_apply, l, ← sum_ofBits]; exact sum_congr rfl fun c _ => by rw [eqw_N (y := (r[·]!)) h]; rfl
theorem ml_sum {ι : Type} (r) (s : Finset ι) (c : ι → F) (t : ι → ℕ → F) : ml r (fun i => ∑ k ∈ s, c k * t k i) = ∑ k ∈ s, c k * ml r (t k) := by
  simp only [← smul_eq_mul (c _), ← map_smul, ← map_sum]; exact congrArg _ (funext fun i => by simp)
/-- f is a sum of products of tables, g the same sum at a point. -/
inductive Bil : (ℕ → F) → (List F → F) → Prop
  | mul (a b) : Bil (fun i => a i * b i) fun r => ml r a * ml r b
  | add {f g f' g'} : Bil f g → Bil f' g' → Bil (fun i => f i + f' i) fun r => g r + g' r
namespace Bil
variable {f f' : ℕ → F} {g g' : List F → F}
theorem congr (h : Bil f g) (e : ∀ i, f' i = f i) (e' : ∀ r, g' r = g r) : Bil f' g' := by rwa [funext e, funext e']
theorem lin (a) : Bil a (ml · a) := (mul a fun _ => 1).congr (by simp) (by simp [ml_const])
theorem const (C) : Bil (fun _ => C) fun _ => C := (lin _).congr (fun _ => rfl) fun r => (ml_const r C).symm
theorem smul (c : F) (h : Bil f g) : Bil (c * f ·) (c * g ·) := by
  induction h with
  | mul a b => exact (mul (c • a) b).congr (by simp [mul_assoc]) (by simp [mul_assoc])
  | add _ _ i j => exact (i.add j).congr (fun _ => mul_add ..) fun _ => mul_add ..
theorem sum {ι : Type} {f : ι → ℕ → F} {g : ι → List F → F} (s : Finset ι) (h : ∀ k ∈ s, Bil (f k) (g k)) :
    Bil (fun i => ∑ k ∈ s, f k i) fun r => ∑ k ∈ s, g k r := by
  induction s using Finset.induction_on with
  | empty => exact const 0
  | insert _ _ n i => exact ((h _ (mem_insert_self ..)).add (i fun k m => h k (mem_insert_of_mem m))).congr (fun _ => sum_insert n) fun _ => sum_insert n
theorem nil (h : Bil f g) : g [] = f 0 := by induction h <;> simp [ml_nil, *]
theorem step (h : Bil f g) : ∃ a b c : ℕ → F, (∀ i, f (2 * i) = a i ∧ f (2 * i + 1) = a i + b i + c i) ∧
    ∀ y, Bil (a + y • b + y ^ 2 • c) fun r => g (y :: r) := by
  induction h with
  | mul a b => exact ⟨fun i => a (2 * i) * b (2 * i), fun i => a (2 * i) * (b (2 * i + 1) - b (2 * i)) + (a (2 * i + 1) - a (2 * i)) * b (2 * i),
      fun i => (a (2 * i + 1) - a (2 * i)) * (b (2 * i + 1) - b (2 * i)), fun i => ⟨rfl, by ring⟩,
      fun y => (mul (fun i => (1 - y) * a (2 * i) + y * a (2 * i + 1)) fun i => (1 - y) * b (2 * i) + y * b (2 * i + 1)).congr
        (fun i => by simp; ring) fun r => by rw [← ml_cons, ← ml_cons]⟩
  | add _ _ i j =>
    obtain ⟨a, b, c, x, y⟩ := i
    obtain ⟨a', b', c', x', y'⟩ := j
    exact ⟨a + a', b + b', c + c', fun i => by simp only [x, x', Pi.add_apply]; exact ⟨trivial, by ring⟩,
      fun z => ((y z).add (y' z)).congr (fun i => by simp; ring) fun _ => rfl⟩
theorem eqs : ∀ (r : List F) {f g v}, Bil f g → v ≠ ml r f → Ok (eqs r v) fun s => s.1.length = r.length ∧ s.2 ≠ g s.1
  | [], _, _, _, h, n => .pure ⟨rfl, n.trans_eq ((ml_nil _).trans h.nil.symm)⟩
  | x :: r, f, g, v, h, n => by
    obtain ⟨a, b, c, e, k⟩ := h.step
    refine (Ok.of (g := fun o => o.2 ≠ ml r (a + o.1 • b + o.1 ^ 2 • c)) (sim_eqr Function.bijective_id x v)
      ((red_eq1 x (ml r a, ml r b, ml r c)).1 v (n.trans_eq ?_)) ?_).bind fun o y => (eqs r (k o.1) y).bind fun s z => .pure ⟨congrArg (· + 1) z.1, z.2⟩
    · rw [ml_cons, show (fun i => (1 - x) * f (2 * i) + x * f (2 * i + 1)) = (1 - x) • a + x • (a + b + c) from funext fun i => by simp [e, mul_add]]
      simp [Seal.ev]; ring
    · rintro o _ rfl y; exact y.trans_eq (by simp [Seal.ev, mul_comm])
theorem sums : ∀ (n i : ℕ) {f g v}, Bil f g → v ≠ ∑ c ∈ range (2 ^ n), f c →
    Ok (rounds (fun _ => sumr id) n i v) fun s => s.1.length = n ∧ s.2 ≠ g s.1
  | 0, _, _, _, _, h, n => .pure ⟨rfl, by simpa [h.nil] using n⟩
  | m + 1, i, f, g, v, h, n => by
    obtain ⟨a, b, c, e, k⟩ := h.step
    refine (Ok.of (g := fun o => o.2 ≠ ∑ j ∈ range (2 ^ m), (a + o.1 • b + o.1 ^ 2 • c) j) (sim_sumr Function.bijective_id v)
      ((red_sum1 (∑ j ∈ range (2 ^ m), a j, ∑ j ∈ range (2 ^ m), b j, ∑ j ∈ range (2 ^ m), c j)).1 v (n.trans_eq ?_)) ?_).bind
      fun o y => (sums m _ (k o.1) y).bind fun s z => .pure ⟨congrArg (· + 1) z.1, z.2⟩
    · rw [pow_succ', sum_mul_range]
      simp [Seal.ev, sum_range_succ, e, sum_add_distrib]
    · rintro o _ rfl y; exact y.trans_eq (by simp [Seal.ev, mul_comm, sum_add_distrib, mul_sum, sum_mul])
end Bil
theorem unfold {n} (x y : F) (w : V) (u A : ℕ → F) (h : ∀ j < n, u j = if j < (n + 1) / 2 then w[j]! * x else w[j - (n + 1) / 2]! * y) :
    ∑ j ∈ range ((n + 1) / 2), w[j]! * halve n x y A j = ∑ j ∈ range n, u j * A j := by
  have e : ∀ j, w[j]! * halve n x y A j = w[j]! * x * A j + if j < n - (n + 1) / 2 then w[j]! * y * A ((n + 1) / 2 + j) else 0 := fun j => by
    simp only [halve, LinearMap.pi_apply]; split_ifs <;> first | omega | (simp; ring)
  rw [sum_congr (s₁ := range n) rfl fun j m => by rw [h j (mem_range.1 m)], sum_congr rfl fun j _ => e j, sum_add_distrib, ← sum_filter]
  generalize hh : (n + 1) / 2 = m
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun j l => by rw [if_pos (mem_range.1 l)]
  · exact sum_congr (by ext; simp; omega) fun j l => by rw [if_neg (by omega), Nat.add_sub_cancel_left]
theorem sim_cross : ∀ k n p v v', v' = v → Sim (cross k n p v') (Seal.cross k n p v) fun a o => a.2.2 = o.2 ∧
    (∀ A, o.1.1 A = ∑ j ∈ range n, a.1[j]! * A j) ∧ ∀ A, o.1.2 A = ∑ j ∈ range n, a.2.1[j]! * A j
  | 0, n, p, _, v, rfl => .send fun a s => .msg (fun i : Fin n => a[i.1]!) <| .round (.refl _) (by simpa using lab_le (d := 1) (b := 6) (by decide)) fun c =>
    .pure ⟨by simp [dot_eq, sum_range, ofFn_get, div_eq_mul_inv], fun A => by
      rw [sum_range]; simp [get_map, ofFn_get, div_eq_mul_inv], fun A => by rw [sum_range]; simp [get_map, s, div_eq_mul_inv]⟩
  | k + 1, n, p, _, v, rfl => .send fun m _ => .msg (m[0]!, m[1]!) <| .one Function.bijective_id (lab_le (d := 3) (by decide)) fun x => by
    by_cases z : x[0]! = 0 <;> simp only [Proto.bind, id, z, if_true, if_false] <;>
    exact (sim_cross k _ _ _ _ (by simp only [Seal.ev]; ring)).bind fun w o h => .pure ⟨h.1,
      fun A => (h.2.1 _).trans (unfold _ _ _ _ _ fun j l => by rw [tab_get _ l]; simp only [mul_one]),
      fun A => (h.2.2 _).trans (unfold _ _ _ _ _ fun j l => by rw [tab_get _ l]; simp only [mul_one])⟩
theorem ok_cross (k n) {v Λ} (A B : ℕ → F) (h : v ≠ ∑ j ∈ range n, A j * B j + Λ) :
    Ok (cross k n 1 v) fun w => w.2.2 ≠ ∑ j ∈ range n, w.1[j]! * A j + ∑ j ∈ range n, w.2.1[j]! * B j + Λ :=
  .of (sim_cross k n 1 v v rfl) ((red_cross Λ k n 1 A B one_ne_zero).1 v (by rwa [one_mul])) fun a o r y => by rwa [r.1, ← r.2.1, ← r.2.2]
end ByteValidator.SealFront
