import Validator.ValidatorProofs.Serial
import Validator.Statement
import Validator.ValidatorProofs.Unif
import Validator.ValidatorProofs.Run
/-! Programs that only fill the log: from g, with at most n calls, all in S, a log in Q is reached but for chance ε. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core
def Log.put (g : Log) (p : Pt) (a : Ans) : Log := fun q => (g q).or (if p = q then some a else none)
def Log.Le (g h : Log) : Prop := ∀ p a, g p = some a → h p = some a
/-- h holds g and differs from it in S only. -/
def Grow (S : Pt → Prop) (g h : Log) : Prop := g.Le h ∧ ∀ p, ¬ S p → h p = g p
variable {S S' : Pt → Prop} {g h k : Log}
theorem Log.Le.refl (g : Log) : g.Le g := fun _ _ => id
theorem Log.Le.trans (x : g.Le h) (y : h.Le k) : g.Le k := fun p a e => y p a (x p a e)
theorem Log.le_put (g : Log) (p a) : g.Le (g.put p a) := fun q b e => by rw [Log.put, e]; rfl
theorem Log.put_self {p} (n : g p = none) (a) : g.put p a p = some a := by rw [Log.put, n, if_pos rfl]; rfl
theorem Log.put_ne {p q} (n : p ≠ q) (a) : g.put p a q = g q := by rw [Log.put, if_neg n, Option.or_none]
theorem Grow.refl (g : Log) : Grow S g g := ⟨.refl g, fun _ _ => rfl⟩
theorem Grow.trans (x : Grow S g h) (y : Grow S h k) : Grow S g k := ⟨x.1.trans y.1, fun p n => (y.2 p n).trans (x.2 p n)⟩
theorem Grow.mono (x : Grow S g h) (s : ∀ p, S p → S' p) : Grow S' g h := ⟨x.1, fun p n => x.2 p (mt (s p) n)⟩
theorem Grow.put {p} (s : S p) (a) : Grow S g (g.put p a) := ⟨g.le_put p a, fun _ n => Log.put_ne (by rintro rfl; exact n s) a⟩
/-- No point of S was asked. -/
def New (S : Pt → Prop) (g : Log) : Prop := ∀ p, S p → g p = none
theorem New.ext (n : New S g) (x : Grow S' g h) (d : ∀ p, S p → ¬ S' p) : New S h := fun p s => (x.2 p (d p s)).trans (n p s)
theorem Q.run_mono {α : Type} (l : g.Le h) {x : α} : ∀ t : Q α, t.run g = some x → t.run h = some x
  | .done _, e => e
  | .ask p _ t, e => by
    obtain ⟨a, u, v⟩ := Option.bind_eq_some_iff.1 e
    rw [Q.run, l p a u]; exact run_mono l _ v
theorem Sq.Tr.mono {α : Type} {f : Log → Option α} (t : Sq.Tr f) (l : g.Le h) {x} (e : f g = some x) : f h = some x :=
  t.ex.elim fun t u => (u h).trans (by rw [Q.run_mono l t (Option.join_eq_some_iff.1 ((u g).symm.trans e))]; rfl)
def Reach (S : Pt → Prop) (Q : Log → Prop) : ℕ → Log → ℝ → Prop
  | 0, g, ε => ind (¬ Q g) ≤ ε
  | n + 1, g, ε => ind (¬ Q g) ≤ ε ∨ ∃ p, S p ∧ g p = none ∧ ∃ e : Ans → ℝ, (U Ans).E e ≤ ε ∧ ∀ a, Reach S Q n (g.put p a) (e a)
namespace Reach
variable {Q Q' : Log → Prop} {n n' : ℕ} {ε ε' : ℝ}
theorem stop (x : ind (¬ Q g) ≤ ε) : ∀ n, Reach S Q n g ε
  | 0 => x
  | _ + 1 => .inl x
theorem here (x : Q g) : Reach S Q 0 g 0 := (ind_neg (not_not.2 x)).le
theorem le0 : ∀ {n n' g ε ε'}, Reach S Q n g ε → n ≤ n' → ε ≤ ε' → Reach S Q n' g ε'
  | 0, _, _, _, _, x, _, e => stop (le_trans x e) _
  | _ + 1, _ + 1, _, _, _, x, l, e => x.imp (le_trans · e) fun ⟨p, s, u, f, v, w⟩ => ⟨p, s, u, f, v.trans e, fun a => le0 (w a) (by omega) le_rfl⟩
theorem le (x : Reach S Q n g ε) (l : n ≤ n') (e : ε ≤ ε') : Reach S Q n' g ε' := le0 x l e
theorem bind0 (s : ∀ p, S p → S' p) (e0 : 0 ≤ ε') : ∀ {n g ε}, Reach S Q n g ε → (∀ h, Grow S g h → Q h → Reach S' Q' n' h ε') → Reach S' Q' (n' + n) g (ε + ε') := by
  have z : ∀ {n g ε}, ind (¬ Q g) ≤ ε → (∀ h, Grow S g h → Q h → Reach S' Q' n' h ε') → Reach S' Q' (n' + n) g (ε + ε') := fun {n g ε} x t => by
    by_cases q : Q g
    · exact (t g (.refl g) q).le (by omega) (le_add_of_nonneg_left ((ind_nonneg _).trans x))
    · exact stop ((ind_le_one _).trans (by rw [ind_pos q] at x; linarith)) _
  intro n
  induction n with
  | zero => exact z
  | succ n ih =>
    rintro g ε (x | ⟨p, a, u, f, v, w⟩) t
    · exact z x t
    · exact .inr ⟨p, s p a, u, fun b => f b + ε', by rw [Law.E_add, Law.E_const]; linarith, fun b => ih (w b) fun h y => t h ((Grow.put a b).trans y)⟩
/-- The first part calls in S only. -/
theorem bind (x : Reach S Q n g ε) (s : ∀ p, S p → S' p) (e0 : 0 ≤ ε') (t : ∀ h, Grow S g h → Q h → Reach S' Q' n' h ε') : Reach S' Q' (n + n') g (ε + ε') :=
  Nat.add_comm n n' ▸ bind0 s e0 x t
theorem mono (x : Reach S Q n g ε) (s : ∀ p, S p → S' p) (q : ∀ h, Grow S g h → Q h → Q' h) : Reach S' Q' n g ε :=
  (x.bind s le_rfl fun h a b => here (q h a b)).le le_rfl (add_zero _).le
theorem imp (x : Reach S Q n g ε) (q : ∀ h, Grow S g h → Q h → Q' h) : Reach S Q' n g ε := x.mono (fun _ => id) q
/-- A first part that cannot fail. -/
theorem sure (x : Reach S Q n g 0) (s : ∀ p, S p → S' p) (e0 : 0 ≤ ε') (t : ∀ h, Grow S g h → Q h → Reach S' Q' n' h ε') : Reach S' Q' (n + n') g ε' :=
  (x.bind s e0 t).le le_rfl (zero_add _).le
theorem call (p : Pt) : Reach (· = p) (fun h => ∃ a, h p = some a) 1 g 0 := by
  cases e : g p with
  | some a => exact .inl (here (S := (· = p)) (Q := fun h => ∃ a, h p = some a) ⟨a, e⟩)
  | none => exact .inr ⟨p, rfl, e, fun _ => 0, (Law.E_const _ _).le, fun a => here ⟨a, Log.put_self e a⟩⟩
/-- One call, new or not, then the rest. -/
theorem ask (p : Pt) (s : S p) (e0 : 0 ≤ ε) (t : ∀ h a, Grow (· = p) g h → h p = some a → Reach S Q n h ε) : Reach S Q (n + 1) g ε :=
  ((call p).sure (fun _ e => e ▸ s) e0 fun h x ⟨a, y⟩ => t h a x y).le (Nat.add_comm _ _).le le_rfl
/-- Parts for all members of a list, each kept by larger logs. -/
theorem all {ι : Type} {P : ι → Log → Prop} (m : ∀ i g h, g.Le h → P i g → P i h) : ∀ (l : List ι) g, (∀ i ∈ l, ∀ h, Grow S g h → Reach S (P i) n h 0) →
    Reach S (fun h => ∀ i ∈ l, P i h) (l.length * n) g 0
  | [], _, _ => (here nofun).le (Nat.zero_le _) le_rfl
  | i :: l, g, t => ((t i (.head _) g (.refl g)).sure (fun _ => id) le_rfl fun h x y => (all m l h fun j a k z => t j (.tail _ a) k (x.trans z)).imp
      fun k z w => (List.forall_mem_cons (p := (P · k))).2 ⟨m i h k z.1 y, w⟩).le (n' := (l.length + 1) * n) (by rw [Nat.succ_mul]; omega) le_rfl
/-- New points w i, .., w (i + N - 1) are asked in turn until an answer is good. -/
theorem tries {p : ℝ} (p1 : p ≤ 1) (w : ℕ → Pt) (E : Ans → Prop) (pe : p ≤ (U Ans).P E) {M} (inj : ∀ i < M, ∀ j < M, w i = w j → i = j) :
    ∀ N i g, i + N = M → (∀ j < M, i ≤ j → g (w j) = none) → Reach (fun v => ∃ j < M, v = w j)
      (fun h => ∃ j < M, i ≤ j ∧ (∃ a, h (w j) = some a ∧ E a) ∧ ∀ k < j, i ≤ k → ∃ a, h (w k) = some a ∧ ¬ E a) N g ((1 - p) ^ N)
  | 0, _, _, _, _ => (ind_le_one _).trans_eq (pow_zero _).symm
  | N + 1, i, g, e, fr => by
    have u := fr i (by omega) le_rfl
    refine .inr ⟨w i, ⟨i, by omega, rfl⟩, u, fun a => ind (¬ E a) * (1 - p) ^ N, ?_, fun a => ?_⟩
    · rw [Law.E_mul', pow_succ']
      exact mul_le_mul_of_nonneg_right (((U Ans).P_not _).trans_le (sub_le_sub_left pe _)) (pow_nonneg (sub_nonneg.2 p1) _)
    by_cases x : E a
    · exact (here ⟨i, by omega, le_rfl, ⟨a, Log.put_self u a, x⟩, fun _ _ _ => by omega⟩).le N.zero_le (by simp only [ind_neg (not_not.2 x), zero_mul, le_rfl])
    · refine ((tries p1 w E pe inj N (i + 1) _ (by omega) fun j l m => (Log.put_ne (fun y => ?_) _).trans (fr j l (by omega))).imp
        fun h y ⟨j, l, m, b, c⟩ => ⟨j, l, by omega, b, fun k r t => ?_⟩).le le_rfl (by simp only [ind_pos x, one_mul, le_rfl])
      · have := inj i (by omega) j l y; omega
      · by_cases d : k = i
        exacts [⟨a, d ▸ y.1 _ _ (Log.put_self u a), x⟩, c k r (by omega)]
theorem few (b j : ℕ) : (1 - 1 / 2 ^ b : ℝ) ^ 2 ^ (b + j) ≤ 1 / 2 ^ j := by
  have p0 : (0 : ℝ) < 1 / 2 ^ b := by positivity
  have p1 : (1 : ℝ) / 2 ^ b ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have a := one_add_mul_le_pow (a := (1 : ℝ) / 2 ^ b) (by linarith) (2 ^ (b + j))
  rw [show ((2 ^ (b + j) : ℕ) : ℝ) * (1 / 2 ^ b) = 2 ^ j by push_cast; rw [pow_add]; field_simp] at a
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans a) (pow_nonneg (by linarith) _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
/-- Sharper: (1 - 2^-b)^(k 2^b) ≤ 2^-k. -/
theorem few' (b k : ℕ) : (1 - 1 / 2 ^ b : ℝ) ^ (2 ^ b * k) ≤ 1 / 2 ^ k := by
  have p0 : (0 : ℝ) < 1 / 2 ^ b := by positivity
  have p1 : (1 : ℝ) / 2 ^ b ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have a := one_add_mul_le_pow (a := (1 : ℝ) / 2 ^ b) (by linarith) (2 ^ b)
  rw [show ((2 ^ b : ℕ) : ℝ) * (1 / 2 ^ b) = 1 by push_cast; field_simp] at a
  rw [pow_mul, ← one_div_pow (2 : ℝ) k]
  refine pow_le_pow_left₀ (pow_nonneg (by linarith) _) ?_ _
  rw [le_div_iff₀ two_pos]
  refine (mul_le_mul_of_nonneg_left (one_add_one_eq_two.ge.trans a) (pow_nonneg (by linarith) _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
/-- **Grinding**: the first good answer among k 2^b new points, for an event of chance 2^-b; it fails with chance 2^-k. -/
theorem grind (b k : ℕ) (w : ℕ → Pt) (E : Ans → Prop) (pe : 1 / 2 ^ b ≤ (U Ans).P E) (inj : ∀ i < 2 ^ b * k, ∀ j < 2 ^ b * k, w i = w j → i = j)
    (fr : ∀ j < 2 ^ b * k, g (w j) = none) : Reach (fun v => ∃ j < 2 ^ b * k, v = w j)
      (fun h => ∃ j < 2 ^ b * k, (∃ a, h (w j) = some a ∧ E a) ∧ ∀ i < j, ∃ a, h (w i) = some a ∧ ¬ E a) (2 ^ b * k) g (1 / 2 ^ k) :=
  ((tries ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)) w E pe inj _ 0 g (Nat.zero_add _) fun j l _ => fr j l).imp
    fun _ _ ⟨j, l, _, a, c⟩ => ⟨j, l, a, fun i m => c i m i.zero_le⟩).le le_rfl (few' b k)
/-! Inner calls of letter a; all calls of letter a. -/
def _root_.ByteValidator.Inn (a : ℕ) (p : Pt) : Prop := p[0]! = Fin.ofNat 256 a ∧ p[1]! < 2
def _root_.ByteValidator.Let (a : ℕ) (p : Pt) : Prop := p[0]! = Fin.ofNat 256 a
theorem go (a) : ∀ k i f r c p d o g, f < 2 → Reach (Inn a) (fun h => ∃ c' l, gbGo h a k i f r c p d o =
    some (gpt a ((if k = 0 then f else 0) + 2) (if k = 0 then r else 0) 0 c' (if k = 0 then p else (d.drop (80 * (k - 1))).take 80), l)) k g 0
  | 0, _, _, _, _, _, _, _, _, _ => here ⟨_, _, rfl⟩
  | k + 1, i, f, r, c, p, d, o, g, l => ask (gpt a f r i c p) ⟨rfl, show f % 256 < 2 by omega⟩ le_rfl fun h y _ e =>
    (go a k (i + 1) 0 0 ((y 0).1.take 40) (d.take 80) (d.drop 80) (gpt a f r i c p :: o) h two_pos).imp fun t x ⟨c', l, z⟩ => ⟨c', l, by
      rw [gbGo, x.1 _ _ e, Option.bind_some, z]
      cases k <;> simp [Nat.mul_add, Nat.add_comm]⟩
theorem gb (a ro d) : Reach (Inn a) (fun h => ∃ z, gb h a ro d = some z ∧ Let a z.1) (d.length / 80) g 0 :=
  ((go a _ _ _ _ _ _ _ _ g one_lt_two).imp fun _ _ ⟨_, _, z⟩ => ⟨_, z, rfl⟩).le (by omega) le_rfl
/-- All calls of a long input. -/
theorem whole (a ro d) : Reach (Let a) (fun h => ∃ z y, ByteValidator.gb h a ro d = some z ∧ h z.1 = some y) (d.length / 80 + 1) g 0 :=
  (gb a ro d).sure (fun _ x => x.1) le_rfl fun _ _ ⟨z, e, l⟩ => (call z.1).mono (fun _ x => x ▸ l) fun _ x ⟨y, u⟩ => ⟨z, y, (Sq.gb' a ro d).mono x.1 e, u⟩
theorem dig (a ro d n) : Reach (Let a) (fun h => ∃ z, dig h a ro d n = some z ∧ z.1.length = min n 64) (d.length / 80 + 1) g 0 :=
  (whole a ro d).imp fun _ _ ⟨z, y, e, u⟩ => ⟨_, by rw [ByteValidator.dig, e, Option.bind_some, u]; rfl, by simp [(y 0).2]⟩
/-- The log after the answers l. -/
def run : Log → (List Ans → Pt) → List Ans → Log
  | g, _, [] => g
  | g, f, a :: l => run (g.put (f []) a) (fun x => f (a :: x)) l
theorem run_snoc (a) : ∀ l g f, run g f (l ++ [a]) = (run g f l).put (f l) a
  | [], _, _ => rfl
  | _ :: l, _, _ => run_snoc a l _ _
theorem le_run : ∀ l (g : Log) f, g.Le (run g f l)
  | [], g, _ => .refl g
  | a :: l, g, _ => (g.le_put _ a).trans (le_run l _ _)
theorem prog : ∀ {n g ε}, Reach S Q n g ε → ∃ f, ∃ e : List Ans → Log, (U (Tape n)).P (fun ω => ¬ (Q (e (List.ofFn ω)) ∧ Log.Le (e (.ofFn ω)) (run g f (.ofFn ω)))) ≤ ε := by
  have z : ∀ {n g ε}, ind (¬ Q g) ≤ ε → ∃ f, ∃ e : List Ans → Log, (U (Tape n)).P (fun ω => ¬ (Q (e (List.ofFn ω)) ∧ Log.Le (e (.ofFn ω)) (run g f (.ofFn ω)))) ≤ ε :=
    fun {n g ε} x => ⟨fun _ => [], fun _ => g, Law.E_le _ fun ω => (ind_mono fun y q => y ⟨q, le_run _ _ _⟩).trans x⟩
  intro n
  induction n with
  | zero => exact z
  | succ n ih =>
    rintro g ε (x | ⟨p, -, -, f, v, w⟩)
    · exact z x
    choose F e t using fun a => ih (w a)
    refine ⟨fun l => l.casesOn p F, fun l => l.casesOn g e, le_trans ?_ v⟩
    rw [Law.P, ← E_equiv (Fin.consEquiv fun _ => Ans), E_pair]
    refine Law.E_mono _ fun a => le_trans (le_of_eq (Law.E_congr _ fun ω => ?_)) (t a)
    rw [show List.ofFn (Fin.consEquiv (fun _ => Ans) (a, ω)) = a :: .ofFn ω by simp [List.ofFn_succ, Fin.consEquiv]]; rfl
end Reach
end ByteValidator
