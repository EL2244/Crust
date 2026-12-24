import OTCombiners.Definitions.Combiners
import OTCombiners.Candidates.Oracle
import Shared.Complexity.Classes.Oracle
import Shared.Complexity.Machines.Universal
import Shared.Complexity.PolyTime.Bridge
import Shared.LinearAlgebra.Growth
/-!
# Facts about polynomial time

After some lengths of codes come the only two facts that the impossibility proof uses: a polynomial-time oracle
algorithm asks few and short questions, and there are countably many such algorithms.
-/
noncomputable section
namespace OTCombiners
open Complexity Shared

/-! ## Lengths of codes -/

section
variable {α β : Type} [Coded α] [Coded β]

theorem codeLength_pair (a : α) (b : β) : codeLength (a, b) = codeLength a + codeLength b + 1 := by
  simp only [codeLength_eq]
  rfl

theorem codeLength_inl (a : α) : codeLength (.inl a : α ⊕ β) = 1 + codeLength a + 1 := by
  simp only [codeLength_eq]
  rfl

theorem codeLength_inr (b : β) : codeLength (.inr b : α ⊕ β) = 3 + codeLength b + 1 := by
  simp only [codeLength_eq]
  rfl

theorem codeLength_le_inl (a : α) : codeLength a ≤ codeLength (.inl a : α ⊕ β) := by rw [codeLength_inl]; omega

theorem codeLength_le_inr (b : β) : codeLength b ≤ codeLength (.inr b : α ⊕ β) := by rw [codeLength_inr]; omega

theorem codeLength_nat (n : ℕ) : codeLength n = 2 * n + 1 := by rw [codeLength_eq, size_enc_nat]

theorem length_lt_codeLength (l : List α) : l.length < codeLength l := codeLength_eq l ▸ length_lt_size_enc l

theorem codeLength_list_le {l : List α} {n k : ℕ} (short : l.length ≤ n) (h : ∀ a ∈ l, codeLength a ≤ k) :
    codeLength l ≤ n * (k + 1) + 1 := by
  simp only [codeLength_eq] at h ⊢
  exact (size_enc_list_le h).trans (by gcongr)

theorem codeLength_bitstring_le {l : Bitstring} {n : ℕ} (short : l.length ≤ n) : codeLength l ≤ n * 4 + 1 :=
  codeLength_list_le short fun b _ => by cases b <;> decide

theorem View.codeLength_eq (v : View) :
    codeLength v = 2 * v.κ + codeLength v.input + codeLength v.tape + codeLength v.messages + 4 := by
  rw [show codeLength v = codeLength (v.κ, v.input, v.tape, v.messages) from rfl]
  simp only [codeLength_pair, codeLength_nat]
  omega

/-- The code of a view can be told from other strings. -/
@[ptime] theorem View.recognized {I : Type} {e : I → Complexity.Tree} : Recognized e fun _ => View :=
  .of_codes (β := fun _ => ℕ × Bitstring × Bitstring × List Bitstring) (by ptime)
    (fun _ v => (v.κ, v.input, v.tape, v.messages)) (fun _ _ => rfl) fun _ (a, b, c, d) => ⟨⟨a, b, c, d⟩, rfl⟩

/-- A view contains `κ` in unary. -/
theorem View.κ_le_codeLength (v : View) : v.κ ≤ codeLength v := by
  rw [View.codeLength_eq]
  omega

end

theorem polyBounded_of_polyTime {f : ℕ → ℕ} (h : PolyTime f) : PolyBounded f := by
  obtain ⟨M, c, h⟩ := h
  refine PolyBounded.mono (g := fun n => (2 * n + 1 + 1) ^ c) (by fun_prop) fun n => ?_
  have : codeLength (f n) ≤ (codeLength n + 1) ^ c := (h n).length_le
  rw [codeLength_nat, codeLength_nat] at this
  omega

/-- The views of a protocol have polynomial length. -/
theorem Shape.IsPolyTime.short_views {s : Shape} (hs : s.IsPolyTime) :
    ∃ L, PolyBounded L ∧ ∀ κ v, s.Allows κ v → codeLength v ≤ L κ := by
  have := polyBounded_of_polyTime hs.tape
  have := polyBounded_of_polyTime hs.messages
  have := polyBounded_of_polyTime hs.length
  refine ⟨fun κ => 2 * κ + s.tape κ * 4 + s.messages κ * (s.length κ * 4 + 1 + 1) + 15, by fun_prop, fun κ v hv => ?_⟩
  have input := codeLength_bitstring_le hv.input
  have tape := codeLength_bitstring_le hv.tape.le
  have messages := codeLength_list_le hv.messages fun x hx => codeLength_bitstring_le (hv.length x hx).le
  simp only [View.codeLength_eq, hv.parameter]
  omega

/-! ## Few and short questions -/

variable {X Q A Y W Q' A' : Type} [Coded Q]

/-- On the input `x` the algorithm asks at most `n` questions, each of length at most `n`, whatever the answers. -/
structure Within (M : OracleAlgorithm X Q A Y) (x : X) (n : ℕ) : Prop where
  few : M.rounds x ≤ n
  short : ∀ l, l.length < M.rounds x → codeLength (M.query x l) ≤ n

namespace Within
variable {M : OracleAlgorithm X Q A Y} {x : X} {n k : ℕ}

theorem mono (h : Within M x n) (le : n ≤ k) : Within M x k := ⟨h.few.trans le, fun l hl => (h.short l hl).trans le⟩

theorem short_query (h : Within M x n) (O : Q → A) {i : ℕ} (hi : i < M.rounds x) :
    codeLength (M.query x (M.answers O x i)) ≤ n :=
  h.short _ ((M.length_answers O x i).trans_lt hi)

/-- Only the answers to short questions matter. -/
theorem run_congr (h : Within M x n) {O O' : Q → A} (same : ∀ q, codeLength q ≤ n → O q = O' q) :
    M.run O x = M.run O' x := by
  have answers (i : ℕ) (hi : i ≤ M.rounds x) : M.answers O x i = M.answers O' x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [OracleAlgorithm.answers, same _ (h.short_query O hi), ih (by omega), OracleAlgorithm.answers]
  exact congrArg (M.output x) (answers _ le_rfl)

/-- If each short question is answered with `k` queries to another oracle, then `n * k` queries give the output. -/
theorem computes [Nonempty A] (h : Within M x n) {O : W → Q → A} {O' : W → Q' → A'}
    (hO : ∀ q, codeLength q ≤ n → Computes O' (fun w => O w q) k) : Computes O' (fun w => M.run (O w) x) (n * k) := by
  have answer (q : Q) : Computes O' (fun w => if codeLength q ≤ n then O w q else Classical.arbitrary A) k := by
    split_ifs with short
    exacts [hO q short, .const _]
  have answers (i : ℕ) (hi : i ≤ M.rounds x) : Computes O' (fun w => M.answers (O w) x i) (i * k) := by
    induction i with
    | zero => exact .const []
    | succ i ih =>
      rw [Nat.succ_mul]
      refine ((ih (by omega)).bind fun l => (answer (M.query x l)).map fun a => l ++ [a]).congr fun w => ?_
      rw [ite_eq_left (h.short_query _ hi), OracleAlgorithm.answers]
  exact ((answers _ le_rfl).map (M.output x)).mono (Nat.mul_le_mul_right _ h.few)

end Within

theorem exists_within [Coded X] [Coded A] [Coded Y] {M : OracleAlgorithm X Q A Y} (fast : M.IsPolyTime) :
    ∃ t, PolyBounded t ∧ ∀ n x, codeLength x ≤ n → Within M x (t n) := by
  obtain ⟨_, c, rounds⟩ := fast.rounds
  obtain ⟨d, short⟩ := fast.short
  refine ⟨fun n => (n + 1) ^ c + (n + 1) ^ d, by fun_prop, fun n x hx => ⟨?_, fun l hl => ?_⟩⟩
  · have : codeLength (M.rounds x) ≤ (n + 1) ^ c := (rounds x).length_le.trans (Nat.pow_le_pow_left (by omega) c)
    rw [codeLength_nat] at this
    exact le_trans (by omega) (Nat.le_add_right _ _)
  · exact (short x l hl).trans ((Nat.pow_le_pow_left (by omega) d).trans (Nat.le_add_left _ _))

/-- A reduction with advice of polynomial length asks polynomially many questions, of polynomial length. -/
theorem exists_within_advice {M : OracleAlgorithm (Bitstring × View) Q Bitstring Bool} (fast : M.IsPolyTime) {s : Shape}
    (hs : s.IsPolyTime) {a : ℕ → ℕ} (ha : PolyBounded a) :
    ∃ t, PolyBounded t ∧ ∀ κ advice v, advice.length ≤ a κ → s.Allows κ v → Within M (advice, v) (t κ) := by
  obtain ⟨L, hL, views⟩ := hs.short_views
  obtain ⟨t, ht, within⟩ := exists_within fast
  refine ⟨fun κ => t (a κ * 4 + 1 + L κ + 1), ht.comp (by fun_prop), fun κ advice v short hv => within _ _ ?_⟩
  have := codeLength_bitstring_le short
  have := views κ v hv
  rw [codeLength_pair]
  omega

/-- At the security parameter `κ` there are at most `t` messages, and each message and the output take at most `t`
questions, of length at most `t`. -/
structure Construction.Bounded (C : Construction Q) (κ t : ℕ) : Prop where
  messages : C.shape.messages κ ≤ t
  next : ∀ v, C.shape.Allows κ v → Within C.next v t
  output : ∀ v, C.shape.Allows κ v → Within C.output v t

theorem Construction.IsPolyTime.bounded {C : Construction Q} (fast : C.IsPolyTime) :
    ∃ t, PolyBounded t ∧ ∀ κ, C.Bounded κ (t κ) := by
  obtain ⟨L, hL, views⟩ := fast.shape.short_views
  obtain ⟨t, ht, next⟩ := exists_within fast.next
  obtain ⟨u, hu, output⟩ := exists_within fast.output
  refine ⟨fun κ => C.shape.messages κ + t (L κ) + u (L κ),
    ((polyBounded_of_polyTime fast.shape.messages).add (ht.comp hL)).add (hu.comp hL), fun κ => ?_⟩
  dsimp only
  exact ⟨by omega, fun v hv => (next _ v (views κ v hv)).mono (by omega),
    fun v hv => (output _ v (views κ v hv)).mono (by omega)⟩

/-- If each question is answered by one query to the ideal oracle, then the protocol makes few queries to it. -/
theorem Construction.Bounded.fewQueries {C : Construction Q} {κ t : ℕ} (h : C.Bounded κ t) {ι K : Type} {len : ι → ℕ}
    {O : World len × (K → Bool) → Q → Bitstring} (hO : ∀ q, Computes (withHash fun _ => False) (fun w => O w q) 1) :
    FewQueries (fun w => C.run (O w)) κ t where
  messages := h.messages
  next v hv := (((h.next v hv).computes fun q _ => hO q).map fit).mono (Nat.mul_one t).le
  output v hv := ((h.output v hv).computes fun q _ => hO q).mono (Nat.mul_one t).le

/-! ## Countably many algorithms -/

theorem countable_polyTime [Coded X] [Coded Y] : Countable {f : X → Y // PolyTime f} := by
  have described (f : {f : X → Y // PolyTime f}) :
      ∃ (d : Bitstring) (T : X → ℕ), (TuringMachine.ofString d).ComputesIn f.1 T := by
    obtain ⟨M, c, h⟩ := f.2
    obtain ⟨d, hd⟩ := M.exists_description
    exact ⟨d, _, by rwa [← d.append_nil, hd]⟩
  choose d T computes using described
  refine Function.Injective.countable (f := d) fun f g same => Subtype.ext (funext fun x => encode_injective ?_)
  exact (computes f x).unique (same ▸ computes g x)

instance [Coded X] [Coded A] [Coded Y] : Countable {M : OracleAlgorithm X Q A Y // M.IsPolyTime} := by
  have := countable_polyTime (X := X) (Y := ℕ)
  have := countable_polyTime (X := X × List A) (Y := Q)
  have := countable_polyTime (X := X × List A) (Y := Y)
  let parts (M : {M : OracleAlgorithm X Q A Y // M.IsPolyTime}) :
      {f : X → ℕ // PolyTime f} × {f : X × List A → Q // PolyTime f} × {f : X × List A → Y // PolyTime f} :=
    (⟨_, M.2.rounds⟩, ⟨_, M.2.query⟩, ⟨_, M.2.output⟩)
  refine Function.Injective.countable (f := parts) fun M M' same => Subtype.ext ?_
  exact congrArg (fun f => OracleAlgorithm.mk f.1.1 f.2.1.1.curry f.2.2.1.curry) same

end OTCombiners
