import Foundations.Prob.Indist

/-! Defines oracle circuits of bounded size and indistinguishability of oracle experiments against them. Proves
closure under composition, pairing and oracle simulation, and that indistinguishable strings yield
indistinguishable oracle experiments. -/

noncomputable section

namespace Pke

variable {Q R α β γ : Type} [Bits Q] [Bits R] [Bits α] [Bits β] [Bits γ] {s s' t c : ℕ} {ε δ : ℝ}

/-- `A` has an oracle circuit of size `s`: whenever the oracle is computed by a circuit of size `c`, `A` with that
oracle is computed by a circuit of size `s (c + 1)`. -/
def OracleCirc (A : (Q → R) → α → β) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Bits γ] (O : γ → Q → R) (c : ℕ), HasCirc (fun p : γ × Q => O p.1 p.2) c →
    HasCirc (fun p : γ × α => A (O p.1) p.2) (s * (c + 1))

theorem OracleCirc.mono {A : (Q → R) → α → β} (h : OracleCirc A s) (hs : s ≤ t) : OracleCirc A t :=
  fun γ _ O c hO => (h γ O c hO).mono (Nat.mul_le_mul_right _ hs)

/-- An ordinary circuit is an oracle circuit that makes no query. -/
theorem HasCirc.oracleCirc {A : α → β} (h : HasCirc A s) : OracleCirc (fun (_ : Q → R) => A) s :=
  fun _ _ _ c _ => (h.comp_proj IsProj.id.snd).mono (Nat.le_mul_of_pos_right s c.succ_pos)

theorem OracleCirc.comp_proj {A : (Q → R) → β → γ} (h : OracleCirc A s) {f : α → β} (hf : IsProj f) :
    OracleCirc (fun O x => A O (f x)) s :=
  fun δ _ O c hO => (h δ O c hO).comp_proj (IsProj.id.fst.prodMk (hf.comp IsProj.id.snd))

/-- Applying projections to the queries and to the answers preserves the size. -/
theorem OracleCirc.comp_oracle {Q' R' : Type} [Bits Q'] [Bits R'] {A : (Q' → R') → α → β} (h : OracleCirc A s)
    {q : Q' → Q} {r : R → R'} (hq : IsProj q) (hr : IsProj r) : OracleCirc (fun O => A fun x => r (O (q x))) s :=
  fun γ _ O c hO => h γ (fun k x => r (O k (q x))) c
    (hr.comp_circ (hO.comp_proj (IsProj.id.fst.prodMk (hq.comp IsProj.id.snd))))

/-- A circuit of size `t` applied to the input together with the output adds `t` to the size. -/
theorem OracleCirc.share {A : (Q → R) → α → β} (h : OracleCirc A s) {g : α × β → γ} (hg : HasCirc g t) :
    OracleCirc (fun O x => g (x, A O x)) (s + t) := fun δ _ O c hO =>
  (hg.comp ((IsProj.id.snd.hasCirc (s := 0)).prodMk (h δ O c hO))).mono <| by
    have : t ≤ t * (c + 1) := Nat.le_mul_of_pos_right t c.succ_pos
    rw [Nat.add_mul]
    omega

/-- Composition of two oracle circuits; the sizes add. -/
theorem OracleCirc.comp {A : (Q → R) → β → γ} {B : (Q → R) → α → β} (hA : OracleCirc A s) (hB : OracleCirc B t) :
    OracleCirc (fun O x => A O (B O x)) (s + t) := fun δ _ O c hO =>
  ((hB δ O c hO).share ((hA δ O c hO).comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd))).mono <| by
    rw [Nat.add_mul, Nat.add_comm]

theorem OracleCirc.prodMk {A : (Q → R) → α → β} {B : (Q → R) → α → γ} (hA : OracleCirc A s) (hB : OracleCirc B t) :
    OracleCirc (fun O x => (A O x, B O x)) (s + t) :=
  fun δ _ O c hO => ((hA δ O c hO).prodMk (hB δ O c hO)).mono (Nat.add_mul ..).ge

/-- The oracle is simulated: each answer is computed from the query and a single answer of another oracle. -/
theorem OracleCirc.wrap {Q' R' : Type} [Bits Q'] [Bits R'] {A : (Q' → R') → α → β} (h : OracleCirc A s) {q : Q' → Q}
    {r : R × Q' → R'} (hq : IsProj q) (hr : HasCirc r t) :
    OracleCirc (fun O => A fun x => r (O (q x), x)) (s * (t + 1)) := fun δ _ O c hO =>
  (h δ (fun k x => r (O k (q x), x)) _ ((hO.comp_proj (IsProj.id.fst.prodMk (hq.comp IsProj.id.snd))).share
    (hr.comp_proj (IsProj.id.snd.prodMk IsProj.id.fst.snd)))).mono <| by
    rw [Nat.mul_assoc, Nat.succ_mul t, Nat.mul_succ t]
    exact Nat.mul_le_mul_left s (by omega)

/-- An oracle circuit becomes an ordinary circuit when both oracle and input are computed from a common string. -/
theorem OracleCirc.hasCirc {A : (Q → R) → α → β} (h : OracleCirc A s) {O : γ → Q → R} {f : γ → α}
    (hO : HasCirc (fun p : γ × Q => O p.1 p.2) c) (hf : HasCirc f t) :
    HasCirc (fun x => A (O x) (f x)) (s * (c + 1) + t) :=
  (hf.share (h γ O c hO)).mono (Nat.add_comm _ _).le

/-- Two experiments, each supplying an oracle and an input, are distinguished by oracle circuits of size `s` with
advantage at most `ε`. -/
def OracleIndist (s : ℕ) (ε : ℝ) (μ ν : Law ((Q → R) × α)) : Prop :=
  ∀ A : (Q → R) → α → F2, OracleCirc A s → |(μ.pr fun p => A p.1 p.2 = 1) - ν.pr fun p => A p.1 p.2 = 1| ≤ ε

variable {μ ν π : Law ((Q → R) × α)}

theorem OracleIndist.symm (h : OracleIndist s ε μ ν) : OracleIndist s ε ν μ :=
  fun A hA => (abs_sub_comm _ _).trans_le (h A hA)
/-- Computing oracle and input from indistinguishable strings gives indistinguishable oracle experiments. -/
theorem Indist.oracle {μ ν : Law γ} (h : μ ≈[s', ε] ν) {O : γ → Q → R} {f : γ → α}
    (hO : HasCirc (fun p : γ × Q => O p.1 p.2) c) (hf : HasCirc f t) (hs : s * (c + 1) + t ≤ s') :
    OracleIndist s ε (μ.map fun x => (O x, f x)) (ν.map fun x => (O x, f x)) :=
  fun A hA => h (fun x => A (O x) (f x)) ((hA.hasCirc hO hf).mono hs)

end Pke
