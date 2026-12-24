import Concrete.Supply
/-! What column knowledge does and does not exclude when Dec is any function. -/
open Finset BigOperators Classical
set_option exponentiation.threshold 512
namespace TapeTheorems.Witness

/-- A verifier that reads nothing of the proof: it accepts when a witness exists. It has column knowledge with
all errors 0, for every relation, with four rounds and 2^16 columns. -/
noncomputable def blind {Inst Wit : Type} [Inhabited Wit] (R : Inst → Wit → Prop) : IOP Inst Unit Unit Unit Wit where
  last := 3
  ℓ := 2 ^ 16
  law _ := Law.uniform _
  pos _ := {0}
  pos_ne _ := singleton_nonempty _
  pos_sub _ := by simp
  V X _ _ _ := ∃ w, R X w
  V_local _ _ _ _ _ _ := id
  R := R
  ε _ := 0
  ε0 _ := le_rfl
  B _ _ _ _ := False
  B_small _ _ _ _ := (Law.P_false _).le
  Dec X _ _ := if h : ∃ w, R X w then h.choose else default
  CK X f c _ _ A _ h := by
    have ex : ∃ w, R X w := by
      by_contra hn
      exact absurd h (not_lt.mpr ((Law.P_mono _ (B := fun _ => False) fun _ hρ => hn hρ.2).trans (Law.P_false _).le))
    simp only [dif_pos ex]; exact ex.choose_spec
/-- On the approval relation it accepts the blinded key of every note of every key, whoever sends the proof. -/
theorem blind_accepts {Hash : Type} (L : Ledger Hash) [Inhabited (L.Key × Hash)] (sk : L.Key) (o : L.Note)
    (h : o.ak = L.h (.c1 sk)) (c ρ f) :
    (blind fun (y : Hash) (w : L.Key × Hash) => Ledger.Approval (L := L) y w).V o.y c ρ f :=
  ⟨(sk, o.α), by simp [Ledger.Approval, Ledger.Note.y, h]⟩

/-- A verifier that accepts everything has column knowledge with errors below 1 only if every instance has a witness. -/
theorem accept_all {Inst Msg Sym Chal Wit : Type} [Fintype Chal] [Inhabited Msg] [Inhabited Sym]
    (I : IOP Inst Msg Sym Chal Wit) (all : ∀ X c ρ f, I.V X c ρ f) (small : ∀ i, I.ε i < 1) (X : Inst) : ∃ w, I.R X w := by
  have one : ∀ i (A : Chal → Prop), (∀ ρ, A ρ) → (I.law i).P A = 1 := fun i A h =>
    (Law.E_congr _ fun ρ => ind_pos (h ρ)).trans (Law.E_const _ _)
  have good : ∀ n ≤ I.last, ∃ c : List (Chal × Msg), c.length = n ∧ Good (I.B X fun _ => default) c := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[], rfl, trivial⟩
    | succ n ih =>
      intro hn
      obtain ⟨c, e, g⟩ := ih (by omega)
      have : ∃ ρ, ¬ I.B X (fun _ => default) c ρ := by
        by_contra hc
        push Not at hc
        have := I.B_small X (fun _ => default) c (by omega)
        rw [one _ _ hc] at this
        exact absurd (small _) (not_lt.mpr this)
      obtain ⟨ρ, hρ⟩ := this
      exact ⟨(ρ, default) :: c, by simp [e], hρ, g⟩
  obtain ⟨c, e, g⟩ := good _ le_rfl
  exact ⟨_, I.CK X _ c e g _ Subset.rfl ((small _).trans_eq (one _ _ fun ρ => ⟨I.pos_sub ρ, all _ _ _ _⟩).symm)⟩
/-- The withdrawal with no inputs has no spend witness, so the spend relation excludes that verifier. -/
theorem no_witness {Hash : Type} {L : Ledger Hash} (rt memo) (w : L.SpendWit) : ¬ Ledger.Spend ⟨rt, [], [], 1, memo⟩ w := by
  rintro ⟨h1, -, h3, h4⟩
  have a : w.ins = [] := List.map_eq_nil_iff.mp h1.symm
  have b : w.outs = [] := List.map_eq_nil_iff.mp h3.symm
  simp [a, b, Ledger.total] at h4

/-- Without the IOP's errors the supply bound is false: at T = 2^34, Q = 2^30 the other terms sum to less than the
probability of Sup in the concrete instance. -/
theorem eps_needed : ¬ Concrete.game.line.law.P Concrete.supply.Sup ≤
    0 + 2 ^ 30 / 2 ^ 256 + 2 ^ 30 * (1.43 * 2 ^ 34 / 2 ^ 228) + 2 ^ 34 / 2 ^ 173 + 2 * 2 ^ 34 / 2 ^ 255 :=
  not_le.mpr (lt_of_lt_of_le (by norm_num) Concrete.supply_instance.2.2.2.2.2.2.2.1)
end TapeTheorems.Witness
