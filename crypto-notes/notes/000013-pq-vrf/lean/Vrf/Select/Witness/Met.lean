import Vrf.Select.Witness.Vole
import Vrf.Select.Witness.Chains
import Vrf.Vole.Sound.Witness.Toy
import Vrf.Qrom.Witness.Met
/-! # Premises that hold together -/
noncomputable section
namespace Vrf.Select.Witness
open Classical Common Function Vrf.Qrom

section
open Vrf.Vole
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
/-- The lucky answer is the challenge 0 of the degree check. -/
def zeroChi (g : Table (Vole.Pt.Ans (R := R) (X := X))) (_ : Fin (R.more + 4) → Vole.Pt R X) (k : Vole.Pt R X) : Prop :=
  ∃ h, k = .chi h ∧ g (.chi h) = 0
theorem zeroChi_rare (salted g m) (k : Vole.Pt R X) :
    mean (tables fun z : (Select.Vole.chain salted zeroChi).Cell k => Vole.Pt.law z.1)
      (fun w => ind (zeroChi ((Select.Vole.chain salted zeroChi).put g k w) m k)) ≤ .ofReal (Fintype.card (R.NH → S.K) : ℝ)⁻¹ := by
  by_cases e : ∃ h, k = .chi h
  · obtain ⟨h, rfl⟩ := e
    refine (mean_ind_mono (E' := fun w => w ⟨.chi h, rfl⟩ = (0 : R.NH → S.K)) _ fun w _ ⟨h', e, l⟩ => by
      cases e; exact (dif_pos rfl).symm.trans l).trans ?_
    refine (Common.mean_map _ _ fun c : R.NH → S.K => ind (c = 0)).ge.trans (le_of_eq ?_)
    refine (congrArg (Common.mean · _) (tables_eval (fun z : (Select.Vole.chain salted zeroChi).Cell (.chi h) => Vole.Pt.law z.1)
      ⟨.chi h, rfl⟩)).trans ?_
    refine (mean_ind_eq _ _).trans ?_
    rw [Vole.Pt.law, unif_apply, ENNReal.ofReal_inv_of_pos (by simp [Fintype.card_pos]), ENNReal.ofReal_natCast]
  · rw [(mean_ind_eq_zero ..).2 fun _ _ ⟨h, l, _⟩ => e ⟨h, l⟩]; exact zero_le
variable (R X) in
/-- The three premises on the chain at the share ε, with the chain that they give. -/
def Chained (ε : ℝ) : Prop := let C := Select.Vole.chain (R := R) (X := X) True zeroChi
  (∀ g m m' k, (∀ l, Select.Vole.uses (R := R) (X := X) True k l → m l = m' l) → zeroChi g m k → zeroChi g m' k) ∧
  (∀ g m k, mean (tables fun z : C.Cell k => Vole.Pt.law z.1) (fun w => ind (zeroChi (C.put g k w) m k)) ≤ .ofReal ε) ∧
  C.Ok Vole.Pt.law all ε
theorem chained : Chained R X (Fintype.card (R.NH → S.K) : ℝ)⁻¹ :=
  ⟨fun _ _ _ _ _ l => l, zeroChi_rare True, Select.Vole.ok (fun _ _ => rfl) (fun _ _ _ _ _ l => l) (zeroChi_rare True)⟩
end

open Vrf.Vole Vole.Toy in
/-- The premises on the chain of the proof system hold together over a field of 2^32 elements with salts and digests of 256 bits, at
the share 2^-64. A challenge uses the salt and two digests, and some table is lucky for it. -/
theorem voleMet : let S := Toy.S 4 Long Long; let X : Space (S := S) := Toy.X 4 Long Long; let k : Vole.Pt (S := S) R X := .chi (0 : Long)
    Chained (S := S) R X (1 / 2 ^ 64) ∧ (∀ i : Fin 4, Select.Vole.uses True k i ↔ i ≠ 3) ∧ Select.Vole.uses True k (0 : Fin 4) ∧ (∀ z : Vole.Pt (S := S) R X, Nonempty z.Ans) ∧
    ∃ g m, (Select.Vole.chain True zeroChi).Hit g m k := by
  intro S X k
  have u (i : Fin 4) : Select.Vole.uses True k i ↔ i ≠ 3 := by
    show i.val ≤ 2 ∧ (True ∨ i.val ≠ 0) ↔ _; revert i; decide
  refine ⟨?_, u, (u 0).2 (by decide), fun _ => inferInstance, ?_⟩
  · convert chained (S := S) (R := R) (X := X)
    erw [Fintype.card_fun, card_K, Fintype.card_fin]; norm_num
  let s : St := ⟨(1, 0), fun e => one_ne_zero (congrArg Prod.fst e)⟩
  refine ⟨fun | .salt .. | .first .. | .second .. => (0 : Long) | .chi _ => 0 | _ => Classical.arbitrary _,
    ![.salt s (), .first none (0 : Long) (0, 0, 0) (), .second (0 : Long) 0 0 (), k], fun i h => ?_, two_pos, fun i h => ?_, (0 : Long), rfl, rfl⟩ <;>
    have := (u i).1 h <;> fin_cases i <;> first | exact ⟨rfl, rfl⟩ | rfl | exact (this rfl).elim

abbrev Dg := Fin (2 ^ 256)
abbrev Side : Empty → Type := fun _ => Unit
/-- It asks three points. Its verifier asks the first again. -/
def three : Prog (ℕ ⊕ Empty) (Two (fun _ => Dg) Side) (Fin 3 → Dg) :=
  .ask (.inl 0) fun a => .ask (.inl 1) fun b => .ask (.inl 2) fun c => .ret ![a, b, c]
def again (_ : Fin 3 → Dg) : Prog (ℕ ⊕ Empty) (Two (fun _ => Dg) Side) Dg := .ask (.inl 0) .ret
/-- The premises of the selection lemma hold together for three equal values of 256 bits, at the density 2^-512, with no side world. -/
theorem tuplesMet : let P := plain ℕ Dg 3; let S : Set (Fin 3 → Dg) := Set.range fun y _ => y; let ν (_ : ℕ) := unif Dg
    P.Ok ν all ∧ (∀ _ : Unit, Quantum.Tabled Env.closed all ∧ Player all all 0 0 3 three ∧
      Implies ν Env.closed three (· ∈ S) fun g _ => P.Hit S g ![0, 1, 2]) ∧
    mean (PMF.pure ()) (fun _ => P.density S) ≤ .ofReal (1 / 2 ^ 512) ∧
    Implies ν Env.closed (checked three again) (fun y => y.1 ∈ S ∧ y.2 = y.1 0) (fun g _ => P.Hit S g ![0, 1, 2]) ∧ ∃ g, P.Hit S g ![0, 1, 2] := by
  intro P S ν
  have hit (g : ℕ → Dg) (t : ![g 0, g 1, g 2] ∈ S) : P.Hit S g ![0, 1, 2] :=
    ⟨by decide, fun _ => trivial, by convert t using 1; funext i; fin_cases i <;> rfl⟩
  refine ⟨plain_ok 3, fun _ => ⟨tabled_closed _, player ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩,
    implies_pure (fun g => ![g 0, g 1, g 2]) (fun _ => rfl) hit⟩, ?_,
    implies_pure (fun g => (![g 0, g 1, g 2], g 0)) (fun _ => rfl) fun g t => hit g t.1, fun _ => 0, by decide, fun _ => trivial, 0, rfl⟩
  rw [mean_pure]
  refine (range_density 2 _).trans_eq ?_
  rw [Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
/-- It queries 64 points in superposition, calls a free oracle, and names three points. -/
def namer : Quantum.Attacker Unit (ℕ ⊕ Unit) (Two (fun _ => Dg) fun _ => Bool) (Fin 3 → ℕ) :=
  Normal.Met.sweep (fun _ v => .inl v) (fun | .inl _, u => if u = 0 then 1 else 0 | _, _ => 0) fun _ b =>
    .ask (.inr ()) fun r => .ret ![0, 1, if b = 1 ∧ r then 2 else 3]
/-- The premises of the plain case hold for a player with one query in superposition, which is a player beside a side world too. -/
theorem plainMet : (∃ ν : (c : ℕ ⊕ Unit) → PMF (Two (fun _ => Dg) (fun _ => Bool) c), ∀ x, ν (.inl x) = unif Dg) ∧
    namer.Meets Sum.isLeft (Reads all Sum.isLeft · 1) 1 1 0 ∧ Player all all 1 1 0 (namer.shadow ()) ∧
    Quantum.Tabled (Env.random fun _ : Unit => unif Bool) all :=
  have c : namer.Caps Sum.isLeft 1 1 1 0 := Normal.Met.sweep_meets (fun _ _ => rfl) fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  ⟨⟨fun | .inl _ => unif Dg | .inr _ => unif Bool, fun _ => rfl⟩,
    ⟨c.1, fun i => ⟨fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩, le_rfl, le_rfl, (c.2 i).2.2.2.1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    (counting.1 _ _ _ _ _ _ 1 1 1 0 c).1 () _ _ (by rintro (_ | _) h <;> first | rfl | cases h) (by rintro (_ | _) h <;> first | rfl | cases h),
    Core.Proof.whole_tabled (Core.Proof.whole_random _) _⟩
/-- The premises of the chain lemma hold together on the chain of two digests of 256 bits at the share 2^-128, with one bad answer at one point
and no side world. The honest run wins with that share. -/
theorem chainsMet : let C := two (D := Dg) (C := Fin (2 ^ 128)) fun _ => 0; let ν (z : Pt Dg) := unif (Pt.Ans Dg (Fin (2 ^ 128)) z)
    let F : Finset (Pt Dg) := {.inl (.inl 1)}; let bad (w : (z : F) → Pt.Ans Dg (Fin (2 ^ 128)) z) := w ⟨.inl (.inl 1), by simp [F]⟩ = (0 : Dg)
    let p := honest (D := Dg) (C := Fin (2 ^ 128))
    mean (tables fun z : F => ν z) (fun w => ind (bad w)) ≤ .ofReal (1 / 2 ^ 256) ∧ (∀ _ : Fin 2, (2 : ℝ) ^ 256 ≤ Fintype.card Dg) ∧
    C.Ok ν all (1 / 2 ^ 128) ∧ C.Apart ∧ Quantum.Tabled Env.closed all ∧ Player all (all ∘ C.cell) 0 0 3 p ∧
    Law.Calls (Sum.elim (all ∘ C.cell) fun _ => false) p 3 ∧
    Implies ν Env.closed p (·.2.2 = 0) (fun g y => bad (fun z => g z) ∨ C.Hit g (script y).1 (script y).2) ∧
    Implies ν Env.closed (checked p fun _ => .ask (.inl (.inl (.inl 0))) .ret) (fun y => y.1.2.2 = 0 ∧ y.2 = y.1.1)
      (fun g y => bad (fun z => g z) ∨ C.Hit g (script y.1).1 (script y.1).2) ∧
    passes ν Env.closed p (·.2.2 = 0) = (2 ^ 128)⁻¹ := by
  intro C ν F bad p
  have h := honest_wins (D := Dg) (C := Fin (2 ^ 128)) fun _ => 0
  refine ⟨?_, fun _ => (two_at fun _ => 0).2, (two_at _).1, (two_ok _).2, tabled_closed _, h.1,
    ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩, fun g a y b c => .inr (h.2.1 g a y b c),
    implies_pure _ (fun _ => rfl) fun g t => .inr ⟨fun i _ => ?_, fun i => by fin_cases i <;> rfl, _, rfl, t.1⟩,
    h.2.2.trans (by rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat])⟩
  · refine (Common.mean_map _ _ fun c : Dg => ind (c = 0)).ge.trans (le_of_eq ?_)
    refine (congrArg (Common.mean · _) (tables_eval (fun z : F => ν z) ⟨.inl (.inl 1), by simp [F]⟩)).trans ?_
    refine (mean_ind_eq (unif Dg) _).trans ?_
    rw [unif_apply, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
      Nat.cast_pow, Nat.cast_ofNat]
  · fin_cases i <;> exact ⟨⟨_, rfl, by simp⟩, rfl⟩
end Vrf.Select.Witness
