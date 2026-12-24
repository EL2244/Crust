import Vrf.Hash.ChainTree.Main
/-! # Pins: the games, the named pair, the counts and the claims, written out -/
noncomputable section
namespace Vrf.Hash.ChainTree.Witness
open Classical Common Quantum Vrf.Core
/-- The counts and bounds cover all programs and all quantum adversaries, and the quantum bound falls with the depth. -/
def Counted : Prop :=
  (∀ (Q G α β : Type) (R : Q → Type) (RG : G → Type) (c : Code Unit R α Unit RG β) o o' (n : ℕ),
    (AddsCalls c o o' n ↔ ∀ A q, Law.Calls o (A ()) q → Law.Calls o' (c.run A ()) (q + n)) ∧
    (AddsQueries c o o' n ↔ ∀ (A : Attacker Unit Q R α) q d k, A.Caps o 1 q d k →
      (A.inside c).Caps o' 1 q d (k + n) ∧ Same (c.run A.shadow ()) ((A.inside c).shadow ()))) ∧
  (∀ (Q α : Type) (R : Q → Type) (win : (Unit → Prog Q R α) → ℝ) o (n : ℕ),
    (RareCalls win o n ↔ ∀ A (q : ℕ), Law.Calls o (A ()) q → win A ≤ (q + n) * (q + n - 1) / 2 ^ 257) ∧
    (RareQueries win o n ↔ ∀ (A : Attacker Unit Q R α) (q d c : ℕ), A.Caps o 1 q d c → win A.shadow ≤ cubic q d (c + n))) ∧
  ∀ q d c : ℝ, cubic q d c ≤ (2 * √(2 * d * q) + c) ^ 2 * (q + c) / 2 ^ 256
/-- Under each hash, two proofs count just if both are accepted and differ, in the secret or in the path. -/
def Judges : Prop := ∀ (X Msg : Type) (g : X → Node),
  (∀ (e : Point Node Node Msg ↪ X) s pk p m π π', reopens e s (.fixed g) (fun _ => pure ((pk, (p, m), π), π')) =
    if verify (M := Id) (g ∘ e) s pk p m π ≠ none ∧ verify (M := Id) (g ∘ e) s pk p m π' ≠ none ∧ π ≠ π' then 1 else 0) ∧
  ∀ (e : Point Table.Key Half Msg ↪ X) h pk c m π π', Table.reopens e h (.fixed g) (fun _ => pure ((pk, (c, m), π), π')) =
    if Table.verify (M := Id) (g ∘ e) h pk c m π ≠ none ∧ Table.verify (M := Id) (g ∘ e) h pk c m π' ≠ none ∧ π ≠ π' then 1 else 0
/-- The named pair holds points that the two checks hash at one step, and the reduction returns it. -/
def Named : Prop := ∀ (X Msg : Type) (g : X → Node),
  (∀ (e : Point Node Node Msg ↪ X) s pk p m π π', ∀ u ∈ clash s (g ∘ e) p π π',
    u ∈ (root (noted (g ∘ e)) s p π).2.zip (root (noted (g ∘ e)) s p π').2 ∧ (π.2.length = s.h → π'.2.length = s.h →
      fixed g ((finder e s).run (fun _ => pure ((pk, (p, m), π), π')) ()) = .pure u)) ∧
  (∀ (e : Point Table.Key Half Msg ↪ X) h pk c m π π', ∀ u ∈ Table.clash h (g ∘ e) pk c π π',
    u ∈ (Table.root (noted (g ∘ e)) h pk c π).2.zip (Table.root (noted (g ∘ e)) h pk c π').2 ∧ (π.2.length = h → π'.2.length = h →
      fixed g ((Table.finder e h).run (fun _ => pure ((pk, (c, m), π), π')) ()) = .pure u)) ∧
  (∀ (f : Point Node Node Msg → Node) x y, (root (noted f) two (at' 1) (x, [y])).2 = [.step x, .parent y (f (.step x))]) ∧
  ∀ (f : Point Table.Key Half Msg → Node) pk x y,
    (Table.root (noted f) 1 pk 1 (x, [y])).2 = [.leaf pk.salt 1 x, .parent y (f (.leaf pk.salt 1 x))]
/-- The claims on the chain tree at the inputs of SHA-256, for up to 2^32 chains of fewer than 2^32 steps. -/
def TreeAtBytes : Prop := ∀ (h L : ℕ) (hh : h ≤ 32) (hL : 0 < L ∧ L < 2 ^ 32), let s : Shape := ⟨h, L, hh, hL⟩; let S := scheme e s
  (∀ E, Tabled E All → (∀ x, S.gapAt E x () = 0) ∧
    (∀ U due A, (S.system U).chance E (Scheme.gaps U due) A = 0 ∧ (S.system U).chance E (Scheme.errs U) A = 0) ∧
    ∀ A, S.forks E A ≤ reopens e s E A ∧ reopens e s E A ≤ collision E (oracle e) ((finder e s).run A ())) ∧
  (∀ (g : Point Node Node Bytes → Node) pk p m m' π π', verify (M := Id) g s pk p m π ≠ none →
    verify (M := Id) g s pk p m' π' ≠ none → π ≠ π' → ∃ u ∈ clash s g p π π', u.1 ≠ u.2 ∧ g u.1 = g u.2) ∧
  Adds (finder e s) All All (2 * (L + h)) ∧ Rare (reopens e s (rom _)) All (2 * (L + h) + 2) ∧ Judged (reopens e s) ∧
  TwoProofs [reopens e s (rom _), S.forks (rom _)] (2 * (L + h) + 2)
/-- The same for the Merkle table. -/
def TableAtBytes : Prop := ∀ h : ℕ, let e := asBytes 48 16; let S := Table.scheme e h
  (∀ E, Tabled E All → (∀ x, S.gapAt E x () = 0) ∧
    (∀ U due A, (S.system U).chance E (Scheme.gaps U due) A = 0 ∧ (S.system U).chance E (Scheme.errs U) A = 0) ∧
    ∀ A, S.forks E A ≤ Table.reopens e h E A ∧ Table.reopens e h E A ≤ collision E (oracle e) ((Table.finder e h).run A ())) ∧
  (∀ (g : Point Table.Key Half Bytes → Node) pk c m m' π π', Table.verify (M := Id) g h pk c m π ≠ none →
    Table.verify (M := Id) g h pk c m' π' ≠ none → π ≠ π' → ∃ u ∈ Table.clash h g pk c π π', u.1 ≠ u.2 ∧ g u.1 = g u.2) ∧
  Adds (Table.finder e h) All All (2 * (1 + h)) ∧ Rare (Table.reopens e h (rom _)) All (2 * (1 + h) + 2) ∧
  Judged (Table.reopens e h) ∧ TwoProofs [Table.reopens e h (rom _), S.forks (rom _)] (2 * (1 + h) + 2)
/-- The comparison with key search, the free prefixes and the sizes of the two rows in the summary. -/
def Numbers : Prop := (∀ q d c : ℕ, d ≤ q → (q + c : ℝ) ≤ 2 ^ 127 →
    birthday (q + c) ≤ (q + c) / 2 ^ 128 ∧ cubic q d c ≤ 4 * (q + c) ^ 2 / 2 ^ 128) ∧
  (∀ (pk x : Node) (c j) (m : Bytes) (y : Point Node Node Bytes), m.length < 2 ^ 64 →
    (∀ pk c j v m, y = .output pk c j v m → m.length < 2 ^ 64) → (Point.output pk c j x m).bytes <+: y.bytes → .output pk c j x m = y) ∧
  (∀ (g : Point Table.Key Half Bytes → Node) pk c m π, Table.verify (M := Id) g 20 pk c m π ≠ none → (wire π).length = 656) ∧
  (∀ (g : Point Node Node Bytes → Node) pk p m π,
    verify (M := Id) g ⟨10, 1024, by decide, by decide⟩ pk p m π ≠ none → (wire π).length = 352) ∧
  ∀ (x : Half) (y z : Node), wire (x, [y, z]) = .ofFn x ++ .ofFn y ++ .ofFn z

theorem counted : Counted := ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨.rfl, .rfl⟩, fun _ _ _ _ _ _ => ⟨by
  simp only [RareCalls, birthday, div_div, ← pow_succ' (2 : ℝ) 256], .rfl⟩,
  fun _ _ _ => div_le_div_of_nonneg_right (min_le_left ..) (by positivity)⟩
theorem pr_pure {a b : Prop} [Decidable b] (i : a ↔ b) : (PMF.pure a True).toReal = if b then 1 else 0 := by
  rw [propext i]; by_cases c : b <;> simp [c, PMF.pure_apply]
theorem judges : Judges := fun X Msg g => ⟨fun e s pk p m π π' => by
    have H := sim_oracle e g
    rw [reopens, Env.Pr, Env.law_fixed]
    simp only [fixed_bind, fixed_pure, PMF.pure_bind, show ∀ a b c, fixed _ _ = _ from sim_opens _ H s]
    refine pr_pure ?_
    simp only [verify_eq, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not]; rfl, fun e s pk p m π π' => by
    have H := sim_oracle e g
    rw [Table.reopens, Env.Pr, Env.law_fixed]
    simp only [fixed_bind, fixed_pure, PMF.pure_bind, show ∀ a b c, fixed _ _ = _ from Table.sim_opens _ H s]
    refine pr_pure ?_
    simp only [Table.verify_eq, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not]; rfl⟩
theorem named : Named := fun X Msg g => ⟨fun e s pk p m π π' u hu => ⟨(lastDiff_mem hu).2, fun a b => by
    rw [finder, run_finally, fixed_bind, fixed_pure, PMF.pure_bind]
    simp only
    rw [fixed_compare _ (sim_root _ (sim_logged e g) _ _ _) (sim_root _ (sim_logged e g) _ _ _),
      List.take_of_length_le a.le, List.take_of_length_le b.le]
    rw [clash, Option.mem_def] at hu
    exact congrArg _ (by rw [← Option.getD_some (a := u), ← hu]; congr!)⟩, fun e s pk p m π π' u hu => ⟨(lastDiff_mem hu).2, fun a b => by
    rw [Table.finder, run_finally, fixed_bind, fixed_pure, PMF.pure_bind]
    simp only
    rw [fixed_compare _ (Table.sim_root _ (sim_logged e g) _ _ _ _) (Table.sim_root _ (sim_logged e g) _ _ _ _),
      List.take_of_length_le a.le, List.take_of_length_le b.le]
    rw [Table.clash, Option.mem_def] at hu
    exact congrArg _ (by rw [← Option.getD_some (a := u), ← hu]; congr!)⟩, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem treeAtBytes : TreeAtBytes := fun _ _ _ _ =>
  have ⟨c, x, u⟩ := chainTree; have f := (treeFigures _ _).1 e _
  ⟨fun E t => ⟨(c _ _ e _ E t).1, (c _ _ e _ E t).2, fun A => (u _ _ e _).1 E A t⟩, fun g => x _ g _, (u ..).2.1, (u ..).2.2, f.1, f.2⟩
theorem tableAtBytes : TableAtBytes := fun h =>
  have ⟨c, x, u⟩ := table; have f := (treeFigures _ _).2 (asBytes 48 16) h
  ⟨fun E t => ⟨(c _ _ _ h E t).1, (c _ _ _ h E t).2, fun A => (u _ _ _ h).1 E A t⟩, fun g => x _ g h, (u ..).2.1, (u ..).2.2, f.1, f.2⟩
theorem numbers : Numbers := by
  obtain ⟨b, s, w, t, r⟩ := treeNumbers
  refine ⟨fun q d c h => (b q d c h).2.2, fun pk x c j m y a a' => (s _ _ _ y).2 ?_, t _, ?_, fun _ _ _ => by simp [wire]⟩
  · simp only [List.forall_mem_cons]
    exact ⟨fun _ _ _ _ _ z => by cases z; exact a, a', by simp⟩
  · obtain ⟨⟨_, _, _, _⟩, ⟨⟩, -, k⟩ := r (10, 1024, 352) (by simp)
    exact k _
theorem headlines : Counted ∧ Judges ∧ Named ∧ TreeAtBytes ∧ TableAtBytes ∧ Numbers :=
  ⟨counted, judges, named, treeAtBytes, tableAtBytes, numbers⟩
end Vrf.Hash.ChainTree.Witness
