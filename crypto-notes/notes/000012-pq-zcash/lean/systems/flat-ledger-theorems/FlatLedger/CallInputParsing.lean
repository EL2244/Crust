import FlatLedger.CallLayoutFields
/-! One-call inputs of the format parse uniquely on numbers in range. -/
set_option linter.unusedSimpArgs false
namespace FlatLedger.Gate.OneCallLayout
def Ag (n : ℕ) (a b : Lane) : Prop := ∀ i < n, a i = b i
theorem ag_cat {N n : ℕ} (h : n ≤ N) (a b a' b' : Lane) : Ag N (cat n a b) (cat n a' b') ↔ Ag n a a' ∧ Ag (N - n) b b' := by
  constructor
  · intro e
    exact ⟨fun i hi => by simpa [cat, hi] using e i (by omega), fun i hi => by simpa [cat] using e (n + i) (by omega)⟩
  · intro e i hi
    unfold cat; split_ifs with c
    exacts [e.1 i c, e.2 _ (by omega)]
theorem ag_ex {N n : ℕ} (h : n ≤ N) (x y : Bv n) : Ag N (ex x) (ex y) ↔ x = y :=
  ⟨fun e => funext fun i => by simpa [ex] using e i (by omega), fun e _ _ => e ▸ rfl⟩
theorem ag_bits (n a b : ℕ) : Ag n (bits a) (bits b) ↔ a % 2 ^ n = b % 2 ^ n := by
  rw [← val_bits, ← val_bits]; exact ⟨val_congr, val_inj⟩
theorem ag_rfl (n a) : Ag n a a ↔ True := iff_true_intro fun _ _ => rfl
theorem ag_oc [CmWidth] (c c' : Option (Bv CmWidth.w)) : Ag 512 (c.elim 0 cwd) (c'.elim 0 cwd) ↔ c = c' := by
  have hi := CmWidth.hi
  have one : ∀ c, cwd c 504 = 1 := fun c => by
    rw [cwd, cat, if_neg (by omega)]; simp [bits]
  refine ⟨fun e => ?_, fun e _ _ => e ▸ rfl⟩
  rcases c with _ | c <;> rcases c' with _ | c'
  · rfl
  · exact absurd ((e 504 (by omega)).trans (one _)) zero_ne_one
  · exact absurd ((e 504 (by omega)).symm.trans (one _)) zero_ne_one
  · exact congrArg some ((ag_ex le_rfl _ _).mp ((ag_cat (by omega) _ _ _ _).mp e).1)
theorem ag_cw [CmWidth] (c c' : Bv CmWidth.w) : Ag 512 (cwd c) (cwd c') ↔ c = c' := (ag_oc (some c) (some c')).trans Option.some_inj
theorem ag_id (c c' : Option (Bv 512)) (h : c ≠ some 0) (h' : c' ≠ some 0) (e : Ag 512 (c.elim 0 ex) (c'.elim 0 ex)) : c = c' := by
  have z : ex (0 : Bv 512) = 0 := funext fun i => by simp [ex]
  rw [← z] at e
  rcases c with _ | c <;> rcases c' with _ | c'
  · rfl
  · exact absurd (congrArg some ((ag_ex le_rfl _ _).mp e).symm) h'
  · exact absurd (congrArg some ((ag_ex le_rfl _ _).mp e)) h
  · exact congrArg some ((ag_ex le_rfl _ _).mp e)
section
variable [CmWidth]
/-- Tag 22 is that of the stream st, whose output is longer than one call's. -/
def tag : Cl → ℕ
  | .vk .. => 1 | .kd .. => 2 | .ak .. => 3 | .nk .. => 4 | .pk .. => 5 | .ow .. => 6 | .cm .. => 7 | .k1 .. => 8 | .k2 .. => 9
  | .nf .. => 10 | .dm .. => 11 | .nm .. => 12 | .B .. => 13 | .D .. => 14 | .fe0 .. => 15 | .fe1 .. => 15 | .tx .. => 16
  | .en .. => 17 | .ch .. => 18 | .pd .. => 19 | .w1 .. => 20 | .w2 .. => 21 | .nd f .. => if f then 25 else 23 | .fl .. => 24
def fld (pid : Bv 248) : Cl → Lane × Lane × ℕ
  | .vk v => (ex v, 0, 32) | .kd x r => (ex x, ex r, 0) | .ak b k => (ex b, ex k, 0) | .nk k => (ex k, ex pid, 0)
  | .pk a x => (ex a, ex x, 0) | .ow r p => (ex r, ex p, 0)
  | .cm o a j v => (ex o, cat 256 (bits a) (cat 8 (bits j) (ex pid)), v) | .k1 k c => (ex k, cwd c, 0) | .k2 k c => (ex k, cwd c, 0)
  | .nf k c f => (cat 256 (ex k) (ex pid), cwd c, f) | .dm s f => (cat 256 (ex s) (ex pid), 0, f) | .nm y => (ex y, 0, 0)
  | .B t d n => (ex t, ex d, n) | .D p c i => (ex p, c.elim 0 cwd, i)
  | .fe0 o w k l => (ex o, cat 64 (bits w) (cat 64 (bits k) (bits l)), 0) | .fe1 x i => (ex x, i.elim 0 ex, 1)
  | .tx _ => (0, 0, 0) | .en _ => (0, 0, 0) | .ch k e => (ex k, ex e, 0) | .pd k a => (ex k, bits a, 0)
  | .w1 k n i => (ex k, ex n, i + 1) | .w2 k n i => (ex k, ex n, i + 1) | .nd _ t l r => (ex l, ex r, t)
  | .fl a b d e => (cat 256 (bits a) (bits b), cat 256 (bits d) (bits e), 0)
def inp (pid : Bv 248) (c : Cl) : Lane := blk (fld pid c).1 (fld pid c).2.1 (fld pid c).2.2 (tag c)
/-- One call, numbers in their fields, id nonzero. -/
def InR : Cl → Prop
  | .cm _ a j v => a < 2 ^ 256 ∧ j < 2 ^ 8 ∧ v < 2 ^ 51 | .nf _ _ f => f < 2 ^ 51 | .dm _ f => f < 2 ^ 51
  | .B _ _ n => n < 2 ^ 51 | .D _ _ i => i < 2 ^ 51 | .fe0 _ w k l => w < 2 ^ 64 ∧ k < 2 ^ 64 ∧ l < 2 ^ 64
  | .fe1 _ i => i ≠ some 0 | .tx _ => False | .en _ => False | .pd _ a => a < 2 ^ 256 | .w1 _ _ i => i + 1 < 2 ^ 51
  | .w2 _ _ i => i + 1 < 2 ^ 51 | .nd _ t _ _ => t < 2 ^ 51
  | .fl a b d e => a < 2 ^ 256 ∧ b < 2 ^ 256 ∧ d < 2 ^ 256 ∧ e < 2 ^ 256 | _ => True
theorem h_inp (pid long c) (r : InR c) : h pid long c = hh (inp pid c) := by
  cases c <;> first | exact r.elim | rfl
omit [CmWidth] in
theorem ag_le {N n : ℕ} (h : n ≤ N) {a b} (e : Ag N a b) : Ag n a b := fun i hi => e i (by omega)
set_option maxHeartbeats 1000000 in
theorem inp_inj (pid) (c c' : Cl) (r : InR c) (r' : InR c') (e : Ag 1088 (inp pid c) (inp pid c')) : c = c' := by
  rw [inp, inp, blk, blk, ag_cat (by omega), ag_cat (by omega), ag_cat (by omega), ag_cat (by omega), ag_bits, ag_bits] at e
  obtain ⟨e1, e2, e3, e4, -⟩ := e
  cases c <;> cases c' <;> simp only [tag] at e4 <;> (try (first | omega | (split_ifs at e4 <;> omega))) <;>
    simp only [fld, InR] at e1 e2 e3 r r'
  case fe0.fe1 => omega
  case fe1.fe0 => omega
  case fe1.fe1 => rw [(ag_ex le_rfl _ _).mp e1, ag_id _ _ r r' e2]
  case fe0.fe0 =>
    have := ag_le (n := 192) (by omega) e2
    simp (disch := omega) only [ag_cat, ag_bits, Nat.reduceSub] at this
    rw [(ag_ex le_rfl _ _).mp e1]; congr 1 <;> omega
  case pd.pd =>
    have := (ag_bits _ _ _).mp (ag_le (n := 256) (by omega) e2)
    rw [(ag_ex (by omega) _ _).mp e1]; congr 1; omega
  case nd.nd f _ _ _ g _ _ _ =>
    rw [(ag_ex le_rfl _ _).mp e1, (ag_ex le_rfl _ _).mp e2]
    cases f <;> cases g <;> simp at e4 <;> congr 1 <;> omega
  all_goals
    simp (disch := omega) only [ag_cat, ag_ex, ag_bits, ag_oc, ag_cw, ag_rfl, Nat.reduceSub, and_true] at e1 e2
    congr 1 <;> first | assumption | omega
end
end FlatLedger.Gate.OneCallLayout
