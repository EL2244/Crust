import Proof.AdditiveDegrees
import Proof.ReedSolomonRows
import Proof.FileTests
/-! Degrees of maps into the field; the rows of outer proofs and folds. -/
open Finset
set_option linter.deprecated false
namespace ReadStatement
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.ProductDecider RecursiveGate LedgerRules.BackendDecider NodeTexts
def Dg : ℕ → ((ℕ → U) → FF) → Prop
  | 0, r => ∀ x y, r x = r y
  | d + 1, r => ∀ a : ℕ → U, Dg d fun x => r (fun j => x j ^^^ a j) + r x
namespace Dg
variable {r s : (ℕ → U) → FF}
theorem cg {d} (e : ∀ x, r x = s x) (h : Dg d s) : Dg d r := funext e ▸ h
theorem const (c) : ∀ {d}, Dg d fun _ => c
  | 0 => fun _ _ => rfl
  | _ + 1 => fun _ => const _
theorem add : ∀ {d r s}, Dg d r → Dg d s → Dg d fun x => r x + s x
  | 0, _, _, a, b => fun x y => congrArg₂ _ (a x y) (b x y)
  | _ + 1, _, _, a, b => fun z => cg (fun _ => add_add_add_comm ..) (add (a z) (b z))
theorem sc (c) : ∀ {d r}, Dg d r → Dg d fun x => c * r x
  | 0, _, a => fun x y => congrArg _ (a x y)
  | _ + 1, _, a => fun z => cg (fun _ => (mul_add ..).symm) (sc c (a z))
theorem succ : ∀ {d r}, Dg d r → Dg (d + 1) r
  | 0, _, a => fun _ _ _ => congrArg₂ _ (a ..) (a ..)
  | _ + 1, _, a => fun z => succ (a z)
theorem le {d e} (h : Dg d r) (l : d ≤ e := by omega) : Dg e r := by induction l with | refl => exact h | step _ i => exact i.succ
theorem shift (z : ℕ → U) : ∀ {d r}, Dg d r → Dg d fun x => r fun j => x j ^^^ z j
  | 0, _, a => fun _ _ => a _ _
  | _ + 1, _, a => fun y => cg (fun x => by simp only [UInt64.xor_assoc, UInt64.xor_comm (y _)]) (shift z (a y))
theorem mul : ∀ {m n r s}, Dg m r → Dg n s → Dg (m + n) fun x => r x * s x
  | 0, n, r, s, a, b => cg (fun x => by rw [a x 0]) (b.sc _).le
  | m + 1, 0, r, s, a, b => cg (fun x => by rw [b x 0, mul_comm]) (a.sc _)
  | m + 1, n + 1, r, s, a, b => fun z => cg (fun x => by rw [add_mul, mul_add, add_assoc, CharTwo.add_cancel_left]) (add (d := m + 1 + n) (mul (a z) (b.shift z)).le (mul a (b z)))
theorem sum {d} {f : ℕ → (ℕ → U) → FF} (h : ∀ i, Dg d (f i)) : ∀ n, Dg d fun x => ∑ i ∈ range n, f i x
  | 0 => const 0
  | n + 1 => cg (fun _ => sum_range_succ ..) ((sum h n).add (h n))
theorem prod {f : ℕ → (ℕ → U) → FF} (h : ∀ i, Dg 1 (f i)) : ∀ n, Dg n fun x => ∏ i ∈ range n, f i x
  | 0 => const 1
  | n + 1 => cg (fun _ => prod_range_succ ..) ((prod h n).mul (h n))
theorem ite {d} (c : Prop) [Decidable c] (a : Dg d r) (b : Dg d s) : Dg d fun x => if c then r x else s x := by split <;> assumption
theorem up : ∀ {d r}, Deg d r → Dg d fun x => eu (r x)
  | 0, _, a => fun x y => congrArg eu (a x y)
  | _ + 1, _, a => fun z => cg (fun _ => (eu_xor ..).symm) (up (a z))
theorem down (l) : ∀ {d} {t : (ℕ → U) → T}, (Dg d fun x => iF (t x)) → Deg d fun x => limb (t x) l
  | 0, _, a => fun x y => congrArg (limb · l) (iF_inj (a x y))
  | _ + 1, t, a => fun z => .cg (fun _ => by unfold limb; split_ifs <;> rfl) (down l (t := fun x => fadd (t fun j => x j ^^^ z j) (t x)) (cg (fun _ => iF_add ..) (a z)))
theorem eqt {f : ℕ → (ℕ → U) → FF} (h : ∀ i, Dg 1 (f i)) : ∀ (l : List ℕ) j, Dg l.length fun x => eqT (l.map (f · x)) j
  | [], _ => const _
  | i :: l, j => ((ite _ (cg (fun _ => CharTwo.sub_eq_add ..) ((const 1).add (h i))) (h i)).mul (eqt h l _)).le (by simp; omega)
end Dg
attribute [local irreducible] Dg valK valA v2F RootCheck.v1W RootCheck.v1F
/-- all entries have degree d -/
def Da (d : ℕ) (t : (ℕ → U) → Fs) : Prop := ∀ i : ℕ, Dg d fun x => φ (t x)[i]!
theorem Da.tab {d n} {f : ℕ → (ℕ → U) → F} (h : ∀ i, Dg d fun x => φ (f i x)) : Da d fun x => (Array.range n).map (f · x) := fun i => .cg (fun _ => φ_tab ..) (.ite _ (h i) (.const 0))
theorem Da.eq {f : ℕ → (ℕ → U) → F} (h : ∀ i, Dg 1 fun x => φ (f i x)) (I : Array ℕ) {d} (l : I.size ≤ d) : Da d fun x => eq (I.map (f · x)) := fun i =>
  .cg (fun _ => by rw [φ_eq, ls, Array.toList_map, List.map_map]; rfl) ((Dg.eqt h I.toList i).le l)
theorem valK_dg {k a b c d er eb ew es} (h : kOk k = true) (p : Da a er) (q : Da b eb) (r : Da c ew) (s : Da d es) : Dg (d + (a + (b + c))) fun x => φ (valK k (er x) (eb x) (ew x) (es x)) :=
  .cg (fun _ => valK_eq h ⟨le_rfl, le_rfl⟩ ..) (.sum (fun _ => (s _).mul (.sum (fun _ => (p _).mul (.sum (fun _ => ((q _).mul (r _)).sc _) _)) _)) _)
variable {Y : Fl} (h : ok Y = true) {g : ℕ → ℕ}
theorem el_dg (o i) : Dg 1 fun x => φ ⟨x (g (o + 3 * i)), x (g (o + 3 * i + 1)), x (g (o + 3 * i + 2))⟩ := ((Dg.up (.proj _)).add ((Dg.up (.proj _)).mul (.const (d := 0) yF))).add ((Dg.up (.proj _)).mul (.const (d := 0) (yF ^ 2)))
theorem el_da (o n) : Da 1 fun x => el3 (fun c => x (g c)) o n := .tab (el_dg o)
section
variable {k : ByteArray} {u w : (ℕ → U) → F} (p : Dg 1 fun x => φ (u x)) (q : Dg 1 fun x => φ (w x))
include p
theorem sq_dg : Dg 2 fun x => φ (u x * u x) := .cg (fun _ => φ_mul ..) (p.mul p)
theorem v1W_dg (t : kOk k = true) (a b c n) : Dg 25 fun x => let e := el3 fun c => x (g c); φ (RootCheck.v1W k (u x) (e a n) (e b 8) (e c 64)) := by
  simp only [RootCheck.v1W, eqF_eq, el3, ← Array.map_reverse, ← Array.map_extract, ← Array.map_append]
  exact valK_dg t (.eq (el_dg _) _ (d := 14) (by simp; omega)) (el_da _ _) (.eq (el_dg _) _ (d := 8) (by simp)) fun i => match i with
    | 3 => p.succ | 4 => sq_dg p | 5 => .const (φ 1) | 0 | 1 | 2 | _ + 6 => .const (φ 0)
include q in
theorem v1F_dg (t : kOk k = true) (a b c n) : Dg 83 fun x => let e := el3 fun c => x (g c); φ (RootCheck.v1F k (w x) (u x) (e a n) (e b 8) (e c 64)) := by
  simp only [RootCheck.v1F, eqF_eq, el3, ← Array.map_extract]
  have : Da 64 fun x => lagv (w x) := .tab fun _ => .cg (fun _ => φ_prod ..) (.prod (fun _ => by split; exacts [.const _, .cg (fun _ => φ_add ..) (q.add (.const _))]) 64)
  exact valK_dg t (.tab fun _ => .cg (fun _ => φ_mul ..) ((this _).mul (Da.eq (el_dg _) _ (d := 8) (by simp) _))) (el_da _ _) (.eq (el_dg _) _ (d := 8) (by simp)) fun i => match i with
    | 0 => p.succ | 1 => sq_dg p | 2 => .const (φ 1) | 3 | 4 | 5 | _ + 6 => .const (φ 0)
omit p
theorem v2F_dg {z n} (t : cOkF k z n = true) (l : n ≤ 17) (a b c) : Dg 59 fun x => let e := el3 fun c => x (g c); φ (v2F k (e a 32) (e b (n + 8)) (e c (n + 8))) := by
  have o := hG (cOkF_ok t)
  refine .cg (fun _ => (congrArg φ (v2F_n t (by simp [el3]) (by simp [el3]))).trans (valC_eq (o.1 ▸ o.2.2) ..)) ?_
  simp only [φ_gv, el3, Array.size_map, ← Array.map_extract]
  exact .sum (fun _ => (el_da _ _ _).mul (.sum (fun _ => (Da.eq (el_dg _) _ (d := 25) (by simp; omega) _).mul (.sum (fun _ => ((Da.eq (el_dg _) _ (d := 25) (by simp; omega) _).mul (Da.eq (el_dg _) _ (d := 8) (by simp) _)).sc _) _)) _)) _
end
include h in
theorem res_dg {a} (m : a ∈ CompiledCircuits.DerivationTables.ids) (t) : Dg 95 fun x => φ (NodeTexts.res Y a (fun c => x (g c)) t) := by
  obtain ⟨⟨-, -, -, n, -, p⟩, ⟨c, -⟩, -⟩ := ok_id h 0 .empty m; have l := (lits_id a m).1; have k := (ok_k h).1
  unfold NodeTexts.res resG; dsimp only; split_ifs <;> refine .cg (fun _ => φ_add ..) ((el_da _ _ _).le.add ?_)
  exacts [.cg (fun _ => by rw [valA_eq h m (by simp [el3]), mle_eq, RareEvents.Rn_len]; rfl) (.sum (fun _ => ((Dg.eqt (el_da _ _) (.range _) _).mul (.const (d := 0) _)).le (by simp; split at p <;> omega)) _),
    (v1W_dg (el_da _ _ _) k _ _ _ _).le, (v1F_dg (el_da _ _ _) (el_da _ _ _) k _ _ _ _).le, (v2F_dg c (by omega) _ _ _).le]
theorem Deg.gate {d r} (a : Deg d r) (j n) (c : Bool) : Deg (d + 1) fun x => if (x j).toNat.testBit n = c then r x else 0 :=
  .cg (fun x => by cases (x j).toNat.testBit n <;> cases c <;> simp) (.bil lin_and and_lin a (((Deg.proj j).map (lin_bit n (-1))).xor (.const (if c then 0 else -1))))
theorem Deg.sel {d r} (a : Deg d r) (j c) : ∀ n, Deg (d + n) fun x => if (x j).toNat % 2 ^ n = c % 2 ^ n then r x else 0
  | 0 => .cg (fun _ => if_pos (by simp [Nat.mod_one])) a
  | n + 1 => .cg (fun x => by
      rw [← ite_and]; refine if_congr ⟨fun e => ⟨by simpa using congrArg (·.testBit n) e, Nat.ModEq.of_dvd (pow_dvd_pow 2 n.le_succ) e⟩, fun e => ?_⟩ rfl rfl
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, e.2, ← Nat.toNat_testBit, ← Nat.toNat_testBit, e.1]) ((a.sel j c n).gate j n (c.testBit n))
include h in
theorem rowsF_deg (i) : ∀ r ∈ rowsF Y i, Deg 100 r := by
  simp only [rowsF, List.forall_mem_flatMap, NodeText.R, List.forall_mem_map]; intro p m a n q _
  have : a ∈ CompiledCircuits.DerivationTables.ids ∧ a < 32 := by
    have := List.fst_mem_of_mem_zipIdx m; revert a; generalize p.1 = p at *; revert p; unfold CompiledCircuits.DerivationTables.kids; split <;> decide
  exact .cg (fun _ => if_congr (by rw [show a % 2 ^ 5 = a from Nat.mod_eq_of_lt this.2]; rfl) rfl rfl) ((Dg.down (q % 3) (res_dg h this.1 (q / 3))).sel (16 + 1536 * p.2 + 0) a 5)
variable {a : (ℕ → U) → ℕ → U} {v : (ℕ → U) → ℕ → K} (p : ∀ j, Deg 1 (a · j)) (q : ∀ c, Deg 1 fun x => ⟨v x c⟩)
include q
theorem lcv_dg : ∀ l, Dg 1 fun x => iF (lcv (v x) l)
  | [] => .const (iF T.zero)
  | e :: l => .cg (fun _ => by rw [lcv, iF_add, iF_mul]; exact congrArg (_ * · + _) (RowChecker.iF_kT _)) (((Dg.up (q e.1)).sc _).add (lcv_dg l))
theorem dot_dg : ∀ l, Dg 2 fun x => iF (dotv (v x) l)
  | [] => .const (iF T.zero)
  | _ :: l => .cg (fun _ => by rw [dotv, iF_add, iF_mul]) (((lcv_dg q _).mul (lcv_dg q _)).add (dot_dg l))
theorem bit_deg (j) : ∀ l, Deg 1 fun x => (Bits.ev (RowChecker.blk (v x) j) l).toUInt64
  | [] => .const _
  | y :: l => .cg (fun x => by show (_ ^^ _).toUInt64 = (if Bits.col (RowChecker.blk (v x) j) y then _ else _) ^^^ _; cases Bits.col _ y <;> cases Bits.ev _ l <;> rfl) (((q _).map (lin_bit (y / 256) 1)).xor (bit_deg j l))
include p
theorem rowsP_deg (i) : ∀ r ∈ rowsP Y i, Deg 2 fun x => r (a x) (v x) := by
  simp only [rowsP, List.forall_mem_append, List.forall_mem_flatMap, NodeText.R, List.forall_mem_map, List.forall_mem_cons, List.mem_range]
  refine ⟨⟨fun j l => .succ ((q _).xor (s := fun x => ⟨(stm (a x)).getD j 0⟩) ?_), fun j _ r _ => .cg (fun x => (by decide : ∀ a b c : Bool, (a && b ^^ c).toUInt64 = a.toUInt64 &&& b.toUInt64 ^^^ c.toUInt64) _ _ _) (((bit_deg q j _).and (bit_deg q j _)).xor (bit_deg q j _).succ)⟩, fun r _ l _ =>
    ⟨Dg.down l (.cg (fun _ => by rw [iF_add, iF_mul]) (((lcv_dg q _).mul (lcv_dg q _)).add (lcv_dg q _).succ)), Dg.down l (lcv_dg q _).succ, Dg.down l (.cg (fun _ => iF_add ..) ((dot_dg q _).add (lcv_dg q _).succ)), nofun⟩⟩
  interval_cases j <;> first | exact p _ | exact fun _ _ _ => rfl
end ReadStatement
