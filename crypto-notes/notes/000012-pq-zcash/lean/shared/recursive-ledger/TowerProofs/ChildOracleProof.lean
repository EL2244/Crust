import TowerProofs.ChildTies
import TowerProofs.ChildKeccakLayers
/-! The child's oracle proof on values: port, table, ties, layers, lincheck, opening. -/
open Finset Classical
namespace TowerProofs.OracleLayers
open IP IndexMaps KeccakLincheck KeccakPerm
variable {K Msg Cell S α : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
def gath (τ : List ℕ) (m : ℕ) : ℕ := τ.foldr (fun t a => (m.testBit t).toNat + 2 * a) 0
theorem gath_bit (m) : ∀ (τ : List ℕ), gath τ m < 2 ^ τ.length ∧ (∀ i (h : i < τ.length), (gath τ m).testBit i = m.testBit τ[i]) ∧
    ∀ P : List K, eqT (pick 0 P τ) (gath τ m) = (τ.map fun t => if m.testBit t then P.getD t 0 else 1 - P.getD t 0).prod
  | [] => ⟨one_pos, nofun, fun _ => rfl⟩
  | t :: τ => by
    obtain ⟨a, b, c⟩ := gath_bit m τ
    have e : gath (t :: τ) m = (m.testBit t).toNat + 2 * gath τ m := rfl
    have := (m.testBit t).toNat_le
    refine ⟨by rw [List.length_cons, pow_succ]; omega, fun i h => ?_, fun P => ?_⟩
    · cases i with
      | zero => rw [e]; cases h : m.testBit t <;> simp [h, Nat.add_mod]
      | succ i => rw [Nat.testBit_succ, show gath (t :: τ) m / 2 = gath τ m by omega]; exact b i _
    · rw [List.map_cons, List.prod_cons, ← c, pick, List.map_cons, eqT, show gath (t :: τ) m / 2 = gath τ m by omega, e]; cases m.testBit t <;> simp [pick, Nat.add_mod]
theorem pick_id (P : List K) : pick 0 P (List.range P.length) = P := List.ext_getElem (by simp [pick]) fun i a b => by simp [pick, b]
theorem sum_gath {τ n} (h : τ.Perm (List.range n)) (F : ℕ → K) : ∑ m ∈ range (2 ^ n), F (gath τ m) = ∑ m ∈ range (2 ^ n), F m := by
  have l : τ.length = n := by simpa using h.length_eq
  have inj : ∀ a ∈ range (2 ^ n), ∀ b ∈ range (2 ^ n), gath τ a = gath τ b → a = b := fun a x b y e => Nat.eq_of_testBit_eq fun i => by
    by_cases u : i < n
    · obtain ⟨j, v, rfl⟩ := List.getElem_of_mem (h.mem_iff.mpr (List.mem_range.mpr u)); rw [← (gath_bit (K := K) a τ).2.1, e, (gath_bit (K := K) b τ).2.1]
    · have := Nat.pow_le_pow_right two_pos (not_lt.mp u); rw [Nat.testBit_lt_two_pow ((mem_range.mp x).trans_le this), Nat.testBit_lt_two_pow ((mem_range.mp y).trans_le this)]
  have mp : ∀ a ∈ range (2 ^ n), gath τ a ∈ range (2 ^ n) := fun a _ => mem_range.mpr (l ▸ (gath_bit (K := K) a τ).1)
  exact sum_bij (fun a _ => gath τ a) mp inj (fun b m => (surj_on_of_inj_on_of_card_le _ mp (fun a b x y => inj a x b y) le_rfl b m).imp fun _ ⟨x, y⟩ => ⟨x, y.symm⟩) fun _ _ => rfl
/-- rounds in any order -/
theorem mle_perm {τ} {P : List K} (h : τ.Perm (List.range P.length)) (X) : mle P (fun m => X (gath τ m)) = mle (pick 0 P τ) X := by
  rw [mle_eq, mle_eq, show (pick 0 P τ).length = P.length by simpa [pick] using h.length_eq, TowerProofs.ip, TowerProofs.ip, ← sum_gath h fun m => _ * X m]
  refine sum_congr rfl fun a m => ?_
  have g := gath_bit (K := K) a (List.range P.length)
  rw [(gath_bit (K := K) a τ).2.2, (h.map _).prod_eq, ← g.2.2, pick_id, show gath (List.range P.length) a = a from Nat.eq_of_testBit_eq fun i => by
    by_cases u : i < P.length
    · rw [g.2.1 i (by simpa), List.getElem_range]
    · have := Nat.pow_le_pow_right two_pos (not_lt.mp u); rw [Nat.testBit_lt_two_pow ((mem_range.mp m).trans_le this), Nat.testBit_lt_two_pow (g.1.trans_le (by simpa using this))]]
theorem safe_le {δ ε : ℝ} (h : δ ≤ ε) {φ : α → Prop} {p : IP Msg Cell α} (a : Safe δ φ p) : Safe ε φ p := by simpa using safe_and a (safe_true (sub_nonneg.2 h) p fun _ => trivial)
/-- The relation: weights on the 2^15 bits (z + 64 word) of a row for tables A, B, C at (bit, place = lam + 16 q); public parts from the port; pl = the word that feeds a lane of call lam.
σ, σ', κ = orders of variables; X, Y generate the words and E. -/
structure Rl (K Msg : Type) where
  (o nr : ℕ) (X Y : K) (rz : List K) (σ σ' κ : List ℕ)
  A : ℕ → ℕ → ℕ → K
  B : ℕ → ℕ → ℕ → ℕ → K
  C : ℕ → ℕ → ℕ → ℕ → ℕ → K
  P : Msg → ℕ → ℕ → K
  be : Msg → K
  pl : ℕ → ℕ → Option ℕ
  cd : K → ℕ → K
namespace Rl
variable (R : Rl K Msg)
/-- bit i of row n, in the symbols f -/
def W (f : ℕ → K) (n i : ℕ) : K := R.cd (f (gath R.κ (i / 2 ^ 5 + 2 ^ 10 * n))) (i % 2 ^ 5)
def st (w : ℕ → K) (a : ℕ) : ℕ → St K
  | 0 => wire 15 (R.pl a) w | k + 1 => layB 0 1 (st w a k) (RC.getD (24 - R.nr + k) 0)
def ou (j h z : ℕ) : K := if h < 4 ∧ h / 3 = j then R.Y ^ (h % 3) * R.X ^ z else 0
def tb (x : Msg) (w : ℕ → ℕ → K) : Tb K := ⟨fun n z q => ip 15 (R.A z q) (w n), fun j n z q => ip 15 (R.B j z q) (w n) + R.P x j q + (if q / 2 ^ 4 ≤ 4 then 1 else 0) * dt (R.ou j) (R.st (w n) (q % 2 ^ 4) R.nr), fun k j n z q => ip 15 (R.C k j z q) (w n)⟩
/-- The rows -/
def Rows (x : Msg) (w : ℕ → ℕ → K) : Prop := ∀ j < 3, ∀ n < 2 ^ R.o, ∀ q < 2 ^ 8, (R.tb x w).err R.o R.rz (R.be x) j n q = 0
variable (a : K × List K × K × K)
def t3 (F : ℕ → K) : K := ∑ j ∈ range 3, (a.1 ^ 2 ^ (R.o + 8)) ^ j * F j
/-- the rider: weight of bit i of a row -/
def rd (i : ℕ) : K := mle (a.2.1.drop R.o) fun y => let z := y % 2 ^ 6; let q := y / 2 ^ 6; let r := fun k => mle (a.2.1.take R.o) (rf R.o a.1 k)
  R.t3 a (R.C 0 · z q i) + r 1 * R.t3 a (R.C 1 · z q i) + r 2 * R.t3 a (R.C 2 · z q i) + a.2.2.1 * R.A z q i + a.2.2.1 ^ 2 * R.t3 a (R.B · z q i)
def U0 : St K := fun h z => a.2.2.1 ^ 2 * (mle (a.2.1.drop (R.o + 6 + 4)) fun q => if q ≤ 4 then 1 else 0) * R.t3 a (R.ou · h z)
def om (r : List K) (Φ : St K → K) (i : ℕ) : K := mle r (fun l => Φ (wire 15 (R.pl l) (Pi.single i 1))) + R.rd a i
variable (dE : Msg → ℕ → K) (ch : Cell → Option K)
noncomputable def fr (x : Msg) : IP Msg Cell ((ℕ → K) × (ℕ → K) × K) := (ties dE ch R.o R.rz (R.be x)).bind fun a =>
  (layers R.Y dE ch (fun k => RC.getD (24 - R.nr + k) 0) R.nr (pick 0 (a.2.1.take R.o ++ (a.2.1.drop (R.o + 6)).take 4) R.σ, dt (R.U0 a), a.2.2.2 + a.2.2.1 ^ 2 * mle (a.2.1.drop (R.o + 6)) fun q => R.t3 a (R.P x · q))).bind fun b =>
  (qrounds dE ch 15 b.2.2).bind fun c => let p := pick 0 b.1 R.σ'; let t := c.1.reverse; let y := pick 0 (t.drop 5 ++ p.take R.o) R.κ
    check (eqT y 0 ≠ 0) (.ret (fun z => mle t (R.om a (p.drop R.o) b.2.1) * eqT y 0 * eqT (t.take 5) z, fun i => eqT y i / eqT y 0, c.2))
/-- tp = the opening -/
noncomputable def V (tp : Msg → (ℕ → K) → (ℕ → K) → K → IOP Msg Cell S Unit) : IOP Msg Cell S Msg := .send 0 fun x => .coin 0 fun _ => .commit 0 ((R.fr dE ch x).andThen fun e => (tp x e.1 e.2.1 e.2.2).bind fun _ => .ret x)
def Num : Prop := R.Y ^ 3 = R.Y + 1 ∧ R.rz.length = 6 ∧ R.σ'.Perm (List.range (R.o + 4)) ∧ R.σ.length = R.o + 4 ∧ pick 0 R.σ R.σ' = List.range (R.o + 4) ∧ R.κ.Perm (List.range (10 + R.o))
variable {R ch} {δ ε : ℝ} (h : R.Num) (d : Draw δ ((2 ^ (R.o + 8) * 3 : ℕ) / Fintype.card K) ch)
omit [CharP K 2] in
theorem cm (a b : List K) (F : ℕ → ℕ → K) : (mle a fun i => mle b (F i)) = mle b fun j => mle a (F · j) := by
  simp only [mle_eq, ip, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem sp (r : List K) {n} (h : n ≤ r.length) (F : ℕ → ℕ → K) : (mle r fun i => F (i % 2 ^ n) (i / 2 ^ n)) = mle (r.take n) fun x => mle (r.drop n) (F x) := by
  conv_lhs => rw [← List.take_append_drop n r, mle_app, List.length_take_of_le h]
  rw [cm]; exact mle_congr fun x m => by rw [List.length_take_of_le h] at m; simp only [dm m]
theorem mc (r : List K) (c : K) : (mle r fun _ => c) = c := by simpa [mle_one] using mle_cmul r c fun _ => 1
include h d
theorem fr_safe {x f} (n : ¬ R.Rows x (R.W f)) : Safe δ (fun e => e.2.2 ≠ ∑ z ∈ range 32, e.1 z * ip (10 + R.o) e.2.1 fun i => R.cd (f i) z) (R.fr dE ch x) := by
  obtain ⟨hY, lz, p1, l1, p2, p3⟩ := h
  have d6 : Draw δ (6 / Fintype.card K) ch := d.le (by gcongr; exact_mod_cast (by have := Nat.two_pow_pos R.o; rw [pow_add]; omega))
  have ad : ∀ (r : List K) f g, (mle r fun i => f i + g i) = mle r f + mle r g := fun r f g => mle_add ..
  have sm : ∀ {ι : Type} (r : List K) (T : Finset ι) (F : ι → ℕ → K), (mle r fun i => ∑ j ∈ T, F j i) = ∑ j ∈ T, mle r (F j) := fun r T F => by simpa [mle] using folds_sum T (fun _ => 1) F r 0
  have mr : ∀ (r : List K) (f : ℕ → K) c, (mle r fun i => f i * c) = mle r f * c := fun r f c => by simpa only [mul_comm] using mle_cmul r c f
  have l2 : R.σ'.length = R.o + 4 := by simpa using p1.length_eq
  have pm : ∀ r : List K, r.length = R.o + 4 → ∀ F : ℕ → ℕ → K, (mle r fun I => F (gath R.σ' I % 2 ^ R.o) (gath R.σ' I / 2 ^ R.o)) = mle ((pick 0 r R.σ').take R.o) fun n => mle ((pick 0 r R.σ').drop R.o) (F n) := fun r e F =>
    (mle_perm (e ▸ p1) fun m => F (m % 2 ^ R.o) (m / 2 ^ R.o)).trans (sp _ (by simp [pick, l2]) F)
  refine (ties_safe dE d lz (by simpa only [Rows, not_forall, exists_prop] using n)).bind fun a y => (layers_safe d6 hY (n := R.o + 4) (fun I => ip 15 (R.rd a) (R.W f (gath R.σ' I % 2 ^ R.o)))
    (A := fun k I => R.st (R.W f (gath R.σ' I % 2 ^ R.o)) (gath R.σ' I / 2 ^ R.o) k) _ (fun _ _ _ _ _ _ _ => rfl) _ ⟨by simp [pick, l1], ⟨_, fun _ => rfl⟩, fun e => y.2 ?_⟩).bind fun b z => ?_
  · have l := y.1; have lt : (a.2.1.take R.o).length = R.o := by simp; omega
    have pk : ∀ P : List K, P.length = R.o + 4 → pick 0 (pick 0 P R.σ) R.σ' = P := fun P e => by
      conv_rhs => rw [← pick_id P, e, ← p2]
      simp only [pick, List.map_map]; exact List.map_congr_left fun t u => by have := List.mem_range.mp (p1.mem_iff.mp u); simp [l1, this]
    dsimp only at e ⊢
    rw [pm _ (by simp [pick, l1]) fun n l => dt (R.U0 a) (R.st (R.W f n) l R.nr) + ip 15 (R.rd a) (R.W f n), pk _ (by simp; omega), List.take_left' lt, List.drop_left' lt] at e
    have fe : ∀ F, mle a.2.1 (fl R.o F) = mle (a.2.1.take R.o) fun n => mle (a.2.1.drop R.o) fun y => F n (y % 2 ^ 6) (y / 2 ^ 6) := fun F => sp _ (by omega) fun n y => F n (y % 2 ^ 6) (y / 2 ^ 6)
    have f2 : ∀ G : ℕ → K, (mle (a.2.1.drop R.o) fun y => G (y / 2 ^ 6)) = mle (a.2.1.drop (R.o + 6)) G := fun G => by rw [sp _ (by simp; omega) fun _ q => G q, mc, List.drop_drop]
    have f3 : ∀ G : ℕ → K, (mle (a.2.1.drop R.o) fun y => (if y / 2 ^ 6 / 2 ^ 4 ≤ 4 then 1 else 0) * G (y / 2 ^ 6 % 2 ^ 4)) = (mle (a.2.1.drop (R.o + 6 + 4)) fun q => if q ≤ 4 then 1 else 0) * mle ((a.2.1.drop (R.o + 6)).take 4) G := fun G => by
      rw [f2 fun q => (if q / 2 ^ 4 ≤ 4 then 1 else 0) * G (q % 2 ^ 4), sp _ (by simp; omega) fun l q => (if q ≤ 4 then 1 else 0) * G l, List.drop_drop]; simp only [mr, mle_cmul]
    have u0 : ∀ G, dt (R.U0 a) G = a.2.2.1 ^ 2 * (mle (a.2.1.drop (R.o + 6 + 4)) fun q => if q ≤ 4 then 1 else 0) * R.t3 a fun j => dt (R.ou j) G := fun G => by simp only [dt, U0, t3, mul_sum, sum_mul, mul_assoc]; exact sum_comm
    have ri : ∀ w, ip 15 (R.rd a) w = mle (a.2.1.drop R.o) fun y => let z := y % 2 ^ 6; let q := y / 2 ^ 6; let r := fun k => mle (a.2.1.take R.o) (rf R.o a.1 k)
        R.t3 a (fun j => ip 15 (R.C 0 j z q) w) + r 1 * R.t3 a (fun j => ip 15 (R.C 1 j z q) w) + r 2 * R.t3 a (fun j => ip 15 (R.C 2 j z q) w) + a.2.2.1 * ip 15 (R.A z q) w + a.2.2.1 ^ 2 * R.t3 a fun j => ip 15 (R.B j z q) w := fun w => by
      simp only [ip, rd, ← mr, ← sm, t3, add_mul, sum_add_distrib, mul_sum, sum_mul, mul_assoc, sum_comm (t := range 3)]
    have f4 := fun j w => f3 fun l => dt (R.ou j) (R.st w l R.nr)
    simp only [Tb.t, fe, Matrix.cons_val, th, tb, mc, u0, ri, t3, mul_add, sum_add_distrib, ad, sm, mle_cmul, f2 (R.P x _), f4, mul_left_comm (_ ^ _) (mle (a.2.1.drop (R.o + 6 + 4)) _), ← mul_sum] at e ⊢
    linear_combination e - (a.2.2.1 ^ 2 * ∑ j ∈ range 3, (a.1 ^ 2 ^ (R.o + 8)) ^ j * mle (a.2.1.drop (R.o + 6)) (R.P x j)) * two0 (K := K)
  obtain ⟨z1, z2, z3⟩ := z
  rw [pm _ z1 fun n l => b.2.1 (R.st (R.W f n) l 0) + ip 15 (R.rd a) (R.W f n)] at z3
  have lp : ((pick 0 b.1 R.σ').take R.o).length = R.o := by simp [pick, l2]
  dsimp only; generalize (pick 0 b.1 R.σ').take R.o = r, (pick 0 b.1 R.σ').drop R.o = s at *
  have rv : ∀ (r : List K) F, r.length = 15 → mle r (fun i => F (brev 15 i)) = mle r.reverse F := fun r F l => by rw [mle_eq, mle_eq, List.length_reverse, l]; exact sum_et r l fun v i => v * F i
  refine (qrounds_safe dE (d6.le (by gcongr; norm_num)) (fun k rs => ip k (folds rs fun i => R.om a s b.2.1 (brev 15 i)) (folds rs fun i => mle r (R.W f · (brev 15 i)))) (fun n rs => by simpa using ip_deg _ _ _) (fun n rs => by simp only [folds_snoc, ip_succ n])
    fun e => z3 (e.trans ((sum_brev 15 fun i => R.om a s b.2.1 i * mle r (R.W f · i)).trans ?_))).bind fun c u => safe_check fun v e => u.1 (e.trans ?_)
  · simp only [← mle_cmul, ← sm]; refine congrArg _ (funext fun n => ?_)
    simp only [om, add_mul, sum_add_distrib, ad, mc, ← mr, ← sm]
    refine congrArg₂ _ (congrArg _ (funext fun l => ?_)) rfl
    have := z2.aff 15 (R.pl l); have e := this.1 (R.W f n); simp only [this.2, sub_zero, zero_add, add_zero, ip, cf] at e; rw [← e]; rfl
  · have lt : (c.1.reverse.drop 5).length = 10 := by simp [u.2]
    simp only [ip, pow_zero, sum_range_one, ← mle.eq_1]
    rw [rv _ _ u.2, rv _ (fun i => mle r (R.W f · i)) u.2]; unfold W
    rw [sp c.1.reverse (n := 5) (by simp [u.2]) fun z g => mle r fun n => R.cd (f (gath R.κ (g + 2 ^ 10 * n))) z, mle_eq (List.take 5 _), List.length_take_of_le (by simp [u.2]), ip, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have := mle_perm (τ := R.κ) (P := c.1.reverse.drop 5 ++ r) (by rwa [List.length_append, lt, lp]) fun i => R.cd (f i) z
    rw [mle_app, lt, cm] at this
    rw [this, mle_eq (pick _ _ _), show (pick _ _ R.κ).length = 10 + R.o by simpa [pick] using p3.length_eq, ip]
    simp only [div_mul_eq_mul_div, ← sum_div]; field_simp
/-- soundness given the opening: Cd u = the list near table u -/
theorem V_safe {tp} {L : ℕ} (e : L * δ ≤ ε) (d0 : 0 ≤ δ) (Cd : Msg → Tab S → Finset (ℕ → K)) (l : ∀ x u, #(Cd x u) ≤ L)
    (t : ∀ x u ez wt v, (∀ f ∈ Cd x u, v ≠ ∑ z ∈ range 32, ez z * ip (10 + R.o) wt fun i => R.cd (f i) z) → (tp x ez wt v).Safe ε (fun _ _ => False) [u]) :
    (R.V dE ch tp).Safe ε (fun T x => ∃ u ∈ T[0]?, ∃ f ∈ Cd x u, R.Rows x (R.W f)) [] := fun x => by
  have e0 : 0 ≤ ε := le_trans (by positivity) e
  have : ∀ u, ((R.fr dE ch x).andThen fun e => (tp x e.1 e.2.1 e.2.2).bind fun _ => .ret x).Safe ε (fun T x => ∃ u ∈ T[0]?, ∃ f ∈ Cd x u, R.Rows x (R.W f)) ([] ++ [u]) := fun u => by
    by_cases g : ∃ f ∈ Cd x u, R.Rows x (R.W f)
    · have : ∀ (p : IOP Msg Cell S Unit) T, p.Safe ε (fun _ _ => True) T := fun p => by
        induction p <;> simp only [IOP.Safe, *, implies_true, not_true, filter_false, card_empty, Nat.cast_zero]; exact fun _ => by positivity
      exact (safe_true e0 _ fun _ => trivial).andThen fun _ _ => (IOP.safe_bind _ _ _).2 (IOP.Safe.mono le_rfl (fun _ _ ⟨_, p⟩ _ => p ▸ ⟨u, rfl, g⟩) (this _ _))
    · exact (safe_le ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l x u)) d0).trans e) (safe_all _ fun f m => fr_safe dE h d fun r => g ⟨f, m, r⟩)).andThen fun _ y =>
        (IOP.safe_bind _ _ _).2 (IOP.Safe.mono le_rfl (fun _ _ _ => False.elim) (t x u _ _ _ y))
  simp only [IOP.Safe, this, implies_true, not_true, filter_false, card_empty, Nat.cast_zero]; positivity
#print axioms V_safe
end Rl
end TowerProofs.OracleLayers
