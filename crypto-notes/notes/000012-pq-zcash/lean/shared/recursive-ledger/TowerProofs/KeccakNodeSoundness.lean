import TowerProofs.LaurentKeccakStages
import TowerProofs.SuccinctForms
/-! Soundness at IOP level: stages, slots, uncommitted Keccak layers, the end batching, the node's commitment. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
abbrev Ix := ℕ × ℕ
def IX : Finset Ix := range 25 ×ˢ range 64
/-- State bits x = (lane, bit in round order). ML = the linear layer, RC = round constants, pp, od, zr = packing of two lanes; ui = place of a bit in a block;
pl = block of instance (i, d, e), none on dead tiles; pi = block of (client, slot); fi = instance of (client, slot). -/
structure RK (K S Cell : Type) where
  (ln nr ns ne nt dp : ℕ)
  ML : Ix → Ix → K
  RC : ℕ → Ix → K
  (n1 n2 pp od zr : ℕ → ℕ)
  ui : Ix → ℕ
  pl : ℕ → ℕ → ℕ → Option ℕ
  pi : ℕ → ℕ → Option ℕ
  fi : ℕ → ℕ → ℕ × ℕ × ℕ
  (τ0 o0 : List K → List K → ℕ → K)
  r0 : List K → List K → List K
  Rw : T2 K
  st : List (Stage K)
  pub : S → (ℕ → K) → ℕ → K
  (Vi Vo : (ℕ → K) → ℕ → Ix → K)
  /-- values of the tables on a client, from its In and Out bits -/
  val : S → ℕ → (ℕ → Ix → K) → (ℕ → Ix → K) → T2 K
  XB : ℕ → K → K
  c9 : Cell → Option K
  cg : Cell → Option (Fin (ln + nr) → K)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2]
namespace RK
variable (R : RK K S Cell) (N : Core K Msg Cell S) (W : T2 K)
def lv (i d e : ℕ) : K := if (R.pl i d e).isSome then 1 else 0
def lin (X : Ix → T3 K) (x : Ix) : T3 K := fun i d e => ∑ y ∈ IX, R.ML x y * X y i d e
def St : ℕ → Ix → T3 K
  | 0, x => fun i d e => rd N.nJ W (R.pl i d e) (R.ui x)
  | l + 1, x => fun i d e => (R.lin (St l) (R.n1 x.1, x.2) i d e + 1) * R.lin (St l) (R.n2 x.1, x.2) i d e + R.lin (St l) x i d e + R.RC l x * R.lv i d e
def fo (τ o : ℕ → K) (r : List K) (X : T3 K) : K := ∑ y ∈ range 128 ×ˢ range 4 ×ˢ range (2 ^ R.ne), o y.1 * (τ y.2.1 * eqT r y.2.2) * X y.2.1 y.1 y.2.2
def xw (U : Ix → K) (t : K) (k : ℕ) : K := (∑ y ∈ IX, if R.pp y.1 = R.pp k then U y * t⁻¹ ^ (64 * R.od y.1 + R.zr y.2) else 0) * t ^ (64 * R.od k)
noncomputable def layers : ℕ → (τ o : ℕ → K) → List K → (Ix → K) → K → IP Msg Cell (Cl2 K)
  | 0, τ, o, r, U, v => .ret ⟨v, push IX U fun x => some (R.ui x), push (range 128 ×ˢ range 4 ×ˢ range (2 ^ R.ne)) (fun y => o y.1 * (τ y.2.1 * eqT r y.2.2)) fun y => R.pl y.2.1 y.1 y.2.2, 0⟩
  | l + 1, τ, o, r, U, v => (laur N.dK N.s v).bind fun t => (kcore N.dK N.s R.c9 N.C R.XB (R.ne + 6) R.n1 R.n2 τ o (fun y => eqT r (y % 2 ^ R.ne) * t.1 ^ R.zr (y / 2 ^ R.ne)) (R.xw U t.1)
      (t.2 + ∑ x ∈ IX, R.xw U t.1 x.1 * t.1 ^ R.zr x.2 * (R.RC l x * R.fo τ o r R.lv))).bind fun a =>
      layers l N.C.RV (N.C.lag 7 a.1) (a.2.1.take R.ne) (fun y => ∑ x ∈ IX, a.2.2.1 ^ x.1 * eqT (a.2.1.drop R.ne) x.2 * R.ML x y) a.2.2.2
noncomputable def front (x : S) : IP Msg Cell ((ℕ → K) × K) :=
  chal R.cg fun c => (stages N.dK N.s R.st ((List.ofFn c).take R.ln) (fun t => ∑ i ∈ range (2 ^ R.nr), ten (mon ((List.ofFn c).drop R.ln)) i * R.Rw i t) 0).bind fun g =>
  (qrounds N.dK (N.s.ch 1) R.ns (g.2.2 + mle g.1 (R.pub x g.2.1))).bind fun b => send 2 fun m =>
  (R.layers N R.dp (R.τ0 g.1 b.1) (R.o0 g.1 b.1) (R.r0 g.1 b.1) (fun y => mle b.1 (R.Vo g.2.1 · y)) (b.2 + N.dK m 0)).bind fun k =>
  batch N.dK ⟨fun g => N.s.ch (g % 3), N.s.chv⟩ N.sp N.TF 2 2 (fun i => if i = 0 then N.dK m 0 else k.v) fun i => if i = 0 then ⟨i, push IX (fun y => mle b.1 (R.Vi g.2.1 · y)) fun y => some (R.ui y),
    push (range (2 ^ R.ns) ×ˢ range (2 ^ R.ln)) (fun y => eqT b.1 y.1 * eqT g.1 y.2) fun y => R.pi y.2 y.1, 0⟩ else ⟨i, k.U, k.w, k.pb⟩
noncomputable def V : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  N.L0.com N.dK fun P => .commit 1 <| .read 1 0 fun x => (R.front N x).andThen fun b => (opn N.dK (N.s.ch 1) N.Ls N.L0 0 2 P b.1 b.2).bind fun o => .ret (x, o)
def In (j s : ℕ) (y : Ix) : K := rd N.nJ W (R.pi j s) (R.ui y)
def Out (j s : ℕ) (y : Ix) : K := R.St N W R.dp y (R.fi j s).1 (R.fi j s).2.1 (R.fi j s).2.2
/-- every row of every client vanishes, with Out computed from the committed bits -/
def Rel (x : S) : Prop := ∀ j < 2 ^ R.ln, ∀ i < 2 ^ R.nr, dot R.nt (R.Rw i) (R.val x j (R.In N W j) (R.Out N W j) R.st.length) = 0
variable [Fintype Cell]
structure OK (ε : ℝ) : Prop where
  c9 : Draw ε ((381 : ℕ) / Fintype.card K) R.c9
  cg : Draw ε ((R.ln + R.nr : ℕ) / Fintype.card K) R.cg
  XB : ∀ i < 382, Deg 381 (R.XB i) ∧ ∑ d ∈ range 128, R.XB i (N.C.om d) = if i = 127 then 1 else 0
  bit : (∀ x y, Bit (R.ML x y)) ∧ ∀ l x, Bit (R.RC l x)
  n : ∀ i < 25, R.n1 i < 25 ∧ R.n2 i < 25
  pk : ∀ x ∈ IX, R.ui x < 2 ^ 11 ∧ R.pp x.1 < 15 ∧ 64 * R.od x.1 + R.zr x.2 < 128 ∧ ∀ y ∈ IX, R.pp x.1 = R.pp y.1 → 64 * R.od x.1 + R.zr x.2 = 64 * R.od y.1 + R.zr y.2 → x = y
  inst : ∀ c b X, c.length = R.ln → b.length = R.ns → mle b (fun s => mle c fun j => X (R.fi j s).1 (R.fi j s).2.1 (R.fi j s).2.2) = R.fo (R.τ0 c b) (R.o0 c b) (R.r0 c b) X
  /-- the program: the stages open all products and end on views of bits -/
  st : ∀ x j a b (c : ℕ → K), (∀ s y, Bit (a s y)) → (∀ s y, Bit (b s y)) → StOk R.nt (R.val x j a b) (fun w => dot R.nt w (R.val x j a b 0) =
    R.pub x w j + ∑ y ∈ IX, (ip R.ns (R.Vi w · y) (a · y) + ip R.ns (R.Vo w · y) (b · y))) R.st fun t => ∑ i ∈ range (2 ^ R.nr), c i * R.Rw i t
variable {R N W} {ε : ℝ} (h : R.OK N ε) (g : N.OK ε) (hW : ∀ J u, Bit (W J u))
include h hW
theorem St_bit : ∀ l x i d e, Bit (R.St N W l x i d e)
  | 0, _, _, _, _ => rd_bit hW _ _
  | l + 1, _, i, d, e => have b : ∀ x, Bit (R.lin (R.St N W l) x i d e) := fun _ => Bit.sum _ fun _ _ => (h.bit.1 ..).mul (St_bit l ..)
      ((((b _).add (.inr rfl)).mul (b _)).add (b _)).add ((h.bit.2 ..).mul (by unfold lv Bit; split_ifs <;> simp))
include g
theorem layers_safe : ∀ l τ o r U v, v ≠ ∑ x ∈ IX, U x * R.fo τ o r (R.St N W l x) → Safe ε (Cl2.False N.nJ W) (R.layers N l τ o r U v)
  | 0, τ, o, r, U, v, n => fun e => n (e.trans (by rw [ip_push _ _ _ fun x m => (h.pk x m).1]; simp only [Sf_push, Pi.zero_apply, add_zero]; rfl))
  | l + 1, τ, o, r, U, v, n => by
    have dp : ∀ p (A : Ix → K) (f : ℕ → K), dot 128 (fun b => ∑ x ∈ IX, if R.pp x.1 = p ∧ 64 * R.od x.1 + R.zr x.2 = b then A x else 0) f =
        ∑ x ∈ IX, if R.pp x.1 = p then A x * f (64 * R.od x.1 + R.zr x.2) else 0 := fun p A f => by
      simp only [dot, sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun x m => by by_cases e : R.pp x.1 = p <;> simp [e, (h.pk x m).2.2.1]
    have fl : ∀ τ o r (c : ℕ → K) (X : ℕ → T3 K), LC.CF (R.ne + 6) τ o (fun y => eqT r (y % 2 ^ R.ne) * c (y / 2 ^ R.ne)) (fun i d y => X (y / 2 ^ R.ne) i d (y % 2 ^ R.ne)) =
        ∑ z ∈ range 64, c z * R.fo τ o r (X z) := fun τ o r c X => by
      simp only [LC.CF, fo, ip, pow_add, sum_split, sum_product, mul_sum]
      rw [sum_comm (s := range 64)]; refine sum_congr rfl fun d _ => ?_
      rw [sum_comm (s := range 64)]; refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => sum_congr rfl fun e m => ?_
      have := mem_range.mp m
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]; ring
    refine (laur_safe N.dK g.s (n := 15) (U := fun p b => ∑ x ∈ IX, if R.pp x.1 = p ∧ 64 * R.od x.1 + R.zr x.2 = b then U x else 0)
      (S := fun p b => ∑ x ∈ IX, if R.pp x.1 = p ∧ 64 * R.od x.1 + R.zr x.2 = b then R.fo τ o r (R.St N W (l + 1) x) else 0) fun e => n (e.trans ?_)).bind fun t y =>
      (kcore_safe N.dK g.s g.C h.c9 h.XB (B := fun k i d y => R.lin (R.St N W l) (k, y / 2 ^ R.ne) i d (y % 2 ^ R.ne)) (fun _ _ _ _ => Bit.sum _ fun _ _ => (h.bit.1 ..).mul (St_bit h hW ..))
        h.n fun e => y ?_).bind fun a z => layers_safe l _ _ _ _ _ fun e => z.2 (e.trans ?_)
    · simp only [dp]; rw [sum_comm]
      refine sum_congr rfl fun x m => ?_
      rw [sum_ite_eq, if_pos (mem_range.mpr (h.pk x m).2.1), sum_eq_single x (fun y k n => if_neg fun e => n ((h.pk y k).2.2.2 x m e.1 e.2)) (fun n => absurd m n), if_pos ⟨rfl, rfl⟩]
    · simp only [mul_left_comm (R.xw U t.1 _)] at e
      rw [sum_congr rfl fun k _ => fl τ o r (fun z => R.xw U t.1 k * t.1 ^ R.zr z) fun z i d e => (R.lin (R.St N W l) (R.n1 k, z) i d e + 1) * R.lin (R.St N W l) (R.n2 k, z) i d e +
        R.lin (R.St N W l) (k, z) i d e, ← sum_product', ← IX, ← CharTwo.sub_eq_add, sub_eq_iff_eq_add, ← sum_add_distrib] at e
      simp only [dp, mul_sum IX]; rw [sum_comm, e]
      refine sum_congr rfl fun x m => ?_
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_range, (h.pk x m).2.1, if_true, xw, St, fo, mul_add _ _ (R.RC l x * _), sum_add_distrib, mul_left_comm _ (R.RC l x), ← mul_sum]
      ring
    · have l1 : (a.2.1.take R.ne).length = R.ne := by simp [z.1]
      simp only [sum_mul IX]; rw [sum_comm]; nth_rw 1 [IX]; rw [sum_product]
      refine sum_congr rfl fun k _ => ?_
      have := fl N.C.RV (N.C.lag 7 a.1) (a.2.1.take R.ne) (eqT (a.2.1.drop R.ne)) fun z => R.lin (R.St N W l) (k, z)
      have q := fun y => eqT_app (a.2.1.take R.ne) (a.2.1.drop R.ne) y
      simp only [l1, List.take_append_drop] at q
      unfold LC.skip
      simp only [← q, LC.CF, ← z.1, ← mle_eq, mle, ← folds_sum] at this
      rw [mle, this, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp only [fo, lin, mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
omit hW in
theorem front_safe {f : ℕ → K} (hf : ∀ i, f i ^ 2 ^ 32 = f i) {x} (n : ¬ R.Rel N (N.bits f) x) : Safe ε (fun b => b.2 ≠ ip (6 + N.nJ) b.1 f) (R.front N x) := by
  have hW : ∀ J u, Bit (N.bits f J u) := fun _ _ => g.cd _ _
  simp only [Rel, not_forall] at n
  obtain ⟨j, hj, i, hi, n⟩ := n
  have dm : ∀ I < 2 ^ R.ln, ∀ g, (I + 2 ^ R.ln * g) % 2 ^ R.ln = I ∧ (I + 2 ^ R.ln * g) / 2 ^ R.ln = g := fun I i g =>
    ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i], by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt i, zero_add]⟩
  refine safe_chal h.cg _ (prs_nz _ 1 R.ln (fun y => dot R.nt (R.Rw (y / 2 ^ R.ln)) (R.val x (y % 2 ^ R.ln) (R.In N (N.bits f) (y % 2 ^ R.ln)) (R.Out N (N.bits f) (y % 2 ^ R.ln)) R.st.length))
    ⟨j + 2 ^ R.ln * i, by rw [pow_add]; nlinarith, by simpa only [dm j hj] using n⟩) fun c z => (stages_safe N.dK g.s (n := R.ln) _ _ _ _ (by simp)
      (fun j _ => h.st x j (R.In N (N.bits f) j) (R.Out N (N.bits f) j) _ (fun _ _ => rd_bit hW _ _) fun _ _ => St_bit h hW ..) fun e => z ?_).bind fun a y => ?_
  · have l : ((List.ofFn c).take R.ln).length = R.ln := by simp
    simp only [Nat.lt_one_iff, exists_eq_left, not_not]
    rw [e, tf_eq, prs_eq, show (eqP ((List.ofFn c).take R.ln) ++ mon ((List.ofFn c).drop R.ln)).length = R.ln + R.nr by simp [eqP, mon], pow_add, sum_split, sum_comm, mle_eq, ip, l]
    refine sum_congr rfl fun I m => ?_
    simp only [ten_eq, l, dm I (mem_range.mp m), dot, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  refine (qrounds_safe N.dK (g.s.d 1) (fun n rs => ∑ y ∈ IX, (ip n (folds rs (R.Vi a.2.1 · y)) (folds rs fun s => mle a.1 (R.In N (N.bits f) · s y)) +
    ip n (folds rs (R.Vo a.2.1 · y)) (folds rs fun s => mle a.1 (R.Out N (N.bits f) · s y)))) (fun n rs => Deg.sum _ fun u _ => by simpa using (ip_deg _ _ _).add (ip_deg _ _ _))
    (fun n rs => by simp only [folds_snoc, ip_succ n, sum_add_distrib]; ring) fun e => y.2.2 ?_).bind fun b z m => ?_
  · have fs := fun (F : Ix → ℕ → K) => folds_sum IX (fun _ => 1) F a.1 0
    simp only [one_mul] at fs
    rw [mle_congr fun j l => y.2.1 j (y.1 ▸ l), mle, mle_add, fs]
    simp only [folds_nil, ip, mle, mle_add, folds_sum] at e ⊢
    rw [← e]; linear_combination -folds a.1 (R.pub x a.2.1) 0 * two0 (K := K)
  refine Safe.bind (φ := fun k => N.dK m 0 = ∑ y ∈ IX, mle b.1 (R.Vi a.2.1 · y) * mle b.1 (fun s => mle a.1 (R.In N (N.bits f) · s y)) → k.False N.nJ (N.bits f)) ?_ fun k q =>
    batch_safe2 N.dK g.s _ _ g.TF le_rfl le_rfl (fun k l => by split_ifs <;> exact l) (B := fun J g c => N.cd (f (g + 64 * J)) c) (fun _ _ _ => g.cd _ _)
      (fun i => by rw [Nat.mod_add_div]; exact g.span _ (hf i)) ?_
  · by_cases e : N.dK m 0 = ∑ y ∈ IX, mle b.1 (R.Vi a.2.1 · y) * mle b.1 (fun s => mle a.1 (R.In N (N.bits f) · s y))
    · refine (layers_safe h g hW _ _ _ _ _ _ fun t => z.1 ?_).mono fun _ a _ => a
      simp only [← h.inst _ _ _ y.1 z.2] at t
      simp only [ip, pow_zero, sum_range_one, sum_add_distrib, ← mle.eq_1, ← e, Out, ← t]; linear_combination -N.dK m 0 * two0 (K := K)
    · exact safe_true g.s.1 _ fun _ t => absurd t e
  simp only [apply_ite Pair.c, ite_self, filter_eq']
  by_cases e : N.dK m 0 = ∑ y ∈ IX, mle b.1 (R.Vi a.2.1 · y) * mle b.1 (fun s => mle a.1 (R.In N (N.bits f) · s y))
  · exact ⟨1, by norm_num, by simp; exact q e⟩
  · refine ⟨0, by norm_num, fun t => e ?_⟩
    simp only [mem_range, Nat.ofNat_pos, if_true, sum_singleton, Pi.zero_apply, add_zero, Sf_push] at t
    rw [t, ip_push _ _ _ fun x m => (h.pk x m).1]
    refine sum_congr rfl fun u _ => congrArg _ ?_
    simp only [sum_product, mle_eq, ip, z.2, y.1, mul_sum, mul_assoc]; rfl
omit hW in
/-- soundness -/
theorem sound : IOP.Safe ε (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ R.Rel N (N.X T o) o.1) (R.V N) [] := by
  obtain ⟨θ, o⟩ := g.L0
  refine Lv.com_safe _ o fun u P f hp t x e => ?_
  have op := opn_safe N.dK g.s.1 (g.s.d 1) N.Ls N.L0 o g.Ls (T := [] ++ [u] ++ [t]) (l := 0) (n := 2) ⟨rfl, two_pos⟩ hp
  refine Safe.andThen (φ := fun b => (∀ i, f i ^ 2 ^ 32 = f i) → ¬ R.Rel N (N.bits f) x → b.2 ≠ ip (6 + N.nJ) b.1 f) ?_
    fun b z => (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun T a p y => ?_) (op _ _))
  · by_cases c : (∀ i, f i ^ 2 ^ 32 = f i) ∧ ¬ R.Rel N (N.bits f) x
    · exact (front_safe h g c.1 c.2).mono fun _ a _ _ => a
    · exact safe_true g.s.1 _ fun _ a b => absurd ⟨a, b⟩ c
  · obtain ⟨_, rfl⟩ := p
    refine ⟨e, ?_⟩
    show R.Rel N (N.bits (ext _ a.2 N.Ls N.L0 0 2 a.1)) x
    rw [y.2.1]; by_contra n; exact z (Core.sub g (hp.sup o) y.2.2) n (g.nv ▸ y.1.symm)
end RK
#print axioms RK.sound
end TowerProofs
