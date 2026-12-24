import CircuitFiles.Weights
import CircuitFiles.Rows
/-! On a valid input the program's table satisfies the circuit, for all draws. -/
open Finset Classical
noncomputable section
namespace NodeHiding.Files
open TowerField RecursiveVerifier
local notation "ι" => algebraMap KK FF
variable {S : Setup KK FF} {kl : ℕ → ℕ → List ℕ} {G : ℕ → ℕ → Lc} {t : Tbl}

theorem bits_iK (hx : S.x = AdjoinRoot.root fK) (a : K) {i} (l : i < 64) :
    nat (S.bits (iK a)) i = if a.getLsbD i then 1 else 0 := by
  have e : ∀ f : ℕ → Bool, ∃ b : K, ∀ i < 64, b.getLsbD i = f i := fun f =>
    ⟨BitVec.ofBoolListLE ((List.range 64).map f) |>.cast (by simp), fun i l => by
      rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]; simp [l]⟩
  obtain ⟨b, hb⟩ := e fun i => nat (S.bits (iK a)) i = 1
  have : iK b = iK a := by
    rw [S.word (iK a), iK, io, sum_range, hx]
    exact sum_congr rfl fun i _ => by rw [hb i i.2]; simp [nat]
  rw [← iK_inj this, hb i l, this]
  generalize nat (α := ZMod 2) _ i = z
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl <;> simp [l]

theorem fill_row {f : Fill} (h : f.ok kl = true) {z : ℕ → ZMod 2} (hz : ∀ y < 16384, y % 256 ∈ f.outs → z y = f.run kl z y)
    (z0 : ∀ i ∈ f.zero, z (256 * i + 167) = 0) (hk : ∀ q < 3, ∀ r < 16384, ∀ y ∈ kl q r, y < 16384) {r} (l : r < 16384)
    (o : (∀ q < 3, ∀ y ∈ kl q r, y % 256 ∉ f.chg) → BitRow kl z r) : BitRow kl z r := by
  simp only [Fill.ok, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.any_eq_true,
    List.mem_append] at h
  rcases h.2 r l with (a | ⟨a, b⟩) | ⟨⟨⟨⟨m, e⟩, c⟩, b⟩, a⟩
  · refine o fun q l y n => a y ?_
    have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [n]
  · rw [BitRow, a]
    rcases b with b | ⟨i, n, b⟩ <;> simp [b, evb, z0 _, *]
  · generalize f.at'.getD r 0 = n at m e c b
    have k : ∀ y, (y ∈ kl 0 r ∨ y ∈ kl 1 r) ∨ y ∈ kl 2 r → z y = f.run kl z y := fun y q => by
      rcases a y q with u | u
      · exact hz y (by rcases q with (q | q) | q <;> exact hk _ (by omega) r l y q) u
      · rw [Fill.run, run_keep _ fun _ _ x => by omega, if_pos u.1]
    have v : ∀ l : List ℕ, (∀ y ∈ l, (y ∈ kl 0 r ∨ y ∈ kl 1 r) ∨ y ∈ kl 2 r) → evb z l = evb (f.run kl z) l :=
      fun l q => congrArg List.sum (List.map_congr_left fun y n => k y (q y n))
    have x : f.run kl z (f.rows.getD n (0, 0)).2 = _ := run_fix m rfl b fun s s' u => funext fun _ => by
      have p : ∀ l : List ℕ, (∀ y ∈ l, f.bt.getD y 0 ≤ n) → evb s l = evb s' l :=
        fun l q => congrArg List.sum (List.map_congr_left fun y n => u y (q y n))
      simp only [p _ fun y q => h.1 n m y (.inl (.inl q)), p _ fun y q => h.1 n m y (.inl (.inr q)), p _ fun y q => h.1 n m y (.inr q)]
    rw [← Fill.run] at x
    simp only [e] at x
    rw [BitRow, v _ fun _ q => .inl (.inl q), v _ fun _ q => .inl (.inr q), v (kl 2 r) fun _ q => .inr q,
      show evb _ (kl 2 r) = _ from ((List.perm_cons_erase c).map _).sum_eq, List.map_cons, List.sum_cons, x, ← evb,
      add_assoc, CharTwo.add_self_eq_zero, add_zero]

namespace Plan
variable {P : Plan} {M : ℕ → FF} {w : Tbl} {D : P.Draws}
theorem ok_all (h : P.ok kl G = true) : P.stepsOk = true ∧ P.rowsOk G = true ∧ P.blocksOk kl G = true ∧ P.shapeOk = true ∧
    P.flowOk = true ∧ P.drawsOk = true ∧ P.weightsOk = true ∧ P.foldOk = true ∧ P.onlyOk kl G = true := by simpa only [ok, Bool.and_eq_true, and_assoc] using h
theorem point_congr {t t' : Tbl} {n} (h : ∀ c ∈ (List.range n).flatMap fun i => cols (P.pt i), t c = t' c) :
    ∀ e < n, P.point t e = P.point t' e := fun e l =>
  ev_congr fun c m => h c (List.mem_flatMap.mpr ⟨e, List.mem_range.mpr l, m⟩)
theorem src_dep : P.Dep (P.src S kl M w D)
  | .pad _, _, _, _ => rfl
  | .val, _, _, h => by simp only [src, ext_cg (point_congr h)]
  | .msg _ e, t, t', h => by
    simp only [src]
    rw [hS_cg (point_congr fun c m => h c (List.mem_append_right _ m))]
    refine congrArg (fun W => (hS _ 1 W _ _ e).coeff _) (funext fun _ => funext fun p => ?_)
    refine sum_congr rfl fun i l => congrArg (· * _) (ev_congr fun c m => h c (List.mem_append_left _ ?_))
    rw [List.getD_eq_getElem _ _ (mem_range.mp l)] at m
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem _, m⟩
theorem prog_fix (h : P.ok kl G = true) : ∃ wd, P.Fix S kl (fun _ => true) (P.src S kl M w D) wd (P.prog S kl M w D) :=
  ⟨_, fix_run (ok_all h).1 src_dep _⟩
theorem prog_free {c} (h : P.tm c = 0) : P.prog S kl M w D c = w c := run_keep _ fun _ _ a => by omega
theorem free_holds {k} (f : P.Free k) (h : k.Holds w) : k.Holds (P.prog S kl M w D) := by
  have e : ∀ l, (∀ c ∈ cols l, c ∈ k.cols) → ev (P.prog S kl M w D) l = ev w l := fun l q => ev_congr fun c m => prog_free (f c (q c m))
  rw [Con.Holds, e _ fun c m => List.mem_append_right _ m, ← h, Con.lhs, Con.lhs]
  refine congrArg _ (List.map_congr_left fun p n => ?_)
  rw [e, e] <;> exact fun c m => List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, n, by simp [m]⟩)
theorem lhs_sum (k : Con) : k.lhs t = ∑ i ∈ range k.ps.length, ev t (k.ps.getD i ([], [])).1 * ev t (k.ps.getD i ([], [])).2 := by
  rw [Con.lhs, sum_range, ← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by simp) fun i _ _ => by simp_all

variable (h : P.ok kl G = true) (v : P.Valid S kl G M w)
include h in
theorem val_eq : ev (P.prog S kl M w D) (tri P.v) = ext P.n (P.point (P.prog S kl M w D)) M 0 := by
  obtain ⟨wd, f⟩ := prog_fix (S := S) (M := M) (w := w) (D := D) h
  have a := (ok_all h).2.2.2.2.2.2.2.1
  simp only [foldOk, Bool.and_eq_true] at a
  exact wrote_val f a.1.2
include h v
/-- the last assertion of the fold -/
theorem final_holds : P.final.Holds (P.prog S kl M w D) := by
  obtain ⟨wd, f⟩ := prog_fix (S := S) (M := M) (w := w) (D := D) h
  have hv := val_eq (S := S) (M := M) (w := w) (D := D) h
  have fr := fun c => prog_free (S := S) (kl := kl) (M := M) (w := w) (D := D) (c := c)
  generalize P.prog S kl M w D = t at f hv fr
  obtain ⟨s, -, -, -, -, -, o, a, -⟩ := ok_all h
  have we := fun i => weight_eq s o a f fr (i := i)
  simp only [foldOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at a
  obtain ⟨⟨⟨z, -⟩ | ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c8⟩, -⟩, r⟩ := a
  · rw [z]; rfl
  set W := fun p => ∑ i ∈ range P.weight.ps.length, ev t (P.weight.ps.getD i ([], [])).2 * P.weights S kl w i p with hW
  have len : P.claim.ps.length = P.weight.ps.length := by simpa using congrArg List.length c5
  have k : ∀ e ≤ P.n, ev t (tri (P.t e)) = St P.n 1 (fun _ => W) (fun _ => M) (P.point t) e := fun e l => by
    induction e with
    | zero =>
      rw [← same_ev c3, ← solved_holds s f c1, lhs_sum, len, St_zero]
      simp only [sum_range_one, hW, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i m => ?_
      have m := mem_range.mp m
      have e2 : (P.claim.ps.getD i ([], [])).2 = (P.weight.ps.getD i ([], [])).2 := by
        have := congrArg (·[i]?) c5
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem m, List.getElem?_eq_getElem (len ▸ m)] using this
      rw [ev_congr (t' := w) fun c q => fr c (c6 _ (by rw [List.getD_eq_getElem _ _ (len ▸ m)]; exact List.getElem_mem _) c q),
        v.claims i m, e2, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    | succ e ih =>
      obtain ⟨⟨⟨⟨⟨⟨-, m0⟩, m1⟩, a⟩, a'⟩, b⟩, b'⟩ := r e l
      have a := (isMul_ev a').mp (solved_holds s f a)
      have b := (isMul_ev b').mp (solved_holds s f b)
      simp only [ev_app, wrote_val f m0, wrote_val f m1, ih (by omega), src, ← hW] at a b
      rw [← hS_01 _ _ _ _ _ (by omega : e < P.n), quad (hS_deg ..), quad (hS_deg ..)] at a
      rw [← hS_y, quad (hS_deg ..)]
      simp only [Bool.false_eq_true, if_false, if_true, ← point.eq_1] at a b
      generalize hS P.n 1 (fun _ => W) (fun _ => M) (P.point t) e = g at a b ⊢
      generalize P.point t e = p at a b ⊢
      linear_combination -b - p * a - (g.coeff 0 + g.coeff 1 * p + g.coeff 0 * p + g.coeff 2 * p) * two0 (F := FF)
  rw [isMul_ev c8, k _ le_rfl, St_end, sum_range_one, hv, ← same_ev c4, ← solved_holds s f c2, lhs_sum, ext_top _ _ W]
  simp only [hW, mul_sum]
  rw [sum_comm]
  refine congrArg (· * _) (sum_congr rfl fun i m => ?_)
  rw [we i (mem_range.mp m), ext_top, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem part_holds {kind r k} (a : kind < 3) (b : r < 16384) (m : k ∈ parts (row G kind r)) : k.Holds (P.prog S kl M w D) := by
  obtain ⟨wd, f⟩ := prog_fix (S := S) (M := M) (w := w) (D := D) h
  have o := (ok_all h).2.1
  simp only [rowsOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at o
  rcases (o kind a r b).2 k m with (q | q) | rfl
  exacts [free_holds q (v.rows kind a r b k m q), solved_holds (ok_all h).1 f q, final_holds h v]

theorem const_eq {c a} (k : P.const G c a = true) : P.prog S kl M w D c = iK a.2.2 := by
  obtain ⟨wd, f⟩ := prog_fix (S := S) (M := M) (w := w) (D := D) h
  have o := (ok_all h).2.2.2.1
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at o
  obtain ⟨k, p, q, u⟩ : ∃ k : Con, k.ps = [] ∧ same k.c [(c, kT 1), (168, kT a.2.2)] = true ∧ k.Holds (P.prog S kl M w D) := by
    simp only [const, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at k
    rcases k with ⟨⟨x, y⟩, k, m, ⟨p, q⟩, -⟩ | ⟨⟨p, q⟩, u⟩
    exacts [⟨k, p, q, part_holds h v x y m⟩, ⟨_, p, q, solved_holds (ok_all h).1 f u⟩]
  rw [Con.Holds, Con.lhs, p, same_ev q] at u
  simp only [List.map_nil, List.sum_nil, ev_cons, ev_nil, iF_kT, iK1, prog_free o.1, v.one, map_one, mul_one, one_mul, add_zero] at u
  exact (algebraMap KK FF).injective (CharTwo.add_eq_zero.mp u.symm)

/-- Lemma 8(a) for the circuit -/
theorem prog_sat (hx : S.x = AdjoinRoot.root fK) : Sat S (circ kl G) (pub (P.prog S kl M w D)) (table (P.prog S kl M w D)) := by
  obtain ⟨wd, f⟩ := prog_fix (S := S) (M := M) (w := w) (D := D) h
  obtain ⟨-, a, b, c, -⟩ := ok_all h
  simp only [rowsOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at a
  simp only [blocksOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at b
  simp only [shapeOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
  refine (sat_iff (fun k x r y => (a k x r y).1) b.1.2).mpr ⟨fun x q => ?_, fun k x r y => parts_iff.mp fun _ => part_holds h v x y,
    fun u l r m => ?_⟩
  · rw [prog_free, v.shape x q]
    by_cases z : x < P.tms.size
    · exact (c.2 x z).resolve_right (by omega)
    · rw [tm, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
  have free : (∀ q < 3, ∀ y ∈ kl q r, P.tm (256 * u + y % 256) = 0) → BitRow kl (bitAt S (P.prog S kl M w D) u) r := fun z => by
    have e : ∀ q < 3, evb (bitAt S (P.prog S kl M w D) u) (kl q r) = evb (bitAt S w u) (kl q r) := fun q x =>
      congrArg List.sum (List.map_congr_left fun y n => by rw [bitAt, bitAt, prog_free (z q x y n)])
    rw [BitRow, e 0 (by omega), e 1 (by omega), e 2 (by omega)]; exact v.bits u l r m z
  rcases b.2 u l with z | ⟨n, z⟩; · exact free fun _ _ y _ => z _ (by omega)
  split at z; swap; · cases z
  next u' i e =>
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at z
  obtain ⟨⟨⟨⟨rfl, x⟩, chg⟩, outs⟩, mode⟩ := z
  refine fill_row (b.1.1 i x) (fun y p q => ?_) (fun j p => ?_) b.1.2 m
    fun z => free fun q x y n => (chg _ (by omega)).resolve_right (z q x y n)
  · rw [bitAt, f _ n rfl _ (outs _ q), e]
    simp only [stepVal, AddEquiv.apply_symm_apply, nat, dif_pos (show y / 256 < 64 by omega)]
    congr 1; omega
  · rcases mode with z | ⟨k, z⟩; · simp [z] at p
    rw [bitAt, show (256 * j + 167) % 256 = 167 by omega, show (256 * j + 167) / 256 = j by omega, const_eq h v k, bits_iK hx _ (z j p).1]
    simpa using (z j p).2
end Plan
end NodeHiding.Files
