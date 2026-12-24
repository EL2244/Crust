import Ledger.LeakRepeatsGuards
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
/-! What is known and what opens, for Leak off Bad between two moves (Log). -/
namespace PrunedLedger.LedgerResults
open Hide
variable {P : Params} {U : Nat} {S : Scheme Nat} {rs : List Nat} {ps : List (Entry U T)}
  {ω : K Tag Nat → Nat} {L ans} {n : T → T} {log : List (Ev U)}
local notation "E" => envT (U := U) S rs

/-- Known handles: a handle (known, not open) is a node that a row of the table shows or decodes. -/
theorem leak_table_shown (hP : P.Ok) (G : Pre P E ω L ans n ps log) {x : T} (w : ¬ x.IsW) (k : Kn n x)
    (o : ¬ Opened n x) : ∃ ev ∈ log, ∃ y, Row P E ps ev y ∧ Same n x y := handle_row G hP w o k

/-- What opens: keys and notes. -/
theorem leak_table_open_keys (hP : P.Ok) (G : Log P E ω L ans n ps log) (a : Fin U) (k f : Nat) (b : T) (N : Full T) :
    (Kn n ((E).sk a) ↔ .corrupt a ∈ log) ∧ (Kn n (vr E a) ↔ Kn n ((E).sk a)) ∧
    (Opened n (sigKey .h ((E).sk a)) ↔ Kn n ((E).sk a)) ∧
    (Opened n (((E).K a).nk k) ↔ Kn n (vr E a)) ∧ (Opened n (((E).K a).β k) ↔ Kn n (vr E a)) ∧
    (Opened n (akOf E a b) ↔ Kn n b) ∧
    (Opened n (pkOf E a k) ↔ Kn n (akOf E a (((E).K a).β k)) ∧ Kn n (((E).K a).nk k)) ∧
    (Kn n (N.mk' .h) ↔ Kn n N.nk ∧ Kn n N.ak ∧ Kn n N.rcm ∧ Kn n N.ψ) ∧
    (Opened n (N.nf .h f) ↔ Kn n (N.mk' .h)) :=
  have w := G.fix.kw
  ⟨kn_sk G.toPre hP, (kn_vr G.toPre hP).trans (kn_sk G.toPre hP).symm, op2.trans (and_iff_left (w _)),
    op3.trans (and_iff_left ⟨w _, w _⟩), op3.trans (and_iff_left ⟨w _, w _⟩), op_ak G.fix, pk_open G hP,
    ⟨fun h => op_mk.1 (kn_unlisted G hP (by decide) h), fun h => G.fix.known (op_mk.2 h)⟩,
    op2.trans (and_iff_left (w _))⟩

/-- What opens, plans: coins (ζ, s, rcm, β_p, θ, τ) and γ never open, and ζ is never known. -/
theorem leak_table_open_plan (hP : P.Ok) (G : Log P E ω L ans n ps log) {e} (he : e ∈ ps) {j} (hj : j < e.q.c P)
    (r i : Nat) {N} (hN : e.Makes P E N) :
    ¬ Opened n (e.co E r i) ∧ ¬ Kn n (e.co E 6 j) ∧ ¬ Opened n (e.γ P E j) ∧
    (Opened n (e.op P E j).rk ↔ Kn n (e.γ P E j) ∧ ∀ b ∈ e.βs P E j, Kn n (akOf E e.a b)) ∧
    (Opened n (e.ρ E) ↔ Kn n (e.co E 7 1)) ∧
    (Opened n (e.op P E j).B ↔ ∀ y ∈ e.at P E j, Kn n (e.co E 1 y.2)) ∧
    (Opened n ((e.op P E j).rest .h) ↔ Kn n (e.op P E j).B) ∧
    (Opened n ((e.op P E j).desc .h) ↔ Kn n (e.op P E j).rk ∧ Kn n ((e.op P E j).rest .h)) ∧
    (Opened n (e.pad E i) ↔ Kn n (e.co E 2 i)) ∧
    (Opened n ((e.eff P E).tx .h) ↔ ∀ a ∈ (e.eff P E).A, Kn n a) ∧
    (Opened n (N.tri .h).κ ↔ Kn n N.rcm) ∧ (Kn n N.rcm → Kn n N.ψ) ∧
    (Opened n ((N.tri .h).cm .h) ↔ Kn n (N.tri .h).κ) :=
  ⟨co_shut G.toPre hP he r i, ζ_secret G hP he j, γ_shut G hP he j, op_rk, ρ_open G hP he, B_open G hP he hj,
    rest_open G hP he hj, op2, pad_open G hP he, op_tx G.fix, κ_open G hP he hN,
    fun k => (kn_rcm G hP he hN k).2, cm_open G hP he hN⟩

/-- A descriptor or pad opens only by a job, a nullifier only with ak, nk, rcm, ψ together;
and the guard of the simulation theorem: β is known only with r. -/
theorem leak_table_only (hP : P.Ok) (G : Log P E ω L ans n ps log) {e} (he : e ∈ ps) (j i f : Nat) (N : Full T) :
    (Opened n ((e.op P E j).desc .h) ↔
      .job e j ∈ log ∨ .jobS e j ∈ log ∨ ∃ j', .job e j' ∈ log ∧ j = e.pred P j') ∧
    (Opened n (e.pad E i) → ∃ j x, .job e j ∈ log ∧ (.inr x, i) ∈ e.at P E j) ∧
    (Opened n (N.nf .h f) ↔ Kn n N.nk ∧ Kn n N.ak ∧ Kn n N.rcm ∧ Kn n N.ψ) ∧
    ∀ b ∈ e.βs P E j, Kn n b → .corrupt e.a ∈ log ∨ ∃ e' j', .jobS e' j' ∈ log ∧ e'.a = e.a :=
  ⟨A_open G hP he, fun o => kn_s G hP he ((pad_open G hP he).1 o), nf_open G hP, fun _ hb => guard G hP he hb⟩

/-- two nodes that are not open repeat (have one reading) exactly if c -/
def Rep (n : T → T) (x y : T) (c : Prop) : Prop := ¬ Opened n x → ¬ Opened n y → (n x = n y ↔ c)
theorem leak_table_rep_keys (hP : P.Ok) (G : Log P E ω L ans n ps log) (a a' : Fin U) (k k' f f' : Nat)
    (N N' : Note T) :
    Rep n (sigKey .h ((E).sk a)) (sigKey .h ((E).sk a')) (a = a') ∧
    Rep n (((E).K a).nk k) (((E).K a').nk k') (a = a' ∧ k = k') ∧
    Rep n (((E).K a).β k) (((E).K a').β k') (a = a' ∧ k = k') ∧
    Rep n (akOf E a (((E).K a).β k)) (akOf E a' (((E).K a').β k')) (a = a' ∧ k = k') ∧
    Rep n (pkOf E a k) (pkOf E a' k') (a = a' ∧ k = k') ∧
    (.corrupt a ∉ log → .corrupt a' ∉ log →
      Rep n ((((E).K a).full .h k N).nf .h f) ((((E).K a').full .h k' N').nf .h f')
        (a = a' ∧ k = k' ∧ n N.rcm = n N'.rcm ∧ n N.ψ = n N'.ψ ∧ f = f')) := by
  have F := G.fix
  have c : ∀ {a c k}, ¬ Opened n (.h .key [vr E a, .w c, .w k]) → .corrupt a ∉ log := fun o m =>
    o (op3.2 ⟨(kn_vr G.toPre hP).2 m, F.kw _, F.kw _⟩)
  refine ⟨fun o o' => ⟨fun h => sk_inj G hP (sm2.1 (F.inj id id o o' h)).2.1, ?_⟩,
    fun o o' => ⟨fun h => (key3_inj G hP (c o) (c o') h).imp_right (·.2), ?_⟩,
    fun o o' => ⟨fun h => (key3_inj G hP (c o) (c o') h).imp_right (·.2), ?_⟩,
    fun o o' => ⟨fun h => ak_same G hP o (F.inj id id o o' h), ?_⟩, fun o o' => ⟨pk_inj G hP o o', ?_⟩,
    fun h h' o o' => nf_iff G hP h h' o o'⟩ <;> first | (rintro ⟨rfl, rfl⟩; rfl) | (rintro rfl; rfl)
theorem leak_table_rep_plan (hP : P.Ok) (G : Log P E ω L ans n ps log) {e e'} (he : e ∈ ps) (he' : e' ∈ ps)
    (j j' fee fee' : Nat) {i i' x x'} (hx : e.q.acts[i]? = some (.inr x)) (hx' : e'.q.acts[i']? = some (.inr x')) :
    Rep n ((e.op P E j).desc .h) ((e'.op P E j').desc .h) (e = e' ∧ j = j') ∧
    Rep n (e.ρ E) (e'.ρ E) (e = e') ∧ Rep n (e.pad E i) (e'.pad E i') (e = e' ∧ i = i') ∧
    Rep n (((e.note E i x).tri .h).cm .h) (((e'.note E i' x').tri .h).cm .h) (e = e' ∧ i = i') ∧
    Rep n (((e.chg P E fee).tri .h).cm .h) (((e'.chg P E fee').tri .h).cm .h)
      (e = e' ∧ e.q.w - fee = e'.q.w - fee') := by
  have F := G.fix
  refine ⟨fun o o' => ⟨fun h => A_inj G hP he he' o (F.inj id id o o' h), by rintro ⟨rfl, rfl⟩; rfl⟩,
    fun o o' => ⟨fun h => (co_inj G hP he he' (sm2.1 (F.inj id id o o' h)).2.1).1, by rintro rfl; rfl⟩,
    fun o o' => ⟨fun h => (co_inj G hP he he' (sm2.1 (F.inj id id o o' h)).2.2).imp_right fun _ => by omega,
      by rintro ⟨rfl, rfl⟩; rfl⟩,
    fun o o' => ⟨fun h => (co_inj G hP he he' (cm_same G hP he (.inl ⟨i, x, hx, rfl⟩) o (F.inj id id o o' h)).1).imp_right
      fun _ => by omega, ?_⟩,
    fun o o' => ⟨fun h => (cm_same G hP he (.inr ⟨fee, rfl⟩) o (F.inj id id o o' h)).imp_left
      fun g => (co_inj G hP he he' g).1, ?_⟩⟩
  · rintro ⟨rfl, rfl⟩; cases hx.symm.trans hx'; rfl
  · rintro ⟨rfl, h⟩; simp only [Entry.chg, h]

/-- Sums: σ_j is the mask plus d_j modulo 2^64, where d_j does not read the mask and d_{j+1} - d_j is
the net of cell j+1; for a uniform word m and any d, this is uniform. -/
theorem leak_table_sums (e : Entry U T) : ∃ d : Nat → Int,
    (∀ j, d j = ((List.range (j + 1)).map fun i => (e.cell P E i).net (i + 1 = e.q.c P)).sum - e.q.vb) ∧
    ∀ j < e.q.c P, (e.op P E j).σ = ((e.dec (e.co E 7 0) + d j) % 2 ^ 64).toNat := by
  refine ⟨_, fun _ => rfl, fun j hj => ?_⟩
  have : ∀ j < e.q.c P, ((List.range (j + 1)).map fun i => (e.cell P E i).net (i + 1 = e.q.c P)).sum =
      (((items (E).H ((E).K e.a) e.q e.z e.dec).take ((j + 1) * P.C)).map fun i : Item T => i.act.net).sum
        - (if j + 1 = e.q.c P then e.q.w else 0 : Nat) := by
    intro j; induction j with
    | zero => intro _; rw [Nat.zero_add, List.range_one, Nat.one_mul]; by_cases l : 1 = e.q.c P <;> simp [Entry.cell, pcell, Cell.net, chunk, l, Function.comp_def]
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega), if_neg (by omega), Nat.succ_mul (j + 1),
        List.take_add]
      by_cases l : j + 1 + 1 = e.q.c P <;> simp [Entry.cell, pcell, Cell.net, chunk, l, Function.comp_def]
      ring
  rw [this j hj]
  simp only [Entry.op, popen, Run.opening, dcell, Entry.co]; congr 2; ring
theorem sum_shift (M : Nat) (g : Nat → ℚ) (c : Nat) :
    ∑ m ∈ Finset.range M, g ((m + c) % M) = ∑ m ∈ Finset.range M, g m := by
  induction c with
  | zero => exact Finset.sum_congr rfl fun m h => by rw [Nat.add_zero, Nat.mod_eq_of_lt (Finset.mem_range.1 h)]
  | succ c ih =>
    have a := Finset.sum_range_succ (fun m => g ((m + c) % M)) M
    rw [Finset.sum_range_succ', Nat.add_mod_left, Nat.zero_add] at a
    rw [← ih, ← add_right_cancel a]; exact Finset.sum_congr rfl fun m _ => by congr 2; omega
theorem leak_table_uniform (k : Nat) (hk : 0 < k) (d : Int) (g : Nat → ℚ) :
    avg (2 ^ 64 * k) (fun m => g ((m + d) % 2 ^ 64).toNat) = avg (2 ^ 64) g := by
  have e : ∀ m : Nat, ((m + d) % 2 ^ 64).toNat = (m + (d % 2 ^ 64).toNat) % 2 ^ 64 := fun m => by omega
  simp only [e]
  generalize (d % 2 ^ 64).toNat = c; generalize 2 ^ 64 = M
  have : ∀ k, ∑ m ∈ Finset.range (M * k), g ((m + c) % M) = k * ∑ m ∈ Finset.range M, g m := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul, ← sum_shift M g c]
      simp only [Nat.add_assoc, Nat.mul_add_mod]
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [avg, avg, this, Nat.cast_mul, mul_comm (M : ℚ), mul_div_mul_left _ _ hk]
end PrunedLedger.LedgerResults
