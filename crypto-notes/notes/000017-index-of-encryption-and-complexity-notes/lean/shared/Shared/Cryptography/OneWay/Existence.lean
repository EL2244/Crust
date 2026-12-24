import Shared.Cryptography.Monotonic
import Shared.Cryptography.OneWay.DirectProduct
import Shared.Cryptography.OneWay.Flatten
import Shared.Cryptography.OneWay.Losses

/-!
# Equivalent forms of the existence of one-way functions

The input may have any polynomial length, the function may have a public index, and it may be only weakly one-way.
-/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

/-- One-wayness survives when unused bits are added to the input and the output is rewritten. -/
theorem OneWay.comp_proj {X X' Y Y' : Type} [Bits X] [Bits X'] [Bits Y] [Bits Y'] [Finite X] [Nonempty X] [Finite X']
    [Nonempty X'] {f : X → Y} {S : ℕ} {ε : ℝ} (h : OneWay f S ε) {cut : X' → X} {write : Y → Y'} (hcut : IsProj cut)
    (uniform : law cut = unif X) (hwrite : IsProj write) (injective : Function.Injective write) :
    OneWay (fun x => write (f (cut x))) S ε := fun A hA => by
  have := h (fun y => cut (A (write y))) (hcut.comp_circ (hA.comp_proj hwrite))
  rw [← uniform] at this
  exact (Law.pr_mono _ fun x e => injective e).trans this

namespace OneWayFunctionExists
variable {L : Level} [L.IsStandard] {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Bits (X n)] [∀ n, Coded (Idx (X n))]
  [∀ n, Coded (Y n)] [∀ n, Bits (Y n)] [∀ n, Coded (Idx (Y n))] [∀ n, Faithful (Y n)]

/-- The inputs may be any tuples or tables of polynomially many bits. -/
theorem of_oneWay [∀ n, AddCommGroup (X n)] [∀ n, LinearBits (X n)] [∀ n, Finite (X n)] {f : ∀ n, X n → Y n}
    (hf : Efficient f) (hard : L fun n => OneWay (f n)) (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    OneWayFunctionExists L := by
  obtain ⟨a, φ, -, ha, -, read, wires⟩ := exists_flattening X hX
  obtain ⟨W⟩ := exists_writing hY
  obtain ⟨k, c, hk, fits⟩ : ∃ (k : ℕ → ℕ) (c : ℕ), PTime enc k ∧ ∀ᶠ n in atTop, a (k n) ≤ n ∧ n ≤ k n ^ c := by
    obtain ⟨c, hc⟩ := (polyBounded_of_pbound ha.pbound).exists_le_pow
    refine ⟨(c + 1).nthRoot, 2 * (c + 1), PTime.self.nthRoot _, (eventually_ge_atTop ((2 + 2) ^ (c + 1))).mono fun n hn => ?_⟩
    obtain ⟨two, below, above⟩ := nthRoot_bounds c.succ_pos hn
    exact ⟨((hc _ two).trans (Nat.pow_le_pow_right (two_pos.trans_le two) c.le_succ)).trans below, above⟩
  let cut (n : ℕ) (x : Str n) : Str (a (k n)) := fun i => if h : i.val < n then x ⟨i, h⟩ else 0
  have hcut : Efficient cut := by
    have length : PTime enc fun n => a (k n) := ha.pull k hk
    unfold cut
    efficient
  have write : Efficient W.write := efficient_iff.2 W.ptime_write
  refine ⟨fun n => W.length (k n), fun n x => W.write _ (f _ ((φ _).symm (cut n x))),
    efficient_iff.2 (write.call hk.weaken (hf.call hk.weaken (read.call hk.weaken (efficient_iff.1 hcut)))), ?_⟩
  refine Level.of_reduces (Level.comp hard (by monotonic) (fits.mono fun _ h => h.2))
    (.of_imp (by monotonic) (fits.mono fun n le S ε h => ?_))
  have plain : cut n = fun x i => x (Fin.castLE le.1 i) := funext fun x => funext fun i => dite_eq_left (i.2.trans_le le.1)
  refine h.comp_proj (cut := fun x => (φ _).symm (cut n x)) ((wires _).2.comp (by rw [plain]; fun_prop))
    ((law_comp (plain ▸ law_coordinates (Fin.castLE_injective le.1)) _).trans (law_bijective (φ _).symm.bijective))
    (W.isProj _) fun y y' e => Faithful.inj (funext fun i => ?_)
  simpa [W.write_eq, bits] using congrFun e ((W.position _).symm i)

/-- Hard puzzles that can be sampled together with a solution. The solutions need not be checkable. -/
theorem of_puzzles {μ : ∀ n, Law (Y n × X n)} {solves : ∀ n, Y n → X n → Prop} (hμ : Samplable μ)
    (solved : ∀ n, ∀ p ∈ (μ n).support, solves n p.1 p.2)
    (hard : L fun n S ε => ∀ A : Y n → X n, HasCirc A S → ((μ n).pr fun p => solves n p.1 (A p.1)) ≤ ε)
    (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) : OneWayFunctionExists L := by
  obtain ⟨r, g, hr, hg, eq⟩ := hμ
  obtain rfl := funext eq
  rw [polyTime_iff_ptime] at hr
  obtain ⟨s, hs, circ⟩ := Efficient.polySize (f := fun n ρ => (g n ρ).2) (by efficient [hg.call]) (.cube hr) hX
  refine of_oneWay (f := fun n ρ => (g n ρ).1) (by efficient [hg.call]) (Level.of_reduces hard
    (.linear (fun _ _ _ _ _ h hS hε A hA => (h A (hA.mono hS)).trans hε) (by monotonic) (.const 1) hs (.const 1)
      (.of_forall fun n S ε _ h A hA => ?_))) (.cube hr) hY
  rw [Nat.cast_one, one_mul]
  refine (Law.pr_mono _ fun ρ e => ?_).trans (h (fun y => (g n (A y)).2) (((circ n).comp hA).mono (by omega)))
  simpa only [e] using solved n _ (mem_support_law.2 ⟨A (g n ρ).1, rfl⟩)

variable [∀ n, AddCommGroup (X n)] [∀ n, LinearBits (X n)] [∀ n, Finite (X n)]

/-- A family of functions with a public index. -/
theorem of_family {K : ℕ → Type} [∀ n, Coded (K n)] [∀ n, Bits (K n)] [∀ n, Coded (Idx (K n))] [∀ n, Faithful (K n)]
    {keys : ∀ n, Law (K n)} {f : ∀ n, K n → X n → Y n} (hkeys : Samplable keys)
    (hf : Efficient fun n => Function.uncurry (f n)) (hard : L fun n => OneWayFamily (keys n) (f n))
    (hK : PSpace enc K := by ptime) (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    OneWayFunctionExists L := by
  refine of_puzzles (μ := fun n => (keys n).bind fun k => law fun x => ((k, f n k x), x))
    (solves := fun n y x => f n y.1 x = y.2) (by efficient [hkeys.call, hf.call₂]) (fun n p hp => ?_) hard hX (hK.prod hY)
  obtain ⟨k, -, hp⟩ := Law.mem_support_bind.1 hp
  obtain ⟨x, rfl⟩ := mem_support_law.1 hp
  rfl

/-- **Yao.** It is enough that every inverter fails with probability `1 / q n`, for one polynomial `q`. -/
theorem of_weak {f : ∀ n, X n → Y n} {q : ℕ → ℕ} (hf : Efficient f) (hq : PolyBounded q) (pos : ∀ᶠ n in atTop, 0 < q n)
    (hard : L fun n S _ => OneWay (f n) S (1 - 1 / q n)) (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    OneWayFunctionExists L := by
  obtain ⟨p, hp, le⟩ : ∃ p : ℕ → ℕ, PTime enc p ∧ ∀ n, q n ≤ p n :=
    let ⟨c, hc⟩ := hq
    ⟨fun n => n ^ c + c, by ptime, hc⟩
  obtain ⟨s, hs, circ⟩ := hf.polySize hX hY
  have weak : Monotonic fun n S _ => OneWay (f n) S (1 - 1 / q n) := fun _ _ _ _ _ h hS _ => h.mono hS le_rfl
  have tiny : L fun n _ ε => 1 / 2 ^ n ≤ ε := Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)
  refine of_oneWay (f := fun n (x : Fin (2 * p n * n) → X n) i => f n (x i)) (by efficient [hf.call])
    (Level.of_reduces (Level.and hard tiny weak (monotonic_le _)) ?_)
  refine .of_size_and_loss (weak.and (monotonic_le _))
    (fun n S => 2 * p n * (4 * p n * n * S) * (s n + 2 * len (Y n) + 2 * S + 3 * len (X n))) (fun _ S => 2 * S) ?_
    fun n S hn hS => ?_
  · filter_upwards [pos, eventually_gt_atTop 0] with n pos hn S hS ε _ small h
    have p0 := pos.trans_le (le n)
    refine (OneWay.pi (G := 4 * p n * n * S) p0 (by positivity) (circ n)
      (h.1.mono le_rfl (sub_le_sub_left (one_div_natCast_le pos (le n)) 1)) n).mono le_rfl ?_
    have half : ε ≤ 1 / (2 * S) := by rw [le_div_iff₀' (by positivity)]; exact_mod_cast small
    calc _ ≤ (1 / (2 * S) : ℝ) + 2 * p n * n / (4 * p n * n * S : ℕ) := add_le_add (h.2.trans half) le_rfl
      _ = (1 / S : ℝ) := by push_cast; field_simp; norm_num
  · have := (polyBounded_of_pbound hp.pbound).comp hn
    have := hs.comp hn
    have := (polyBounded_of_pbound (PTime.len hX.idx).pbound).comp hn
    have := (polyBounded_of_pbound (PTime.len hY.idx).pbound).comp hn
    repeat' first | assumption | exact .const _ | apply PolyBounded.add | apply PolyBounded.mul

end OneWayFunctionExists
end Cryptography
