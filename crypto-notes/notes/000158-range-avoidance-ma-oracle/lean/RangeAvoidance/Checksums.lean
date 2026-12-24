import RangeAvoidance.Checksums.Scales
import RangeAvoidance.Checksums.Walsh
import RangeAvoidance.Checksums.Recovery
import RangeAvoidance.Checksums.Climb

/-!
# Arthur can sample the differences

At the position `a` stand the checksums of the table over the translates `a + S`, for one pseudorandom set `S` of each size.
A random translate is a fair sample (`Translates`, `Scales`), checksums reveal the changes in it if they are few
(`Recovery`), and Arthur finds a size for which they are (`Climb`). All the checksums are computed in layers (`Walsh`).
-/

noncomputable section

namespace RangeAvoidance

open Complexity Finset Pointwise

namespace Checksum

section
variable {h n p : ℕ} [NeZero p] {V : Type} [DecidableEq V]

/-- The checksums at one position: one for each scale. -/
abbrev Sums (h n p : ℕ) : Type := Fin (h + 1) × Cell n p → ZMod 3

/-- The checksums of the table `w` at the position `a` (Definition 8.7). -/
def sums (p : ℕ) (fields : Moduli (h + 8)) (pack : Str h × V → Str n) (w : Str h → V) (a : Str h) : Sums h n p :=
  fun c => checksum pack w (a +ᵥ scale fields c.1.val) c.2

/-- Arthur's sample, from the checksums of two tables at one position. -/
def sample (μ : ℕ) (pack : Str h × V → Str n) (unpack : Str n → Str h × V) (σ σ' : Sums h n p) : Sample h V :=
  climb μ fun r => changes pack unpack (fun c => σ (⟨min r h, by omega⟩, c)) fun c => σ' (⟨min r h, by omega⟩, c)

/-- The size of sample that gives the precision `1 / (q + 1)`. -/
def sampleSize (h q : ℕ) : ℕ := 3200 * (h + 1) ^ 3 * (q + 1) ^ 2

theorem sample_fair (fields : Moduli (h + 8)) {pack : Str h × V → Str n} {unpack : Str n → Str h × V} {q : ℕ}
    (back : ∀ x, unpack (pack x) = x) (prime : p.Prime) (large : 4 * (12 * sampleSize h q * n) < p) (w w' : Str h → V)
    {g : Change h V → ℝ} (hg : ∀ t, |g t| ≤ 1) :
    (unif (Str h)).pr (fun a => ¬(sample (sampleSize h q) pack unpack (sums p fields pack w a)
      (sums p fields pack w' a)).Estimates w w' g (1 / (q + 1))) ≤ 1 / 100 := by
  let δ : ℝ := 1 / (4 * (q + 1))
  have hδ : 0 < δ := by positivity
  have hμ : 0 < sampleSize h q := by unfold sampleSize; positivity
  let typical (ψ : Str h → ℝ) (r : ℕ) (a : Str h) : Prop := Typical δ (sampleSize h q) (1 / 2 ^ (h - 2 * (r + 1)))
    (differences w w') ((a +ᵥ scale fields r) ∩ differences w w') ψ
  have rare {ψ : Str h → ℝ} (hψ : ∀ b, |ψ b| ≤ 1) (r : ℕ) :
      (unif (Str h)).pr (fun a => ¬typical ψ r a) ≤ 1 / (200 * (h + 1)) := by
    have := (pseudorandom_scale fields r).pr_not_typical (by positivity) hδ (Nat.cast_pos.2 hμ) (differences w w') hψ
    have size : δ ^ 2 * sampleSize h q = 200 * (h + 1) ^ 3 := by simp only [δ, sampleSize]; push_cast; field_simp; norm_num
    rw [density_scale, size] at this
    refine this.trans ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_)
    have : (0 : ℝ) ≤ h := by positivity
    nlinarith
  calc _ ≤ (unif (Str h)).pr fun a => ∃ r ∈ range (h + 1),
        ¬typical (fun _ => 1) r a ∨ ¬typical (fun b => g (b, w b, w' b)) r a := Law.pr_mono _ fun a unfair => by
        by_contra good
        simp only [mem_range, Nat.lt_succ_iff, not_exists, not_and, not_or, not_not] at good
        rw [show (1 / (q + 1) : ℝ) = 4 * δ by simp only [δ]; field_simp] at unfair
        refine unfair (climb_estimates (fun r => (a +ᵥ scale fields r) ∩ differences w w') hδ.le
          (one_div_le_one_div_of_le (by norm_num) (by linarith [q.cast_nonneg (α := ℝ)])) hμ
          (by simp [scale_last]) (fun r hr few => ?_) (fun r hr => (good r hr).1) fun r hr => (good r hr).2)
        simp only [sums, min_eq_left hr]
        exact changes_checksum back prime (lt_of_le_of_lt (by gcongr) large)
    _ ≤ #(range (h + 1)) * (1 / (200 * (h + 1)) + 1 / (200 * (h + 1)) : ℝ) :=
      Law.pr_exists_mem_le_card_mul _ _ fun r _ =>
        (Law.pr_or_le _ _ _).trans (add_le_add (rare (by simp) r) (rare (fun _ => hg _) r))
    _ = _ := by rw [card_range]; push_cast; field_simp; norm_num

end

variable {α : Type} {e : α → Tree} {h n p : α → ℕ} [∀ a, NeZero (p a)] {V : α → Type} [∀ a, Coded (V a)]
  [∀ a, DecidableEq (V a)] {pack : ∀ a, Str (h a) × V a → Str (n a)} {unpack : ∀ a, Str (n a) → Str (h a) × V a}

theorem inLayers_sums {fields : ∀ a, Moduli (h a + 8)} (hh : PTime e h) (hn : PTime e n) (hp : PTime e p)
    (hfields : PTime e fields) (hV : Packed e V) (hpack : PTime (ext e fun a => Str (h a) × V a) fun x => pack x.1 x.2) :
    InLayers e fun a => sums (p a) (fields a) (pack a) := by
  have terms := InLayers.of_local (e := ext e fun a => Fin (h a + 1) × Cell (n a) (p a)) hh.weaken (hV.pull _ ptree_ext)
    (fun x b v => syndrome (pack x.1 (b, v none)) x.2.2) (by unfold syndrome bucket mark; ptime)
  have total := inLayers_sum_translate (e := ext e fun a => Fin (h a + 1) × Cell (n a) (p a))
    (S := fun x => scale (fields x.1) x.2.1.val) hh.weaken (pdec_mem_scale hh.weaken.weaken hfields.weaken.weaken (by ptime) .var)
  exact InLayers.pi (F := fun a c w b => sums (p a) (fields a) (pack a) w b c)
    ((terms.andThen total hh.weaken).congr fun _ _ _ => by simp only [around_none]; rfl) hh (by ptime)

theorem ptime_changes {σ σ' : ∀ a, Cell (n a) (p a) → ZMod 3} (hn : PTime e n) (hp : PTime e p)
    (hpack : PTime (ext e fun a => Str (h a) × V a) fun x => pack x.1 x.2)
    (hunpack : PTime (ext e fun a => Str (n a)) fun x => unpack x.1 x.2) (hσ : PTime e σ) (hσ' : PTime e σ') :
    PTime e fun a => changes (pack a) (unpack a) (σ a) (σ' a) := by
  have recovers {τ : ∀ a, Cell (n a) (p a) → ZMod 3} (hτ : PTime e τ) : PTime e fun a => recover (pack a) (unpack a) (τ a) := by
    unfold recover bucket mark
    ptime
  unfold changes
  ptime

theorem ptime_sample {μ : α → ℕ} {σ σ' : ∀ a, Sums (h a) (n a) (p a)} (hh : PTime e h) (hn : PTime e n) (hp : PTime e p)
    (hμ : PTime e μ) (hpack : PTime (ext e fun a => Str (h a) × V a) fun x => pack x.1 x.2)
    (hunpack : PTime (ext e fun a => Str (n a)) fun x => unpack x.1 x.2) (hσ : PTime e σ) (hσ' : PTime e σ') :
    PTime e fun a => sample (μ a) (pack a) (unpack a) (σ a) (σ' a) := by
  have climbs {found : ∀ a, ℕ → Finset (Change (h a) (V a))} (hf : PTime (ext e fun _ => ℕ) fun x => found x.1 x.2) :
      PTime e fun a => climb (μ a) (found a) := by
    have : PTime e fun a => stop (μ a) (found a) := .find _ (by ptime) (hh.pbound.of_le fun a => stop_le _ _)
    unfold climb
    ptime
  exact climbs (ptime_changes hn.weaken hp.weaken (hpack.pull _ (ptree_ext.ext_map _)) (hunpack.pull _ (ptree_ext.ext_map _))
    (by ptime) (by ptime))

end Checksum

open Checksum in
/-- Tables have checksums of any polynomial precision, computed in layers, from which Arthur draws a fair sample of the
differences in polynomial time. -/
theorem exists_checksums {α : Type} {e : α → Tree} {h q : α → ℕ} {V : α → Type} [∀ p, Coded (V p)]
    {fields : ∀ p, Moduli (h p + 8)} (hh : PTime e h) (hfields : PTime e fields) (hV : Packed e V) (hq : PTime e q) :
    ∃ C : ∀ p, Checksums (h p) (V p) (q p), Checksums.Efficient e C := by
  have (a : α) : DecidableEq (V a) := Classical.decEq _
  obtain ⟨n, pack, unpack, hn, hpack, hunpack, back⟩ : Packed e fun a => Str (h a) × V a := by ptime
  have hμ : PTime e fun a => sampleSize (h a) (q a) := by unfold sampleSize; ptime
  obtain ⟨p, hp, prime⟩ := PDec.exists_ptime_nat (e := e) (b := fun a => 2 * (4 * (12 * sampleSize (h a) (q a) * n a) + 1))
    (p := fun a p => p.Prime ∧ 4 * (12 * sampleSize (h a) (q a) * n a) < p) (PTime.pbound (by ptime)) (by ptime) fun a =>
      let ⟨p, prime, lt, le⟩ :=
        Nat.exists_prime_lt_and_le_two_mul _ (Nat.add_one_ne_zero (4 * (12 * sampleSize (h a) (q a) * n a)))
      ⟨p, le, prime, Nat.lt_of_succ_lt lt⟩
  have (a : α) : NeZero (p a) := ⟨(prime a).2.1.ne_zero⟩
  obtain ⟨width, write, read, hwidth, hwrite, hread, same⟩ : Packed e fun a => Sums (h a) (n a) (p a) := by ptime
  refine ⟨fun a => ⟨width a, fun w b => write a (sums (p a) (fields a) (pack a) w b),
    fun σ σ' => sample (sampleSize (h a) (q a)) (pack a) (unpack a) (read a σ) (read a σ'), fun w w' g hg => ?_⟩,
    hwidth, (inLayers_sums hh hn hp hfields hV hpack).map write hwrite, ?_⟩
  · simpa only [same] using sample_fair (fields a) (back a) (prime a).2.1 (prime a).2.2 w w' hg
  · dsimp only
    exact ptime_sample hh.weaken hn.weaken hp.weaken hμ.weaken (hpack.pull _ (ptree_ext.ext_map _))
      (hunpack.pull _ (ptree_ext.ext_map _)) (by ptime) (by ptime)

end RangeAvoidance
