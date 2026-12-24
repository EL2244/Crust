import Vrf.Ring.Cipher.MainHide
import Vrf.Ring.Witness.Hashed
import Vrf.Qrom.Witness.Counted
/-! # Witnesses, controls and pins for zero knowledge in the suite Aes -/
noncomputable section
namespace Vrf.Ring.HideAes.Witness
open Classical Common Common.Subgaussian Vrf.Ascon Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Setup Fintype Hide Function
open scoped ENNReal
attribute [local implicit_reducible] Vole.hashed hashedFaker wholeOps wholeFaker wholeTree Vole.digests Vole.plain Setup.digests kinds Setup.blocks Setup.coded Setup.scheme Ring.table
/-- The premises hold together at the code, for a fresh salt of any length. At W = 2^80 the bound for 24 bytes is below 2^-21. -/
theorem code_meets (s : ℕ) (X M : Type) : (Code.salted s).G.Exact ∧ LinearIndependent (ZMod 2) (Code.salted s).β ∧ (Code.salted s).z.binds = false ∧
    (Code.aes s X M).Counts (BitVec 108) ∧ Nonempty ((Code.salted s).Outputs (Code.saltedLanes s) X M) ∧
    (Code.aes s X M).hidden = 377 ∧ (Code.aes s X M).blocks = 337920 ∧ 5 * √((2 : ℝ) ^ 80 / 2 ^ 128) + 1 / 2 ^ 42 ≤ 1 / 2 ^ 21 := by
  refine ⟨Code.small.exact, Code.small.basis, rfl, Top.codeCounts s X M, outputs_exist .., (Code.Counting.sizes ..).1, (Code.Counting.sizes ..).2, ?_⟩
  have : √((2 : ℝ) ^ 80 / 2 ^ 128) ≤ 1 / 2 ^ 24 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith
variable {S : Setup} {ℓ : S.Lanes} {X M G : Type} {RG : G → Type}
/-- **Controls on the premise.** It fails for a part with two values if the blocks of a leaf ignore the salt, and for any part if
two blocks of a leaf are one or if a tape is fixed. A part with one value gives a bound above 1 after μ + 1 proofs. -/
theorem counts_needs (a : S.Aes X M) (B : Type) (c : a.Counts B) : (Nontrivial B → ∀ x n, ∃ σ σ', a.leaf σ x n ≠ a.leaf σ' x n) ∧
    (∀ σ x, Injective (a.leaf σ x)) ∧ (∀ i, Surjective (a.cut i)) ∧ ∀ μ W, 1 ≤ a.hideErr 1 μ W (μ + 1) := by
  obtain ⟨ev, _, _, pt, blk, ctr, h⟩ := c
  refine ⟨fun ⟨b, b', ne⟩ x n => ?_, fun σ x n n' e => ?_, fun i t => ?_, fun μ W => ?_⟩
  · let ρ := (pt (Classical.arbitrary _)).2
    refine ⟨pt.symm (b, ρ), pt.symm (b', ρ), fun e => ne ?_⟩
    rw [(h _).2, (h _).2, pt.apply_symm_apply, pt.apply_symm_apply] at e
    exact (Prod.mk.inj (blk.injective e)).1
  · rw [(h _).2, (h _).2] at e
    exact (Prod.mk.inj (Sum.inr.inj ((ctr _).injective (Prod.mk.inj (blk.injective e)).2))).2
  · obtain ⟨y, -, e⟩ := (PMF.mem_support_map_iff ..).1 (show t ∈ ((unif _).map (a.cut i)).support by rw [ev i]; exact PMF.mem_support_uniformOfFintype t)
    exact ⟨y, e⟩
  · have : 0 ≤ S.stuck X M := ENNReal.toReal_nonneg
    simp only [Aes.hideErr, Nat.choose_self, one_pow, Nat.cast_one, div_one]
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_left ?_) ?_ <;> simp only [Aes.clash, Aes.load, renewing, prefixes] <;> positivity
/-- One hidden key and one shown block. -/
@[reducible] def toy : Grid where
  M := Bool
  B := Unit
  C := Unit
  Pl := Unit
  Hid := Unit
  Shw := Unit
  blk := ⟨fun _ => false, fun _ _ _ => Subsingleton.elim ..⟩
  h := 1
  arcs _ := [((), (), .inr ())]
  pair _ := List.pairwise_singleton ..
  own _ _ h := by rw [List.mem_singleton.1 h]; nofun
  few _ := le_rfl
def toyKers : toy.Kers Unit Bool where
  μ := 1
  blocks := 0
  both _ _ w _ := .pure (w.2 ())
  left _ _ _ ω E := .pure (E (ω (.inl ()), ()) false)
  stuck _ := False
  reads _ _ _ := []
  short _ _ _ := le_rfl
  blind _ _ _ _ h ω y := by rw [List.mem_singleton.1 h]; simp
  agree _ _ _ _ _ _ _ h _ := congrArg PMF.pure (h _ List.mem_cons_self)
/-- **Control on the planting.** Its premises hold, and at a fixed cipher the two kernels differ. -/
theorem planting_needs : toyKers.mids (fun _ => 1) () ≠ toyKers.sims (fun _ => 1) () := fun e => by
  have : true ∈ (toyKers.sims (fun _ => 1) ()).support := (PMF.mem_support_bind_iff ..).2 ⟨(), PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_bind_iff ..).2 ⟨((), fun _ => true), @PMF.mem_support_uniformOfFintype _ (_) (_) _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  rw [← e] at this
  obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 this
  obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  cases (PMF.mem_support_pure_iff ..).1 h
variable [Fintype X] {W₀ : Ideal.World} {u : S.Outputs ℓ X M} {a : S.Aes X M}
abbrev Asks (W₀ : Ideal.World) (u : S.Outputs ℓ X M) (a : S.Aes X M) (RG : G → Type) := (a.scheme u W₀).Wants RG (KeyBits × Fin S.N)
/-- An honest request, for a ring that lists the key at each place, is served. -/
def served (w : KeyBits × Fin S.N) (x : X) (m : M) : Asks W₀ u a RG Prop :=
  .ask (.other (.inl (.inl none))) fun h => .ask (.other (.inl (.inl (some x)))) fun h' =>
    .ask (.prove ⟨fun _ => asconF w.1.key h, x, m, asconF w.1.key h'⟩ w) fun π => .ret (π ≠ none)
variable (w : KeyBits × Fin S.N) (x : X) (m : M)
theorem served_calls (o : _ → Bool) (k) (h : ∀ g, o (.other g) = false) (h' : ∀ s w, (o (.prove s w)).toNat ≤ k) :
    Law.Calls o (served (W₀ := W₀) (u := u) (a := a) (RG := RG) w x m) k :=
  ⟨by rw [h]; exact Nat.zero_le _, fun _ => ⟨by rw [h]; exact Nat.zero_le _, fun _ => ⟨by rw [h, h]; exact h' .., fun _ => trivial⟩⟩⟩
theorem served_fits : Scheme.Wants.Fits _ (served (W₀ := W₀) (u := u) (a := a) (RG := RG) w x m) 0 0 0 1 :=
  ⟨(Counted.classical (served_calls w x m _ 0 (fun _ => rfl) fun _ _ => le_rfl)).mono zero_le_one le_rfl le_rfl le_rfl,
    served_calls w x m _ 1 (fun _ => rfl) fun _ _ => le_rfl⟩
/-- One query of AES-128 in superposition and then a request meet the premise on counts. -/
theorem superposed (y : Fin 2 → S.Seed × Bool × S.Seed) (f : S.Seed → ZMod 2) :
    let ask (i : Fin 2) : Asks W₀ u a RG (ZMod 2) := .ask (.hash (.inr (.inl (y i)))) fun v => .ret (f v)
    Scheme.Wants.Fits _ ((Quantum.Wit.deutsch.shadow ()).via ask >>= fun _ => served w x m) 1 1 0 1 := by
  intro ask
  refine ⟨(Qrom.Witness.oneQuery.1.via (f := ask) (k := 1) fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩).bind (n := 0) fun _ =>
    served_calls w x m _ 0 (fun _ => rfl) fun _ _ => le_rfl, ?_⟩
  exact lawCalls_bind (a := 0) (calls_via_zero (g := ask) (fun _ => ⟨le_rfl, fun _ => trivial⟩) _) fun _ => (served_fits w x m).2
def asked (side : Table (Two (Ring.hashed W₀ (Option X) Block).R RG)) : Req S X M := let h := side (.inl (.inl none)); let h' := side (.inl (.inl (some x)))
  ⟨((⟨fun _ => asconF w.1.key h, x, m, asconF w.1.key h'⟩, h, h'), w), rfl, rfl⟩
theorem host_served (t : Table (Two (Two (Ring.hashed W₀ (Option X) Block).R RG) (Aes.Ans u))) (T : (a.scheme u W₀).Told) (τ) :
    fixed t (Prod.fst <$> (served w x m).serve T.host (τ, [])) =
      (fixed (fun z => t (.inr z)) (T.simulate (asked w x m fun z => t (.inl z)).1.1 τ)).map (·.1 ≠ none) := by
  rw [show t = Math.join (fun z => t (.inl z)) fun z => t (.inr z) from funext fun c => by cases c <;> rfl, Vole.fixed_map]
  refine Eq.trans (congrArg _ (a₂ := (fixed (Math.join (fun z => t (.inl z)) fun z => t (.inr z)) (T.host (RG := RG)
    (.prove (asked w x m fun z => t (.inl z)).1.1.1 w) (τ, []))).map fun r => (r.1 ≠ none, r.2)) (Vole.fixed_map _ _ _)) ?_
  rw [Scheme.Told.host, fixed_bind]
  erw [fixed_full (W₀ := W₀) (run := a.run u), PMF.pure_bind, if_pos (asked w x m fun z => t (.inl z)).2, Vole.fixed_map, fixed_own]
  simp only [PMF.map_comp]; rfl
variable {E : Env G RG} (hE : Quantum.Tabled E Qrom.all)
include hE
theorem steady : Math.Steady ((a.scheme u W₀).wide E (Aes.ideal u)) := steady_both (steady_both (Math.steady_table _ _) (Math.steady_of_tabled hE))
  (steady_both (Math.steady_random _) (steady_both (Math.steady_table _ _) (Math.steady_table _ _)))
/-- The simulator serves an honest request unless no counter serves. -/
theorem sim_serves : ((a.scheme u W₀).wide E (Aes.ideal u)).Pr (Prod.fst <$> (served w x m).serve (a.told u W₀).host ([], [])) = 1 - S.stuck X M := by
  refine (steady hE).pr_eq fun t => ?_
  rw [Math.pr_fixed]
  erw [host_served]
  dsimp only [Aes.told, Book.add]
  erw [Vole.fixed_map, Math.fixed_via _ _ _ (fun y => fixed_eq_val _ (run_still u a y)), Math.fixed_via _ _ _ (fun z => fixed_eq_val _ (noDraw_run _ z)),
    fixed_keep (asked w x m fun z => t (.inl z))]
  have := mean_ind_add_not (S.whole X M).faker.plan fun P => found X M P = none
  erw [mean_map, mean_map, mean_map]
  simp only [mean_map, page, Hide.drawn, mean_bind, mean_const, ne_eq, Option.map_eq_none_iff]
  rw [Setup.stuck, Faker.stuck, ← mean_ind, eq_sub_iff_add_eq', ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)]
  exact congrArg ENNReal.toReal this
/-- **Control on the game:** a simulator that gives no proof loses. -/
theorem mute_loses (hS : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β) (hb : S.z.binds = false) {B : Type} [Fintype B] (c : a.Counts B) (μ) :
    let T : (a.scheme u W₀).Told := ⟨Unit, (), fun _ z => call (R := (a.scheme u W₀).Probe) (.inl z), fun _ t => pure (none, t)⟩
    1 - S.stuck X M - a.hideErr (card B) μ 0 1 ≤ T.gap E (Aes.ideal u) (served w x m) := by
  intro T
  have z : ((a.scheme u W₀).wide E (Aes.ideal u)).Pr (Prod.fst <$> (served w x m).serve T.host ((), [])) = 0 := (steady hE).pr_eq fun t => by
    rw [Math.pr_fixed]
    erw [host_served]
    erw [mean_map, mean_pure]
    simp
  have := aesHides S ℓ X M W₀ u a B μ hS hβ hb c G RG E _ 0 0 0 1 hE (served_fits w x m)
  simp only [Core.work, Nat.cast_zero, mul_zero, Real.sqrt_zero, add_zero, zero_pow two_ne_zero] at this
  have key {r s z e c : ℝ} (h : |r - s| ≤ e) (hs : s = c) (hz : z = 0) : c - e ≤ |r - z| := by
    rw [hz, sub_zero]; exact le_trans (by linarith [(abs_le.1 h).1]) (le_abs_self r)
  exact key this (sim_serves w x m hE) z
omit hE
/-- Pins: the simulator passes the ciphers' calls on and answers hashes from its book, and the code's blocks. -/
theorem pins (l : S.Book X M) : (∀ c, (a.told u W₀).query l (.inr c) = call (R := (a.scheme u W₀).Probe) (.inl (.inr c))) ∧
    (∀ y, (a.told u W₀).query [] (.inl y) = call (R := (a.scheme u W₀).Probe) (.inl (.inl y))) ∧
    (a.told u W₀).simulate = Book.add (a.run u) ∧ Code.input 0 22528 12 = 0x5800000000000000000c#128 ∧
    Code.input (.allOnes 256) 1 1 = 0xfffffffffffffffefffffffffffffffe#128 := ⟨fun _ => rfl, fun _ => rfl, rfl, by decide, by decide⟩
/-- At the code, the control loses with chance above 1/2. -/
theorem code_control (X M : Type) : 1 / 2 ≤ 1 - (Code.salted 128).stuck X M - (Code.aes 128 X M).hideErr (2 ^ 108) 3 0 1 := by
  have a := (Top.codeHideFigure X M 0 le_rfl).2.2 1 (by norm_num)
  have b : (Code.salted 128).stuck X M ≤ 1 / 2 ^ 10 :=
    (Code.never_le _ X M rfl rfl rfl Code.shortShare.1 Code.shortShare.2).trans (by gcongr <;> norm_num)
  simp only [zero_div, Real.sqrt_zero, mul_zero] at a
  linarith
omit [Fintype X] in
/-- Pins for the terms of the bound. -/
theorem bound_pins (b W : ℝ) (μ n : ℕ) : let N : ℝ := card S.Seed; let h : ℝ := 2 * (S.cap + S.G.τ) + (a.nb + 2) * S.G.τ
    let load := (2 * μ + h * μ * b / N) / N
    a.hideErr b μ W n = √(W * load) + n * (h * (μ + h + h * μ * b / N) / N + (a.nb + 4) * card S.Leaf * load + (S.whole X M).faker.stuck) +
      (a.hidden * n).choose (μ + 1) / N ^ μ + n.choose (μ + 1) / b ^ μ +
      2 * (prefixes (card S.z.Sent) W n + prefixes (card S.z.Salt) W n + 3 * prefixes (card S.z.D) W n) := by
  simp only [Aes.hideErr, Aes.clash, Aes.load, Aes.hidden, Aes.blocks, renewing]; push_cast; rfl
end Vrf.Ring.HideAes.Witness
