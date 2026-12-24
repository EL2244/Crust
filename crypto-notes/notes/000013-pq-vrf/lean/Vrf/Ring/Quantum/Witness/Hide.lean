import Vrf.Ring.Quantum.Proof.Hide.Top
import Vrf.Ring.Witness.Code
import Vrf.Ring.Witness.Hashed
import Vrf.Ring.Quantum.Proof.Stuck
import Vrf.Qrom.Witness.Counted
/-! # Witnesses, controls and pins for zero knowledge on the code's calls -/
noncomputable section
namespace Vrf.Ring.Hide.Witness
open Classical Common Common.Subgaussian Vrf.Ascon Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Setup Fintype
open scoped ENNReal
attribute [local implicit_reducible] Vole.hashed hashedFaker wholeOps wholeFaker wholeTree Vole.digests Vole.plain Setup.digests kinds Setup.blocks Setup.coded Setup.scheme Ring.table

/-- The premises hold at the code's parameters, for a fresh salt of any length. With 24 bytes and 2^64 proofs the whole bound is
3√(W/2^128) + √W/2^93 + 2^-62, which is below 2^-22 at W = 2^80. -/
theorem code_meets (s : ℕ) (X M : Type) : (Code.salted s).G.Exact ∧ LinearIndependent (ZMod 2) (Code.salted s).β ∧
    (Code.salted s).z.binds = false ∧ Nonempty ((Code.salted s).Outputs (Code.saltedLanes s) X M) ∧
    ∀ W n : ℝ, 0 ≤ W → 0 ≤ n → n ≤ 2 ^ 64 → (Code.salted 192).hiding' X M W n ≤ 3 * √(W / 2 ^ 128) + √W / 2 ^ 93 + 1 / 2 ^ 62 ∧
      (W ≤ 2 ^ 80 → (Code.salted 192).hiding' X M W n ≤ 1 / 2 ^ 22) := by
  refine ⟨Code.small.exact, Code.small.basis, rfl, outputs_exist .., fun W n hW hn l => ?_⟩
  have a := (prefixFigures W n hW hn).1 l
  have b : (Code.salted 192).stuck X M ≤ 1 / 2 ^ 340 := Code.never_le _ X M rfl rfl rfl Code.shortShare.1 Code.shortShare.2
  have c : n * (Code.salted 192).stuck X M ≤ 1 / 2 ^ 63 := (mul_le_mul l (b.trans (b := 1 / 2 ^ 340) (c := 1 / 2 ^ 127)
    (by gcongr <;> norm_num)) ENNReal.toReal_nonneg (by norm_num)).trans (by norm_num)
  have e : (Code.salted 192).hiding' X M W n = √(W / 2 ^ 128) + n * (Code.salted 192).stuck X M +
      (2 * prefixes (2 ^ 192) W n + 8 * prefixes (2 ^ 256) W n) := by
    have k (m : ℕ) : (card (BitVec m) : ℝ) = 2 ^ m := by rw [card_congr BitVec.equivFin.toEquiv]; simp
    rw [hiding', renewing, show (card (Code.salted 192).Seed : ℝ) = _ from k 128, show (card (Code.salted 192).z.Sent : ℝ) = _ from k 192,
      show (card (Code.salted 192).z.Salt : ℝ) = _ from k 256]
    ring
  have f : (Code.salted 192).hiding' X M W n ≤ 3 * √(W / 2 ^ 128) + √W / 2 ^ 93 + 1 / 2 ^ 62 := by rw [e]; linarith
  refine ⟨f, fun w => f.trans ?_⟩
  have : √(W / 2 ^ 128) ≤ 1 / 2 ^ 24 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have : √W ≤ 2 ^ 40 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  linarith

variable {S : Setup} {ℓ : S.Lanes} {X M G : Type} [Fintype X] {W₀ : Ideal.World} {u : S.Outputs ℓ X M} {RG : G → Type}
abbrev Asks (W₀ : Ideal.World) (u : S.Outputs ℓ X M) (RG : G → Type) := (S.called ℓ X M W₀ u).Wants RG (KeyBits × Fin S.N)
/-- An honest request, for a ring that lists the key at each place. -/
def request (w : KeyBits × Fin S.N) (x : X) (m : M) : Asks W₀ u RG (S.St X M × Option (Reply S X M)) :=
  .ask (.other (.inl (.inl none))) fun h => .ask (.other (.inl (.inl (some x)))) fun h' =>
    let s : Stm (Fin S.N → Block) X M Block := ⟨fun _ => asconF w.1.key h, x, m, asconF w.1.key h'⟩
    .ask (.prove s w) fun π => .ret ((s, h, h'), π)
/-- A proof comes. -/
def served (w : KeyBits × Fin S.N) (x : X) (m : M) : Asks W₀ u RG Prop := (·.2 ≠ none) <$> request w x m
/-- A proof comes, and its bits of work are those that the hash gives. -/
def checks (w : KeyBits × Fin S.N) (x : X) (m : M) : Asks W₀ u RG Prop := request w x m >>= fun r => r.2.elim (pure False) fun π =>
  (· = π.2) <$> Ask.own ((S.tag ℓ X M W₀ r.1 π.1).via (S.blocks ℓ X M u).run)
variable (w : KeyBits × Fin S.N) (x : X) (m : M)
theorem request_calls (o : _ → Bool) (k) (h : ∀ g, o (.other g) = false) (h' : ∀ s w, (o (.prove s w)).toNat ≤ k) :
    Law.Calls o (request (W₀ := W₀) (u := u) (RG := RG) w x m) k :=
  ⟨by rw [h]; exact Nat.zero_le _, fun _ => ⟨by rw [h]; exact Nat.zero_le _, fun _ => ⟨by rw [h, h]; exact h' .., fun _ => trivial⟩⟩⟩
theorem served_fits : Scheme.Wants.Fits _ (served (W₀ := W₀) (u := u) (RG := RG) w x m) 0 0 0 1 :=
  ⟨(Counted.classical (lawCalls_map _ (request_calls w x m _ 0 (fun _ => rfl) fun _ _ => le_rfl))).mono zero_le_one le_rfl le_rfl le_rfl,
    lawCalls_map _ (request_calls w x m _ 1 (fun _ => rfl) fun _ _ => le_rfl)⟩
/-- One query in superposition and then a request meet the premise on counts. -/
theorem superposed (y : Fin 2 → (S.blocks ℓ X M u).Call) (f : ∀ i, (S.blocks ℓ X M u).Ans (y i) → ZMod 2) :
    let ask (i : Fin 2) : Asks W₀ u RG (ZMod 2) := .ask (.hash (y i)) fun v => .ret (f i v)
    Scheme.Wants.Fits _ ((Quantum.Wit.deutsch.shadow ()).via ask >>= fun _ => served w x m) 1 1 0 1 := by
  intro ask
  refine ⟨(Qrom.Witness.oneQuery.1.via (f := ask) (k := 1) fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩).bind (n := 0) fun _ =>
    lawCalls_map _ (request_calls w x m _ 0 (fun _ => rfl) fun _ _ => le_rfl), ?_⟩
  exact lawCalls_bind (a := 0) (calls_via_zero (g := ask) (fun _ => ⟨le_rfl, fun _ => trivial⟩) _) fun _ => (served_fits w x m).2
theorem checks_fits : Scheme.Wants.Fits _ (checks (W₀ := W₀) (u := u) (RG := RG) w x m) 0 0 (8 * (S.nv X M + 16)) 1 := by
  have run (y) : ((S.blocks ℓ X M u).run y).Calls (fun _ => true) (8 * 1) := by
    refine .map (.mono (a := Hash.calls (Hash.home y) * 1) (.each fun _ => .call_one _) ?_)
    unfold Hash.calls; split <;> omega
  have c (o : _ → Bool) (k) (h : ∀ z, (o (.hash z)).toNat ≤ k) (r : S.St X M × Option (Reply S X M)) : Law.Calls o (r.2.elim (pure False) fun π =>
      (· = π.2) <$> Ask.own ((S.tag ℓ X M W₀ r.1 π.1).via (S.blocks ℓ X M u).run) : Asks W₀ u RG Prop) (k * (8 * (S.nv X M + 16))) := by
    rcases r with ⟨s, _ | π⟩
    · trivial
    exact lawCalls_map _ (Prog.Calls.via (o := fun _ => true) (o' := o) (k := k) (g := fun z => call (Ask.hash z)) (fun z => ⟨by simpa using h z, fun _ => trivial⟩) (.via run (S.tag_calls ℓ X M W₀ s π.1))).law
  refine ⟨(Counted.classical ?_).mono zero_le_one le_rfl le_rfl le_rfl, ?_⟩
  · exact lawCalls_mono (lawCalls_bind (request_calls w x m _ 0 (fun _ => rfl) fun _ _ => le_rfl) (c _ 1 fun _ => le_rfl)) (by omega)
  · exact lawCalls_mono (lawCalls_bind (request_calls w x m _ 1 (fun _ => rfl) fun _ _ => le_rfl) (c _ 0 fun _ => le_rfl)) (by omega)

/-! ## At fixed tables -/
section Fixed
variable (side : Table (Two (hashed W₀ (Option X) Block).R RG)) (code : Table (S.blocks ℓ X M u).Ans)
def pointsOf : Pts S X M := fun z => val (fun y => val code ((S.blocks ℓ X M u).run y)) ((S.digests ℓ X M).run z)
omit [Fintype X] in
theorem routed {β} (p : Prog (S.Point X M) Pt.Ans β) :
    fixed code ((p.via (S.digests ℓ X M).run).via (S.blocks ℓ X M u).run) = fixed (pointsOf code) p :=
  (Math.fixed_via _ _ (fun y => val code ((S.blocks ℓ X M u).run y))
    (fun _ => fixed_eq_val _ (by exact noDraw_map _ (noDraw_each fun _ => noDraw_call _))) _).trans
    (Math.fixed_via _ _ _ (fun z => fixed_eq_val _ (noDraw_run _ z)) _)
def asked : Req S X M := let h := side (.inl (.inl none)); let h' := side (.inl (.inl (some x)))
  ⟨((⟨fun _ => asconF w.1.key h, x, m, asconF w.1.key h'⟩, h, h'), w), rfl, rfl⟩
theorem real_request (hS : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β) :
    fixed (Math.join side code) ((request w x m).via (S.called ℓ X M W₀ u).proving) =
      (unif _).map fun k => ((asked w x m side).1.1, proved (asked w x m side) k (pointsOf code)) := by
  have := (routed code _).trans (fixed_prove hS hβ (asked w x m side) (pointsOf code))
  simp only [via_bind] at this
  refine Eq.trans (b := (fixed (Math.join side code) ((S.called ℓ X M W₀ u).proving (RG := RG) (.prove (asked w x m side).1.1.1 w))).map
    ((asked w x m side).1.1, ·)) (Vole.fixed_map _ _ _) ?_
  rw [Scheme.proving, fixed_bind]
  erw [fixed_full (W₀ := W₀) (run := (S.blocks ℓ X M u).run), PMF.pure_bind, if_pos (asked w x m side).2, fixed_own]
  refine (congrArg _ (Eq.trans ?_ this)).trans (PMF.map_comp ..)
  congr 1
  simp only [via_bind]
  congr 1; funext π; cases π; exacts [rfl, by simp [Setup.tag]; rfl]
theorem host_request (T : (S.called ℓ X M W₀ u).Told) (t) : fixed (Math.join side code) ((request w x m).serve T.host (t, [])) =
    (fixed code (T.simulate (asked w x m side).1.1 t)).map fun r => (((asked w x m side).1.1, r.1), r.2, [w]) := by
  refine Eq.trans (b := (fixed (Math.join side code) (T.host (RG := RG) (.prove (asked w x m side).1.1.1 w) (t, []))).map
    fun r => (((asked w x m side).1.1, r.1), r.2)) (Vole.fixed_map _ _ _) ?_
  rw [Scheme.Told.host, fixed_bind]
  erw [fixed_full (W₀ := W₀) (run := (S.blocks ℓ X M u).run), PMF.pure_bind, if_pos (asked w x m side).2, Vole.fixed_map, fixed_own]
  exact PMF.map_comp ..
theorem sim_request (query) : fixed (Math.join side code) ((request w x m).serve
      (⟨_, [], query, Book.add (S.blocks ℓ X M u).run⟩ : (S.called ℓ X M W₀ u).Told).host ([], [])) =
    drawn.map fun d => let p := page (asked w x m side) d (pointsOf code); (((asked w x m side).1.1, p.map shown), [(0, p)], [w]) := by
  rw [host_request]
  dsimp only [Book.add]
  erw [Vole.fixed_map, (routed code _).trans (fixed_keep (asked w x m side) (pointsOf code))]
  simp only [PMF.map_comp]; rfl
theorem fixed_tag (s π) : fixed code ((S.tag ℓ X M W₀ s π).via (S.blocks ℓ X M u).run) = .pure (val (pointsOf code) (S.ground X M s π)) :=
  (routed code _).trans (fixed_eq_val _ (S.ground_brief X M ..).1)
end Fixed
variable {E : Env G RG}
abbrev world (W₀ : Ideal.World) (u : S.Outputs ℓ X M) (E : Env G RG) := (S.called ℓ X M W₀ u).wide E (.random (S.called ℓ X M W₀ u).ν)
theorem steady (hE : Quantum.Tabled E Qrom.all) : Math.Steady (world W₀ u E) := steady_both (steady_both (Math.steady_table _ _) (Math.steady_of_tabled hE)) (Math.steady_random _)
theorem joined {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (t : Table (Two R R')) : t = Math.join (fun z => t (.inl z)) fun z => t (.inr z) :=
  funext fun c => by cases c <;> rfl
/-- The simulator serves an honest request unless no counter serves. -/
theorem sim_serves (hE : Quantum.Tabled E Qrom.all) :
    (world W₀ u E).Pr (Prod.fst <$> (served w x m).serve (told u W₀).host ([], [])) = 1 - S.stuck X M := by
  refine (steady hE).pr_eq fun t => ?_
  rw [joined t, Math.pr_fixed, served, serve_map, Vole.fixed_map, Vole.fixed_map]
  erw [sim_request]
  have := mean_ind_add_not (S.whole X M).faker.plan fun P => found X M P = none
  erw [mean_map, mean_map, mean_map]
  simp only [mean_map, page, drawn, mean_bind, mean_const, ne_eq, Option.map_eq_none_iff]
  rw [Setup.stuck, Faker.stuck, ← mean_ind, eq_sub_iff_add_eq', ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)]
  exact congrArg ENNReal.toReal this
theorem real_serves (hE : Quantum.Tabled E Qrom.all) (hS : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β) (hb : S.z.binds = false) :
    1 - S.stuck X M - S.hiding' X M 0 1 ≤ (world W₀ u E).Pr ((served w x m).via (S.called ℓ X M W₀ u).proving) := by
  have := calledHides S ℓ X M W₀ u hS hβ hb G RG E _ 0 0 0 1 hE (served_fits w x m)
  simp only [Core.work, Nat.cast_zero, Nat.cast_one, mul_zero, Real.sqrt_zero, add_zero, zero_pow two_ne_zero] at this
  have a : -S.hiding' X M 0 1 ≤ (world W₀ u E).Pr ((served w x m).via (S.called ℓ X M W₀ u).proving) -
    (world W₀ u E).Pr (Prod.fst <$> (served w x m).serve (told u W₀).host ([], [])) := (abs_le.1 this).1
  rw [sim_serves w x m hE] at a
  linarith
/-- **Control:** a simulator that gives no proof loses. -/
theorem mute_loses (hE : Quantum.Tabled E Qrom.all) (hS : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β) (hb : S.z.binds = false) :
    let T : (S.called ℓ X M W₀ u).Told := ⟨Unit, (), fun _ y => call (R := Tested u) (.inl y), fun _ t => pure (none, t)⟩
    1 - S.stuck X M - S.hiding' X M 0 1 ≤ T.gap E (.random (S.called ℓ X M W₀ u).ν) (served w x m) := by
  intro T
  have : (world W₀ u E).Pr (Prod.fst <$> (served w x m).serve T.host ((), [])) = 0 := (steady hE).pr_eq fun t => by
    rw [joined t, Math.pr_fixed, served, serve_map, Vole.fixed_map, Vole.fixed_map, host_request]
    erw [mean_map, mean_map, mean_map, mean_pure]
    simp
  erw [Scheme.Told.gap, this, sub_zero]
  exact (real_serves w x m hE hS hβ hb).trans (le_abs_self _)
/-- **Control:** a simulator that programs nothing loses, where a map without fixed points keeps the test on the bits of work. -/
theorem plain_loses (hE : Quantum.Tabled E Qrom.all) (hS : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β) (hb : S.z.binds = false)
    (ρ : Equiv.Perm (Fin S.z.den)) (moves : ∀ t, ρ t ≠ t) (keeps : ∀ t, (ρ t).val < S.z.num ↔ t.val < S.z.num) :
    let T : (S.called ℓ X M W₀ u).Told := ⟨_, [], fun _ y => call (R := Tested u) (.inl y), Book.add (S.blocks ℓ X M u).run⟩
    1 / 2 - S.stuck X M - S.hiding' X M 0 1 ≤ T.gap E (.random (S.called ℓ X M W₀ u).ν) (checks w x m) := by
  intro T
  have real : (world W₀ u E).Pr ((checks w x m).via (S.called ℓ X M W₀ u).proving) =
      (world W₀ u E).Pr ((served w x m).via (S.called ℓ X M W₀ u).proving) := (steady hE).eq fun t => by
    rw [joined t, checks, served, via_bind, via_map, fixed_bind, Vole.fixed_map, real_request w x m _ _ hS hβ, PMF.bind_map, PMF.map_comp,
      ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun k => ?_)
    have := fun y => ground_eq hS hβ (asked w x m fun z => t (.inl z)) k (pointsOf fun z => t (.inr z)) (y := y)
    simp only [Function.comp, proved]
    revert this
    dsimp only
    generalize val (pointsOf fun z => t (.inr z)) ((O S X M).search ..) = y
    intro h
    cases y with
    | none => exact congrArg PMF.pure (by simp)
    | some y =>
      erw [Option.map_some, Option.elim_some, via_map, Vole.fixed_map, Ask.own, via_via,
        Math.fixed_via _ _ (fun z => t (.inr z)) (fun _ => rfl), fixed_tag, PMF.pure_map, h y rfl]
      exact congrArg PMF.pure (by simp)
  have sim : (world W₀ u E).Pr (Prod.fst <$> (checks w x m).serve T.host ([], [])) ≤ 1 / 2 := (steady hE).one fun t => by
    let s := asked w x m fun z => t (.inl z)
    let g := pointsOf fun z => t (.inr z)
    let A (d : Draw S X M) : Prop := ∃ p ∈ page s d g, val g (S.ground X M s.1.1 p.proof) = (p.plan p.i).1.val
    have e : mean (fixed t (Prod.fst <$> (checks w x m).serve T.host ([], []))) ind = mean drawn fun d => ind (A d) := by
      rw [joined t, checks, serve_seq, Vole.fixed_map, fixed_bind]
      erw [sim_request]
      simp only [mean_map, mean_bind]
      refine congrArg _ (funext fun d => ?_)
      simp only [A]
      cases page s d g with
      | none => exact (mean_pure ..).trans (by simp)
      | some p =>
        erw [Option.map_some, Option.elim_some, serve_map, Vole.fixed_map, Ask.own, serve_via]
        simp only [serve_call, Scheme.Told.host]
        erw [serve_still (fun z => own (call z)), Vole.fixed_map, Math.fixed_via _ _ (fun z => t (.inr z)) (fun _ => rfl), fixed_tag]
        simp [shown]; rfl
    let τ : Plan S ≃ Plan S := .piCongrRight fun _ => ρ.prodCongr (.refl _)
    have f (P) : found X M (τ P) = found X M P :=
      congrArg₂ Option.map rfl (congrArg (List.find? · _) (funext fun i => decide_eq_decide.2 (and_congr_left' (keeps _))))
    have c (P) : chal X M (τ P) = chal X M P := by rw [chal, f, chal]
    have same : (mean drawn fun d => ind (A d)) = mean drawn fun d => ind (A (d.1, τ d.2.1, d.2.2)) := by
      simp only [drawn, mean_bind, mean_map]
      refine congrArg _ (funext fun r => ?_)
      rw [← mean_unif_equiv τ]; simp only [c]
    have apart (d : Draw S X M) : ind (A d) + ind (A (d.1, τ d.2.1, d.2.2)) ≤ 1 := by
      by_cases a : A d
      · rw [ind_neg (p := A (d.1, τ d.2.1, d.2.2)), add_zero]; exact ind_le_one _
        rintro ⟨p', m', e'⟩
        obtain ⟨p, m, e⟩ := a
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 m
        obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 m'
        obtain rfl : y = y' := Option.some.inj (hy.symm.trans ((f _).symm.trans hy'))
        have : (pageAt s (d.1, τ d.2.1, d.2.2) g y.1).proof = (pageAt s d g y.1).proof := by simp only [pageAt, seen, c]; rfl
        rw [this, e] at e'
        exact moves _ (Fin.ext e'.symm)
      · rw [ind_neg a, zero_add]; exact ind_le_one _
    have two := mean_le_one drawn apart
    rw [mean_add, ← same, ← two_mul] at two
    rw [Math.pr_fixed, e]
    have := ENNReal.toReal_mono ENNReal.one_ne_top two
    rw [ENNReal.toReal_mul] at this
    norm_num at this ⊢; linarith
  have := real_serves (W₀ := W₀) (u := u) w x m hE hS hβ hb
  refine le_trans ?_ (le_abs_self _)
  show _ ≤ (world W₀ u E).Pr ((checks w x m).via (S.called ℓ X M W₀ u).proving) - (world W₀ u E).Pr (Prod.fst <$> (checks w x m).serve T.host ([], []))
  linarith
/-- At the code's sizes such a map exists, and both controls lose with chance above 1/4. -/
theorem code_controls (X M : Type) : (∃ ρ : Equiv.Perm (Fin Code.setup.z.den), (∀ t, ρ t ≠ t) ∧ ∀ t, (ρ t).val < Code.setup.z.num ↔ t.val < Code.setup.z.num) ∧
    1 / 4 ≤ 1 / 2 - Code.setup.stuck X M - Code.setup.hiding' X M 0 1 := by
  let r (t : Fin (2 ^ 16)) : Fin (2 ^ 16) := ⟨if t.val % 2 = 0 then t + 1 else t - 1, by split <;> omega⟩
  refine ⟨⟨Function.Involutive.toPerm r fun t => Fin.ext ?_, fun t e => ?_, fun t => ?_⟩, ?_⟩
  · simp only [r]; split_ifs <;> omega
  · have : (if t.val % 2 = 0 then t.val + 1 else t - 1) = t := congrArg Fin.val e
    split_ifs at this <;> omega
  · show (if t.val % 2 = 0 then t.val + 1 else t - 1) < 2 ^ 7 ↔ t.val < 2 ^ 7
    split_ifs <;> omega
  · have b : Code.setup.stuck X M ≤ 1 / 2 ^ 10 := (Code.never_le _ X M rfl rfl rfl Code.shortShare.1 Code.shortShare.2).trans (by gcongr <;> norm_num)
    have k (m : ℕ) : (card (BitVec m) : ℝ) = 2 ^ m := by rw [card_congr BitVec.equivFin.toEquiv]; simp
    rw [hiding', renewing, show (card Code.setup.Seed : ℝ) = _ from k 128,
      show (card Code.setup.z.Salt : ℝ) = _ from k 256]
    try rw [show (card Code.setup.z.D : ℝ) = _ from k 256]
    simp only [prefixes, zero_mul, zero_div, Real.sqrt_zero]
    linarith

/-! ## Pins -/
/-- The games of zero knowledge with tests, on any scheme. -/
theorem game_pins {W : Ideal.World} {K X M V : Type} (C : Scheme W K X M V) (T : C.Told) (E : Env G RG) (E₀) (t : T.τ) (ws) :
    (∀ g, C.proving (RG := RG) (.other g) = call (R := Two (Two W.R RG) C.RZ) (.inl g)) ∧
    (∀ z, C.proving (RG := RG) (.hash z) = call (R := Two (Two W.R RG) C.RZ) (.inr z)) ∧
    (∀ s w, C.proving (RG := RG) (.prove s w) = C.full s >>= fun x => if C.rel x w then own (C.Γ.prove x w) else pure none) ∧
    (∀ s w, T.host (RG := RG) (.prove s w) (t, ws) = C.full s >>= fun x =>
      if C.rel x w then (fun r => (r.1, r.2, ws ++ [w])) <$> own (T.simulate x t) else pure (none, t, ws)) ∧
    (∀ z, T.host (RG := RG) (.hash z) (t, ws) = (·, t, ws) <$> own ((T.query t z).via fun
      | .inl z => call z | .inr p => pure (ws[p.1]?.filter fun w => decide (C.Γ.secret w = p.2)))) ∧
    (∀ B, T.gap E E₀ B = |(Core.beside (Core.beside W.env E) E₀).Pr (B.via C.proving) -
      (Core.beside (Core.beside W.env E) E₀).Pr (Prod.fst <$> B.serve T.host (T.start, []))|) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- The simulator: an empty book passes queries on, the newest page fixes the plan at its digest, and a label under its salt
is tested. A failed test gives the oracle's answer, and a witness with another string does too. -/
theorem simulator_pins (p : S.Page X M) (n) (l : S.Book X M) : (∀ y, Book.query u [] y = call (R := Tested u) (.inl y)) ∧
    (∀ i j, Book.query u [(n, some p)] ⟨grindAt p.v.h i |>.1, j⟩ = Setup.patch u ⟨grindAt p.v.h i |>.1, j⟩ (some (p.plan i))) ∧
    (∀ h i j, h ≠ p.v.h → Book.query u [(n, some p)] ⟨grindAt h i |>.1, j⟩ = call (R := Tested u) (.inl ⟨grindAt h i |>.1, j⟩)) ∧
    (∀ k a j, let b := (labelAt p.σ ((S.whole X M).X.tag fun i j => (p.v.t i j).1) k a).1
      Book.query u ((n, some p) :: l) ⟨b, j⟩ = call (R := Tested u) (.inr (n, S.keyBits (a + p.v.lab k))) >>= fun r =>
        Setup.patch u ⟨b, j⟩ (r.bind fun w => if string p.x.1 w ∘ .inr = a + p.v.lab k then some ((p.unseen (string p.x.1 w)).2.2 k) else none)) ∧
    (∀ σ t k a j, σ ≠ p.σ → Book.query u [(n, some p)] ⟨(labelAt σ t k a).1, j⟩ = call (R := Tested u) (.inl ⟨(labelAt σ t k a).1, j⟩)) ∧
    (∀ (b : S.Hash ℓ X M) a code t, (u.split b fun j => val (Math.join code t) (Setup.patch u ⟨b, j⟩ (some a))) =
      (a, (u.split b fun j => code ⟨b, j⟩).2)) ∧
    (told u W₀).start = [] ∧ (told u W₀).query = Book.query u ∧ (told u W₀).simulate = Book.add (S.blocks ℓ X M u).run := by
  refine ⟨fun _ => rfl, fun i j => ?_, fun h i j e => ?_, fun k a j => ?_, fun σ t k a j e => ?_, fun y a code t => ?_, rfl, rfl, rfl⟩
  · exact congrArg (Setup.patch u _) (by simp [Page.sets, grindAt, rest])
  · exact congrArg (Setup.patch u _) (show _ = none by simp [Page.sets, grindAt, rest, e])
  · intro b
    have : p.guess b = some (a + p.v.lab k) := if_pos ⟨rfl, rfl⟩
    simp only [Book.query, List.findSome?_cons, Option.bind_some, this, Option.map_some]; rfl
  · have : p.guess (labelAt (ℓ := ℓ) σ t k a).1 = none := if_neg fun c => e c.1
    simp only [Book.query, List.findSome?_cons, Option.bind_some, this, Option.map_none]; rfl
  · simp only [Setup.patch, val_map, val_each, val_call, Math.join]
    exact (u.split y).apply_symm_apply (a, (u.split y fun j => code ⟨y, j⟩).2)
omit [Fintype X] in
/-- The terms of the bound. -/
theorem bound_pins (W n : ℝ) : prefixes 4 1 1 = 5 / 8 ∧ S.hiding' X M W n = √(W / card S.Seed) + n * (S.whole X M).faker.stuck +
    2 * (prefixes (card S.z.Sent) W n + prefixes (card S.z.Salt) W n + 3 * prefixes (card S.z.D) W n) :=
  ⟨by rw [prefixes, show (1 : ℝ) * (1 / 4) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num, rfl⟩
end Vrf.Ring.Hide.Witness
