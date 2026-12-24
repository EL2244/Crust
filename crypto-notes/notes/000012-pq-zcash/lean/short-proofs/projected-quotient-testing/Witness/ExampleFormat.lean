import Statements
import StaggeredStatements
import OracleBinding
/-! A format for the running example whose grinding is 0, 5, 3 and 20 bits, the size of its answers, and the non-interactive bounds at it. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
namespace ProjQuotientTest.Witness
open PolyMultLevels (Pr Proto IsGenerator Query Prog Log Accepts Chain Path descent)

/-- Every message of a finite type is the value of some number. -/
noncomputable def parse (M : Type) [Finite M] (n : ℕ) : Option M :=
  if h : n < Nat.card M then some ((Finite.equivFin M).symm ⟨n, h⟩) else none

lemma parse_onto {M : Type} [Finite M] (m : M) : ∃ n, parse M n = some m :=
  ⟨Finite.equivFin M m, by simp [parse]⟩

/-- `g` bits of grinding, then the challenge. -/
def grind {Ch : Type} (g : ℕ) (a : Fin (2 ^ 20) × Ch) : Option Ch := if a.1.1 < 2 ^ (20 - g) then some a.2 else none

lemma Pr_mem {α : Type} [Fintype α] (T : Finset α) : Pr (fun b => b ∈ T) = #T / Fintype.card α := by simp [Pr]

lemma grind_prob {A Rest Ch : Type} [Fintype A] [Fintype Rest] [Fintype Ch] [Nonempty A] {g : ℕ} (hg : g ≤ 20)
    (e : A ≃ Rest × Fin (2 ^ 20) × Ch) (c : Ch) :
    Pr (fun a => grind g (e a).2 = some c) = ((1 / 2 ^ g : ℝ≥0) : ℝ) / Fintype.card Ch := by
  have : Nonempty Rest := ⟨(e (Classical.arbitrary A)).1⟩
  have hc : (0 : ℝ) < Fintype.card Ch := by exact_mod_cast Fintype.card_pos_iff.2 ⟨c⟩
  have hr : (0 : ℝ) < Fintype.card Rest := by exact_mod_cast Fintype.card_pos
  rw [PolyMultLevels.Pr_equiv e fun b => grind g b.2 = some c, PolyMultLevels.Pr_prod]
  have : Pr (fun b : Fin (2 ^ 20) × Ch => grind g b = some c) = ((1 / 2 ^ g : ℝ≥0) : ℝ) / Fintype.card Ch := by
    let T : Finset (Fin (2 ^ 20) × Ch) := ({i : Fin (2 ^ 20) | i.1 < 2 ^ (20 - g)} : Finset _) ×ˢ {c}
    have k : Pr (fun b : Fin (2 ^ 20) × Ch => grind g b = some c) = #T / Fintype.card (Fin (2 ^ 20) × Ch) := by
      rw [PolyMultLevels.Pr_congr (F := fun b => b ∈ T) fun ⟨i, x⟩ => by
        by_cases h : i.1 < 2 ^ (20 - g) <;> simp [grind, h, T, @eq_comm _ c]]
      exact Pr_mem T
    rw [k, show (#T : ℝ) = 2 ^ (20 - g) by
      rw [card_product, card_singleton, mul_one, Fin.card_filter_val_lt,
        min_eq_right (Nat.pow_le_pow_right two_pos (by omega))]; push_cast; rfl, Fintype.card_prod, Fintype.card_fin]
    have : (2 : ℝ) ^ 20 = 2 ^ (20 - g) * 2 ^ g := by rw [← pow_add]; congr 1; omega
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, this]
    push_cast; field_simp
  simp only [this, sum_const, card_univ, nsmul_eq_mul]
  field_simp

variable {B F Ω Lab : Type} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype F] [Fintype Ω] [Fintype Lab]
  (Dom : Finset B) (R : Ω → Type) [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] (Zs : Finset F) (N : ℕ)

abbrev Proj (t : Ω × Zs) : Type :=
  (R t.1 × OpenMod B 18 t.2.1) × ((∅ : Finset (Fin 211)) → B) →ₗ[B] Fin 1 → B

/-- A way to read `N` symbols as a projection, whatever the sample and the fold challenge. -/
abbrev Reading : Type := ∀ t, (Fin N → B) ≃ Proj (B := B) R Zs t

/-- The further bits of an answer: 20 bits for grinding and one value for each kind of challenge, with `N` symbols
for the projection. -/
abbrev Ext (Ω : Type) : Type := Fin (2 ^ 20) × Ω × Zs × (Fin N → B) × (Fin 13 → Dom)

noncomputable abbrev clearEx := clear (R := R) B 413 1 (∅ : Finset (Fin 211))
  (fun t : Σ t : (Claim F (Fin 211) × degreeLT F 23) × Zs, OpenMod B 18 t.2.1 => OpenMod B 18 t.1.2.1)
  (fun _ _ => openRound B 18 23 Zs 3) (1 / 2 ^ 128) (1 / 2 ^ 125) (1 / 2 ^ 108) (Fin 13 → Dom)

variable {N} in
/-- A string is two message slots and a nonce. -/
noncomputable def fmt (rd : Reading (B := B) R Zs N) : (clearEx Dom R Zs).Format (ℕ × ℕ × ℕ) (Lab × Ext Dom Zs N Ω) :=
  (fun a => grind 0 (a.2.1, a.2.2.1), fun o =>
  (fun s => parse _ s.1, fun _ => (fun s => parse _ s.2.1, fun _ =>
  (fun a => grind 5 (a.2.1, a.2.2.2.1), fun ζ =>
  (fun s => parse _ s.1, fun _ =>
  (fun a => grind 3 (a.2.1, rd (o, ζ) a.2.2.2.2.1), fun _ =>
  (fun s => parse _ s.1, fun _ =>
  (fun a => grind 20 (a.2.1, a.2.2.2.2.2), fun _ => ()))))))))

variable {N} in
theorem fmt_ground [Nonempty Lab] [Nonempty Ω] [Nonempty Zs] [Nonempty Dom] (rd : Reading (B := B) R Zs N)
    (hZ : ((23 - 1 + 3 : ℕ) : ℝ) / #Zs ≤ 1 / 2 ^ 123) :
    Proto.Ground (1 / 2 ^ 128) _ (fmt (Lab := Lab) Dom R Zs rd) := by
  refine ⟨⟨1 / 2 ^ 0, by push_cast; norm_num, fun c => ?_⟩, fun o m h => ⟨⟨1 / 2 ^ 5, ?_, fun c => ?_⟩, fun ζ v =>
    ⟨⟨1 / 2 ^ 3, by push_cast; norm_num, fun c => ?_⟩, fun γ g =>
      ⟨⟨1 / 2 ^ 20, by push_cast; norm_num, fun c => ?_⟩, fun _ => trivial⟩⟩⟩⟩
  · exact (grind_prob (Rest := Lab × Zs × (Fin N → B) × (Fin 13 → Dom)) (by norm_num)
      ⟨fun a : Lab × Ext Dom Zs N Ω => ((a.1, a.2.2.2), a.2.1, a.2.2.1), fun b => (b.1.1, b.2.1, b.2.2, b.1.2),
        fun _ => rfl, fun _ => rfl⟩ c).le
  · push_cast at hZ ⊢; linarith
  · exact (grind_prob (Rest := Lab × Ω × (Fin N → B) × (Fin 13 → Dom)) (by norm_num)
      ⟨fun a : Lab × Ext Dom Zs N Ω => ((a.1, a.2.2.1, a.2.2.2.2), a.2.1, a.2.2.2.1),
        fun b => (b.1.1, b.2.1, b.1.2.1, b.2.2, b.1.2.2), fun _ => rfl, fun _ => rfl⟩ c).le
  · exact (grind_prob (Rest := Lab × Ω × Zs × (Fin 13 → Dom)) (by norm_num)
      ⟨fun a : Lab × Ext Dom Zs N Ω => ((a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.2), a.2.1, rd (o, ζ) a.2.2.2.2.1),
        fun b => (b.1.1, b.2.1, b.1.2.1, b.1.2.2.1, (rd (o, ζ)).symm b.2.2, b.1.2.2.2),
        fun _ => by simp, fun _ => by simp⟩ c).le
  · exact (grind_prob (Rest := Lab × Ω × Zs × (Fin N → B)) (by norm_num)
      ⟨fun a : Lab × Ext Dom Zs N Ω => ((a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1), a.2.1, a.2.2.2.2.2),
        fun b => (b.1.1, b.2.1, b.1.2.1, b.1.2.2.1, b.1.2.2.2, b.2.2), fun _ => rfl, fun _ => rfl⟩ c).le

/-- The running example, non-interactive: `n / 2^128 + 3 n² / 2^257`. -/
theorem example_noninteractive [Inhabited B] [Nonempty Ω] {ψ : ∀ o, Fin 211 → R o} (hB : Fintype.card B = 2 ^ 32)
    (hF : finrank B F = 4) (hn : #Dom = 230685) (h : Example (F := F) (Dom := Dom) ψ) (hL : Fintype.card Lab = 2 ^ 256)
    (rd : Reading (B := B) R ({ζ : F | IsGenerator B ζ} : Finset F) N)
    {Inp : Type} [Fintype Inp] (path : Dom → List Bool) (tag : Inp → Query (Fin 211 → B) Lab (ℕ × ℕ × ℕ)) {n : ℕ}
    {adv : Prog Inp (Lab × Ext Dom ({ζ : F | IsGenerator B ζ} : Finset F) N Ω)} (ha : adv.Bound n) :
    let E := openEnds (W := Fin 211) B 18 23 ({ζ : F | IsGenerator B ζ} : Finset F)
    Pr (fun H : Inp → Lab × Ext Dom ({ζ : F | IsGenerator B ζ} : Finset F) N Ω =>
      let log := adv.run tag H []
      ∃ root tr, Accepts log ⟨_, fmt Dom R _ rd⟩ path (fun tr => Set.range tr.q)
          (fun tr U => (state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).accepts univ (Set.range tr.q)) root tr ∧
        ¬ ∃ w ∈ (state Subtype.val (descent log path root) ψ E tr.v tr.st tr.γ tr.g).extract 729
          (readPart (monomials B 18) 23), Opens 23 tr.st w) ≤ n / 2 ^ 128 + 3 * n ^ 2 / 2 ^ 257 := by
  have : Nonempty Dom := (card_pos.1 (by omega)).to_subtype
  have : Nonempty Lab := Fintype.card_pos_iff.1 (by omega)
  have g := gen_card (B := B) (K := F)
  rw [hB, hF] at g
  have : Nonempty ({ζ : F | IsGenerator B ζ} : Finset F) := (card_pos.1 (by omega)).to_subtype
  refine (compiled_noninteractive h.1 (fmt Dom R _ rd) (fmt_ground Dom R _ rd h.2.1) path tag ha).trans_eq ?_
  rw [hL, pow_succ' (2 : ℝ) 256, Nat.cast_pow, Nat.cast_ofNat]; ring

/-- Binding at the running example, non-interactive, for any law of samples that names with its errors. -/
theorem example_bound [Inhabited B] [Nonempty Ω] {ψ : ∀ o, Fin 211 → R o} (hB : Fintype.card B = 2 ^ 32)
    (hF : finrank B F = 4) (hn : #Dom = 230685) (hg : ∀ o, Gap B (R o) 2)
    (h1 : ∀ U : Dom → Fin 211 → B, Names 413 Subtype.val U ψ 1 729 174 3 4 ∅ (1 / 2 ^ 128) (1 / 2 ^ 125))
    (hL : Fintype.card Lab = 2 ^ 256) (rd : Reading (B := B) R ({ζ : F | IsGenerator B ζ} : Finset F) N) :
    ∃ G : (Dom → Fin 211 → B) → ∀ o, R o → Fin 211 × Fin 18 → B[X],
      ∀ (path : Dom → List Bool) (Inp : Type) [Fintype Inp] (tag : Inp → Query (Fin 211 → B) Lab (ℕ × ℕ × ℕ)) (n : ℕ)
        (adv : Prog Inp (Lab × Ext Dom ({ζ : F | IsGenerator B ζ} : Finset F) N Ω)), adv.Bound n →
      Pr (fun O : Inp → Lab × Ext Dom ({ζ : F | IsGenerator B ζ} : Finset F) N Ω =>
        let log := adv.run tag O []
        ∃ root tr, Accepts log ⟨_, fmt Dom R _ rd⟩ path (fun tr => Set.range tr.q)
            (fun tr U => (state Subtype.val U ψ (openEnds B 18 23 _) tr.v tr.st tr.γ tr.g).accepts univ
              (Set.range tr.q)) root tr ∧
          ¬ Bound ψ 23 (descent log path root) tr.v tr.st (G (descent log path root) tr.o tr.v)) ≤
        n / 2 ^ 128 + 3 * n ^ 2 / 2 ^ 257 := by
  have : Nonempty Dom := (card_pos.1 (by omega)).to_subtype
  have : Nonempty Lab := Fintype.card_pos_iff.1 (by omega)
  have g := gen_card (B := B) (K := F)
  rw [hB, hF] at g
  have : Nonempty ({ζ : F | IsGenerator B ζ} : Finset F) := (card_pos.1 (by omega)).to_subtype
  obtain ⟨G, h⟩ := binding_noninteractive (r := 174) (pts := fun x : Fin 13 → Dom => Set.range x) rfl
    (fun ζ h => (mem_filter.1 h).2) (by omega) hg (fun U => hF ▸ (h1 U).mono (by norm_num) (by norm_num))
    (fun T hT => (Row.independent (Row.sound_all group0_ok _ List.mem_cons_self) (t := 13) (hn ▸ rfl) T hT).trans
      (by norm_num [dy])) (show 23 - 1 + 3 < #{ξ : F | IsGenerator B ξ} by omega) (by norm_num) (by norm_num)
    (fmt Dom R _ rd) (fmt_ground (Lab := Lab) Dom R _ rd (zeta_le hB hF))
  refine ⟨G, fun path Inp _ tag n adv ha => (h path Inp tag n adv ha).trans_eq ?_⟩
  rw [hL, pow_succ' (2 : ℝ) 256, Nat.cast_pow, Nat.cast_ofNat]; ring

lemma grind_zero {Ch : Type} (g : ℕ) (c : Ch) : grind g (0, c) = some c := if_pos (Nat.two_pow_pos _)
lemma bind_of {α β : Type*} {o : Option α} {a : α} {k : α → Option β} {r : Option β} (h : o = some a) (h' : k a = r) :
    o.bind k = r := h ▸ h'
lemma map_of {α β : Type*} {o : Option α} {a : α} {f : α → β} (h : o = some a) : o.map f = some (f a) := h ▸ rfl

variable {N} in
omit [Fintype Lab] in
/-- The verifier accepts an honest opening: 24 different queries, answered with any labels `l 0` to `l 23`, commit to
the zero table, answer the sample with 0 and open to 0. -/
theorem format_accepts [Inhabited B] [Nonempty Ω] [Nonempty Zs] [Nonempty Dom] (ψ : ∀ o, Fin 211 → R o)
    (rd : Reading (B := B) R Zs N) (path : Dom → List Bool) (hp : ∀ x, (path x).length = 18) (y : Fin 211 → F) (χ : F)
    (l : ℕ → Lab) : ∃ log : Log (Fin 211 → B) Lab (Ext Dom Zs N Ω) (ℕ × ℕ × ℕ),
      (log.map (·.1)).Nodup ∧ log.map (·.2.1) = (List.range 24).map l ∧
      ∃ root tr, Accepts log ⟨_, fmt Dom R Zs rd⟩ path (fun tr => Set.range tr.q)
        (fun tr U => (state Subtype.val U ψ (openEnds B 18 23 Zs) tr.v tr.st tr.γ tr.g).accepts univ
          (Set.range tr.q)) root tr ∧ descent log path root = 0 ∧ tr.v = 0 ∧ tr.st = (y, χ, 0) := by
  obtain ⟨o⟩ := ‹Nonempty Ω›; obtain ⟨ζ⟩ := ‹Nonempty Zs›; obtain ⟨x⟩ := ‹Nonempty Dom›
  obtain ⟨n₁, h₁⟩ := parse_onto ((0, y, χ, 0) : R o × Claim F (Fin 211))
  obtain ⟨n₂, h₂⟩ := parse_onto (0 : degreeLT F 23)
  obtain ⟨n₃, h₃⟩ := parse_onto (0 : OpenMod B 18 ζ.1)
  obtain ⟨n₄, h₄⟩ := parse_onto (0 : Fin 1 → degreeLT B 413)
  let a (i : ℕ) : Lab × Ext Dom Zs N Ω := (l i, 0, o, ζ, 0, fun _ => x)
  let log : Log (Fin 211 → B) Lab (Ext Dom Zs N Ω) (ℕ × ℕ × ℕ) :=
    (List.range 18).map (fun d => (.node d (l (d + 1)) (l (d + 1)), a d)) ++ [(.leaf 0, a 18), (.init, a 19),
      (.first (l 19) (l 0) (0, 0, 0), a 20), (.chain 1 (l 20) (n₁, n₂, 0), a 21), (.chain 2 (l 21) (n₃, 0, 0), a 22),
      (.chain 3 (l 22) (n₄, 0, 0), a 23)]
  have c₁ := Chain.first (log := log) (start := ⟨_, fmt Dom R Zs rd⟩) (root := l 0) (s := (0, 0, 0)) (a₀ := a 19)
    (a := a 20) (by simp [log]) (by simp [log, a]) (map_of (grind_zero 0 o))
  have c₂ := c₁.chain (s := (n₁, n₂, 0)) (a := a 21) (by simp [log, a])
    (bind_of h₁ (bind_of h₂ (map_of (grind_zero 5 ζ))))
  have c₃ := c₂.chain (s := (n₃, 0, 0)) (a := a 22) (by simp [log, a])
    (bind_of h₃ (map_of (grind_zero 3 (rd (o, ζ) 0))))
  have c₄ := c₃.chain (s := (n₄, 0, 0)) (a := a 23) (by simp [log, a])
    (bind_of h₄ (map_of (grind_zero 20 fun _ : Fin 13 => x)))
  have P : ∀ (p : List Bool) (d : ℕ), d + p.length = 18 → Path log d (l d) p 0 := by
    intro p
    induction p with
    | nil => exact fun d h => (show 18 = d by simpa using h.symm) ▸ .leaf (a := a 18) (by simp [log])
    | cons b p ih =>
      refine fun d h => .node (a := a d) (l := l (d + 1)) (r := l (d + 1))
        (List.mem_append_left _ (List.mem_map_of_mem ?_)) ?_
      · rw [List.length_cons] at h; exact List.mem_range.2 (by omega)
      · rw [Bool.cond_self]; exact ih _ (by rw [List.length_cons] at h; omega)
  have Z {d m p c} (h : Path log d m p c) : c = 0 := by
    induction h with
    | leaf h => simp [log] at h; exact h.1
    | node _ _ ih => exact ih
  refine ⟨log, by simp [log, List.range_succ], rfl, l 0, _, ⟨⟨_, _, c₄⟩, fun _ => 0, fun z _ => P _ _ (by simp [hp]),
    ⟨?_, ?_⟩, fun z _ => ⟨z, mem_univ _, mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, rfl⟩⟩, funext fun z => ?_, rfl, rfl⟩
  · simp
  · simp
  · have : word (Subtype.val : Dom → B) (fun _ => 0) ∅ (fun i => (ψ o i, (openEnds B 18 23 Zs).ψ
        ⟨(((y, χ, 0), 0), ζ), 0⟩ i)) (0, (openEnds B 18 23 Zs).v ⟨(((y, χ, 0), 0), ζ), 0⟩) z = 0 :=
      Prod.ext (by
        show inv _ (defect _ 0 _) = 0
        simp [defect_apply]) rfl
    rw [this]; simp
  · have h : ∃ c, Path log 0 (l 0) (path z) c := ⟨_, P _ _ (by simp [hp])⟩
    exact (dif_pos h).trans (Z h.choose_spec)

omit [Fintype Ω] [∀ o, Module B[X] (R o)] [∀ o, IsScalarTower B B[X] (R o)] in
/-- A projection is `e + 72` symbols. -/
lemma reading_exists {e : ℕ} (hF : finrank B F = 4) (he : ∀ o, finrank B (R o) = e) :
    Nonempty (Reading (B := B) R Zs (e + 72)) := by
  refine ⟨fun t => (LinearEquiv.ofFinrankEq (R := B) _ _ ?_).toEquiv⟩
  have hm := monic_X_pow_sub_C t.2.1 (show 18 ≠ 0 by norm_num)
  have k : finrank B (OpenMod B 18 t.2.1) = 72 := by
    rw [← (AEval.of B _ (AdjoinRoot.root (X ^ 18 - C t.2.1))).finrank_eq,
      ← finrank_mul_finrank B F, hF, (AdjoinRoot.powerBasis' hm).finrank, AdjoinRoot.powerBasis'_dim,
      natDegree_X_pow_sub_C]
  simp [finrank_linearMap, he, k]

omit [Fintype Ω] in
lemma ext_card {a : ℕ} (hB : Fintype.card B = 2 ^ 32) (hF : finrank B F = 4) (hn : #Dom = 230685)
    (hΩ : Nat.card Ω ≤ 2 ^ a) : Nat.card (Ext Dom Zs N Ω) ≤ 2 ^ (a + 32 * N + 382) := by
  have z : Nat.card Zs ≤ 2 ^ 128 := by
    rw [Nat.card_eq_finsetCard]
    refine (card_le_univ _).trans_eq ?_
    rw [Module.card_eq_pow_finrank (K := B), hB, hF, ← pow_mul]
  have p : Nat.card (Fin N → B) = 2 ^ (32 * N) := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, hB, ← pow_mul]
  have q : Nat.card (Fin 13 → Dom) ≤ 2 ^ 234 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_finsetCard, hn]; norm_num
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fin, p,
    show a + 32 * N + 382 = 20 + (a + (128 + (32 * N + 234))) by omega, pow_add, pow_add, pow_add, pow_add]
  gcongr

variable {K : Type} [Field K] [Algebra B K] [Fintype K]

/-- The 73 short samples meet the hypotheses of `example_noninteractive` and `example_bound` at 364 symbols, and the
further bits of an answer are at most 30,280. -/
theorem format_short (hB : Fintype.card B = 2 ^ 32) (hF : finrank B F = 4) (hn : #Dom = 230685)
    (hK : finrank B K = 4) (𝒮 : Short B K (Fin 211) 73 211) (hc : 𝒮.Classes) (hu : 𝒮.Unpacked)
    (hs : ∀ l, #(𝒮.A l) = 58040098 * 2 ^ 96) :
    Example (F := F) (Dom := Dom) 𝒮.psi ∧ Nonempty 𝒮.Coins ∧ (∀ o, Gap B (𝒮.Mod o) 2) ∧
      (∀ U : Dom → Fin 211 → B, Names 413 Subtype.val U 𝒮.psi 1 729 174 3 4 ∅ (1 / 2 ^ 128) (1 / 2 ^ 125)) ∧
      Nonempty (Reading (B := B) 𝒮.Mod Zs 364) ∧ Nat.card (Ext Dom Zs 364 𝒮.Coins) ≤ 2 ^ 30280 := by
  refine ⟨running_example_short hB hF hn hK 𝒮 hc hu hs, ⟨fun l => (⟨_, (𝒮.ne l).choose_spec⟩, 0)⟩, fun o => (𝒮.gap o).mono (by omega), fun U =>
    (Row.unpacked (Row.sound_all group0_ok _ List.mem_cons_self) hB (by simp [hn]) ∅ hK 𝒮 rfl (by norm_num) hc hu
      (by simp only [hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, le_refl])
      (by simp only [hs, prod_const, card_univ, Fintype.card_fin, le_refl])).mono (by norm_num [dy]) (by norm_num [dy]),
    reading_exists _ Zs (e := 292) hF fun o => ?_, ext_card Dom Zs 364 (a := 250 * 73) hB hF hn ?_⟩
  · rw [← (AEval.of B (Fin 73 → K) _).finrank_eq, ← finrank_mul_finrank B K, hK]; simp
  · have k (l) : Nat.card (𝒮.A l × K) ≤ 2 ^ 250 := by
      rw [Nat.card_prod, Nat.card_eq_finsetCard, hs, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := B),
        hB, hK]
      norm_num
    rw [Nat.card_pi, pow_mul]
    exact (prod_le_pow_card _ _ _ fun l _ => k l).trans_eq (by rw [card_univ, Fintype.card_fin])

/-- The long sample meets them at 426 symbols, and the further bits of an answer are at most 36,670. -/
theorem format_long (hB : Fintype.card B = 2 ^ 32) (hF : finrank B F = 4) (hn : #Dom = 230685)
    (hK : finrank B K = 354) :
    let Ω := ({ξ | IsGenerator B ξ} : Finset K) × K
    let R := fun o : Ω => AEval B K o.1.1
    Example (F := F) (Dom := Dom) (R := R) (fun o (i : Fin 211) => AEval.of B K o.1.1 (o.2 ^ (i : ℕ))) ∧
      Nonempty Ω ∧ (∀ o, Gap B (R o) 2) ∧
      (∀ U : Dom → Fin 211 → B, Names (R := R) 413 Subtype.val U (fun o (i : Fin 211) => AEval.of B K o.1.1 (o.2 ^ (i : ℕ)))
        1 729 174 3 4 ∅ (1 / 2 ^ 128) (1 / 2 ^ 125)) ∧
      Nonempty (Reading (B := B) R Zs 426) ∧ Nat.card (Ext Dom Zs 426 Ω) ≤ 2 ^ 36670 := by
  have g := gen_card (B := B) (K := K)
  refine ⟨running_example_long hB hF hn hK, ?_, fun o => (gap_field (mem_filter.1 o.1.2).2).mono (by omega), fun U => ?_,
    reading_exists _ Zs (e := 354) hF fun o => (AEval.of B K _).finrank_eq.symm.trans hK,
    ext_card Dom Zs 426 (a := 32 * 354 + 32 * 354) hB hF hn ?_⟩
  · refine ⟨⟨Classical.choice (card_pos.1 (Nat.pos_of_ne_zero fun h => ?_)).to_subtype, 0⟩⟩
    rw [h, hB, hK, zero_add] at g
    exact absurd g (by decide +kernel)
  · suffices h : Names (R := fun o : ({ξ | IsGenerator B ξ} : Finset K) × K => AEval B K o.1.1) 413 Subtype.val U
        (fun o (i : Fin 211) => AEval.of B K o.1.1 (o.2 ^ (i : ℕ))) 1 729 174 3 4 ∅ (dy (1, 128)) (dy (1, 125)) from
      h.mono (by norm_num [dy]) (by norm_num [dy])
    obtain ⟨f, h1, h2, -⟩ :=
      Row.sound_all group0_ok _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine (long_sample (n := 230685) (r := 174) (s := 1) ∅ (by simp [hn]) f.hA f.hc' (by omega)
      (fun ξ h => (mem_filter.1 h).2) (by positivity) delta_pow f.h1 f.h2).mono ?_ (hB ▸ h2)
    rw [Module.card_eq_pow_finrank (K := B) (V := K), Nat.cast_pow]
    rw [hB, hK] at g ⊢
    exact le_trans (le_add_of_nonneg_right (by positivity)) (h1.2 _ g)
  · have hc : Fintype.card K = 2 ^ (32 * 354) := by rw [Module.card_eq_pow_finrank (K := B), hB, hK, ← pow_mul]
    rw [Nat.card_prod, Nat.card_eq_finsetCard, Nat.card_eq_fintype_card, pow_add, ← hc]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
end ProjQuotientTest.Witness
