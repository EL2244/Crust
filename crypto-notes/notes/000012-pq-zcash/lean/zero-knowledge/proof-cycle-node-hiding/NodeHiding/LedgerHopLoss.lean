import NodeHiding.LedgerPremises
import NodeHiding.SpliceBound
/-! The ledger hop with the loss written as a sum -/
open Classical
noncomputable section
namespace NodeHiding
open Reproofs PrunedLedger KeyedHops Hide Finset
open scoped BigOperators
variable {U N Z : ℕ} (P : Params) (S : Scheme ℕ) {H : Hash ℕ} {b : Bool}

def loss {ν} (used : ν → Bool) (f : ν → List ν → ℚ) : List ν → ℚ
  | [] => 0 | K :: T => loss used f T + if used K then f K T else 0
theorem chainS {ν} [Fintype ν] [DecidableEq ν] (hN : 0 < N) {pos} {p : Pg Tag ν} {x₀ : ν → Tag × List ℕ} {Q} (used : ν → Bool) :
    ∀ ks : List ν, (∀ K S, K :: S <:+ ks → K ∉ S ∧ p.Free S K ∧ (p.q H pos S K).Sep K ∧
      (p.q H pos S K).Ok (x₀ K) Q [] ∧ (¬ used K → (p.q H pos S K).NoUse)) →
    game H pos N [] p ≤ game H pos N ks p + loss used (fun K S => redAdv N H pos S K (x₀ K) p + Q / N) ks
  | [], _ => by simp [loss]
  | K :: S, h => by
    obtain ⟨a, b, s, c, d⟩ := h K S (List.suffix_refl _)
    have := chainS hN used S fun K' S' s => h K' S' (s.trans (List.suffix_cons _ _))
    rw [loss]; split <;> rename_i u
    · have := hop hN a b s c; linarith
    · have e : game H pos N S p = game H pos N (K :: S) p := expect_congr rfl fun ρ _ => congrArg KeyedHops.ind (by
        rw [← Mode.run (a := fun _ => keyed H pos (ρ K)) ⟨a, .inl ⟨rfl, fun _ _ => rfl⟩⟩ p b,
          ← Mode.run (a := fun c _ => ρ c) ⟨a, .inr ⟨rfl, fun _ _ => rfl⟩⟩ p b]
        exact Qt.noUse _ (d u))
      linarith

theorem hopS (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (A : PrunedLedger.Adv U) (k : A.EarlyOpen ⟨[], [], [], false⟩) {Q used}
    (o : Counted P S H A b Q Z used) :
    (𝔼 ρ : Nm Z → Fin N, KeyedHops.ind (gameR P S (envR S (om H fun i => ρ ((tbl Z).atom i))) A ⟨[], [], []⟩ ⟨[], []⟩ = b))
      ≤ (gameG P S H Z A).wt N (good b)
        + (loss used (fun K T => redAdv N H keyPos T K (vacant K.1) ((gameG P S H Z A).pg b) + Q / N) (keyList Z)
        + ((List.range Z).map fun j => avg N fun y => (gameG P S H Z A).find H N y (some j)).sum + (2 * Q * Z : ℕ) / N) := by
  obtain ⟨cap, ct, nu⟩ := o
  have d := db_disc H _ fun _ F => UnstoppedGame.early_db (S := S) hP _ k F
  obtain ⟨-, -, o3, o4⟩ := once_same (N := N) (H := H) (b := b) (gameOne H (play' P S A) .init [] []) _ _ (met0 (Z := Z))
  have ky := keyed_of_disc (H := H) (b := b) (once_disc _ _ _ _ _ _ d (fun _ h => h) fun _ h => h) ct
  have a := chainS hN used _ fun K T s => let ⟨a, b, c, d⟩ := ky.hops K T s; ⟨a, b, c, d, nu K T s⟩
  have l := last_le (H := H) (pos := (tbl Z).pos) (b := b) hN _ [] Z _ ky.last
  have p := pre_le (N := N) _ [] [] Z _ (o3 _ (dr_play _ .init [] [] [])) ky.last
  have c : (𝔼 ρ : Nm Z → Fin N, KeyedHops.ind ((play' P S A).run (om H fun i => ρ ((tbl Z).atom i)) = b)) ≤
      KeyedHops.game H (tbl Z).pos N [] _ :=
    Finset.expect_le_expect fun ρ _ => ind_mono fun e => o4 _ nofun (win1_play (ρ := fun c => ρ c) _ .init [] [] []
      ⟨rfl, by simp [St.init], by simp [St.init]⟩ nofun (of_decide_eq_true e) [])
  have st := (gameG_stops _).trans (no_stop hP hN H _ k cap)
  simp only [wt_split, ov, List.map_nil, List.sum_nil] at l p
  simp only [play_eq' hP hS] at c
  rw [KeyedHops.game.eq_1 _ _ _ (keyList Z)] at a
  simp only [gameG, show (tbl Z).pos = keyPos from rfl] at *; linarith

namespace World
variable {Q cap : ℕ} {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td] [Finite St] [Finite X] [Finite Str] [Finite Os]
  [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂] (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)
theorem mean_const {c : ℝ} (h : 0 ≤ c) : w.mean cap (fun _ _ _ => c) ≤ c :=
  Law.E_le _ fun td => Law.E_le _ fun o => by cases o; exacts [h, (Law.E_const ..).le]
theorem mean_loss {ν} (used : ν → Bool) (f : _ → _ → _ → ν → List ν → ℚ) {c : ℝ} : ∀ ks,
    (∀ K T, K :: T <:+ ks → used K → w.mean cap (fun td i F => f td i F K T) ≤ c) →
    w.mean cap (fun td i F => loss used (f td i F) ks) ≤ ks.countP used * c
  | [], _ => by simpa [loss] using w.mean_const le_rfl
  | K :: T, h => by
    have := mean_loss used f T fun K' T' s => h K' T' (s.trans (List.suffix_cons _ _))
    by_cases u : used K
    · have a := h K T (List.suffix_refl _) u
      simp only [loss, u, if_true, Rat.cast_add, mean_add, List.countP_cons, Nat.cast_add, Nat.cast_one]; linarith
    · simpa [loss, u] using this
theorem mean_sum (f : _ → _ → _ → ℕ → ℚ) {c : ℝ} : ∀ n, (∀ j < n, w.mean cap (fun td i F => f td i F j) ≤ c) →
    w.mean cap (fun td i F => (((List.range n).map (f td i F)).sum : ℚ)) ≤ n * c
  | 0, _ => by simpa using w.mean_const le_rfl
  | n + 1, h => by
    have := mean_sum f n fun j l => h j (by omega)
    have a := h n (by omega)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Rat.cast_add,
      mean_add, Nat.cast_add, Nat.cast_one]; linarith

theorem ledU [NeZero N] (hP : P.Ok) (hS : S.Correct) {Q' e e'} (L : w.LedgerU P S N H cap Q' Z e e') (s) :
    let r := fun s (b : Bool) => w.mean cap fun td i F =>
      let r : ℝ := realFixed P S N H (tbl Z).atom ((w.B cap td i F).side P s); if b then r else 1 - r
    r s true + r (!s) false ≤ 1 + 2 * Z * (e + e' + 3 * Q' / N) := by
  intro r
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  have f : ∀ (f : (Nm Z → Fin N) → Bool) (b : Bool), (𝔼 ρ, KeyedHops.ind (f ρ = b)) = if b then 𝔼 ρ, KeyedHops.ind (f ρ) else 1 - 𝔼 ρ, KeyedHops.ind (f ρ) := by
    rintro f (_ | _)
    · rw [if_neg nofun, eq_sub_iff_add_eq, ← expect_add_distrib, ← expect_const (s := (univ : Finset (Nm Z → Fin N))) univ_nonempty (1 : ℚ)]
      exact expect_congr rfl fun ρ _ => by cases f ρ <;> simp [KeyedHops.ind]
    · simp
  have k : ∀ s b, r s b ≤ w.mean cap (fun td i F => (gameG P S H Z ((w.B cap td i F).side P s)).wt N (good b))
        + Z * (e + e' + 3 * Q' / N) := fun s b => by
    obtain ⟨used, hu, c, prf, ow⟩ := L.2 s b
    have q : (0 : ℝ) ≤ Q' / N := by positivity
    have a := w.mean_loss (cap := cap) used (c := e + Q' / N) (fun td i F K T => redAdv N H keyPos T K (vacant K.1)
      ((gameG P S H Z ((w.B cap td i F).side P s)).pg b) + Q' / N) _ fun K T t u => by
        push_cast; rw [mean_add]; exact add_le_add (prf K T t u) (w.mean_const q)
    have g := w.mean_sum _ Z ow
    have d := w.mean_const (cap := cap) (c := (((2 * Q' * Z : ℕ) / N : ℚ) : ℝ)) (by positivity)
    have u := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hu) (add_nonneg L.1 q)
    have v : (((2 * Q' * Z : ℕ) / N : ℚ) : ℝ) = Z * (2 * Q' / N) := by push_cast; ring
    refine (w.mean_mono fun td i F h => le_trans (le_of_eq ?_) (Rat.cast_le.2 (hopS P S hP hS (NeZero.pos N) _
      (side_keeps _ _ _ (c td i F h).1) (c td i F h).2))).trans ?_
    · rw [f]; cases b <;> simp [realFixed, Adv2.side]
    · simp only [Rat.cast_add, mean_add, Adv2.side] at *
      have : (Z : ℝ) * (e + e' + 3 * Q' / N) = Z * (e + Q' / N) + Z * e' + Z * (2 * Q' / N) := by ring
      linarith
  have t := (w.mean_add (cap := cap) _ _).ge.trans ((w.mean_mono fun td i F _ => (by
    simp only [gameG, (once_same (H := H) _ _ _ met0).1]
    exact_mod_cast two_sides (H := H) (Z := Z) P S hP (NeZero.pos N) (w.B cap td i F) s :
      (((gameG P S H Z ((w.B cap td i F).side P s)).wt N (good true) : ℚ) : ℝ)
      + ((gameG P S H Z ((w.B cap td i F).side P (!s))).wt N (good false) : ℚ) ≤ 1)).trans w.mean_one)
  linarith [k s true, k (!s) false]
end World
end NodeHiding
