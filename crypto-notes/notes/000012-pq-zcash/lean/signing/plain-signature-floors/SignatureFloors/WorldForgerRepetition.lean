-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldRepeatedTryDefs
import SignatureFloors.WorldCamouflagePath
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}

lemma rp_monoN : ∀ {t : Early X Y M S} {n n' a : ℕ}, t.Calls n a → n ≤ n' → t.Calls n' a
  | .late _, _, _, _, h, _ => h
  | .query _ _, _, _, _, h, hab => ⟨h.1, fun y => rp_monoN (h.2 y) hab⟩
  | .sign _ _, _, _, _, h, hab => ⟨h.1.trans hab, fun y => rp_monoN (h.2 y) (by omega)⟩
  | @Early.coin _ _ _ _ _ _ _ _, _, _, _, h, hab => fun ω => rp_monoN (h ω) hab

def rpQ : Q X Y Bool → (Bool → Early X Y M S) → Early X Y M S
  | .ret b, k => k b
  | .ask x t, k => .query x fun y => rpQ (t y) k

def rpL (ver : M → S → Q X Y Bool) (ms : List M) (k : Early X Y M S) : Late X Y M S → Early X Y M S
  | .giveup => k
  | .out m s => rpQ (ver m s) fun b => if m ∉ ms ∧ b = true then .late (.out m s) else k
  | .query x a => .query x fun y => rpL ver ms k (a y)
  | .sample _ _ => k
  | @Late.coin _ _ _ _ Ω _ L a => .coin Ω L fun ω => rpL ver ms k (a ω)

def rpE (ver : M → S → Q X Y Bool) (k : List M → Early X Y M S) :
    Early X Y M S → List M → Early X Y M S
  | .late a, ms => rpL ver ms (k ms) a
  | .query x a, ms => .query x fun y => rpE ver k (a y) ms
  | .sign m a, ms => .sign m fun s => rpE ver k (a s) (m :: ms)
  | @Early.coin _ _ _ _ Ω _ L a, ms => .coin Ω L fun ω => rpE ver k (a ω) ms

lemma rpQ_plain {k : Bool → Early X Y M S} (hk : ∀ b, (k b).Plain) : ∀ t : Q X Y Bool, (rpQ t k).Plain
  | .ret b => hk b
  | .ask _ t => fun y => rpQ_plain hk (t y)
lemma rpQ_calls {k : Bool → Early X Y M S} {n b : ℕ} (hk : ∀ r, (k r).Calls n b) :
    ∀ {t : Q X Y Bool} {a : ℕ}, t.Depth a → (rpQ t k).Calls n (a + b)
  | .ret _, _, _ => (hk _).mono (by omega)
  | .ask _ _, _, h => ⟨by have := h.1; omega, fun y =>
      (rpQ_calls hk (h.2 y)).mono (by have := h.1; omega)⟩
lemma rpL_plain (ver : M → S → Q X Y Bool) (ms : List M) {k : Early X Y M S} (hk : k.Plain) :
    ∀ a : Late X Y M S, (rpL ver ms k a).Plain
  | .giveup => hk
  | .out _ _ => rpQ_plain (fun b => by split_ifs; exacts [trivial, hk]) _
  | .query _ a => fun y => rpL_plain ver ms hk (a y)
  | .sample _ _ => hk
  | @Late.coin _ _ _ _ _ _ _ a => fun ω => rpL_plain ver ms hk (a ω)
lemma rpE_plain (ver : M → S → Q X Y Bool) {k : List M → Early X Y M S} (hk : ∀ ms, (k ms).Plain) :
    ∀ (a : Early X Y M S) ms, (rpE ver k a ms).Plain
  | .late a, ms => rpL_plain ver ms (hk ms) a
  | .query _ a, ms => fun y => rpE_plain ver hk (a y) ms
  | .sign _ a, _ => fun s => rpE_plain ver hk (a s) _
  | @Early.coin _ _ _ _ _ _ _ a, ms => fun ω => rpE_plain ver hk (a ω) ms
lemma rpL_calls {ver : M → S → Q X Y Bool} {v n b : ℕ} (hv : ∀ m s, (ver m s).Depth v) (ms : List M)
    {k : Early X Y M S} (hk : k.Calls n b) :
    ∀ {a : Late X Y M S} {T : ℕ}, a.Calls T → (rpL ver ms k a).Calls n (T + v + b)
  | .giveup, _, _ => hk.mono (by omega)
  | .out _ _, _, _ => (rpQ_calls (fun r => by split_ifs; exacts [trivial, hk]) (hv _ _)).mono
      (show v + b ≤ _ by omega)
  | .query _ _, _, h => ⟨by have := h.1; omega, fun y =>
      (rpL_calls hv ms hk (h.2 y)).mono (by have := h.1; omega)⟩
  | .sample _ _, _, _ => hk.mono (by omega)
  | @Late.coin _ _ _ _ _ _ _ _, _, h => fun ω => rpL_calls hv ms hk (h ω)
lemma rpE_calls {ver : M → S → Q X Y Bool} {v n b : ℕ} (hv : ∀ m s, (ver m s).Depth v)
    {k : List M → Early X Y M S} (hk : ∀ ms, (k ms).Calls n b) :
    ∀ {a : Early X Y M S} {N T : ℕ} (ms), a.Calls N T → (rpE ver k a ms).Calls (N + n) (T + v + b)
  | .late _, _, _, ms, h => rp_monoN (rpL_calls hv ms (hk ms) h) (by omega)
  | .query _ _, _, _, ms, h => ⟨by have := h.1; omega, fun y =>
      (rpE_calls hv hk ms (h.2 y)).mono (by have := h.1; omega)⟩
  | .sign _ _, _, _, _, h => ⟨by have := h.1; omega, fun y =>
      rp_monoN (rpE_calls hv hk _ (h.2 y)) (by have := h.1; omega)⟩
  | @Early.coin _ _ _ _ _ _ _ _, _, _, ms, h => fun ω => rpE_calls hv hk ms (h ω)

def rpN (ver : M → S → Q X Y Bool) (a : Early X Y M S) : ℕ → List M → Early X Y M S
  | 0, _ => .late .giveup
  | n + 1, ms => rpE ver (rpN ver a n) a ms

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)
section
variable (sk' : SK) (pk' : PK) (f : X → Y)

lemma rp_nonneg : ∀ (a : Early X Y M S) ms, 0 ≤ sc.winEarly sk' pk' f a ms
  | .late _, _ => sc.winLate_nonneg ..
  | .query x a, ms => rp_nonneg (a (f x)) ms
  | .sign _ _, _ => Law.E_nonneg _ fun _ => rp_nonneg _ _
  | @Early.coin _ _ _ _ _ _ _ _, _ => Law.E_nonneg _ fun _ => rp_nonneg _ _

lemma rpQ_win (k : Bool → Early X Y M S) (ms) : ∀ t : Q X Y Bool,
    sc.winEarly sk' pk' f (rpQ t k) ms = sc.winEarly sk' pk' f (k (t.run f)) ms
  | .ret _ => rfl
  | .ask x t => rpQ_win k ms (t (f x))

lemma rpL_win (ms) (k : Early X Y M S) {c : ℝ} (hc : c ≤ sc.winEarly sk' pk' f k ms) :
    ∀ a : Late X Y M S, a.Plain →
    (1 - c) * sc.winLate pk' ms a f + c ≤ sc.winEarly sk' pk' f (rpL (sc.Ver pk') ms k a) ms
  | .giveup, _ => by simpa [winLate, rpL] using hc
  | .out m s, _ => by
      rw [rpL, rpQ_win]
      split_ifs with h
      · simp only [winEarly, winLate, ind_pos h]; linarith
      · simp only [winLate, ind_neg h]; linarith
  | .query x a, h => rpL_win ms k hc (a (f x)) (h _)
  | .sample _ _, h => h.elim
  | @Late.coin _ _ _ _ _ _ L a, h => by
      refine le_trans (le_of_eq ?_) (L.E_mono fun ω => rpL_win ms k hc (a ω) (h ω))
      simp only [winLate, Law.E_add, Law.E_mul, Law.E_const]

lemma rpE_win (k : List M → Early X Y M S) {c : ℝ} : ∀ (a : Early X Y M S) (N T : ℕ) (ms : List M),
    a.Plain → a.Calls N T →
    (∀ ms' : List M, ms'.length ≤ ms.length + N → c ≤ sc.winEarly sk' pk' f (k ms') ms') →
    (1 - c) * sc.winEarly sk' pk' f a ms + c ≤ sc.winEarly sk' pk' f (rpE (sc.Ver pk') k a ms) ms
  | .late a, _, _, ms, h, _, hc => sc.rpL_win sk' pk' f ms _ (hc ms (by omega)) a h
  | .query x a, _, _, ms, h, h2, hc => rpE_win k (a (f x)) _ _ ms (h _) (h2.2 _) hc
  | .sign m a, N, _, ms, h, h2, hc => by
      refine le_trans (le_of_eq ?_) (sc.coin.E_mono fun r => rpE_win k (a _) _ _ (m :: ms) (h _) (h2.2 _)
        fun ms' hl => hc ms' (by have := h2.1; simp only [List.length_cons] at hl; omega))
      simp only [winEarly, Law.E_add, Law.E_mul, Law.E_const]
  | @Early.coin _ _ _ _ _ _ L a, _, _, ms, h, h2, hc => by
      refine le_trans (le_of_eq ?_) (L.E_mono fun ω => rpE_win k (a ω) _ _ ms (h ω) (h2 ω) hc)
      simp only [winEarly, Law.E_add, Law.E_mul, Law.E_const]

lemma rpN_win (a : Early X Y M S) {N T : ℕ} (h1 : a.Plain) (h2 : a.Calls N T) {p κ : ℝ} (p0 : 0 ≤ p)
    (p1 : p ≤ 1) (hκ : 0 ≤ κ)
    (hw : ∀ ms : List M, p - (ms.length + N) * κ ≤ sc.winEarly sk' pk' f a ms) :
    ∀ (n : ℕ) (ms : List M), 1 - (1 - p) ^ n - n * (ms.length + n * N) * κ
      ≤ sc.winEarly sk' pk' f (rpN (sc.Ver pk') a n ms) ms
  | 0, _ => by simp [rpN, winEarly, winLate]
  | n + 1, ms => by
      have hp : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) _
      have hE : 0 ≤ n * (ms.length + N + n * N) * κ := by positivity
      have he : 0 ≤ (ms.length + N) * κ := by positivity
      have hn : 0 ≤ n * N * κ := by positivity
      refine le_trans ?_ (sc.rpE_win sk' pk' f _
        (c := max (1 - (1 - p) ^ n - n * (ms.length + N + n * N) * κ) 0) a N T ms h1 h2
        fun ms' hl => max_le (le_trans ?_ (rpN_win a h1 h2 p0 p1 hκ hw n ms')) (sc.rp_nonneg ..))
      · have c0 := le_max_right (1 - (1 - p) ^ n - n * (ms.length + N + n * N) * κ) 0
        have c1 := le_max_left (1 - (1 - p) ^ n - n * (ms.length + N + n * N) * κ) 0
        have c2 : max (1 - (1 - p) ^ n - n * (ms.length + N + n * N) * κ) 0 ≤ 1 :=
          max_le (by linarith) zero_le_one
        generalize max (1 - (1 - p) ^ n - n * (ms.length + N + n * N) * κ) 0 = c at *
        have a1 := mul_le_mul_of_nonneg_left (hw ms) (sub_nonneg.2 c2)
        have a2 := mul_le_mul_of_nonneg_left c1 (sub_nonneg.2 p1)
        have a3 := mul_nonneg c0 he
        have a4 := mul_nonneg p0 hE
        rw [pow_succ]; push_cast; linarith
      · have : (ms'.length : ℝ) ≤ ms.length + N := by exact_mod_cast hl
        gcongr
end

theorem rep : sc.Rep := by
  intro I _ LI A p Q0 qS v N T n κ hb hκ hA hp hw
  refine ⟨fun k => rpN (sc.Ver k) (.coin I LI fun i => A i k) n [], fun k => ?_, ?_⟩
  · have : ∀ n ms, (rpN (sc.Ver k) (.coin I LI fun i => A i k) n ms).Plain ∧
        (rpN (sc.Ver k) (.coin I LI fun i => A i k) n ms).Calls (n * N) (n * (T + v)) := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨trivial, trivial⟩
      | succ n ih =>
        refine fun ms => ⟨rpE_plain _ (fun ms => (ih ms).1) _ _, ?_⟩
        rw [show (n + 1) * N = N + n * N by ring, show (n + 1) * (T + v) = T + v + n * (T + v) by ring]
        exact rpE_calls (hb.ver k) (fun ms => (ih ms).2) ms (a := .coin I LI fun i => A i k)
          fun i => (hA i k).2
    exact this n []
  · refine le_trans (le_of_eq ?_) (Law.E_mono _ fun r0 => Law.E_mono _ fun f =>
      sc.rpN_win (sc.sk r0 f) (sc.pk r0 f) f (.coin I LI fun i => A i (sc.pk r0 f)) (N := N) (T := T)
        (fun i => (hA i _).1) (fun i => (hA i _).2) (p := LI.E fun i => p i r0 f)
        (LI.E_nonneg fun i => (hp i r0 f).1) (LI.E_le fun i => (hp i r0 f).2) hκ
        (fun ms => le_trans (le_of_eq ?_) (LI.E_mono fun i => hw i r0 f ms)) n [])
    · simp only [EW, Law.E_sub, Law.E_const, List.length_nil, Nat.cast_zero, zero_add]
    · simp only [Law.E_sub, Law.E_const]

theorem lCodeScaledK [Tilt R0 X Y] {pa : Par} (h : sc.Hyp pa) : sc.LCodeScaledK pa := by
  intro s c a ha ha1
  obtain ⟨cd, xx, a1, a2, a3, a4, a5, a6, a7⟩ := Scheme.lCodeScaled h s c a ha ha1
  exact ⟨cd, xx, a1, a2, a3, a4, a5, a6, fun ω => (a7 ω).trans_eq (by ring)⟩
end Scheme
end PlainSigFloors
