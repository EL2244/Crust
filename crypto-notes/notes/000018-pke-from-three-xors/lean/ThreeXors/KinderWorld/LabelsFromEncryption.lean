import ThreeXors.KinderWorld.Hybrids
import Shared.Complexity.Bits.Renaming

/-! # A hard hint problem from noise that hides a secret

This file serves only to show that the assumptions of the kinder world can be met.

The hidden bits are a uniform bit c₀ and a secret s. The string g is an encryption (T, T(s) + E + message) of the selected labels,
which the circuit decrypts with s. Given both labels of every bit, the message is an affine function of s. Such a ciphertext is a
translate of (T, T(s) + E), so it looks uniform and says nothing about c₀. This is the argument of Applebaum, Cash, Peikert and
Sahai for key-dependent messages. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Complexity Cryptography BeyondAlekhnovich

variable {V : Type} [AddCommGroup V] [Module F2 V] [Finite V] [Bits V] [LinearBits V] {h k S : ℕ} {ε : ℝ} {D : Law V}

/-- The selected labels are an affine function of the hidden bits. -/
theorem selected_affine (labels : Fin (h + 1) → F2 → Str k) (τ : F2) (s : Str h) :
    (fun v => labels v ((Fin.cons τ s : Str (h + 1)) v)) = (fun v => labels v ((Fin.cons τ 0 : Str (h + 1)) v)) +
      combine (fun j v => if v = j.succ then labels v 0 + labels v 1 else 0) s := by
  funext v
  rw [Pi.add_apply, combine, Finset.sum_apply]
  refine Fin.cases ?_ (fun j => ?_) v
  · simp [(Fin.succ_ne_zero _).symm]
  · rw [Finset.sum_eq_single j (fun j' _ ne => by simp [ne.symm]) (by simp)]
    simp only [Pi.smul_apply, ite_true, leave_input, Fin.cons_succ, Pi.zero_apply, add_same_left]

/-- An encryption of an affine function of its own key looks uniform. -/
theorem own_key_is_hidden (hides : Pseudorandom (noisySample (Fin h) D) (S + 1) ε) (m₀ : V) (Δ : Fin h → V) :
    Pseudorandom (D.bind fun E => (unif (Str h)).bind fun s => law fun T : Fin h → V => (T, combine T s + E + (m₀ + combine Δ s)))
      S ε := by
  convert pseudorandom_add hides (Δ, m₀) using 1
  simp only [noisySample, Law.bind_map, law_map]
  refine D.bind_congr fun E => Law.bind_congr _ fun s => ?_
  rw [← law_comp (law_add_right Δ)]
  refine law_congr fun T => congrArg (Prod.mk (T + Δ)) ?_
  simp only [combine, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  mod_two

variable (D) (code : (Fin h → V) × V ≃ Str (len ((Fin h → V) × V))) (embed : (Fin (h + 1) → Str k) →ₗ[F2] V)
  (decode : V → Fin (h + 1) → Str k)

/-- The hint problem. The map `decode` is to recover the labels ℓ from E + `embed` ℓ. -/
def encryptedLabels : HintProblem h k where
  codeLength := len ((Fin h → V) × V)
  draw := (unif F2).bind fun τ => D.bind fun E => (unif (Str h)).bind fun s => (unif (Fin h → V)).bind fun T =>
    law fun ℓ => (code (T, combine T s + E + embed ℓ), Fin.cons τ s)
  eval g c := decode (combine (code.symm g).1 (Fin.tail c) + (code.symm g).2)

variable {D code embed decode}

theorem encryptedLabels_hasSize (names : IsRenaming code) {T : ℕ} (small : HasCirc decode T) {s : ℕ}
    (le : T + 2 * (h + 1) * len V ≤ s) : (encryptedLabels D code embed decode).HasSize s := by
  have subtract : HasCirc (fun x : ((Fin h → V) × V) × Str h => combine x.1.1 x.2 + x.1.2) _ :=
    (HasCirc.sum Finset.univ fun j _ => HasCirc.smul (s := 0) (t := 0) (f := fun x : ((Fin h → V) × V) × Str h => x.2 j)
      (g := fun x => x.1.1 j) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))).add (t := 0) IsProj.id.fst.snd.hasCirc
  constructor
  · simp only [encryptedLabels, len_prod, len_fun, Fintype.card_fin]
    nlinarith [Nat.zero_le ((h + 1) * len V)]
  · refine ((small.comp subtract).comp_proj ((names.proj_symm.comp IsProj.id.fst).prodMk IsProj.id.snd.tail)).mono ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    nlinarith [Nat.zero_le (len V)]

/-- In the game, both labels of every bit can be drawn first. -/
theorem encryptedLabels_game (decodes : ∀ E ∈ D.support, ∀ ℓ, decode (E + embed ℓ) = ℓ) :
    (encryptedLabels D code embed decode).game = (unif F2).bind fun τ => (unif (Fin (h + 1) → F2 → Str k)).bind fun labels =>
      (D.bind fun E => (unif (Str h)).bind fun s => law fun T : Fin h → V =>
        (T, combine T s + E + embed fun v => labels v ((Fin.cons τ s : Str (h + 1)) v))).map fun g => ((code g, labels), τ) := by
  have both (c : Str (h + 1)) : unif (Fin (h + 1) → F2 → Str k) = (unif _).bind fun ℓ => (unif _).map (select c ℓ) := by
    simpa only [← unif_fun] using iid_select (unif (Str k)) c
  refine Law.ext' fun φ => Law.ex_congr (unif F2) fun τ => ?_
  refine Eq.trans (D.ex_congr_support fun E drawn => ?_) (Law.ex_comm D (unif _) _)
  refine Eq.trans (Law.ex_congr (unif (Str h)) fun s => ?_) (Law.ex_comm (unif (Str h)) (unif _) _)
  refine Eq.trans (Law.ex_congr (unif (Fin h → V)) fun T => ?_) (Law.ex_comm (unif (Fin h → V)) (unif _) _)
  rw [both (Fin.cons τ s)]
  refine Law.ex_congr (unif _) fun ℓ => Law.ex_congr (unif _) fun other => congrArg φ ?_
  have decrypted : (encryptedLabels D code embed decode).eval (code (T, combine T s + E + embed ℓ)) (Fin.cons τ s) = ℓ := by
    simp only [encryptedLabels, Equiv.symm_apply_apply, Fin.tail_cons, add_assoc, add_same_left, decodes E drawn]
  have selected : (fun v => select (Fin.cons τ s) ℓ other v ((Fin.cons τ s : Str (h + 1)) v)) = ℓ := funext fun _ => ite_eq_left rfl
  rw [decrypted]
  simp only [selected, Fin.cons_zero]
  rfl

theorem encryptedLabels_hard (names : IsRenaming code) (decodes : ∀ E ∈ D.support, ∀ ℓ, decode (E + embed ℓ) = ℓ)
    (hides : Pseudorandom (noisySample (Fin h) D) (S + 1) ε) :
    Unpredictable (encryptedLabels D code embed decode).game S (1 / 2 + ε) := by
  intro A hA
  have uniform (τ : F2) (labels : Fin (h + 1) → F2 → Str k) :
      Pseudorandom (D.bind fun E => (unif (Str h)).bind fun s => law fun T : Fin h → V =>
        (T, combine T s + E + embed fun v => labels v ((Fin.cons τ s : Str (h + 1)) v))) S ε := by
    obtain ⟨m₀, Δ, affine⟩ : ∃ m₀ Δ, ∀ s : Str h, (embed fun v => labels v ((Fin.cons τ s : Str (h + 1)) v)) = m₀ + combine Δ s :=
      ⟨_, _, fun s => by rw [selected_affine, map_add, combine, map_sum]; simp only [map_smul]; rfl⟩
    simpa only [affine] using own_key_is_hidden hides m₀ Δ
  -- Against a uniform g, the attacker is right for one of the two values of c₀.
  have half : ((unif F2).ex fun τ => (unif (Fin (h + 1) → F2 → Str k)).ex fun labels =>
      (unif ((Fin h → V) × V)).pr fun g => A (code g, labels) = τ) = 1 / 2 := by
    have coin (b : F2) : ((unif F2).ex fun τ => if b = τ then 1 else 0) = 1 / 2 := by
      obtain rfl | rfl := zero_or_one b <;> simp [ex_unif_F2]
    simp only [Law.pr_eq, Law.ex_comm (unif F2), coin, Law.ex_const]
  have close := (unif F2).abs_ex_sub_le_const fun τ => (unif (Fin (h + 1) → F2 → Str k)).abs_ex_sub_le_const fun labels =>
    (uniform τ labels).accept (hA.comp_proj (names.proj.prodMk (.const labels))) τ
  rw [encryptedLabels_game decodes, ← half]
  exact sub_le_iff_le_add'.1 (abs_le.1 close).2

end ThreeXors.KinderWorld
