import ThreeXors.Paper.General.Translation.HypothesisOnStrings
import ThreeXors.Paper.General.Translation.Schemes
import ThreeXors.ExplicitGeneralTheorem

/-! # Proof of the general construction

The mathematics is `pads_give_public_keys`, in `ThreeXors.ExplicitGeneralTheorem`. Here its hypothesis and its
conclusions are translated. The constants stay the same, except that a is tripled. -/

namespace ThreeXors.Paper
open Complexity Cryptography
variable {κ c₀ : ℕ}

theorem Parameters.length_eq (p : Parameters κ c₀) (a₀ : ℕ) : p.length a₀ = 2 ^ (a₀ * (Generic.U κ p.j ^ 2 * p.m)) := by
  rw [length, p.U_eq]

/-- **One family of schemes is secure wherever pads, a shallow function and a hard hint problem exist.** -/
theorem general_construction : GeneralConstruction := by
  obtain ⟨κ, c₀, large, ⟨a₀, a, encrypts, obfuscates⟩, inOneSetting, -⟩ := pads_give_public_keys
  have hc₀ : 0 < c₀ := lt_of_lt_of_le (by norm_num) large.2.1
  have long : 0 < a₀ :=
    (settings_exist κ c₀).elim fun s => pos_of_obfuscates obfuscates (s.W, s.j, c₀) ⟨s.large, le_rfl⟩ hc₀
  -- The factor 3 pays for two more bits of security.
  have surplus (p : Parameters κ c₀) (β : ℕ) :
      a * (β + 2 + Generic.U κ p.j ^ 2 * p.m) ≤ 3 * a * (β + p.U ^ 2 * p.m) := by
    have : 0 < p.U ^ 2 * p.m := Nat.mul_pos (by unfold Setting.U; positivity) (hc₀.trans_le p.isScale)
    rw [← p.U_eq]
    nlinarith [Nat.zero_le (a * β)]
  refine ⟨κ, large.1, c₀, a₀, 3 * a, ?encryption, ?obfuscation, fun s => ⟨?polynomial, ?subexponential⟩, ?fits⟩
  case encryption =>
    have told : PTime enc fun p : Parameters κ c₀ => (p.W, p.j, p.m) := PTree.self
    obtain ⟨E, efficient, correct, secure⟩ := encryption_of_encrypts (fun p : Parameters κ c₀ => (p.W, p.j, p.m))
      (h := encrypts) (fun p => ⟨p.large, p.isScale⟩)
      (told.fst.cons (told.snd.fst.cons (told.snd.snd.cons (.const [])))) long (·.length_eq a₀)
    exact ⟨E, efficient, correct, fun p β small hard => secure p β small (hard.on_strings (surplus p β))⟩
  case obfuscation =>
    have told : PTime enc fun p : ObfuscatorParameters κ c₀ => (p.W, p.j, p.m, p.l, p.t) := PTree.self
    obtain ⟨O, efficient, good⟩ := obfuscation_of_obfuscates (fun p : ObfuscatorParameters κ c₀ => (p.W, p.j, p.m))
      (h := obfuscates) (B := (·.length a₀)) (fun p => ⟨p.large, p.isScale⟩)
      (told.fst.cons (told.snd.fst.cons (told.snd.snd.fst.cons (.const [])))) long (·.length_eq a₀)
      told.snd.snd.snd.fst told.snd.snd.snd.snd (·.small)
    refine ⟨O, efficient, fun p => (good p).trans (Law.pr_mono _ fun w => And.imp_right fun secure β hard => ?_)⟩
    exact secure β (hard.on_strings (le_trans (Nat.mul_le_mul_left a (by omega)) (surplus p.toParameters β)))
  case polynomial =>
    exact fun holds => polynomial_conclusions <| (inOneSetting s.W s.j s.large).1 fun q =>
      Setting.HypothesisHolds.on_strings (ℓ := (q * ·)) (above_polynomialSize holds q)
  case subexponential =>
    intro holds
    obtain ⟨r, pos, above⟩ := above_subexponentialSize holds
    exact subexponential_conclusions <| (inOneSetting s.W s.j s.large).2 r pos <|
      Setting.HypothesisHolds.on_strings (ℓ := fun z => 2 ^ (z / r)) above
  case fits =>
    exact fun s z pos => ⟨large.1, exponent_eq κ ▸ (settings_have_room κ c₀ s.W s.j large s.large).1, pos, le_rfl⟩

end ThreeXors.Paper
