import EvaluationWithoutOT.OneOracle.Efficient

/-! # Running one efficient function after another -/

namespace EvaluationWithoutOT
open Complexity Shared

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ] [Readable β] {O : Oracle} {m : Model}

/-- One oracle machine may run another first. -/
private theorem polyTimeWith_andThen [Readable γ] {F : α → β} {G : α × β → γ} (hF : PolyTimeWith O F)
    (hG : PolyTimeWith O G) : PolyTimeWith O fun x => G (x, F x) :=
  have second : OTime (ext enc fun _ : α => β) (fun p => G (p.1, p.2)) fun _ => O :=
    hG.oTime.pull (fun p : Σ _ : α, β => (p.1, p.2)) (PTime.self.weaken.pair PTime.var)
  Readable.polyTimeWith (hF.oTime.bind (fun x y => G (x, y)) second)

/-- The same holds with advice, if the advice for both machines can be read off one string. -/
private theorem withAdvice_andThen [Readable γ] {F : ℕ × BitString × α → β} {G : ℕ × BitString × α × β → γ}
    (hF : PolyTimeWith O F) (hG : PolyTimeWith O G) {split : BitString → BitString × BitString} (hs : PolyTime split)
    {s : ℕ → ℕ} (advice : ℕ → BitString) (short : ∀ κ, (advice κ).length ≤ s κ) :
    WithAdvice O s fun κ x => G (κ, (split (advice κ)).2, x, F (κ, (split (advice κ)).1, x)) :=
  have first := polyTimeWith_precomp hF (φ := fun x : ℕ × BitString × α => (x.1, (split x.2.1).1, x.2.2)) (by polytime)
  have second := polyTimeWith_precomp hG
    (φ := fun x : (ℕ × BitString × α) × β => (x.1.1, (split x.1.2.1).2, x.1.2.2, x.2)) (by polytime)
  ⟨_, advice, polyTimeWith_andThen first second, fun κ => ⟨short κ, fun _ => rfl⟩⟩

namespace Efficient

theorem of_polyTime {f : α → β} (h : PolyTime f) : Efficient m O fun _ => f :=
  have : PolyTime fun x : ℕ × BitString × α => f x.2.2 := by polytime
  of_uniform ⟨_, fun _ => [], Readable.polyTimeWith this.ptime.oTime, fun _ => ⟨le_rfl, fun _ => rfl⟩⟩ m

/-- An efficient function may use the value of another. -/
theorem andThen [Readable γ] {f : ℕ → α → β} {g : ℕ → α × β → γ} (hf : Efficient m O f) (hg : Efficient m O g) :
    Efficient m O fun κ x => g κ (x, f κ x) := by
  cases m with
  | uniform =>
    obtain ⟨F, a, hF, ha⟩ := hf
    obtain ⟨G, b, hG, hb⟩ := hg
    have noAdvice (κ) : a κ = [] ∧ b κ = [] := by simpa using And.intro (ha κ).1 (hb κ).1
    simp only [fun κ => (ha κ).2, fun κ => (hb κ).2, noAdvice]
    exact withAdvice_andThen hF hG (split := fun _ => ([], [])) (by polytime) (fun _ => []) fun _ => le_rfl
  | nonuniform =>
    obtain ⟨s, hs, F, a, hF, ha⟩ := hf
    obtain ⟨s', hs', G, b, hG, hb⟩ := hg
    have polytime : PolyTime fun s => (ofPrefix (BitString × BitString) s).getD ([], []) := by polytime
    have short (κ) : codeLength (a κ, b κ) ≤ 4 * (s κ + s' κ) + 3 := by
      rw [codeLength_mk]
      linarith [codeLength_bitString (ha κ).1, codeLength_bitString (hb κ).1]
    refine ⟨fun κ => 4 * (s κ + s' κ) + 3, by fun_prop, ?_⟩
    simpa only [fun κ => (ha κ).2, fun κ => (hb κ).2, ofPrefix_encode, Option.getD_some] using
      withAdvice_andThen hF hG polytime (fun κ => encode (a κ, b κ)) short

/-- In the non-uniform model, a short list of strings can be wired in. -/
theorem wired {s : ℕ → ℕ} (hs : PolyBounded s) {w : ℕ → List BitString} (short : ∀ κ, codeLength (w κ) ≤ s κ) :
    Efficient .nonuniform O fun κ (_ : α) => w κ :=
  have : PolyTime fun x : ℕ × BitString × α => (ofPrefix (List BitString) x.2.1).getD [] := by polytime
  ⟨s, hs, _, fun κ => encode (w κ), Readable.polyTimeWith this.ptime.oTime, fun κ => ⟨short κ, fun _ => by simp⟩⟩

end Efficient
end EvaluationWithoutOT
