import Reproof.ProtocolCube
/-! Message i reads only the challenges below i. -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs.Protocol.Setup
open Pad
variable {K F J : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] {S : Setup K F J} (P : Constraints F)

def Ag (n : ℕ) (c c' : ℕ → S.Ch) : Prop := ∀ j < n, c j = c' j

variable {n : ℕ} {c c' : ℕ → S.Ch} (h : Ag n c c') (W : ℕ → ℕ → K) (G : ℕ → F)
include h
namespace Ag
section
omit [CharP F 2]
theorem e_ϱ (l : 1 ≤ n) : S.ϱ c = S.ϱ c' := by unfold ϱ; rw [h 0 l]
theorem e_μ (l : 1 ≤ n) : S.μ₀ c = S.μ₀ c' := by unfold μ₀; rw [h.e_ϱ l]
theorem e_r (l : 1 ≤ n) : S.r c = S.r c' := by funext e; unfold r; rw [h.e_ϱ l]
theorem e_ζ (l : 2 ≤ n) : S.ζ c = S.ζ c' := by unfold ζ; rw [h 1 l]
theorem e_ξ {e : ℕ} (l : 2 + e ≤ n) : ∀ i < e, S.ξ c i = S.ξ c' i := fun i hi => by
  unfold ξ; rw [h _ (by omega)]
theorem e_ξs {a e : ℕ} (l : 2 + a + e ≤ n) : ∀ i < e, sh a (S.ξ c) i = sh a (S.ξ c') i := fun i hi => by
  unfold sh ξ; rw [h _ (by omega)]
theorem e_lam₁ (l : S.ν + 11 ≤ n) : S.lam₁ c = S.lam₁ c' := by unfold lam₁; rw [h _ l]
theorem e_α (l : S.ν + 12 ≤ n) : S.α c = S.α c' := by unfold α; rw [h _ l]
theorem e_r' {e : ℕ} (l : S.ν + 12 + e ≤ n) : ∀ i < e, S.r' c i = S.r' c' i := fun i hi => by
  unfold r'; rw [h _ (by omega)]
theorem e_lam₂ (l : S.ν + 27 ≤ n) : S.lam₂ c = S.lam₂ c' := by unfold lam₂; rw [h _ l]
theorem e_σ (l : S.ν + 28 ≤ n) : S.σ c = S.σ c' := by funext e; unfold σ; rw [h _ l]
theorem e_r'' {e : ℕ} (l : S.ν + 28 + e ≤ n) : ∀ i < e, S.r'' c i = S.r'' c' i := fun i hi => by
  unfold r''; rw [h _ (by omega)]
theorem e_lam₃ (l : S.ν + S.k + 29 ≤ n) : S.lam₃ c = S.lam₃ c' := by unfold lam₃; rw [h _ l]
theorem e_opn (l : S.ν + S.k + 30 ≤ n) : S.opn c = S.opn c' := by funext i; unfold opn; rw [h _ l]
theorem e_ε (l : S.ν + 26 ≤ n) : S.ε c = S.ε c' := by
  funext i; unfold ε; 
  rw [eqn_congr (y := sh 8 (S.r' c)) (y' := sh 8 (S.r' c')) fun i hi => h.e_r' (e := 14) l (8 + i) (by omega)]
theorem e_urow (l : S.ν + 26 ≤ n) : eqn S.k (S.urow c) = eqn S.k (S.urow c') :=
  eqn_congr fun i hi => h.e_r' (e := 14) l _ (by have := S.k_rng; omega)
theorem e_upos (l : S.ν + 26 ≤ n) : ∀ i < 8 - S.k + S.ν, S.upos c i = S.upos c' i := fun i hi => by
  unfold upos
  split_ifs
  · exact h.e_r' (e := 14) l _ (by omega)
  · exact h.e_ξ (e := S.ν + 8) (by omega) _ (by omega)
theorem e_w₀ (l : S.ν + 26 ≤ n) : S.w₀ c = S.w₀ c' := by
  funext q p; simp only [w₀, h.e_urow l, eqn_congr (h.e_upos l)]
theorem e_ϖ (l : S.ν + 26 ≤ n) : S.ϖ c = S.ϖ c' := by
  have a : 8 ≤ 8 - S.k + S.ν := (Nat.pow_le_pow_iff_right one_lt_two).mp (S.cube.1.trans S.cube.2)
  funext q p; simp only [ϖ, h.e_urow l, eqn_congr fun i (hi : i < 5) => h.e_upos l i (by omega)]
theorem e_wt (l : S.ν + 27 ≤ n) : S.wt c = S.wt c' := by
  funext q p; simp only [wt, h.e_w₀ (by omega), h.e_ϖ (by omega), h.e_lam₂ l]
theorem e_scl (l : S.ν + 11 ≤ n) : S.scl c = S.scl c' := by
  funext κ; cases κ <;> simp only [scl, h.e_lam₁ l]
theorem e_msg (l : S.ν + 11 ≤ n) : S.msg c = S.msg c' := by
  funext m κ; simp only [msg, h.e_scl l]
theorem e_lane (l : S.ν + 10 ≤ n) : S.lane P c = S.lane P c' := by
  funext κ i
  have : S.skip i ≤ S.ν + 8 := by unfold skip; split_ifs <;> omega
  simp only [lane, ext_congr (h.e_ξs (a := S.skip i) (e := S.ν + 8 - S.skip i) (by omega))]
theorem e_laneL (l : S.ν + 10 ≤ n) : S.laneL P c = S.laneL P c' := by
  funext i; simp only [laneL, ext_congr (h.e_ξs (a := 6) (e := S.ν + 2) (by omega))]
theorem e_fW (l : S.ν + S.k + 28 ≤ n) : S.fW W c = S.fW W c' := by
  funext p; simp only [fW, ext_congr (h.e_r'' (e := S.k) (by omega))]
end
theorem e_tab (l : 2 ≤ n) : S.tab P W c = S.tab P W c' := by funext κ l v; simp only [tab, h.e_ζ ‹_›]
theorem e_va (l : S.ν + 10 ≤ n) : S.va P W c = S.va P W c' := by
  funext κ l; simp only [va, h.e_tab P W (by omega), ext_congr (h.e_ξ (e := S.ν + 8) (by omega))]
theorem e_M (l : S.ν + 12 ≤ n) : S.M P c = S.M P c' := by
  funext y; simp only [M, h.e_ζ (by omega), h.e_α l, eqn_congr (h.e_ξ (e := 8) (by omega))]
theorem e_zbar (l : S.ν + 10 ≤ n) : S.zbar W c = S.zbar W c' := by
  funext y; simp only [zbar, eqn_congr (h.e_ξs (a := 8) (e := S.ν) (by omega))]
theorem e_v₁ (l : S.ν + 26 ≤ n) : S.v₁ P c = S.v₁ P c' := by
  simp only [v₁, h.e_M P (by omega), ext_congr (h.e_r' (e := 14) l)]
theorem e_Γ₇ (l : S.ν + 28 ≤ n) (x m s) : S.Γ₇ P x c m s = S.Γ₇ P x c' m s := by
  have a : ∀ i : Fin (S.ν + 8), S.ξ c i = S.ξ c' i := fun i => h.e_ξ (e := S.ν + 8) (by omega) i i.2
  have b : S.Γ₄ P x c m = S.Γ₄ P x c' m := by
    simp only [Γ₄, Γ₂, Γ₁, a, h.e_ζ (by omega), h.e_r (by omega), h.e_μ (by omega), h.e_msg (by omega),
      h.e_lam₁ (by omega), h.e_α (by omega), h.e_lane P (by omega), h.e_laneL P (by omega),
      eqn_congr (h.e_ξ (e := 3) (by omega))]
  simp only [Γ₇, Γ₅, b, h.e_msg (by omega), h.e_v₁ P (by omega), h.e_ε (by omega), h.e_lam₂ (by omega),
    h.e_σ l, h.e_wt (by omega)]
  rw [rounds_congr _ _ (h.e_r' (e := 14) (by omega)) (fun _ _ => rfl) fun _ _ => rfl]
theorem e_Ω (l : S.ν + 28 ≤ n) : S.Ω P c = S.Ω P c' := by unfold Ω; rw [h.e_Γ₇ P l]
theorem e_Ω' (l : S.ν + S.k + 28 ≤ n) : S.Ω' P c = S.Ω' P c' := by
  funext p; simp only [Ω', h.e_Ω P (by omega), ext_congr (h.e_r'' (e := S.k) (by omega))]
theorem e_Ξ (l : S.ν + S.k + 28 ≤ n) : S.Ξ P c = S.Ξ P c' := by
  simp only [Ξ, Γ₈, h.e_Γ₇ P (by omega), h.e_msg (by omega)]
  rw [rounds_congr _ _ (h.e_r'' (e := S.k) (by omega)) (fun _ _ => rfl) fun _ _ => rfl]

theorem e_sent (κ : S.Pd) (l : S.rnd κ ≤ n) : S.sent P W G c κ = S.sent P W G c' κ := by
  rcases κ with i | ⟨e, d⟩ | (_ | _) | ⟨m, d⟩ | ⟨e, d⟩ | _ | ⟨e, d⟩ <;> simp only [rnd] at l
  · simp only [sent, scl, plain, Pi₁, h.e_r l]
  · simp only [sent, scl, plain, g₂, h.e_r (by omega), h.e_μ (by omega), h.e_tab P W (by omega),
      lin_congr (h.e_ξ l)]
  · simp only [sent, scl, plain, h.e_μ (by omega), h.e_va P W l]
  · simp only [sent, scl, plain, h.e_μ (by omega)]
  · simp only [sent, scl, plain, h.e_va P W (by omega), h.e_lam₁ l]
  · simp only [sent, scl, plain, hS, h.e_M P (by omega), h.e_zbar W (by omega), lin_congr (h.e_r' l)]
  · simp only [sent, scl, plain, h.e_ε l, h.e_ϖ l]
  · simp only [sent, scl, plain, hS, h.e_Ω P (by omega), lin_congr (h.e_r'' l)]

theorem e_part (μ : S.Mask) : S.part (S.all P W c μ) n = S.part (S.all P W c' μ) n := by
  refine Sent.ext (funext fun k => ?_) ?_ ?_ ?_ ?_ ?_ <;> simp only [part, all] <;> split_ifs with e <;>
    try with_reducible rfl
  · exact h.e_sent P _ _ k e.le
  · simp only [ς', h.e_w₀ (by omega), h.e_ϖ (by omega), h.e_lam₂ e.ge]
  · rw [h.e_Ξ P e.ge, h.e_fW _ e.ge]
  · rw [h.e_Ω' P e.ge]
  · rw [h.e_fW _ (by omega), h.e_lam₃ e.ge]
  · rw [h.e_opn e.ge]
end Ag
omit h

omit [CharP F 2] in
theorem feed_cons (a : S.Ch) (cs : List S.Ch) : Ag cs.length (S.feed cs) (S.feed (a :: cs)) := fun j hj => by
  simp only [feed, List.reverse_cons]
  exact (List.getD_append _ _ _ _ (by simpa using hj)).symm

/-- fed the challenges cs, the prover sends the parts of one record -/
theorem fed_parts [Finite K] [Finite F] (x) (μ : S.Mask) (cs : List S.Ch) (h : Ag cs.length (S.feed cs) c) :
    fed ((S.iop P).msg x W μ) cs = ((List.range cs.length).map (S.part (S.all P W c μ))).reverse := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    have g : Ag cs.length (S.feed cs) c := fun j hj => (feed_cons a cs j hj).trans (h j (Nat.lt_succ_of_lt hj))
    rw [fed, ih g, List.length_cons, List.range_succ, List.map_append, List.reverse_append]
    exact congrArg (· :: _) (g.e_part P W μ)

omit [CharP F 2] in
theorem gather_parts (v : S.Sent) : S.gather ((List.range (S.ν + S.k + 31)).map (S.part v)).reverse = v := by
  have a : ∀ i < S.ν + S.k + 31, ((List.range (S.ν + S.k + 31)).map (S.part v)).getI i = S.part v i := fun i hi => by
    rw [List.getI_eq_getElem _ (by simpa using hi)]; simp
  have r : ∀ κ, S.rnd κ < S.ν + S.k + 31 := fun κ => by cases κ <;> simp only [rnd] <;> omega
  simp only [gather, List.reverse_reverse]
  rw [a _ (by omega), a _ (by omega), a _ (by omega), a _ (by omega)]
  simp only [a _ (r _), part, if_true]
end Reproofs.Protocol.Setup
