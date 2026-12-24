import Shared.Cryptography.Writing
import Shared.Cryptography.Pseudorandom.Generators
import Shared.Cryptography.Pseudorandom.Puncturing

/-!
# Pseudorandom functions from generators

A generator gives pseudorandom functions, and puncturable ones, with keys of `n` bits and with any inputs and outputs of
polynomial length.
-/

noncomputable section
namespace Cryptography
open Complexity Filter Function

section RunningTime
variable {G : ∀ n, Str n → Str n × Str n} {γ : Type} {e : γ → Tree} {n l t : γ → ℕ}

theorem ptime_ggm (eff : Efficient G) ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃n : γ → ℕ⦄ ⦃k : ∀ c, Str (n c)⦄ ⦃p : γ → List F2⦄
    (hn : PTime e n) (hk : PTime e k) (hp : PTime e p) : PTime e fun c => ggm (G (n c)) (k c) (p c) := by
  have time : PTime (ext e fun c => Str (n c)) fun v => G (n v.1) v.2 := eff.call hn.weaken PTime.var
  unfold ggm halfAt
  ptime

@[ptime] theorem ptime_sibling {x : ∀ c, Str (l c)} {i : ∀ c, Fin (l c)} (hl : PTime e l) (hx : PTime e x)
    (hi : PTime e i) : PTime e fun c => sibling (x c) (i c) := by
  unfold sibling
  ptime

theorem pdec_isPrefix {u v : γ → List F2} (hu : PTime e u) (hv : PTime e v) : PDec e fun c => u c <+: v c :=
  PDec.congr (p := fun c => u c = (v c).take (u c).length) (by ptime) fun _ => List.prefix_iff_eq_take

@[ptime] theorem pdec_offPaths {p : ∀ c, Fin (t c) → Str (l c)} {u : γ → List F2} (ht : PTime e t) (hl : PTime e l)
    (hp : PTime e p) (hu : PTime e u) : PDec e fun c => OffPaths (p c) (u c) := by
  unfold OffPaths
  ptime [pdec_isPrefix]

theorem isEfficient_ggmPuncturable {Y : ℕ → Type} [∀ n, Coded (Y n)] {out : ∀ n, Str n → Y n} {l t : ℕ → ℕ}
    (eff : Efficient G) (eff' : Efficient out) (hl : PTime enc l) (ht : PTime enc t) (pos : ∀ n, 0 < t n) :
    MultiPuncturable.IsEfficient fun n => ggmPuncturable (G n) (out n) (l n) (pos n) := by
  have time := efficient_iff.1 eff'
  constructor <;> simp only [ggmPuncturable]
  · efficient [ptime_ggm eff]
  · unfold ggmPuncture
    efficient [ptime_ggm eff]
  · unfold ggmPunctured
    efficient [ptime_ggm eff, pdec_isPrefix]

end RunningTime

section OneLength
variable {K K' K'' X X' Y : Type} {t S S' : ℕ} {ε ε' : ℝ}

/-- Writing the inputs through the injection `w`, and the punctured keys through the bijection `φ`. -/
def MultiPuncturable.recode (F : MultiPuncturable t K K' X Y) {w : X' → X} (inj : Injective w) (φ : K' ≃ K'') :
    MultiPuncturable t K K'' X' Y where
  eval k x := F.eval k (w x)
  puncture k p := φ (F.puncture k fun a => w (p a))
  evalPunctured key x := F.evalPunctured (φ.symm key) (w x)
  correct k p x new := by rw [φ.symm_apply_apply, F.correct _ _ _ fun a => inj.ne (new a)]

/-- Puncturing at one point. -/
def MultiPuncturable.single (F : MultiPuncturable 1 K K' X Y) : Puncturable K K' X Y where
  eval := F.eval
  puncture k x := F.puncture k fun _ => x
  evalPunctured := F.evalPunctured
  correct k _ x' new := F.correct k _ x' fun _ => new.symm

variable [Finite K] [Nonempty K] [Bits Y] [Finite Y] [Nonempty Y]

/-- A pseudorandom function stays one on a part of its domain. -/
theorem PRF.comp_input [Bits X] [Finite X] [Bits X'] [Finite X'] {F : K → X → Y} (h : PRF F S ε) {w : X' → X}
    (inj : Injective w) (proj : IsProj w) : PRF (fun k x => F k (w x)) S ε := fun D hD => by
  rw [← law_restrict inj]
  exact h (fun O => D fun x => O (w x)) <| ((hD.subst_local (Γ := Unit) (sim := fun (O : X → Y) _ x => O (w x))
    (fun j => (HasOracleCirc.queryBit j).comp_proj (proj.comp IsProj.id.snd)) one_pos).comp_proj
      (IsProj.const ((), ()))).mono (Nat.mul_one S).le

variable [Bits K'] [Bits K'']

theorem MultiPuncturable.Secure.mono {F : MultiPuncturable t K K' X Y} (h : F.Secure S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    F.Secure S' ε' := fun p inj => (h p inj).mono hS hε

theorem MultiPuncturable.Secure.recode {F : MultiPuncturable t K K' X Y} (h : F.Secure S ε) {w : X' → X} (inj : Injective w)
    {φ : K' ≃ K''} (proj : IsProj φ) : (F.recode inj φ).Secure S ε := fun p distinct =>
  Indist.map_proj (h (fun a => w (p a)) (inj.comp distinct)) ((proj.comp IsProj.id.fst).prodMk IsProj.id.snd)

theorem MultiPuncturable.Secure.single {F : MultiPuncturable 1 K K' X Y} (h : F.Secure S ε) : F.single.Secure S ε := by
  intro x
  unfold PseudorandomGiven
  rw [← law_apply (K := fun _ : Fin 1 => Y) 0]
  exact Indist.map_proj (h (fun _ => x) (injective_of_subsingleton _)) (f := fun v => (v.1, v.2 0)) (by fun_prop)

end OneLength

theorem MultiPuncturable.IsEfficient.single {K K' X Y : ℕ → Type} [∀ n, Coded (K n)] [∀ n, Coded (K' n)] [∀ n, Coded (X n)]
    [∀ n, Coded (Y n)] {F : ∀ n, MultiPuncturable 1 (K n) (K' n) (X n) (Y n)} (h : MultiPuncturable.IsEfficient F) :
    Puncturable.IsEfficient fun n => (F n).single :=
  ⟨h.eval, efficient_iff.2 (h.puncture.call₂ PTime.self.weaken PTime.var.fst (by ptime)), h.evalPunctured⟩

variable {L : Level} [L.IsStandard] (h : GeneratorExists L)
include h

section Types
variable (X Y : ℕ → Type) [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, Faithful (X n)]
  [∀ n, Finite (X n)] [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))] [∀ n, AddCommGroup (Y n)]
  [∀ n, LinearBits (Y n)] [∀ n, Finite (Y n)]

/-- **A generator gives a pseudorandom function from `X` to `Y` that can be punctured at any polynomial number of points.** -/
theorem GeneratorExists.multiPuncturable_on {t : ℕ → ℕ} (ht : PolyTime t) (pos : ∀ n, 0 < t n)
    (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    ∃ (p : ℕ → ℕ) (F : ∀ n, MultiPuncturable (t n) (Str n) (Str (p n)) (X n) (Y n)), PolyTime p ∧
      MultiPuncturable.IsEfficient F ∧ (L fun n => (F n).Secure) ∧ L fun n => PRF (F n).eval := by
  rw [polyTime_iff_ptime] at ht
  obtain ⟨out, eff', secure'⟩ := h.into Y hY
  obtain ⟨G, eff, secure⟩ := h
  have both := Level.IsStandard.and secure secure' (by monotonic) (by monotonic)
  obtain ⟨c₁, hc₁, circ₁⟩ := eff.polySize.exists_ptime
  obtain ⟨c₂, hc₂, circ₂⟩ := (eff'.polySize (hY := hY)).exists_ptime
  have hm : PTime enc fun n => len (Y n) := PTime.len hY.idx
  obtain ⟨l, w, hl, write, proj, inj⟩ : ∃ (l : ℕ → ℕ) (w : ∀ n, X n → Str (l n)), PTime enc l ∧ Efficient w ∧
      (∀ n, IsProj (w n)) ∧ ∀ n, Injective (w n) :=
    let ⟨W⟩ := exists_writing hX
    ⟨_, W.write, W.ptime_length, efficient_iff.2 W.ptime_write, W.isProj, fun n x y e => Faithful.inj (funext fun j => by
      simpa [W.write_eq, bits] using congrFun e ((W.position n).symm j))⟩
  obtain ⟨p, φ, hp, hφ⟩ := PSpace.exists_rename (e := enc) (Y := fun n => PuncturedKey (t n) (l n) (Str n)) (by ptime)
  have tree := isEfficient_ggmPuncturable eff eff' hl ht pos
  have input {A : ℕ → Type} [∀ n, Coded (A n)] : PTime (ext enc fun n => A n × X n) fun v => w v.1 v.2.2 :=
    write.call PTime.self.weaken PTime.var.snd
  refine ⟨p, fun n => (ggmPuncturable (G n) (out n) (l n) (pos n)).recode (inj n) (φ n), polyTime_iff_ptime.2 hp,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact efficient_iff.2 (tree.eval.call₂ PTime.self.weaken PTime.var.fst input)
  · exact efficient_iff.2 (hφ.ptime (tree.puncture.call₂ PTime.self.weaken PTime.var.fst (by ptime [write.call])))
  · exact efficient_iff.2 (tree.evalPunctured.call₂ PTime.self.weaken (hφ.symm.ptime PTime.var.fst) input)
  · refine Level.IsStandard.of_reduces both (.of_polynomial_loss
      (fun n S => S + t n * (c₁ n + c₂ n) + (t n * l n + t n) * (l n * (c₁ n + c₂ n)))
      (fun n _ => 2 * (t n * l n + t n) * l n + t n) (.of_forall fun n S ε _ h => ?_) (by ptime))
    exact (ggmPuncturable_secure (pos n) h.1 h.2 ((circ₁ n).mono (Nat.le_add_right _ _))
      ((circ₂ n).mono (Nat.le_add_left _ _)) le_rfl).recode (inj n) (hφ.isRenaming n).proj
  · let T (n S : ℕ) : ℕ := S * (c₂ n + n + 1) * ((l n + 2) * (c₁ n + 3 * n) + 1)
    refine Level.IsStandard.of_reduces both (.of_polynomial_loss
      (fun n S => lazySize (l n) (n + n) (T n S) + lazySize (l n) (len (Y n)) S) (fun n S => l n * T n S + S)
      (.of_forall fun n S ε _ h => ?_) (by simp only [lazySize, T]; ptime))
    have leaves := ggm_prf (l := l n) (S' := S * (c₂ n + n + 1)) (T := T n S) h.1 (circ₁ n) (by simp [T]) (by simp)
    exact ((leaves.stretch (S' := S) h.2 (circ₂ n) (by simp) (by simp)).comp_input (inj n) (proj n)).mono le_rfl
      (by push_cast; linarith)

/-- **A generator gives a puncturable pseudorandom function from `X` to `Y`.** -/
theorem GeneratorExists.puncturable_on (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    ∃ (p : ℕ → ℕ) (F : ∀ n, Puncturable (Str n) (Str (p n)) (X n) (Y n)), PolyTime p ∧ Puncturable.IsEfficient F ∧
      (L fun n => (F n).Secure) ∧ L fun n => PRF (F n).eval := by
  obtain ⟨p, F, hp, eff, secure, prf⟩ :=
    h.multiPuncturable_on X Y (t := fun _ => 1) (polyTime_iff_ptime.2 (.const 1)) (fun _ => one_pos) hX hY
  exact ⟨p, fun n => (F n).single, hp, eff.single, Level.imp secure (by monotonic) (.of_forall fun _ _ _ h => h.single), prf⟩

/-- **A generator gives a pseudorandom function from `X` to `Y`.** -/
theorem GeneratorExists.prf_on (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    ∃ F : ∀ n, Str n → X n → Y n, Efficient (fun n => uncurry (F n)) ∧ L fun n => PRF (F n) :=
  let ⟨_, _, _, eff, _, prf⟩ := h.puncturable_on X Y hX hY
  ⟨_, eff.eval, prf⟩

end Types

variable {l m : ℕ → ℕ}

/-- A pseudorandom function with any polynomial input and output lengths. -/
theorem GeneratorExists.prf (hl : PolyTime l) (hm : PolyTime m) :
    ∃ F : ∀ n, Str n → Str (l n) → Str (m n), Efficient (fun n => uncurry (F n)) ∧ L fun n => PRF (F n) :=
  h.prf_on _ _ (.cube (polyTime_iff_ptime.1 hl)) (.cube (polyTime_iff_ptime.1 hm))

/-- A puncturable pseudorandom function with any polynomial input and output lengths. -/
theorem GeneratorExists.puncturable (hl : PolyTime l) (hm : PolyTime m) :
    ∃ (p : ℕ → ℕ) (F : ∀ n, Puncturable (Str n) (Str (p n)) (Str (l n)) (Str (m n))), PolyTime p ∧
      Puncturable.IsEfficient F ∧ (L fun n => (F n).Secure) ∧ L fun n => PRF (F n).eval :=
  h.puncturable_on _ _ (.cube (polyTime_iff_ptime.1 hl)) (.cube (polyTime_iff_ptime.1 hm))

/-- **Goldreich, Goldwasser and Micali.** -/
theorem GeneratorExists.prfExists : PRFExists L := h.prf_on Str Str

omit h in
/-- Conversely, the values of a pseudorandom function at two points form a generator. -/
theorem PRFExists.generatorExists (h : PRFExists L) : GeneratorExists L := by
  obtain ⟨F, eff, secure⟩ := h
  refine .of_generator (G := fun n k (b : F2) => F n k fun _ => b) (by efficient [eff.call₂])
    (Level.IsStandard.of_reduces secure (.of_polynomial_loss (fun n S => S + 2 * n) (fun _ _ => 1) ?_ (by ptime))) ?_
  · filter_upwards [eventually_gt_atTop 0] with n pos S ε _ h
    simpa using PRF.pseudorandom (S' := S) h (x := fun (b : F2) _ => b) (fun _ _ e => congrFun e ⟨0, pos⟩) (by simp)
  · filter_upwards [eventually_gt_atTop 0] with n pos
    simpa using (by omega : n < 2 * n)

end Cryptography
