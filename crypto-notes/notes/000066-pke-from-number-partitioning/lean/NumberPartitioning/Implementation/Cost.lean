import NumberPartitioning.Implementation.Steps
import NumberPartitioning.Background.Machines.RandomCircuits
import NumberPartitioning.Background.Polynomial
import Shared.Cryptography.Spaces
import Shared.Cryptography.Monotonic

/-!
# The cost of `R` copies

If each of the four steps takes time `poly(m)`, then the scheme runs on Turing machines in time `poly(R, m)`, and its
circuits have `R poly(m)` gates.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Parameters

/-! ## Time polynomial in `m` alone -/

/-- A step is given `m` and `k` in unary, but not `R`. -/
def stepInput (P : Parameters) : Tree := enc (P.m, P.k)

theorem stepInput_m : PTime stepInput fun P => P.m := PTree.fst (PTree.self (e := stepInput))
theorem stepInput_k : PTime stepInput fun P => P.k := PTree.snd (PTree.self (e := stepInput))

/-- So whatever is polynomial in its input is polynomial in `m`. -/
theorem exists_le_pow_m {s : Parameters → ℕ} (h : PBound stepInput s) : ∃ c, ∀ P, s P ≤ P.m ^ c := by
  have hm : PTime (fun P : Parameters => enc P.m) fun P => P.m := PTree.self
  have hk := (hm.pbound.of_le fun P => P.k_le).size_enc_nat
  exact PBound.exists_le_pow (h.pull_of_size id ((PBound.size.add hk).add (.const 1))) fun P => P.two_le_m

/-- One machine carries out each step in time `poly(m)`. -/
structure Steps.AreFast (T : ∀ P, Steps P) : Prop where
  prime : PSample stepInput fun P => (T P).prime
  key : PSample (ext stepInput fun P => Str P.m) fun p => (T p.1).key p.2
  encrypt : PSample (ext stepInput fun P => Str P.m × (P.Index → P.WrittenPair) × F2) fun p => (T p.1).encrypt p.2
  score : PTime (ext stepInput fun P => Str P.m × Str P.m × P.WrittenPair) fun p => (T p.1).score p.2

section
variable {α : Type*} {code : α → Tree} {P : α → Parameters} (h : PTime code P)
include h

theorem Parameters.ptime_m : PTime code fun a => (P a).m := PTree.fst h
theorem Parameters.ptime_k : PTime code fun a => (P a).k := (PTree.snd h).fst
theorem Parameters.ptime_R : PTime code fun a => (P a).R := (PTree.snd h).snd
theorem ptree_stepInput : PTree code fun a => stepInput (P a) := PTree.node (ptime_m h) (ptime_k h)

end

namespace Steps

/-! ## Turing machines -/

namespace AreFast
variable {T : ∀ P, Steps P} (h : AreFast T)
include h

theorem samplable_gen : Samplable fun P => (T P).scheme.gen := by
  have hR := ptime_R PTime.self
  have input := ptree_stepInput PTime.self
  have key : PSample (ext enc fun P : Parameters => Str P.m) fun p => (T p.1).key p.2 := h.key.pull _ (input.ext_map _)
  have keys : PSample (ext enc fun P : Parameters => Str P.m) fun p => ((T p.1).key p.2).iid (Fin p.1.R) :=
    key.iid (.fin hR.weaken)
  have prime : PSample enc fun P => (T P).prime := h.prime.pull _ input
  dsimp only [scheme]
  efficient

theorem ppt_enc : PPT fun P => Function.uncurry (T P).scheme.enc := by
  have hR := ptime_R PTime.self
  have copy := h.encrypt.pull (e' := ext (ext enc fun P : Parameters => P.PublicKey × F2) fun p => Fin p.1.R)
    (fun p => ⟨p.1.1, p.1.2.1.1, p.1.2.1.2 p.2, p.1.2.2⟩) (.ext_mk (ptree_stepInput PTime.self.weaken.weaken) (by ptime))
  exact ppt_iff.2 (.pi (.fin hR.weaken) copy)

theorem efficient_dec : Efficient fun P => Function.uncurry (T P).scheme.dec := by
  have hm := ptime_m PTime.self
  have hR := ptime_R PTime.self
  have score := h.score.pull (e' := ext (ext enc fun P : Parameters => P.SecretKey × P.Ciphertext) fun p => Fin p.1.R)
    (fun p => ⟨p.1.1, p.1.2.1.1, p.1.2.1.2 p.2, p.1.2.2 p.2⟩) (.ext_mk (ptree_stepInput PTime.self.weaken.weaken) (by ptime))
  exact efficient_iff.2 (.ite (.ltBinary (hR.weaken.btime.mul_two_pow ((PTime.const 5).mulNat hm.weaken))
    (.sumNat (.univ (.fin hR.weaken)) (Noise.btime_num (by ptime) score))) (.const _) (.const _))

end AreFast

/-! ## Circuits -/

variable {P : Parameters} {s t : ℕ}

theorem hasRandomCirc_gen (T : Steps P) (prime : HasRandomCirc (fun _ : Unit => T.prime) s) (key : HasRandomCirc T.key t) :
    HasRandomCirc (fun _ : Unit => T.scheme.gen) (s + P.R * t) :=
  (hasRandomCirc_bind prime (hasRandomCirc_rewire (hasRandomCirc_copies key (Fin P.R)) (fun q _ => q)
    fun q keys => ((q, fun r => (keys r).1), (q, fun r => (keys r).2)))).mono (by rw [Fintype.card_fin])

theorem hasRandomCirc_enc (T : Steps P) (encrypt : HasRandomCirc T.encrypt s) :
    HasRandomCirc (Function.uncurry T.scheme.enc) (P.R * s) :=
  (hasRandomCirc_rewire (hasRandomCirc_copies encrypt (Fin P.R)) (fun (v : P.PublicKey × F2) r => (v.1.1, v.1.2 r, v.2))
    fun _ c => c).mono (by rw [Fintype.card_fin])

theorem hasCirc_dec (T : Steps P) (few : P.R ≤ 2 ^ P.m) (score : HasCirc T.score s) :
    HasCirc (Function.uncurry T.scheme.dec) (4 * (6 * P.m + 3) + P.R * (5 * (6 * P.m + 3)) + P.R * s + 6) := by
  have fits {l : ℕ} (short : l ≤ 5 * P.m + 2) : P.R * 2 ^ l < 2 ^ (6 * P.m + 3) :=
    (Nat.mul_le_mul_right _ few).trans_lt (by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega))
  have scores : HasCirc (fun (v : P.SecretKey × P.Ciphertext) r => T.score (v.1.1, v.1.2 r, v.2 r))
      (Fintype.card (Fin P.R) * s) := .pi_const fun r => score.comp_proj (by fun_prop)
  have vote := (hasCirc_lt_sum (ι := Fin P.R) (by rw [Fintype.card_fin]; exact fits le_rfl)
    (fits (Nat.le_add_right _ 2))).comp scores
  exact (vote.ifThenElse ((IsProj.const (some (0 : F2))).hasCirc (s := 0)) ((IsProj.const (some 1)).hasCirc (s := 0))).mono
    (by simp)

/-- Fast steps give circuits of size `R poly(m)`. -/
theorem AreFast.hasSize {T : ∀ P, Steps P} (h : AreFast T) :
    ∃ c : ℕ, ∀ P : Parameters, P.R ≤ 2 ^ P.m → (T P).scheme.HasSize (P.R * P.m ^ c) := by
  have hm := stepInput_m
  have hp := ptime_p stepInput_k
  have hw : PTime stepInput fun P => P.w := ptime_summands hm
  obtain ⟨s₁, bound₁, prime⟩ := hasRandomCirc_of_psample (e := stepInput) (f := fun P (_ : Unit) => (T P).prime)
    (h.prime.pull _ ptree_ext)
  obtain ⟨s₂, bound₂, key⟩ := hasRandomCirc_of_psample (f := fun P => (T P).key) h.key
  obtain ⟨s₃, bound₃, encrypt⟩ := hasRandomCirc_of_psample (f := fun P => (T P).encrypt) h.encrypt
  obtain ⟨s₄, bound₄, score⟩ := PTime.hasCirc (f := fun P => (T P).score) h.score (by ptime) (by ptime)
  obtain ⟨c, small⟩ := exists_le_pow_m (((bound₁.add bound₂).add bound₃).add bound₄)
  obtain ⟨d, total⟩ : ∃ d : ℕ, ∀ P : Parameters,
      P.m ^ c + P.R * P.m ^ c + 4 * (6 * P.m + 3) + P.R * (5 * (6 * P.m + 3)) + 6 +
      len P.PublicKey + len P.SecretKey + len P.Ciphertext ≤ P.R * P.m ^ d := by
    apply Exists.intro
    intro P
    have := P.R_pos
    have := P.two_le_m
    have short : len (ZMod P.p) ≤ P.m := len_zmod.trans_le ((Nat.clog_le_iff_le_pow one_lt_two).2 P.p_le_two_pow)
    polynomial [short, P.w_le]
  refine ⟨d, fun P few => ?_⟩
  specialize small P
  specialize total P
  exact ⟨((T P).hasRandomCirc_gen (s := P.m ^ c) (t := P.m ^ c) ((prime P).mono (by omega)) ((key P).mono (by omega))).mono
      (by omega),
    ((T P).hasRandomCirc_enc (s := P.m ^ c) ((encrypt P).mono (by omega))).mono (by omega),
    ((T P).hasCirc_dec (s := P.m ^ c) few ((score P).mono (by omega))).mono (by omega), by omega⟩

end Steps
end NumberPartitioning
