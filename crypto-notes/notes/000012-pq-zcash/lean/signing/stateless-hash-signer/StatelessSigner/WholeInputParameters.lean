import StatelessSigner.WholeInputBound
import StatelessSigner.ParameterSet
/-! The encodings for the parameter set, and RandFnBound on whole inputs. -/
open Finset BigOperators Function
set_option exponentiation.threshold 600
namespace HashSigs.ConcreteParams
open Par QuantumForgery
abbrev Wds (n : ℕ) := {l : List Word // l.length ≤ n}
noncomputable instance (n) : Fintype (Wds n) := (List.finite_length_le Word n).fintype
def toW (n : ℕ) (l : List ℕ) : Wds n := ⟨(l.map (Fin.ofNat _)).take n, List.length_take_le _ _⟩
def Sm (n : ℕ) (l : List ℕ) : Prop := (∀ a ∈ l, a < 2 ^ 64) ∧ l.length ≤ n
theorem toW_val {n l} (h : Sm n l) : (toW n l).1.map Fin.val = l := by
  show List.map _ (List.take _ _) = _
  rw [List.take_of_length_le (by simpa using h.2), List.map_map]
  exact (List.map_congr_left fun a ha => Nat.mod_eq_of_lt (h.1 a ha)).trans (List.map_id _)
theorem toW_inj {n l l'} (h : Sm n l) (h' : Sm n l') (e : toW n l = toW n l') : l = l' := by
  rw [← toW_val h, e, toW_val h']
/-- Word i of a byte string, little endian. -/
irreducible_def wd {n : ℕ} (x : By n) (i : ℕ) : ℕ :=
  finFunctionFinEquiv fun j : Fin 8 => if h : 8 * i + j < n then x ⟨8 * i + j, h⟩ else 0
theorem wd_lt {n} (x : By n) (i) : wd x i < 2 ^ 64 := by
  rw [wd_def]; exact (Fin.is_lt _).trans_le (by norm_num)
theorem wd_inj {n} {x y : By n} (h : ∀ i, 8 * i < n → wd x i = wd y i) : x = y := by
  funext b
  simp only [wd_def] at h
  have := congrFun (finFunctionFinEquiv.injective (Fin.ext (h (b / 8) (by omega)))) ⟨b % 8, by omega⟩
  simpa only [Nat.div_add_mod, b.2, dif_pos, Fin.eta] using this
def w4 (x : By 32) : List ℕ := [wd x 0, wd x 1, wd x 2, wd x 3]
theorem w4_inj {x y} (h : w4 x = w4 y) : x = y := by
  simp only [w4, List.cons.injEq] at h
  refine wd_inj fun i hi => ?_
  have : i < 4 := by omega
  interval_cases i <;> tauto
def wm : List (By 16) → List ℕ
  | [] => []
  | x :: l => wd x 0 :: wd x 1 :: wm l
theorem wm_inj : ∀ {l l'}, wm l = wm l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [wm] at h
  | _ :: _, [], h => by simp [wm] at h
  | x :: l, y :: l', h => by
    simp only [wm, List.cons.injEq] at h
    rw [wm_inj h.2.2, wd_inj (x := x) (y := y) fun i hi => ?_]
    have : i < 2 := by omega
    interval_cases i <;> tauto
theorem wm_sm (l) : Sm (2 * l.length) (wm l) := by
  induction l with
  | nil => simp [Sm, wm]
  | cons x l ih =>
    exact ⟨List.forall_mem_cons.2 ⟨wd_lt _ _, List.forall_mem_cons.2 ⟨wd_lt _ _, ih.1⟩⟩,
      by have := ih.2; simp only [wm, List.length_cons]; omega⟩
theorem enc_sm {T x} (h : par.ok T) (hx : Sm 118 x) : Sm 121 (enc T x) := by
  have h := small_ok h
  obtain ⟨hx, hl⟩ := hx
  rcases T with ⟨l, α, i, p⟩ | _ | ⟨l, _ | j, β⟩ | ⟨_, _, γ⟩ | ⟨I, i, _ | j, β⟩ | I <;>
  simp only [Sm, enc, ad, small, List.cons_append, List.forall_mem_cons, List.forall_mem_append,
    List.length_cons, List.length_append, List.length_nil] at h ⊢
  · have : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) h.2.2.1
    exact ⟨⟨by omega, by omega, hx, this, by simp⟩, by omega⟩
  case dg => exact ⟨⟨by omega, by omega, hx, γ.2, by simp⟩, by omega⟩
  all_goals exact ⟨⟨by omega, by omega, hx⟩, by omega⟩
/-- The input of H after P and id. -/
def inH : (By 32 × par.AdF × Msg) ⊕ (By 32 × By 32 × By 32 × By 32) → By 32 × List ℕ
  | .inl x => (x.1, enc x.2.1.1 (wm x.2.2.1))
  | .inr x => (x.1, 0 :: 8 :: (w4 x.2.1 ++ (w4 x.2.2.1 ++ w4 x.2.2.2)))
theorem inH_sm (i) : Sm 121 (inH i).2 := by
  rcases i with x | x
  · exact enc_sm x.2.1.2 ⟨(wm_sm _).1, (wm_sm _).2.trans (by have := x.2.2.2; omega)⟩
  · have := @wd_lt 32
    simp only [Sm, inH, w4, List.cons_append, List.nil_append, List.forall_mem_cons, this]
    simp
theorem inH_inj : Injective inH := by
  rintro (x | x) (y | y) h <;> simp only [inH, Prod.mk.injEq] at h
  · have := enc_inj x.2.1.2 y.2.1.2 h.2
    exact congrArg _ (Prod.ext h.1 (Prod.ext (Subtype.ext this.1) (Subtype.ext (wm_inj this.2))))
  · exact absurd h.2 (enc_not8 x.2.1.2)
  · exact absurd h.2.symm (enc_not8 y.2.1.2)
  · obtain ⟨a, b⟩ := h
    simp only [List.cons.injEq, true_and] at b
    have b := List.append_inj b (by simp [w4])
    have c := List.append_inj b.2 (by simp [w4])
    exact congrArg _ (Prod.ext a (Prod.ext (w4_inj b.1) (Prod.ext (w4_inj c.1) (w4_inj c.2))))
/-- The eight input words of Λ and the place in its stream. -/
def inL (id : By 32) (path : Word) : par.Pos Word (By 32) (Fin 32) → List ℕ × ℕ
  | .inl (.inl j) => (path :: ad 11 0 0 :: 0 :: 0 :: w4 id, j)
  | .inl (.inr (.inl j)) => (path :: ad 11 0 0 :: 0 :: 0 :: w4 id, 32 + j)
  | .inl (.inr (.inr j)) => (path :: ad 11 0 1 :: 0 :: 0 :: w4 id, j)
  | .inr (.inl (s, j)) => ([(encS s.1).1, (encS s.1).2.1, 0, 0, 0, 0, 0, 0], 16 * (encS s.1).2.2 + j)
  | .inr (.inr (x, j)) => (x.1 :: 12 :: 0 :: 0 :: w4 x.2, j)
theorem encS_sm {s} (h : par.okS s) : (encS s).1 < 2 ^ 64 ∧ (encS s).2.1 < 2 ^ 64 ∧ (encS s).2.2 < 256 := by
  have p2 : ∀ {x n}, x < 2 ^ n → n ≤ par.cum par.L → x < 2 ^ 64 :=
    fun a b => a.trans_le (Nat.pow_le_pow_right (by omega) (cum_L ▸ b))
  rcases s with ⟨l, α, i⟩ | ⟨I, i, J⟩
  · have a : l < 12 := h.1
    have b : i < 64 := h.2.2
    exact ⟨p2 h.2.1 (par.cum_mono h.1), by simp only [encS, ad]; omega, by simp only [encS]; omega⟩
  · have a : i < 23 := h.2.1
    exact ⟨p2 h.1 le_rfl, by simp only [encS, ad]; omega, h.2.2⟩
theorem inL_sm (id path i) : Sm 8 (inL id path i).1 ∧ (inL id path i).2 < 4096 := by
  have w := @wd_lt 32
  rcases i with (j | j | j) | ⟨s, j⟩ | ⟨x, j⟩
  case inr.inl =>
    have := encS_sm s.2
    simp only [Sm, inL, List.forall_mem_cons, this]
    exact ⟨by simp, by omega⟩
  all_goals
    simp only [Sm, inL, w4, ad, List.forall_mem_cons, w, Fin.is_lt]
    exact ⟨by simp, by omega⟩
theorem inL_inj (id path) : Injective (inL id path) := by
  rintro ((j | j | j) | ⟨s, j⟩ | ⟨x, j⟩) ((j' | j' | j') | ⟨s', j'⟩ | ⟨x', j'⟩) h <;>
    simp only [inL, ad, Prod.mk.injEq, List.cons.injEq] at h
  case inr.inl.inr.inl =>
    have : encS s.1 = encS s'.1 := Prod.ext h.1.1 (Prod.ext h.1.2.1 (by omega))
    rw [Subtype.ext (encS_inj s.2 s'.2 this), show j = j' by omega]
  case inr.inr.inr.inr =>
    rw [show x = x' from Prod.ext (Fin.ext h.1.1) (w4_inj h.1.2.2.2.2), show j = j' by omega]
  all_goals first
    | (exfalso; omega)
    | (rw [show j = j' by omega])
    | (have := encS_type s.1; exfalso; omega)
    | (have := encS_type s'.1; exfalso; omega)
def cls (l : List ℕ) : ℕ := if l.getD 1 0 % 16 = 11 then 0 else if l.getD 1 0 % 16 = 12 then 2 else 1
/-- The encoding conditions for the parameter set, for every id and path. -/
def encB (id : By 32) (path : Word) :
    par.Enc (Fin 32) Word (By 32) Msg (By 32 × Wds 121) (Wds 8) (Fin 4096) where
  eH i := ((inH i).1, toW 121 (inH i).2)
  eH_inj a b h := inH_inj (Prod.ext (congrArg (·.1) h :) (toW_inj (inH_sm a) (inH_sm b) (congrArg (·.2) h :)))
  eB i := (toW 8 (inL id path i).1, ⟨(inL id path i).2, (inL_sm id path i).2⟩)
  eB_inj a b h := inL_inj id path (Prod.ext (toW_inj (inL_sm id path a).1 (inL_sm id path b).1
    (congrArg (·.1) h :)) (congrArg (·.2.1) h :))
  cls w := cls (w.1.map Fin.val)
  c0 i := by rw [toW_val (inL_sm id path _).1]; rcases i with _ | _ | _ <;> simp [cls, inL, ad]
  c1 i := by
    rw [toW_val (inL_sm id path _).1]
    have := encS_type i.1.1
    simp only [cls, inL, List.getD_cons_succ, List.getD_cons_zero]
    rw [if_neg (by omega), if_neg (by omega)]
  c2 i := by rw [toW_val (inL_sm id path _).1]; rfl
/-- On addresses in range and messages of at most 59 values, the game's H is the scheme's H. -/
theorem encB_H (id path) (H : By 32 × Wds 121 → By 32) (p) {T x} (h : par.ok T) (hx : x.length ≤ 59) :
    (encB id path).H mk H p T x = H (p, toW 121 (enc T (wm x))) := by
  simp only [Enc.H, encB, inH, par.code_ok h, mk, List.take_of_length_le hx]

open Classical in
/-- For the chosen parameter set: N ≤ 2^30 keys, Q = 2^64. -/
theorem rand_fn_bound_built (id : By 32) (path : Word) (U : Type) [Fintype U] (hU : crd U ≤ 2 ^ 30)
    (G : Reg (QL U Word (By 32) (By 32 × Wds 121) (Wds 8) (By 32)) (par.AL (Fin 32) (Fin 4096)))
    (p : Prog G (U × By 32 × By 32 × By 32 × par.Body)) (ψ : G.St) (q c Q : ℕ) (hQ : Q = 2 ^ 64)
    (hG : ∀ x, (G.pt x).isEval) (hψ : ‖ψ‖ = 1) (hq : nq p q)
    (hc : ncH (fun η y => y.isEval ∧ ¬ (encB id path).Free mk η y) p [] c)
    {inst : Fintype (WL U (By 32 × Wds 121) (Wds 8) (Fin 4096) (Fin 32) (Fin 256) (By 32))} :
    √(𝔼 ω, prob (fun _ => (encB id path).game mk ω) ((encB id path).Wins mk Q ω) p [] ψ) ≤
      2 * q * (√(1 / 2 ^ 192) + √(1 / 2 ^ 127 + (2 : ℝ) ^ (-137.8 : ℝ))) +
        √((c + 1161) * (1 / 2 ^ 192 + (1 / 2 ^ 127 + (2 : ℝ) ^ (-137.8 : ℝ))) + 1 / 2 ^ 194) := by
  have main := rand_fn_bound_whole (encB id path) mk (by convert fit) G p ψ q c Q hG hψ hq hc
  have n : par.nVf = 1161 := by rw [Par.nVf, cum_L]; rfl
  refine le_trans (Real.sqrt_le_sqrt (ex_le' fun _ => le_rfl)) (main.trans ?_)
  rw [n]; push_cast
  gcongr
  · convert eps1_le U hU
  · convert eps2_le U hU hQ
  · convert eps1_le U hU
  · convert eps2_le U hU hQ
  · convert phi_le U hU
open Classical in
/-- The same in bits: 62.49 for quantum queries and 126.99 for evaluations. -/
theorem rand_fn_bound_bits (id : By 32) (path : Word) (U : Type) [Fintype U] (hU : crd U ≤ 2 ^ 30)
    (G : Reg (QL U Word (By 32) (By 32 × Wds 121) (Wds 8) (By 32)) (par.AL (Fin 32) (Fin 4096)))
    (p : Prog G (U × By 32 × By 32 × By 32 × par.Body)) (ψ : G.St) (q c : ℕ)
    (hG : ∀ x, (G.pt x).isEval) (hψ : ‖ψ‖ = 1) (hq : nq p q)
    (hc : ncH (fun η y => y.isEval ∧ ¬ (encB id path).Free mk η y) p [] c) :
    √(𝔼 ω, prob (fun _ => (encB id path).game mk ω) ((encB id path).Wins mk (2 ^ 64) ω) p [] ψ) ≤
      q * (2 : ℝ) ^ (-62.49 : ℝ) + √((c + 1161) * (2 : ℝ) ^ (-126.99 : ℝ)) := by
  have b := Cover.e2_up
  have a1 := Cover.rat_rpow (1416 / 1000 / 2 ^ 63 + 1 / 2 ^ 95) 6249 100 (by norm_num) (by decide +kernel)
  have a2 := Cover.rat_rpow (1002 / 1000 / 2 ^ 127) 12699 100 (by norm_num) (by decide +kernel)
  have s1 : √(1 / 2 ^ 192 : ℝ) ≤ 1 / 2 ^ 96 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have s2 : √(1 / 2 ^ 127 + (2 : ℝ) ^ (-137.8 : ℝ)) ≤ 1416 / 1000 / 2 ^ 64 :=
    Real.sqrt_le_iff.2 ⟨by positivity, (add_le_add_right b _).trans (by norm_num)⟩
  rw [show (-62.49 : ℝ) = -((6249 : ℕ) / (100 : ℕ)) by norm_num, show (-126.99 : ℝ) = -((12699 : ℕ) / (100 : ℕ)) by norm_num]
  push_cast at a1 a2 ⊢
  refine (rand_fn_bound_built id path U hU G p ψ q c _ rfl hG hψ hq hc).trans (add_le_add ?_ (Real.sqrt_le_sqrt ?_))
  · rw [mul_comm 2, mul_assoc]; gcongr; linarith
  · have : (0 : ℝ) ≤ c := by positivity
    nlinarith
end HashSigs.ConcreteParams
