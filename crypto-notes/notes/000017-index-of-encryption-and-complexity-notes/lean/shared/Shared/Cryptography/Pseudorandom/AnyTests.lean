import Shared.Cryptography.Pseudorandom.Puncturing

/-!
# Puncturing at one point, against any class of tests

A test is here any real function, such as the acceptance probability of a quantum circuit. The reduction runs it once, on
the output of a small classical circuit.
-/

noncomputable section
namespace Cryptography
open Complexity

variable {K : Type} {G : K → K × K} {l c : ℕ} {ε : ℝ}

/-- The seeds that branch off the path to `x`, and the seed at `x`. -/
def copath (G : K → K × K) (x : Str l) (k : K) : (Fin l → K) × K :=
  (fun i => ggm G k (sibling x i), ggm G k (List.ofFn x))

/-- Adding a seed at the top of the path. -/
private def push (k : K) (v : (Fin l → K) × K) : (Fin (l + 1) → K) × K := (Fin.cons k v.1, v.2)

private theorem copath_succ (x : Str (l + 1)) (k : K) :
    copath G x k = push (halfAt (G k) (x 0 + 1)) (copath G (fun i => x i.succ) (halfAt (G k) (x 0))) :=
  Prod.ext (funext fun i => by cases i using Fin.cases <;> simp [copath, push, sibling, List.ofFn_succ])
    (by simp [copath, push, List.ofFn_succ])

variable [Bits K]

private theorem hasCirc_push {f : K → (Fin l → K) × K} (circ : HasCirc f c) (a b : F2) :
    HasCirc (fun u : K × K => push (halfAt u a) (f (halfAt u b))) c := by
  have proj : IsProj fun v : ((Fin l → K) × K) × K => push v.2 v.1 := by unfold push; fun_prop
  exact proj.comp_circ ((circ.comp_proj ((IsProj.apply b).comp isProj_halfAt)).prodMk
    (((IsProj.apply a).comp isProj_halfAt).hasCirc (s := 0)))

theorem hasCirc_copath (circ : HasCirc G c) (x : Str l) : HasCirc (copath G x) (l * c) := by
  induction l with
  | zero => exact ((IsProj.pi fun i => i.elim0).prodMk IsProj.id).hasCirc
  | succ l ih => exact (((hasCirc_push (ih _) _ _).comp circ).congr (copath_succ x)).mono (add_one_mul l c).ge

variable [Finite K] [Zero K]

/-- A test that no circuit of size `l * c` turns into a test of the generator cannot tell these seeds from uniform ones. -/
theorem copath_any_test (circ : HasCirc G c) (x : Str l) (D : (Fin l → K) × K → ℝ)
    (h : ∀ f : K × K → _, HasCirc f (l * c) → |((law G).map f).ex D - (law f).ex D| ≤ ε) :
    |(law (copath G x)).ex D - (unif _).ex D| ≤ l * ε := by
  induction l with
  | zero =>
    rw [law_bijective (Function.bijective_iff_has_inverse.2
      ⟨Prod.snd, fun _ => rfl, fun _ => Prod.ext (Subsingleton.elim _ _) rfl⟩)]
    simp
  | succ l ih =>
    have top := h _ ((hasCirc_push (hasCirc_copath circ fun i => x i.succ) (x 0 + 1) (x 0)).mono (by gcongr; omega))
    have below := (unif K).abs_ex_sub_le_const fun k => ih (fun i => x i.succ) (fun v => D (push k v)) fun f hf =>
      h (fun u => push k (f u)) ((IsProj.comp_circ (by unfold push; fun_prop) hf).mono (by gcongr; omega))
    have halves : (law fun u : K × K => (halfAt u (x 0 + 1), halfAt u (x 0))) = unif _ := by
      rcases F2.eq_zero_or_one (x 0) with e | e <;> rw [e]
      exacts [law_bijective (Equiv.prodComm K K).bijective, rfl]
    have whole : (law fun v : K × (Fin l → K) × K => push v.1 v.2) = unif _ :=
      law_bijective ((Equiv.prodAssoc _ _ _).symm.trans ((Fin.consEquiv fun _ => K).prodCongr (.refl K))).bijective
    rw [law_comp halves fun u => push u.1 (copath G (fun i => x i.succ) u.2), law_prod (Ξ := K) (Ω := K)] at top
    rw [funext (copath_succ x), ← whole, law_prod (Ξ := K), Nat.cast_succ, add_one_mul, add_comm _ ε]
    exact (abs_sub_le _ _ _).trans (add_le_add top below)

/-- **The value at `x` looks uniform, given the key punctured at `x`,** to every test that no circuit of size `l * c` turns
into a test of the generator. -/
theorem ggmPuncture_any_test (circ : HasCirc G c) (x : Str l) (D : PuncturedKey 1 l K × K → ℝ)
    (h : ∀ f : K × K → _, HasCirc f (l * c) → |((law G).map f).ex D - (law f).ex D| ≤ ε) :
    |(law fun k => (ggmPuncture G k fun _ => x, ggm G k (List.ofFn x))).ex D -
      ((law fun k => ggmPuncture G k fun _ => x).prod (unif K)).ex D| ≤ 2 * (l * ε) := by
  classical
  let key (s : Fin l → K) : PuncturedKey 1 l K :=
    (fun _ => x, fun v => if OffPaths (fun _ : Fin 1 => x) (sibling x v.2) then s v.2 else 0)
  have read : IsProj key := by unfold key; fun_prop
  have switch {g : (Fin l → K) × K → PuncturedKey 1 l K × K} (hg : IsProj g) :=
    copath_any_test circ x (fun v => D (g v)) fun f hf => h _ (hg.comp_circ hf)
  have there := switch ((read.comp IsProj.id.fst).prodMk IsProj.id.snd)
  have back := (unif K).abs_ex_sub_le_const fun u => switch ((read.comp IsProj.id.fst).prodMk (IsProj.const u))
  simp only [ex_unif_pair, Law.ex_const] at there back
  rw [Law.ex_comm] at there
  rw [Law.ex_prod', two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add there ((abs_sub_comm _ _).trans_le back))

end Cryptography
