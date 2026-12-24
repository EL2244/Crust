import NoisyXor.Generator.Die

/-! # With enough secrets, the favorites themselves look uniform

If errors are so rare that probably no equation has one, then the favorites form a generator without any noise. A uniform
mask makes the true values of every equation uniform, whatever the predicate. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography

variable {G : GateSet} {W I Left Secret : Type} [Fintype W] [Nonempty W] [Bits W] [Fintype I] [Finite Secret]
  [Nonempty Secret] [Bits Left] [Faithful Left] [Fintype Left] {lefts : Law (I → Left)} {value : Left → Secret → F2}
  {h q s : ℕ} {μ ε : ℝ}

theorem Bets.favorites_look_uniform (B : Bets W)
    (hard : LooksUniformGiven G (s + Fintype.card I * tableSize (Left × F2) W) ε lefts (noisyValues μ value)) :
    LooksUniformGiven G s (h * ε + Fintype.card I * B.error μ h) lefts fun left =>
      law fun (seed : Str h × (Fin h → Secret)) i =>
        favoriteFace (B.die μ fun t => seed.1 t + value (left i) (seed.2 t)) := by
  refine (LooksUniformGiven.mix (unif (Str h)) (B.tosses_look_uniform hard)).of_close fun left => ?_
  unfold Bets.tosses
  rw [law_prod', Law.bind_comm (unif (Str h)), ← unif_fun]
  refine Close.bind _ fun x => ?_
  have one (p : Law W) : Close (p.pr (· ≠ favoriteFace p)) (Law.pure (favoriteFace p)) p := by
    simpa using (close_map_map p (fun c => c) fun _ => favoriteFace p).symm
  have all := Close.bind_ex (unif (Str h)) fun mask => Close.pi fun i => one (B.die μ fun t => mask t + value (left i) (x t))
  simp only [Law.pi_pure, Law.ex_sum] at all
  refine all.mono (le_of_eq ((Finset.sum_congr rfl fun i _ => ?_).trans (by simp : ∑ _i : I, B.error μ h = _)))
  exact ex_unif_comp (law_add_right fun t => value (left i) (x t)) fun ξ : Str h =>
    (B.die μ ξ).pr (· ≠ favoriteFace (B.die μ ξ))

/-- There is a rounding function `dec` that turns the `h` masked true values of each equation into one pseudorandom bit. -/
theorem exists_noiseless_generator (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (enough : 4 + 8 * q ≤ (1 - 2 * μ) ^ 2 * h)
    (hard : LooksUniformGiven G (s + Fintype.card I * tableSize (Left × F2) F2) ε lefts (noisyValues μ value)) :
    ∃ dec : Str h → F2, LooksUniformGiven G s (h * ε + Fintype.card I * (1 / 2 ^ q)) lefts fun left =>
      law fun (seed : Str h × (Fin h → Secret)) i => dec fun t => seed.1 t + value (left i) (seed.2 t) := by
  refine ⟨fun ξ => favoriteFace ((Die.teams F2).die μ ξ), ((Die.teams F2).favorites_look_uniform hard).mono le_rfl ?_⟩
  gcongr
  exact Die.teams_error_le (h' := 1) h0 h1 (by simp) (by simpa using enough)

end NoisyXor
