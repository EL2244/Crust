import Vrf.Symmetric.Ideal.Proof.Ascon
/-! # The games can be won, and the premises hold together -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Witness
open Common hiding right
open Classical Vrf.Core Qrom Function Vole
variable {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K)

/-- Asks for one value, inverts P on it, and lists the offset of the key that the input shows. -/
def invert (x : M.In) : M.keyed.values.guessing.Player (List K) := fun pk =>
  .ask (.inr (.output x)) fun y => .ask (.inl (.inr (false, y.getD 0))) fun a : M.X =>
    .ask (.inl (.inl (.inl (M.inputAt pk x)))) fun v => .ret [M.offset (invFun M.inn (a - M.block _ v))]
/-- Tests one guess at the offset. -/
def probe (g : K) : M.keyed.tested.Player Prop := fun _ => .ask (.inr (.peek g)) fun r => .ret r.isSome
/-- With no key added at the end, one value and one inverse call give the offset. -/
def Unmasked : Prop := ∀ (Z G K : Type) (V : Z → Type) (RG : G → Type) (M : Mode V RG K) ν (E : Env G RG) x, M.Ok ν → Whole E →
  M.out = 0 → M.keyed.listing (M.world ν E) (invert M x) = 1 ∧ Mode.Budget (invert M x) 0 0 1 0 0 2 1
/-- One test tells the games apart with the chance that the guess is right. -/
def Probed : Prop := ∀ (Z G K : Type) (V : Z → Type) (RG : G → Type) (M : Mode V RG K) ν (E : Env G RG) g, M.Ok ν → Whole E →
  M.keyed.telling (M.world ν E) (unif _) (unif _) (probe M g) = mass (unif M.Key) {k | M.offset k = g}
/-- A guess counts if it came before the request, and not if it came after. -/
def Timed : Prop := ∀ (Z G K : Type) (V : Z → Type) (RG : G → Type) (M : Mode V RG K) (x : M.In) (y : M.X),
  M.keyed.Early [⟨.output x, some y⟩, ⟨.act (.inr (x, y)), ()⟩] ∧ ¬ M.keyed.Early [⟨.act (.inr (x, y)), ()⟩, ⟨.output x, some y⟩]
/-- The Ascon mode meets the premises of the general bounds. -/
def Meets : Prop := ∀ (In Z : Type) (V : Z → Type), let M := AsconVrf.mode (V := V) AsconVrf.direct In (·.elim)
  M.Ok (AsconVrf.law _ In) ∧ M.Load 3 2 AsconVrf.load ∧ M.Guess (1 / 2 ^ 128)

theorem keygen_mean (g) (P : Equiv.Perm M.X) (φ : M.Key → ENNReal) :
    mean (fixed (join g (both P)) M.keyed.keygen) (fun y => φ y.2) = mean (unif M.Key) φ := by
  simp only [mean_fixed_sample, mean_fixed_map, mean_const]
theorem world_pr {ν E} (hE : Whole E) (p : Prog M.Call M.Ans Prop) (ω : PMF Prop)
    (h : ∀ g P, mean (fixed (join g (both P)) p) ind = mean ω ind) : (M.world ν E).Pr p = (ω True).toReal := by
  rw [Env.Pr, Mode.world, idealPerm, law_table, ← Env.law_sample (Core.beside (.random ν) E) ω]
  refine Proof.pr_eq (tabled hE) fun g => ?_
  simp only [← mean_ind_true, mean_fixed_sample, fixed_drop, h, mean_const]
  exact congrArg (mean · ind) (PMF.bind_pure ω).symm
theorem unmasked : Unmasked := fun Z G K V RG M ν E x ok hE h => by
  refine ⟨(world_pr M hE _ (.pure True) fun g P => ?_).trans (by simp), fun pk => (Counted.classical ?_).mono zero_le_one le_rfl le_rfl le_rfl,
    fun pk => (Counted.classical ?_).mono zero_le_one le_rfl le_rfl le_rfl, fun pk => ?_⟩
  · simp only [System.game, Quantum.Code.run, bind_map_left, mean_pure, ind_true]
    rw [mean_fixed]
    refine (mean_congr _ fun y _ => (mean_pure _ _).trans (ind_pos (Or.inl ?_))).trans (mean_const _ _)
    simp [h, both, join, leftInverse_invFun ok.inn _]
  · exact ⟨le_rfl.trans (Nat.zero_le _), fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  · exact ⟨one_le_two, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem probed : Probed := fun Z G K V RG M ν E g ok hE => by
  have r : M.keyed.tested.real (M.world ν E) (probe M g) = ((unif M.Key).map (M.offset · = g) True).toReal :=
    world_pr M hE _ _ fun t P => by
      simp only [System.bare, Quantum.Code.run, bind_map_left, mean_map]
      rw [← keygen_mean M t P, mean_fixed]
      refine congrArg _ (funext fun y => (mean_pure _ _).trans (ind_congr ?_))
      show (if g = M.offset y.2 then some y.2 else none).isSome = true ↔ M.offset y.2 = g
      by_cases c : g = M.offset y.2
      · rw [if_pos c]; exact iff_of_true rfl c.symm
      · rw [if_neg c]; exact iff_of_false (by simp) (Ne.symm c)
  have i : (M.world ν E).Pr (((M.keyed.blank (unif _)).game fun _ => unif M.X).run (probe M g) ()) = (PMF.pure False True).toReal :=
    world_pr M hE _ _ fun t P => by
      rw [mean_pure, ind_false]
      exact le_zero_iff.1 ((mean_bind _ _ _).le.trans (mean_le _ fun pk _ => (mean_pure _ _).le.trans (ind_neg (by simp)).le))
  rw [Keyed.telling, System.Sim.delta, r, i, ← mean_ind_true, mean_map, mean_ind]
  simp [mass]
theorem timed : Timed := fun Z G K V RG M x y => by
  refine ⟨⟨x, y, [], List.suffix_cons _ _, ⟨fun ⟨_, _, h⟩ => h, by simp⟩, List.mem_cons_self⟩, fun ⟨x', y', l, a, b, c⟩ => ?_⟩
  rcases List.suffix_cons_iff.1 a with e | e
  · cases e; exact b.2 _ List.mem_cons_self
  · rcases List.suffix_cons_iff.1 e with e | e
    · cases e
    · simp at e
theorem meets : Meets := fun In _ _ =>
  ⟨AsconVrf.mode_ok In (·.elim) (fun _ => trivial) fun _ => trivial, AsconVrf.loads In⟩
end Vrf.Symmetric.Ideal.Witness
