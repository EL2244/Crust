import Vrf.Vole.Proof.Quantum.CipherMain
import Vrf.Vole.Proof.Quantum.Digest
/-! # Step 1 with digests, on the cipher -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Function Qrom Late Nizk Fintype
open scoped ENNReal
attribute [local implicit_reducible] hashed hashedFaker
namespace CipherTree
variable {F : CipherTree} {sh : F.Salts} {E : F.Cip} {g g' : F.Tb} {A : F.Pts → Prop} {P : Type}
theorem merge_off {z : F.Pts} (h : ¬ ∃ σ, z.isTree σ) : F.merge sh E g z = g z := by
  cases z <;> first | rfl | exact (h ⟨_, rfl⟩).elim
theorem merge_congr {z : F.Pts} (h : g z = g' z) : F.merge sh E g z = F.merge sh E g' z := by cases z <;> first | rfl | exact h
theorem merge_patch (hA : ∀ z, A z → ¬ ∃ σ, z.isTree σ) (B) : F.merge sh E (Late.patch A B g) = Late.patch A B (F.merge sh E g) := funext fun z => by
  by_cases a : A z
  · rw [merge_off (hA z a), Late.patch, Late.patch, if_pos a, if_pos a]
  · rw [Late.patch, if_neg a]; exact merge_congr (if_neg a)
theorem merge_fill {O : Ov (S := F.S) F.X F.R} (hO : ∀ z, O z ≠ none → ¬ ∃ σ, z.isTree σ) :
    F.merge sh E (Late.fill O g) = Late.fill O (F.merge sh E g) := funext fun z => by
  by_cases a : O z = none
  · rw [Kit.fill_none a]; exact merge_congr (Kit.fill_none a)
  · rw [merge_off (hO z a)]; exact Kit.fill_congr (merge_off (hO z a)).symm
variable [Fintype F.Pts]
theorem onNew_laws (hA : ∀ z, A z → ¬ ∃ σ, z.isTree σ) (f : Kern F.Ans P) : onNew (laws sh E) A f g = onNew Pt.law A f g := by
  refine ext_mean fun φ => ?_
  have a (B) : Late.patch A (F.merge sh E B) g = Late.patch A B g := funext fun z => if_ctx_congr .rfl (fun a => merge_off (hA z a)) fun _ => rfl
  have b (B T) : Late.cover A (F.merge sh E B) T = Late.cover A B T := funext fun z =>
    congrArg (Option.or _) (if_ctx_congr .rfl (fun a => congrArg some (merge_off (hA z a))) fun _ => rfl)
  simp only [onNew, mean_bind, mean_laws, a, b]
theorem onNew_merge (hA : ∀ z, A z → ¬ ∃ σ, z.isTree σ) (f : Kern F.Ans P) :
    onNew Pt.law A (fun g => f (F.merge sh E g)) g = onNew Pt.law A f (F.merge sh E g) := by
  simp only [onNew, merge_patch hA]
theorem cores_merge {St K N : Type} {core : ℕ → Bool → St → K → N → (ℕ → F.z.D) → Kern F.Ans P} {top}
    (co : Kit.Cores (S := F.S) (R := F.R) (X := F.X) core top) :
    Kit.Cores (S := F.S) (R := F.R) (X := F.X) (fun n b s σ x hs g => core n b s σ x hs (F.merge sh E g)) top := by
  have off {j y} (z : F.Pts) (h : z.pre j top = some y) : ¬ ∃ σ, z.isTree σ := by
    rintro ⟨σ, t⟩; cases z <;> first | exact t | cases h
  exact ⟨fun _ _ _ _ _ _ _ _ m h => co.near _ _ _ _ _ _ _ _ m fun z c => merge_congr (h z c), fun _ _ _ _ _ _ _ => co.own _ _ _ _ _ _ _,
    fun j b μ y s σ x g l h => (onNew_merge off _).trans ((co.digest j b μ y s σ x _ l h).trans (onNew_merge off _).symm),
    fun μ y s σ x g h => (onNew_merge off _).trans ((co.plan μ y s σ x _ h).trans (onNew_merge off _).symm)⟩
variable {G : Type} {RG : G → Type} (side : Table RG) (D : F.Salts) (E)
/-- The player does not read the tables of nodes and leaves. -/
theorem game_merge {p : F.Pl RG P Prop} (f : F.Tb → F.R.St → PMF (F.Out' P)) : won (game side D E (p := p) f) =
    won (play (Math.join side (F.extra D E)) True (pi Pt.law) (fun g => f (F.merge (F.sh D) E g)) (p.via F.split)) := by
  simp only [won, game, play, mean_bind, mean_laws]
  refine congrArg _ (congrArg _ (funext fun g => congrArg (mean · _) ?_))
  rw [lawWith_via, lawWith_via]
  congr 1; funext c l
  rcases c with c | (z | c) | s
  · rfl
  · cases z <;> rfl
  · rfl
  · rfl
variable [F.Way]
omit [Fintype F.Pts] in
theorem lost_topped (side : Table RG) (τ) {p : Asker RG F.Ans F.R.St Unit (Proof F.kit.O) Prop} {n : ℕ} (hn : Law.Calls proves p n) (w f) :
    lost (play side True τ (F.kit.topped w f) p) ≤ 0 := by
  have := lost_once side τ le_rfl hn (wit := w) (f := fun g s σ r => (unif F.kit.T.Tops).bind fun a =>
    (f σ r s a g).map fun y => ⟨y.1, some σ, y.2, False⟩) (fun g s σ r y hy => by
      obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl) fun _ _ _ _ => by simp [mean_map]
  rwa [mul_zero] at this
omit [Fintype F.Pts] in
theorem first_digests (fine : F.Fine) (dg : F.kit.Digests) : F.First (chained (F.R.more + 3) (card F.z.D)) := by
  intro _ G RG side p j q d h n D E w hp
  have ps := plays_split side hp
  have pn : Law.Calls proves (p.via F.split) n := calls_of ps.2 fun c => by cases c <;> rfl
  have inj : Injective F.X.tag := tag_inj fine.2.2.2.2
  let K := F.marks.keys
  have fo := Kit.firsts_ok (κ := F.kit) (K := K) (wit := w) inj
  have c : mean (pi (laws (F.sh D) E)) (fun g => ind (¬ K.good g)) ≤ ind (¬ F.Good E) := by
    rw [mean_laws]; exact mean_le _ fun g _ => ind_mono fun n h => n fun σ => h _
  have c' := ENNReal.toReal_mono (ind_ne_top _) c
  have step {f} (fit : (F.kit.firsts K w).Fits f) : |won (game side D E (p := p) (F.kit.topped w f)) -
      won (game side D E (p := p) (F.kit.topped w ((F.kit.firsts K w).anew Pt.law f)))| ≤
      √(Core.work (j * q) d h * (16 / card F.Seed ^ 2)) + (ind (¬ F.Good E)).toReal := by
    have a := plants _ _ _ _ _ _ _ (Math.join side (F.extra D E)) True _ _ _ (p.via F.split) j q d h _ (by positivity)
      (Slices.slots_ok (ν := laws (F.sh D) E) fo fit) ps.1
    rw [Slices.right_eq, show (F.kit.firsts K w).anew (laws (F.sh D) E) f = (F.kit.firsts K w).anew Pt.law f from by
      funext σ r s a g; exact onNew_laws (fun z n => (fo.inside _ _ _ _ n).2) _] at a
    exact a.trans (add_le_add (add_le_of_nonpos_right (lost_topped _ _ pn ..)) c')
  have f := Kit.firsts_fit (K := K) (wit := w) dg Fix.ok
  have a := step f.1
  have b := step f.2
  rw [Kit.topped_plain, show F.kit.plainK = F.kit.coreK 0 false (Kit.draws F.X 0) from Kit.plain_eq] at a
  rw [Kit.anew_mid Fix.ok, ← Kit.mid] at b
  have wr (g s) : ∀ y ∈ (F.kit.opening K w g s).support, ∀ z, y.2 z ≠ none → (¬ ∃ σ, z.isTree σ) ∧ z.after = none := fun y hy z hz => by
    obtain ⟨x, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    cases x with
    | none => cases (PMF.mem_support_pure_iff ..).1 hy; exact (hz rfl).elim
    | some x =>
      obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨B, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨k, -, hy⟩ := (PMF.mem_support_map_iff ..).1 hy
      cases hy
      have : F.kit.firstSlice K x.1 a g z := by_contra fun n => hz (if_neg n)
      rcases this with ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ <;> exact ⟨nofun, rfl⟩
  have c := (cores_merge (sh := F.sh D) (E := E) (Kit.cores dg Fix.ok)).middle (π := fun g => F.kit.opening K w (F.merge (F.sh D) E g))
    (game := fun f => won (play (Math.join side (F.extra D E)) True (pi Pt.law) f (p.via F.split))) (fun g g' e => ?_)
    (fun g s y hy z hz => by_contra fun c => hz (wr _ _ y hy z c).2)
    (grading_gap (c := 2 * (√(Core.work (j * q) d h * (n / card F.z.D)) + n ^ 2 / 2 / card F.z.D)))
    (fun pre f f' x y z => by
      simpa only [Nat.cast_one, one_mul] using refresh _ _ _ pre f f' ps.1 (n := n) (calls_of pn fun c => by cases c <;> rfl) x y z)
    (Way.ζ (F := F)).top_le.2
  · have e (b) : led (fun g => F.kit.opening K w (F.merge (F.sh D) E g)) (Kit.dealt (fun n b s σ (x : Kit.Note F.R F.X × F.kit.Coin) hs g =>
        F.kit.coreAt n b s σ x.1 x.2 hs (F.merge (F.sh D) E g)) 1 b (Kit.draws F.X 1)) = fun g => F.kit.topped w
        ((F.kit.firsts K w).anew Pt.law (F.kit.coreK 0 b (Kit.draws F.X 0))) (F.merge (F.sh D) E g) := by
      rw [← Kit.anew_first dg Fix.ok, Kit.topped_led]
      funext g s
      refine bind_congr_support _ fun y hy => ?_
      simp only [Kit.dealt, Kit.coreC, merge_fill fun z n => (wr _ _ y hy z n).1]
    simp only [e, ← game_merge] at c
    have x : 0 ≤ √(Core.work (j * q) d h * (n / card F.z.D)) := by positivity
    have y : (0 : ℝ) ≤ n ^ 2 / card F.z.D := by positivity
    have z : (0 : ℝ) ≤ F.R.more := by positivity
    rw [div_right_comm] at c
    rw [chained, mul_div_assoc (Core.work ..), mul_div_assoc 4]
    rw [abs_le] at a b c
    push_cast at c ⊢
    refine ⟨by positivity, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith [a.1, a.2, b.1, b.2, c.1, c.2]
  · funext s
    simp only [Kit.opening, Kit.pick_congr (κ := F.kit) (g := F.merge (F.sh D) E g) (g' := F.merge (F.sh D) E g')
      (fun z n => merge_congr (e z (by cases z <;> first | rfl | exact n.elim))) w,
      fun σ => Kit.slice_congr (κ := F.kit) (K := K) (σ := σ) (g := F.merge (F.sh D) E g) (g' := F.merge (F.sh D) E g')
        fun z n => merge_congr (e z (by cases z <;> first | rfl | exact n.elim))]
end CipherTree
end Vrf.Vole
